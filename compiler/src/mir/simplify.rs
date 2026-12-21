//! Tidying a body's control-flow graph: done once it's built, and again after drops are
//! elaborated, which leaves jumps to small blocks behind.

use crate::{
    index::{Idx, IndexVec},
    mir::{
        AssertMsg, BlockData, BlockId, Body, Local, Operand, Place, Proj, Rvalue, START_BLOCK,
        StatementKind, TerminatorKind,
    },
};

/// Makes jumps to empty blocks that only jump on go straight to where those go, removes the
/// blocks nothing reaches, joins each block that only one other jumps to onto that one, and
/// removes the locals nothing uses. What's left is numbered in order.
pub fn simplify(body: &mut Body) {
    let mut blocks = std::mem::take(&mut body.blocks).into_raw();
    let n = blocks.len();

    // Where a jump to each block ends up, past empty blocks that only jump on. (The count
    // stops it in a loop of them, as in `loop {}`.)
    let forward: Vec<BlockId> = (0..n)
        .map(|mut b| {
            for _ in 0..n {
                match blocks[b].terminator.kind {
                    TerminatorKind::Goto(target)
                        if blocks[b].stmts.is_empty() && target.index() != b =>
                    {
                        b = target.index();
                    }
                    _ => break,
                }
            }
            BlockId::new(b)
        })
        .collect();
    for block in &mut blocks {
        for succ in block.terminator.kind.successors_mut() {
            *succ = forward[succ.index()];
        }
    }

    let mut live = vec![false; n];
    let mut stack = vec![START_BLOCK];
    while let Some(b) = stack.pop() {
        if std::mem::replace(&mut live[b.index()], true) {
            continue;
        }
        stack.extend(blocks[b.index()].terminator.kind.successors());
    }
    let mut preds = vec![0usize; n];
    for (b, block) in blocks.iter().enumerate() {
        if live[b] {
            for succ in block.terminator.kind.successors() {
                preds[succ.index()] += 1;
            }
        }
    }
    // Join each `goto` to a block only it reaches.
    let mut joined = vec![false; n];
    for b in 0..n {
        if !live[b] || joined[b] {
            continue;
        }
        while let TerminatorKind::Goto(target) = blocks[b].terminator.kind {
            let t = target.index();
            if t == b || target == START_BLOCK || preds[t] != 1 || joined[t] {
                break;
            }
            let span = blocks[t].terminator.span;
            let taken = std::mem::replace(
                &mut blocks[t],
                BlockData {
                    stmts: vec![],
                    terminator: crate::mir::Terminator {
                        kind: TerminatorKind::Unreachable,
                        span,
                    },
                },
            );
            blocks[b].stmts.extend(taken.stmts);
            blocks[b].terminator = taken.terminator;
            joined[t] = true;
        }
    }

    // Number what's left in reverse postorder, so that a block comes after those that jump
    // to it (but for the jumps back of loops). Of the blocks one jumps to, the first made
    // comes first: the `then` of an `if` before the `else`, and arms in order.
    let mut postorder = vec![];
    let mut seen = vec![false; n];
    let mut stack = vec![(START_BLOCK, false)];
    while let Some((b, done)) = stack.pop() {
        if done {
            postorder.push(b.index());
            continue;
        }
        if std::mem::replace(&mut seen[b.index()], true) {
            continue;
        }
        stack.push((b, true));
        // The last pushed is visited first, and so comes last.
        let mut succs = blocks[b.index()].terminator.kind.successors();
        succs.sort();
        for succ in succs {
            if !seen[succ.index()] {
                stack.push((succ, false));
            }
        }
    }
    let mut new_index = vec![None; n];
    let mut slots: Vec<Option<BlockData>> = blocks.into_iter().map(Some).collect();
    let mut kept = IndexVec::new();
    for &b in postorder.iter().rev() {
        let block = slots[b].take().expect("each block is numbered once");
        new_index[b] = Some(kept.push(block));
    }
    for block in kept.iter_mut() {
        for succ in block.terminator.kind.successors_mut() {
            *succ = new_index[succ.index()].expect("a kept block only jumps to kept ones");
        }
    }
    body.blocks = kept;
    remove_unused_locals(body);
}

/// Removes the temporaries and variables nothing in `body` uses, numbering the rest in
/// order. The return value and the arguments stay.
fn remove_unused_locals(body: &mut Body) {
    let mut used = vec![false; body.locals.len()];
    used[..=body.arg_count].fill(true);
    for_each_local(body, &mut |local| used[local.index()] = true);
    let mut new_index = vec![None; used.len()];
    let mut locals = IndexVec::new();
    for (i, decl) in std::mem::take(&mut body.locals)
        .into_raw()
        .into_iter()
        .enumerate()
    {
        if used[i] {
            new_index[i] = Some(locals.push(decl));
        }
    }
    body.locals = locals;
    for_each_local(body, &mut |local| {
        *local = new_index[local.index()].expect("a used local is kept")
    });
}

/// Calls `f` on every mention of a local in `body`'s blocks.
fn for_each_local(body: &mut Body, f: &mut impl FnMut(&mut Local)) {
    fn place(p: &mut Place, f: &mut impl FnMut(&mut Local)) {
        f(&mut p.local);
        for proj in &mut p.projection {
            if let Proj::Index(local) = proj {
                f(local);
            }
        }
    }
    fn operand(o: &mut Operand, f: &mut impl FnMut(&mut Local)) {
        match o {
            Operand::Copy(p) | Operand::Move(p) => place(p, f),
            Operand::Const(_) => {}
        }
    }
    for block in body.blocks.iter_mut() {
        for stmt in &mut block.stmts {
            match &mut stmt.kind {
                StatementKind::Assign(p, rvalue) => {
                    place(p, f);
                    match &mut **rvalue {
                        Rvalue::Use(o)
                        | Rvalue::UnaryOp(_, o)
                        | Rvalue::Cast(_, o, _)
                        | Rvalue::Repeat(o, _) => operand(o, f),
                        Rvalue::Ref(_, p) | Rvalue::Discriminant(p) | Rvalue::Len(p) => place(p, f),
                        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
                            operand(a, f);
                            operand(b, f);
                        }
                        Rvalue::Aggregate(_, ops) | Rvalue::Build(_, ops) => {
                            ops.iter_mut().for_each(|o| operand(o, f))
                        }
                        Rvalue::Global(_) => {}
                    }
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => f(local),
                StatementKind::Snapshot(_, o) => operand(o, f),
            }
        }
        match &mut block.terminator.kind {
            TerminatorKind::SwitchInt { discr, .. } => operand(discr, f),
            TerminatorKind::Call {
                func, args, dest, ..
            } => {
                operand(func, f);
                args.iter_mut().for_each(|o| operand(o, f));
                place(dest, f);
            }
            TerminatorKind::Assert { cond, msg, .. } => {
                operand(cond, f);
                match msg {
                    AssertMsg::Overflow(_, a, b) => {
                        operand(a, f);
                        operand(b, f);
                    }
                    AssertMsg::NegOverflow(a)
                    | AssertMsg::DivByZero(a)
                    | AssertMsg::RemByZero(a)
                    | AssertMsg::Pattern(a, _) => operand(a, f),
                    AssertMsg::BoundsCheck { len, index } => {
                        operand(len, f);
                        operand(index, f);
                    }
                }
            }
            TerminatorKind::Drop { place: p, .. } => place(p, f),
            TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Unreachable => {}
        }
    }
}
