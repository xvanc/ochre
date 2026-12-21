//! `const fn`: checking the promise that a function can run while compiling.
//!
//! Any function can run while compiling if what it does can be done then: whether it can is
//! worked out, not declared. `const fn` is a promise of it in the signature, checked where
//! the function is defined (for a generic one, for each instance of it that's used) rather
//! than where something calls it. Its code, and the code of every function it may call
//! (including the `drop`s it runs), mustn't:
//!
//! - call a function with no body, as one declared in an `extern` block: its code isn't
//!   there to run;
//! - call through a function pointer, which may point to any function;
//! - read or write a `static mut`, which while compiling only has its first value.
//!
//! Code that only runs at run time isn't checked: the way `if @is_constant(x) { .. } else
//! { .. }` doesn't go while compiling, where every value is known.
//!
//! What runs can still fail, as it could at run time: an assertion, or a dereference of a
//! pointer made from an integer. A function that only runs while compiling is `const`
//! without saying so, and isn't checked.

use std::collections::HashSet;

use crate::{
    ast::Mutability,
    diagnostics::{Diag, ErrorReported},
    eval::Value,
    hir::{DefId, DefKind},
    mir::{BlockId, Body, Local, Operand, Rvalue, START_BLOCK, StatementKind, TerminatorKind},
    span::Span,
    symbol::sym,
    tcx::{AdtFields, TyCtxt},
    ty::{Instance, Ty, TyKind},
};

/// What stops code running while compiling.
enum Blocker {
    /// A call of the function, which has no body.
    NoBody(DefId),
    /// A call through a function pointer.
    Indirect,
    /// A use of the `static mut`.
    MutGlobal(DefId),
}

/// The first thing found that stops it running while compiling, and where.
type Found = Option<(Blocker, Span)>;

/// Checks that `inst`, an instance of a `const fn` whose `const` is at `constness`, can run
/// while compiling, reporting what stops it if it can't.
pub fn check(tcx: &TyCtxt<'_>, inst: &Instance, constness: Span) {
    let mut seen = HashSet::new();
    let mut path = vec![];
    // An error in the code of a function it calls was reported where that's checked.
    let Ok(Some((blocker, at))) = find(tcx, inst, &mut seen, &mut path) else {
        return;
    };
    let name = |inst: &Instance| tcx.def_name(inst.def);
    let (what, why) = match blocker {
        Blocker::NoBody(def) => (
            format!("calls `{}`, which has no body", tcx.def_name(def)),
            "a function with no body, as one in an `extern` block, can only be called at run time",
        ),
        Blocker::Indirect => (
            "calls through a function pointer".to_string(),
            "which function that is is only known as it runs, so it can't be checked",
        ),
        Blocker::MutGlobal(def) => (
            format!("uses the `static mut` `{}`", tcx.def_name(def)),
            "while compiling, a `static mut` only has its first value: it changes at run time",
        ),
    };
    let diag = Diag::error(format!(
        "`{}` is declared `const`, but can't run while compiling",
        name(inst)
    ));
    let mut diag = match path.first() {
        None => diag.primary(at, format!("this {what}")),
        Some((callee, span)) => diag.primary(
            *span,
            format!(
                "this calls `{}`, which can't run while compiling",
                name(callee)
            ),
        ),
    }
    .secondary(constness, "declared `const` here");
    match path.first() {
        None => {}
        Some(_) => {
            for pair in path.windows(2) {
                let [(caller, _), (callee, span)] = pair else {
                    unreachable!("windows of 2");
                };
                diag = diag.span_note(
                    *span,
                    format!("`{}` calls `{}` here", name(caller), name(callee)),
                );
            }
            let (last, _) = path.last().expect("not empty");
            diag = diag.span_note(at, format!("`{}` {what} here", name(last)));
        }
    }
    diag = diag.note(why);
    if !inst.generics.is_empty() {
        diag = diag.note(format!("in `{}`", tcx.instance_name(inst)));
    }
    tcx.dcx.emit_once(diag);
}

/// Searches `inst`'s code, and then the code of what it calls, depth first, for what stops
/// it running while compiling. `path` is the calls that led here, each with where it is in
/// the caller: when something is found, the calls that lead to it.
fn find(
    tcx: &TyCtxt<'_>,
    inst: &Instance,
    seen: &mut HashSet<Instance>,
    path: &mut Vec<(Instance, Span)>,
) -> Result<Found, ErrorReported> {
    if !seen.insert(inst.clone()) {
        return Ok(None);
    }
    let span = tcx.hir.def(inst.def).span;
    if tcx.typeck(inst, span)?.comptime_only {
        return Ok(None);
    }
    let body = tcx.mir(inst, span)?;
    for block in run_while_compiling(&body) {
        let block = &body.blocks[block];
        for stmt in &block.stmts {
            if let StatementKind::Assign(_, rvalue) = &stmt.kind
                && let Rvalue::Global(def) = **rvalue
                && let DefKind::Global(global) = &tcx.hir.def(def).kind
                && global.mutability == Mutability::Mut
            {
                return Ok(Some((Blocker::MutGlobal(def), stmt.span)));
            }
        }
        let term = &block.terminator;
        let mut callees = vec![];
        match &term.kind {
            TerminatorKind::Call { func, .. } => match func {
                Operand::Const(Value::Fn(callee)) => callees.push(callee.clone()),
                Operand::Const(Value::Builtin(_)) => {}
                _ => return Ok(Some((Blocker::Indirect, term.span))),
            },
            TerminatorKind::Drop { place, .. } => {
                drop_fns(tcx, place.ty(tcx, &body.locals).ty, term.span, &mut callees)?;
            }
            _ => {}
        }
        for callee in callees {
            if let DefKind::Fn(f) = &tcx.hir.def(callee.def).kind
                && f.body.is_none()
            {
                return Ok(Some((Blocker::NoBody(callee.def), term.span)));
            }
            path.push((callee.clone(), term.span));
            if let Some(found) = find(tcx, &callee, seen, path)? {
                return Ok(Some(found));
            }
            path.pop();
        }
    }
    Ok(None)
}

/// The blocks of `body` that may run while compiling, in order: those reached from the start
/// without going the way a branch on `@is_constant` goes at run time.
fn run_while_compiling(body: &Body) -> Vec<BlockId> {
    let is_constant = |func: &Operand| {
        matches!(
            func,
            Operand::Const(Value::Builtin(sym::is_constant | sym::is_comptime))
        )
    };
    // The locals `@is_constant` answers into, which are `true` while compiling.
    let answers: HashSet<Local> = body
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator.kind {
            TerminatorKind::Call { func, dest, .. }
                if is_constant(func) && dest.projection.is_empty() =>
            {
                Some(dest.local)
            }
            _ => None,
        })
        .collect();
    let mut reached = HashSet::from([START_BLOCK]);
    let mut todo = vec![START_BLOCK];
    while let Some(block) = todo.pop() {
        let kind = &body.blocks[block].terminator.kind;
        let next = match kind {
            TerminatorKind::SwitchInt {
                discr: Operand::Copy(place) | Operand::Move(place),
                targets,
                otherwise,
            } if place.projection.is_empty() && answers.contains(&place.local) => {
                vec![
                    targets
                        .iter()
                        .find(|(v, _)| *v == 1.into())
                        .map_or(*otherwise, |&(_, b)| b),
                ]
            }
            _ => kind.successors(),
        };
        for b in next {
            if reached.insert(b) {
                todo.push(b);
            }
        }
    }
    let mut blocks: Vec<BlockId> = reached.into_iter().collect();
    blocks.sort();
    blocks
}

/// The `drop` methods dropping a `ty` runs: its own, then its fields'.
fn drop_fns(
    tcx: &TyCtxt<'_>,
    ty: Ty,
    span: Span,
    out: &mut Vec<Instance>,
) -> Result<(), ErrorReported> {
    if !tcx.needs_drop(ty, span) {
        return Ok(());
    }
    out.extend(tcx.drop_method(ty, span)?);
    match tcx.kind(ty) {
        TyKind::Tuple(tys) => {
            for &ty in tys.iter() {
                drop_fns(tcx, ty, span, out)?;
            }
        }
        TyKind::Array(elem, _) => drop_fns(tcx, elem, span, out)?,
        TyKind::Adt(_) => {
            let fields = tcx.adt_fields(ty, span)?;
            let tys: Vec<Ty> = match &*fields {
                AdtFields::Struct(fields) => fields.iter().map(|f| f.ty).collect(),
                AdtFields::Enum(info) => info
                    .variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .map(|f| f.ty)
                    .collect(),
            };
            for ty in tys {
                drop_fns(tcx, ty, span, out)?;
            }
        }
        _ => {}
    }
    Ok(())
}
