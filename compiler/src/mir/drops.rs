//! Drop elaboration: making each [`Drop`](TerminatorKind::Drop) drop exactly what's there.
//!
//! As built, the MIR drops a variable where its scope ends, and a place before it's assigned
//! over, whether or not there's a value there: it may have been moved out, on every path to
//! the drop or only on some, or only in part. This works out which, from what
//! [the initialization analysis](super::init) knows at each drop:
//!
//! - all of it is there: the drop stays;
//! - none of it can be: the drop goes;
//! - it is on some paths and not others: a *drop flag*, a `bool` local kept up to date as
//!   the value is assigned and moved, says whether to drop it; and
//! - some of its parts have been moved out (as `take(t.a)` does): it's an *open drop*,
//!   which drops each part that's left, each worked out in the same way. An enum's open drop
//!   first switches on which variant it holds.
//!
//! A type with a `Drop` of its own is never dropped in parts, as no part of it can be moved
//! out. Afterwards a `Drop` always drops all of a value that's there.

use std::collections::BTreeMap;

use num_bigint::BigInt;

use crate::{
    eval::Value,
    index::Idx,
    mir::{
        BlockData, BlockId, Body, LocalDecl, Operand, Place, Proj, Rvalue, START_BLOCK, Statement,
        StatementKind, Terminator, TerminatorKind,
        init::{self, MovePaths, PathId, State},
        simplify,
    },
    span::Span,
    tcx::{AdtFields, EnumInfo, TyCtxt},
    ty::{Ty, TyKind},
};

/// Elaborates the drops in `body`, which has passed the [initialization
/// check](super::init::check).
pub fn elaborate(tcx: &TyCtxt<'_>, body: &mut Body) {
    let analysis = init::analyze(tcx, body);
    // What's known at each drop, before anything is changed.
    let drops: Vec<(BlockId, Place, BlockId, Span, State)> = body
        .blocks
        .iter_enumerated()
        .filter_map(|(block, data)| match &data.terminator.kind {
            TerminatorKind::Drop { place, target } => Some((
                block,
                place.clone(),
                *target,
                data.terminator.span,
                analysis.before_terminator(tcx, body, block)?,
            )),
            _ => None,
        })
        .collect();
    if drops.is_empty() {
        return;
    }
    let original_blocks = body.blocks.len();
    let mut e = Elaborator {
        tcx,
        body,
        paths: &analysis.paths,
        flags: BTreeMap::new(),
    };
    for (block, place, target, span, state) in drops {
        let (path, indirect) = e.paths.find(&place);
        // Behind a reference or pointer, the value is always there.
        if indirect {
            continue;
        }
        let entry = e.elaborate(path, &state, target, span);
        e.body.blocks[block].terminator.kind = TerminatorKind::Goto(entry);
    }
    e.keep_flags(original_blocks);
    simplify::simplify(body);
}

/// Whether a move path has its value at a drop.
#[derive(Clone, Copy, PartialEq)]
enum Status {
    Init,
    Dead,
    /// On some paths to the drop, and not on others.
    Maybe,
}

struct Elaborator<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    body: &'a mut Body,
    paths: &'a MovePaths,
    /// The drop flag of each path that needs one: whether it holds its value.
    flags: BTreeMap<PathId, crate::mir::Local>,
}

impl Elaborator<'_, '_> {
    fn status(&self, state: &State, path: PathId) -> Status {
        match (state.maybe_init[path], state.maybe_uninit[path]) {
            (false, _) => Status::Dead,
            (true, false) => Status::Init,
            (true, true) => Status::Maybe,
        }
    }

    /// Code that drops what's there of `path`, then goes to `succ`: its first block.
    fn elaborate(&mut self, path: PathId, state: &State, succ: BlockId, span: Span) -> BlockId {
        let tcx = self.tcx;
        let place = self.paths.place(path);
        let ty = place.ty(tcx, &self.body.locals).ty;
        if !tcx.needs_drop(ty, span) {
            return succ;
        }
        let own = self.status(state, path);
        // A part with a path of its own may only have been read, or assigned with the
        // rest: then it's dropped with the whole. (A type with its own `Drop` is never
        // taken apart; nothing can be moved out of it.)
        let together = self
            .paths
            .subtree(path)
            .into_iter()
            .all(|p| self.status(state, p) == own);
        let whole = together || tcx.has_drop_impl(ty, span);
        match own {
            Status::Dead => succ,
            Status::Init if whole => self.drop_block(place, succ, span),
            Status::Maybe if whole => {
                let drop = self.drop_block(place, succ, span);
                self.flag_switch(path, drop, succ, span)
            }
            // Some parts are there and others not: each is dropped on its own.
            Status::Init => self.open(path, state, succ, span),
            Status::Maybe => {
                let open = self.open(path, state, succ, span);
                self.flag_switch(path, open, succ, span)
            }
        }
    }

    /// Code that drops each part of `path` that's there, which (apart from the parts moved
    /// out) has its value.
    fn open(&mut self, path: PathId, state: &State, succ: BlockId, span: Span) -> BlockId {
        let tcx = self.tcx;
        let place = self.paths.place(path);
        let place_ty = place.ty(tcx, &self.body.locals);
        let fields = |adt: &AdtFields, variant: Option<u32>| -> Vec<Ty> {
            match (adt, variant) {
                (AdtFields::Struct(fields), _) => fields.iter().map(|f| f.ty).collect(),
                (AdtFields::Enum(info), Some(v)) => info.variants[v as usize]
                    .fields
                    .iter()
                    .map(|f| f.ty)
                    .collect(),
                (AdtFields::Enum(_), None) => unreachable!("an enum's parts are its variants"),
            }
        };
        match tcx.kind(place_ty.ty) {
            TyKind::Tuple(tys) => self.fields(Some(path), place, &tys, state, succ, span),
            TyKind::Adt(_) => {
                let adt = tcx
                    .adt_fields(place_ty.ty, span)
                    .expect("a type with a value has fields");
                match (&*adt, place_ty.variant) {
                    (AdtFields::Enum(info), None) => {
                        self.open_enum(path, place, info, state, succ, span)
                    }
                    (adt, variant) => {
                        let tys = fields(adt, variant);
                        self.fields(Some(path), place, &tys, state, succ, span)
                    }
                }
            }
            _ => unreachable!(
                "only structs, enums, and tuples have parts that are moved on their own"
            ),
        }
    }

    /// Code that drops the fields of `place`, of types `tys`, in order: each part with a
    /// path of its own as it is, and the others whole.
    fn fields(
        &mut self,
        path: Option<PathId>,
        place: Place,
        tys: &[Ty],
        state: &State,
        succ: BlockId,
        span: Span,
    ) -> BlockId {
        let mut next = succ;
        for (i, &ty) in tys.iter().enumerate().rev() {
            let proj = Proj::Field(i as u32, ty);
            next = match path.and_then(|p| self.paths.child(p, &proj)) {
                Some(child) => self.elaborate(child, state, next, span),
                None if self.tcx.needs_drop(ty, span) => {
                    self.drop_block(place.clone().project(proj), next, span)
                }
                None => next,
            };
        }
        next
    }

    /// Code that drops the fields of the variant the enum in `place` holds.
    fn open_enum(
        &mut self,
        path: PathId,
        place: Place,
        info: &EnumInfo,
        state: &State,
        succ: BlockId,
        span: Span,
    ) -> BlockId {
        let mut targets = vec![];
        for (v, variant) in info.variants.iter().enumerate() {
            let proj = Proj::Downcast(v as u32);
            let tys: Vec<Ty> = variant.fields.iter().map(|f| f.ty).collect();
            let variant_path = self.paths.child(path, &proj);
            let block = self.fields(
                variant_path,
                place.clone().project(proj),
                &tys,
                state,
                succ,
                span,
            );
            targets.push((variant.discr.clone(), block));
        }
        let discr = self.body.locals.push(LocalDecl {
            ty: self.tcx.int(info.repr),
            var: None,
            span,
        });
        let otherwise = self.new_block(vec![], TerminatorKind::Unreachable, span);
        let read = Statement {
            kind: StatementKind::Assign(Place::local(discr), Box::new(Rvalue::Discriminant(place))),
            span,
        };
        let switch = TerminatorKind::SwitchInt {
            discr: Operand::Move(Place::local(discr)),
            targets,
            otherwise,
        };
        self.new_block(vec![read], switch, span)
    }

    fn drop_block(&mut self, place: Place, succ: BlockId, span: Span) -> BlockId {
        self.new_block(
            vec![],
            TerminatorKind::Drop {
                place,
                target: succ,
            },
            span,
        )
    }

    /// A block that goes to `yes` if `path`'s drop flag is set, and `no` if it isn't.
    fn flag_switch(&mut self, path: PathId, yes: BlockId, no: BlockId, span: Span) -> BlockId {
        let flag = *self.flags.entry(path).or_insert_with(|| {
            self.body.locals.push(LocalDecl {
                ty: self.tcx.types.bool,
                var: None,
                span,
            })
        });
        let switch = TerminatorKind::SwitchInt {
            discr: Operand::Copy(Place::local(flag)),
            targets: vec![(BigInt::from(0), no)],
            otherwise: yes,
        };
        self.new_block(vec![], switch, span)
    }

    fn new_block(&mut self, stmts: Vec<Statement>, kind: TerminatorKind, span: Span) -> BlockId {
        self.body.blocks.push(BlockData {
            stmts,
            terminator: Terminator { kind, span },
        })
    }

    // -----------------------------------------------------------------------------------------
    // Keeping the flags
    // -----------------------------------------------------------------------------------------

    /// Sets each drop flag wherever its path is given a value or loses it, in the first
    /// `original_blocks` blocks (the rest are the drops' own).
    fn keep_flags(&mut self, original_blocks: usize) {
        if self.flags.is_empty() {
            return;
        }
        for b in 0..original_blocks {
            let block = BlockId::new(b);
            let stmts = std::mem::take(&mut self.body.blocks[block].stmts);
            let mut kept = Vec::with_capacity(stmts.len());
            for stmt in stmts {
                let mut effects = vec![];
                match &stmt.kind {
                    StatementKind::Assign(place, rvalue) => {
                        for_each_move_in_rvalue(rvalue, &mut |p| effects.push((p.clone(), false)));
                        effects.push((place.clone(), true));
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        effects.push((Place::local(*local), false));
                    }
                    StatementKind::Snapshot(_, op) => {
                        effects.extend(moved_place(op).map(|p| (p, false)))
                    }
                }
                let span = stmt.span;
                kept.push(stmt);
                for (place, set) in effects {
                    kept.extend(self.set_flags(&place, set, span));
                }
            }

            // What the terminator moves out is gone before it runs; what a call gives a
            // value has it on the way to the call's target.
            let terminator = &self.body.blocks[block].terminator;
            let span = terminator.span;
            let mut moved = vec![];
            let mut given = None;
            match &terminator.kind {
                TerminatorKind::SwitchInt { discr: op, .. }
                | TerminatorKind::Assert { cond: op, .. } => {
                    moved.extend(moved_place(op));
                }
                TerminatorKind::Call {
                    func,
                    args,
                    dest,
                    target,
                } => {
                    moved.extend(moved_place(func));
                    moved.extend(args.iter().filter_map(moved_place));
                    given = target.map(|t| (dest.clone(), t));
                }
                _ => {}
            }
            for place in moved {
                kept.extend(self.set_flags(&place, false, span));
            }
            self.body.blocks[block].stmts = kept;
            if let Some((dest, target)) = given {
                let sets = self.set_flags(&dest, true, span);
                if !sets.is_empty() {
                    let edge = self.new_block(sets, TerminatorKind::Goto(target), span);
                    if let TerminatorKind::Call { target, .. } =
                        &mut self.body.blocks[block].terminator.kind
                    {
                        *target = Some(edge);
                    }
                }
            }
        }

        // At the start, only the arguments have values. (A variable's storage starts before
        // it's used, which clears its flags.)
        let span = self.body.span;
        let arg_count = self.body.arg_count;
        let start: Vec<Statement> = self
            .flags
            .iter()
            .filter_map(|(&path, &flag)| {
                let local = self.paths.paths[path].local;
                let is_arg = (1..=arg_count).contains(&local.index());
                (is_arg || self.body.locals[local].var.is_none())
                    .then(|| flag_statement(flag, is_arg, span))
            })
            .collect();
        let first = &mut self.body.blocks[START_BLOCK].stmts;
        first.splice(0..0, start);
    }

    /// Statements setting the flags of `place`'s path and its parts to `set`, if it's a
    /// path of its own (not reached through a reference, pointer, or index).
    fn set_flags(&self, place: &Place, set: bool, span: Span) -> Vec<Statement> {
        let (path, indirect) = self.paths.find(place);
        if indirect {
            return vec![];
        }
        self.paths
            .subtree(path)
            .into_iter()
            .filter_map(|p| self.flags.get(&p))
            .map(|&flag| flag_statement(flag, set, span))
            .collect()
    }
}

fn flag_statement(flag: crate::mir::Local, set: bool, span: Span) -> Statement {
    Statement {
        kind: StatementKind::Assign(
            Place::local(flag),
            Box::new(Rvalue::Use(Operand::Const(Value::Bool(set)))),
        ),
        span,
    }
}

fn moved_place(op: &Operand) -> Option<Place> {
    match op {
        Operand::Move(place) => Some(place.clone()),
        _ => None,
    }
}

fn for_each_move_in_rvalue(rvalue: &Rvalue, f: &mut impl FnMut(&Place)) {
    let mut op = |op: &Operand| {
        if let Operand::Move(place) = op {
            f(place);
        }
    };
    match rvalue {
        Rvalue::Use(o) | Rvalue::UnaryOp(_, o) | Rvalue::Cast(_, o, _) | Rvalue::Repeat(o, _) => {
            op(o)
        }
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            op(a);
            op(b);
        }
        Rvalue::Aggregate(_, ops) | Rvalue::Build(_, ops) => ops.iter().for_each(op),
        Rvalue::Ref(..) | Rvalue::Discriminant(_) | Rvalue::Len(_) | Rvalue::Global(_) => {}
    }
}
