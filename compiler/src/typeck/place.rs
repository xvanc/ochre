//! Places, and whether they can be assigned or borrowed mutably.

use crate::{
    ast::{Ident, Mutability, UnOpKind},
    diagnostics::Diag,
    hir::{DefId, DefKind, ExprId, ExprKind, PatId, PatKind, Res},
    tcx::TraitMember,
    ty::TyKind,
    typeck::FnCtxt,
};

/// What a place is in, which decides whether it can be written.
#[derive(Clone, Copy)]
enum Base {
    Local(PatId),
    /// A local known while compiling, which can't change.
    Comptime(PatId),
    /// A `static`.
    Global(DefId),
    /// A `const`, which is a value, not a place of its own.
    Const(DefId),
    /// Behind a reference.
    Ref(Mutability),
    /// Behind a raw pointer.
    Ptr(Mutability),
    /// A temporary, like the result of a call.
    Temp,
    /// Reached from the expression through a `Deref` impl (see
    /// [`autoderefs`](super::TypeckResults::autoderefs)).
    Overloaded(ExprId),
    /// An associated constant a trait gives the value's type, `x.ID`, with its name.
    AssocConst(Ident),
}

impl FnCtxt<'_, '_> {
    /// What the place `id` is in, and whether it's only part of it. `None` if `id` isn't a
    /// place.
    fn place_base(&self, id: ExprId) -> Option<(Base, bool)> {
        let hir = self.tcx.hir;
        let ty_of = |e: ExprId| self.r.expr_tys.get(&e).map(|&t| self.kind(t));
        match &hir.expr(id).kind {
            ExprKind::Name(_, Res::Local(pat)) => Some((
                if self.r.comptime_locals.contains_key(pat) {
                    Base::Comptime(*pat)
                } else {
                    Base::Local(*pat)
                },
                false,
            )),
            ExprKind::Name(_, Res::Def(def))
                if matches!(hir.def(*def).kind, DefKind::Global(_)) =>
            {
                Some((Base::Global(*def), false))
            }
            ExprKind::Name(_, Res::Def(def))
                if matches!(hir.def(*def).kind, DefKind::Const { .. }) =>
            {
                Some((Base::Const(*def), false))
            }
            ExprKind::RawDeref(inner) => match ty_of(*inner) {
                Some(TyKind::Ptr(m, _)) => Some((Base::Ptr(m), false)),
                Some(TyKind::Ref(m, _)) => Some((Base::Ref(m), false)),
                _ => Some((Base::Temp, false)),
            },
            ExprKind::UnOp(op, inner)
                if op.value == UnOpKind::Deref && self.r.autoderefs.contains_key(inner) =>
            {
                Some((Base::Overloaded(*inner), false))
            }
            ExprKind::UnOp(op, inner) if op.value == UnOpKind::Deref => match ty_of(*inner) {
                Some(TyKind::Ref(m, _)) => Some((Base::Ref(m), false)),
                _ => Some((Base::Temp, false)),
            },
            ExprKind::Field(base, name)
                if matches!(
                    self.r.trait_members.get(&id),
                    Some(TraitMember::DynConst(_))
                ) || (self.r.consts.contains_key(&id)
                    && self
                        .r
                        .expr_tys
                        .get(base)
                        .is_some_and(|&t| !self.is_comptime_only(t))) =>
            {
                Some((Base::AssocConst(*name), false))
            }
            ExprKind::Field(base, _) if self.r.autoderefs.contains_key(base) => {
                Some((Base::Overloaded(*base), true))
            }
            ExprKind::Field(base, _) | ExprKind::Index(base, _) => {
                // Through references, it's in what the last one points to.
                let mut through = None;
                let mut ty = self.r.expr_tys.get(base).copied()?;
                while let TyKind::Ref(m, inner) = self.kind(ty) {
                    through = Some(m);
                    ty = inner;
                }
                match through {
                    Some(m) => Some((Base::Ref(m), true)),
                    None => Some(
                        self.place_base(*base)
                            .map_or((Base::Temp, true), |(b, _)| (b, true)),
                    ),
                }
            }
            _ => None,
        }
    }

    /// Checks that `lhs` can be assigned.
    pub(super) fn check_assignable(&mut self, lhs: ExprId) {
        let hir = self.tcx.hir;
        let span = self.span(lhs);
        let Some((base, part)) = self.place_base(lhs) else {
            self.emit(
                Diag::error("invalid left-hand side of assignment")
                    .code("E0070")
                    .primary(span, "cannot assign to this expression"),
            );
            return;
        };
        let diag = match base {
            // A compile-time constant is a `let` without `mut`, as far as anyone writing to
            // it is concerned.
            Base::Local(local) | Base::Comptime(local) => {
                let PatKind::Binding {
                    mutability: Mutability::Const,
                    name,
                    ..
                } = hir.pat(local).kind
                else {
                    return;
                };
                if !part && self.deferred_init.contains(&local) {
                    return;
                }
                let diag = if part {
                    Diag::error(format!(
                        "cannot assign to a part of `{}`, as `{}` is not declared as mutable",
                        name.symbol, name.symbol
                    ))
                    .code("E0594")
                    .primary(span, "cannot assign")
                } else {
                    Diag::error(format!(
                        "cannot assign twice to immutable variable `{}`",
                        name.symbol
                    ))
                    .code("E0384")
                    .primary(span, "cannot assign twice to immutable variable")
                    .secondary(name.span, format!("first assignment to `{}`", name.symbol))
                };
                diag.help(format!(
                    "consider making this binding mutable: `mut {}`",
                    name.symbol
                ))
            }
            Base::Global(def) => match &hir.def(def).kind {
                DefKind::Global(g) if g.mutability == Mutability::Const => Diag::error(format!(
                    "cannot assign to immutable static `{}`",
                    self.tcx.def_name(def)
                ))
                .code("E0594")
                .primary(span, "cannot assign")
                .help("declare it with `static mut` to change it"),
                _ => return,
            },
            Base::Const(def) => Diag::error(format!(
                "cannot assign to `{}`, a constant",
                self.tcx.def_name(def)
            ))
            .code("E0070")
            .primary(span, "cannot assign")
            .note("a `const` is a value worked out while compiling, not a place in memory")
            .help("for a global that can change, use `static mut`"),
            Base::Ref(Mutability::Const) => {
                Diag::error("cannot assign to data behind a `&` reference")
                    .code("E0594")
                    .primary(span, "cannot assign")
                    .help("a `&mut` reference can be written through")
            }
            Base::Ptr(Mutability::Const) => {
                Diag::error("cannot assign to data behind a read-only `*` pointer")
                    .code("E0594")
                    .primary(span, "cannot assign")
                    .help("a `*mut` pointer can be written through")
            }
            Base::Overloaded(base) => return self.deref_mut_through(base, true),
            Base::AssocConst(name) => Diag::error(format!(
                "cannot assign to `{}`, an associated constant",
                name.symbol
            ))
            .code("E0070")
            .primary(span, "cannot assign"),
            Base::Ref(Mutability::Mut) | Base::Ptr(Mutability::Mut) | Base::Temp => return,
        };
        self.emit(diag);
    }

    /// Checks that `&mut id` is allowed. A value that isn't a place is a temporary, which
    /// is.
    pub(super) fn check_borrow_mut(&mut self, id: ExprId) {
        let hir = self.tcx.hir;
        let span = self.span(id);
        let Some((base, _)) = self.place_base(id) else {
            return;
        };
        let diag = match base {
            Base::Local(local) => match hir.pat(local).kind {
                PatKind::Binding {
                    mutability: Mutability::Const,
                    name,
                    ..
                } => Diag::error(format!(
                    "cannot borrow `{}` as mutable, as it is not declared as mutable",
                    name.symbol
                ))
                .code("E0596")
                .primary(span, "cannot borrow as mutable")
                .help(format!(
                    "consider making this binding mutable: `mut {}`",
                    name.symbol
                )),
                _ => return,
            },
            Base::Comptime(local) => {
                let name = hir.local_name(local);
                Diag::error(format!(
                    "cannot borrow `{}` as mutable, as it's a compile-time constant",
                    name.symbol
                ))
                .code("E0596")
                .primary(span, "cannot borrow as mutable")
            }
            Base::Global(def) => match &hir.def(def).kind {
                DefKind::Global(g) if g.mutability == Mutability::Const => Diag::error(format!(
                    "cannot borrow static `{}` as mutable, as it isn't `static mut`",
                    self.tcx.def_name(def)
                ))
                .code("E0596")
                .primary(span, "cannot borrow as mutable"),
                _ => return,
            },
            Base::Const(def) => Diag::error(format!(
                "cannot borrow `{}` as mutable, as it's a constant",
                self.tcx.def_name(def)
            ))
            .code("E0596")
            .primary(span, "cannot borrow as mutable"),
            Base::Ref(Mutability::Const) => {
                Diag::error("cannot borrow data behind a `&` reference as mutable")
                    .code("E0596")
                    .primary(span, "cannot borrow as mutable")
            }
            Base::Ptr(Mutability::Const) => {
                Diag::error("cannot borrow data behind a read-only `*` pointer as mutable")
                    .code("E0596")
                    .primary(span, "cannot borrow as mutable")
            }
            Base::Overloaded(base) => return self.deref_mut_through(base, false),
            Base::AssocConst(name) => Diag::error(format!(
                "cannot borrow `{}` as mutable, as it's an associated constant",
                name.symbol
            ))
            .code("E0596")
            .primary(span, "cannot borrow as mutable"),
            Base::Ref(Mutability::Mut) | Base::Ptr(Mutability::Mut) | Base::Temp => return,
        };
        self.emit(diag);
    }
}
