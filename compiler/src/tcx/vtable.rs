//! Trait objects: which of a trait's methods a `dyn Trait` calls through its vtable, and
//! what a type's vtable for a trait holds.
//!
//! A `&dyn Trait` is a pair: the address of the value, and the address of the vtable for
//! the value's type and the trait. The vtable's layout follows from the trait's
//! declaration alone, so code compiled separately agrees on it:
//!
//! | slot | holds |
//! |---|---|
//! | 0 | the type descriptor (not made yet: null) |
//! | 1 | the type's drop glue, or null if it needs none |
//! | 2 | the type's size |
//! | 3 | the type's alignment |
//! | 4.. | the type's vtable for each of the trait's supertraits, in the order `trait: A + B` names them |
//! | then | the trait's [dispatchable](TyCtxt::is_dispatchable) methods, in declaration order |
//! | then | a pointer to the value of each of its [associated constants](TyCtxt::vtable_consts) of a run-time type |
//! | then | the offset in the value of each of its [fields](TyCtxt::vtable_fields) |
//!
//! A call of a trait's method on a `dyn` of it, or of one of its supertraits' methods, is a
//! call of the trait's own item, with `Self` as the `dyn` type:
//! [`virtual_slot`](TyCtxt::virtual_slot) says which supertrait vtables it goes through to
//! the one holding the method, and which slot there. A `&dyn Sub` becomes a `&dyn Super`
//! the same way, by going through the vtables to `Super`'s.

use crate::{
    ast::UnOpKind,
    diagnostics::{Diag, ErrorReported},
    eval::{self, Value},
    hir::{DefId, DefKind, ExprId, ExprKind, Res, visit},
    span::Span,
    tcx::TyCtxt,
    ty::{Instance, Ty, TyKind},
};

/// The slots before the supertraits' vtables: the type descriptor, drop glue, size, and
/// alignment.
pub const VTABLE_HEADER: usize = 4;

/// Where a virtual call finds its function: see [`TyCtxt::virtual_slot`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct VirtualSlot {
    /// From the `dyn`'s trait, which supertrait's vtable to go to at each step: an index
    /// into the trait's supertraits.
    pub path: Vec<usize>,
    /// The slot of the vtable reached, counted from its start.
    pub slot: usize,
}

impl TyCtxt<'_> {
    /// Whether a `dyn` value can call the trait's method `item` through its vtable: its
    /// first parameter is `&self`, `&mut self`, `self: *Self`, or `self: *mut Self` (so a
    /// pointer to the value is enough), it has no `<..>` or `const` parameters (a vtable
    /// holds one function per method), and `Self` appears nowhere else in its signature
    /// (the caller doesn't know the type).
    pub fn is_dispatchable(&self, item: DefId) -> bool {
        self.not_dispatchable(item).is_none()
    }

    /// Why the trait's method `item` isn't [dispatchable](Self::is_dispatchable), if it
    /// isn't.
    pub fn not_dispatchable(&self, item: DefId) -> Option<&'static str> {
        let DefKind::Fn(f) = &self.hir.def(item).kind else {
            return Some("it isn't a method");
        };
        let is_self =
            |e: ExprId| matches!(self.hir.expr(e).kind, ExprKind::Name(_, Res::SelfTy(_)));
        let receiver = f
            .params
            .first()
            .is_some_and(|first| match self.hir.expr(first.ty).kind {
                ExprKind::AddrOf(_, inner) | ExprKind::PtrTy(_, inner) => is_self(inner),
                ExprKind::UnOp(op, inner) => op.value == UnOpKind::Deref && is_self(inner),
                _ => false,
            });
        if !receiver {
            Some(
                "its first parameter isn't `&self`, `&mut self`, `self: *Self`, or `self: *mut Self`",
            )
        } else if !f.generics.is_empty() || f.params.iter().any(|p| p.is_const) {
            Some("it has `<..>` or `const` parameters, and a vtable holds one function per method")
        } else if f.params[1..]
            .iter()
            .map(|p| p.ty)
            .chain(f.ret)
            .any(|ty| self.mentions_self(ty))
        {
            Some(
                "its signature uses `Self` other than in `self`, and through a `dyn` the type isn't known",
            )
        } else {
            None
        }
    }

    /// Whether the type expression `ty` uses `Self` other than through an associated
    /// constant, as `Self.Item` does: a `dyn` says what those are (`dyn Tr<Item = u8>`), so
    /// they're the same for every type behind it.
    fn mentions_self(&self, ty: ExprId) -> bool {
        let is_self =
            |e: ExprId| matches!(self.hir.expr(e).kind, ExprKind::Name(_, Res::SelfTy(_)));
        let mut through_item = vec![];
        let mut selfs = vec![];
        visit::walk_expr(self.hir, ty, &mut |node| {
            let visit::Node::Expr(e) = node else { return };
            match self.hir.expr(e).kind {
                ExprKind::Field(base, _) if is_self(base) => through_item.push(base),
                ExprKind::Name(_, Res::SelfTy(_)) => selfs.push(e),
                _ => {}
            }
        });
        selfs.iter().any(|e| !through_item.contains(e))
    }

    /// The methods of the trait `tr` that have a slot in its vtables, in slot order (after
    /// the [header](VTABLE_HEADER)).
    pub fn vtable_methods(&self, tr: DefId) -> Vec<DefId> {
        let DefKind::Trait(t) = &self.hir.def(tr).kind else {
            unreachable!("only traits have vtables");
        };
        t.items
            .iter()
            .copied()
            .filter(|&item| self.is_dispatchable(item))
            .collect()
    }

    /// The slot of the first of the trait `tr`'s [`vtable_methods`](Self::vtable_methods),
    /// after the header and the supertraits' vtables.
    pub fn vtable_methods_start(&self, tr: DefId) -> usize {
        let DefKind::Trait(t) = &self.hir.def(tr).kind else {
            unreachable!("only traits have vtables");
        };
        VTABLE_HEADER + t.supertraits.len()
    }

    /// The associated constants of the trait `tr` that have a slot in its vtables, in
    /// declaration order: those of a type values have at run time (with `Self` as
    /// `self_ty`), whose slot points to the value. One only known while compiling, like
    /// `const Item: type`, is given by the `dyn` type instead (`dyn Iterator<Item = u8>`).
    pub fn vtable_consts(&self, tr: &Instance, self_ty: Ty) -> Result<Vec<DefId>, ErrorReported> {
        let DefKind::Trait(t) = &self.hir.def(tr.def).kind else {
            unreachable!("only traits have vtables");
        };
        let mut consts = vec![];
        for &item in &t.items {
            if let DefKind::AssocConst { ty: Some(_), .. } = self.hir.def(item).kind {
                let ty =
                    eval::assoc_const_ty(self, &self.trait_item_instance(tr, item, Some(self_ty)))?;
                if !self.is_comptime_only(ty) {
                    consts.push(item);
                }
            }
        }
        Ok(consts)
    }

    /// The slot of the first of [`vtable_consts`](Self::vtable_consts), after the methods.
    pub fn vtable_consts_start(&self, tr: DefId) -> usize {
        self.vtable_methods_start(tr) + self.vtable_methods(tr).len()
    }

    /// The slot of the first trait field's offset, after the constants.
    pub fn vtable_fields_start(&self, tr: &Instance, self_ty: Ty) -> Result<usize, ErrorReported> {
        Ok(self.vtable_consts_start(tr.def) + self.vtable_consts(tr, self_ty)?.len())
    }

    /// The traits `trait: A + B` names, with `Self` as `self_ty`: those whose vtables a
    /// vtable for `tr` points to, in order.
    pub fn direct_supertraits(
        &self,
        tr: &Instance,
        self_ty: Ty,
    ) -> Result<Vec<Instance>, ErrorReported> {
        Ok(eval::supertraits(self, tr, self_ty)?
            .into_iter()
            .map(|(s, _)| s)
            .collect())
    }

    /// `tr` and its supertraits, theirs, and so on, with `Self` as `self_ty`, each once,
    /// with the [path](VirtualSlot::path) to its vtable from `tr`'s: the shortest, and of
    /// those, the first in the order the traits name them.
    pub fn supertrait_paths(
        &self,
        tr: &Instance,
        self_ty: Ty,
    ) -> Result<Vec<(Instance, Vec<usize>)>, ErrorReported> {
        let mut found: Vec<(Instance, Vec<usize>)> = vec![(tr.without_bindings(), vec![])];
        let mut next = 0;
        while next < found.len() {
            let (t, path) = found[next].clone();
            next += 1;
            for (i, s) in self
                .direct_supertraits(&t, self_ty)?
                .into_iter()
                .enumerate()
            {
                if !found.iter().any(|(f, _)| *f == s) {
                    let mut path = path.clone();
                    path.push(i);
                    found.push((s, path));
                }
            }
        }
        Ok(found)
    }

    /// The path from `from`'s vtable to `to`'s, for a `dyn` of `from` to become a `dyn` of
    /// `to`, if `to` is `from` or one of its supertraits. `self_ty` stands for `Self`.
    pub fn upcast_path(&self, from: &Instance, to: &Instance, self_ty: Ty) -> Option<Vec<usize>> {
        let paths = self.supertrait_paths(from, self_ty).ok()?;
        let to = to.without_bindings();
        paths
            .into_iter()
            .find(|(t, _)| *t == to)
            .map(|(_, path)| path)
    }

    /// The trait reached from `tr` by following `path` (see
    /// [`VirtualSlot::path`]), with `Self` as `self_ty`.
    pub fn follow_path(
        &self,
        tr: &Instance,
        path: &[usize],
        self_ty: Ty,
    ) -> Result<Instance, ErrorReported> {
        let mut tr = tr.clone();
        for &i in path {
            tr = self.direct_supertraits(&tr, self_ty)?.swap_remove(i);
        }
        Ok(tr)
    }

    /// For a call of `inst`: if it's a trait's method called on a `dyn` of that trait or of
    /// one of its subtraits, where it finds the function.
    pub fn virtual_slot(&self, inst: &Instance) -> Option<VirtualSlot> {
        let self_ty = inst.self_ty?;
        let TyKind::Dyn(dyn_tr) = self.kind(self_ty) else {
            return None;
        };
        let tr = self.hir.def(inst.def).parent?;
        if !matches!(self.hir.def(tr).kind, DefKind::Trait(_)) {
            return None;
        }
        let method = self
            .vtable_methods(tr)
            .iter()
            .position(|&m| m == inst.def)?;
        let of = self.trait_of_trait_item(inst)?;
        let path = self.upcast_path(&dyn_tr, &of, self_ty)?;
        Some(VirtualSlot {
            path,
            slot: self.vtable_methods_start(tr) + method,
        })
    }

    /// The methods `ty`'s vtable for the trait `tr` points to, in slot order: the impl's,
    /// or the trait's defaults.
    pub fn vtable_entries(
        &self,
        ty: Ty,
        tr: &Instance,
        span: Span,
    ) -> Result<Vec<Instance>, ErrorReported> {
        let items = self.impl_items(ty, Some(tr), span)?;
        let name = |def: DefId| self.hir.def(def).name.map(|n| n.symbol);
        Ok(self
            .vtable_methods(tr.def)
            .into_iter()
            .map(|method| {
                let found = items.iter().find(|item| name(item.def) == name(method));
                found
                    .cloned()
                    .expect("an impl of a trait has all its methods, or the trait's defaults")
            })
            .collect())
    }

    /// The method a virtual call of `inst` (see [`virtual_slot`](Self::virtual_slot))
    /// calls on a value of type `ty`, whose vtable for `tr` it starts from.
    pub fn virtual_callee(
        &self,
        inst: &Instance,
        ty: Ty,
        tr: &Instance,
        span: Span,
    ) -> Result<Instance, ErrorReported> {
        let VirtualSlot { path, slot } = self.virtual_slot(inst).expect("a virtual call");
        let tr = self.follow_path(tr, &path, ty)?;
        let method = slot - self.vtable_methods_start(tr.def);
        Ok(self.vtable_entries(ty, &tr, span)?.swap_remove(method))
    }

    /// The methods and associated constants `dyn tr` has, its trait's and its supertraits',
    /// with `Self` as the `dyn` type. A method is called through the vtable if it's
    /// [dispatchable](Self::is_dispatchable), and otherwise, if it has a body, as that body
    /// is for the `dyn` type. A constant is what `dyn Tr<Name = ..>` says (see
    /// [`dyn_assoc_const`](Self::dyn_assoc_const)).
    pub(super) fn dyn_items(
        &self,
        tr: &Instance,
        dyn_ty: Ty,
    ) -> Result<Vec<Instance>, ErrorReported> {
        let mut items = vec![];
        for (t, _) in self.supertrait_paths(tr, dyn_ty)? {
            let DefKind::Trait(def) = &self.hir.def(t.def).kind else {
                unreachable!("a supertrait is a trait");
            };
            items.extend(
                def.items
                    .iter()
                    .copied()
                    .filter(|&item| {
                        matches!(
                            self.hir.def(item).kind,
                            DefKind::Fn(_) | DefKind::AssocConst { .. }
                        )
                    })
                    .map(|item| self.trait_item_instance(&t, item, Some(dyn_ty))),
            );
        }
        Ok(items)
    }

    /// Checks that `dyn tr`, `dyn_ty`, made at `span`, says what each of its trait's (and
    /// its supertraits') associated constants is that's only known while compiling, like
    /// `const Item: type`: a `dyn` has no one type whose impl could say. (One of a run-time
    /// type is in the vtable instead.)
    pub fn check_dyn_bindings(
        &self,
        tr: &Instance,
        dyn_ty: Ty,
        span: Span,
    ) -> Result<(), ErrorReported> {
        let missing: Vec<_> = self
            .comptime_consts(tr, dyn_ty)?
            .into_iter()
            .filter(|&item| !tr.bindings.iter().any(|(d, _)| *d == item))
            .map(|item| {
                self.hir
                    .def(item)
                    .name
                    .expect("an associated constant is named")
                    .symbol
            })
            .collect();
        if missing.is_empty() {
            return Ok(());
        }
        let base = self.instance_name(&tr.without_bindings());
        let names: Vec<String> = missing.iter().map(|n| format!("`{n}`")).collect();
        let given: Vec<String> = missing.iter().map(|n| format!("{n} = ..")).collect();
        self.dcx.emit(
            Diag::error(format!(
                "`dyn {base}` must say what {} {}",
                names.join(" and "),
                if missing.len() == 1 { "is" } else { "are" }
            ))
            .code("E0191")
            .primary(span, "")
            .note(
                "a `dyn` has no one type whose impl could say, and they're needed while compiling",
            )
            .help(format!("write `dyn {base}<{}>`", given.join(", "))),
        );
        Err(ErrorReported)
    }

    /// The value of `inst`, a trait's associated constant, for `dyn_ty`, a `dyn` of the
    /// trait: what its `<Name = ..>` says. A `dyn` that doesn't say is an error, reported
    /// at `span`, as no one type's impl can be asked.
    pub(super) fn dyn_assoc_const(
        &self,
        inst: &Instance,
        dyn_ty: Ty,
        span: Span,
    ) -> Result<Value, ErrorReported> {
        let TyKind::Dyn(tr) = self.kind(dyn_ty) else {
            unreachable!("a `dyn`'s constant");
        };
        if let Some((_, value)) = tr.bindings.iter().find(|(d, _)| *d == inst.def) {
            return Ok(value.clone());
        }
        let name = self
            .hir
            .def(inst.def)
            .name
            .expect("an associated constant is named")
            .symbol;
        let base = self.instance_name(&tr.without_bindings());
        self.dcx.emit_once(
            Diag::error(format!("`dyn {base}` doesn't say what `{name}` is"))
                .code("E0191")
                .primary(span, "")
                .help(format!("say which: `dyn {base}<{name} = ..>`")),
        );
        Err(ErrorReported)
    }

    /// Whether `dyn tr`, `dyn_ty`, implements `of`: it does if `of` is `tr` or one of its
    /// supertraits.
    pub(super) fn dyn_implements(&self, tr: &Instance, of: &Instance, dyn_ty: Ty) -> bool {
        self.upcast_path(tr, of, dyn_ty).is_some()
    }
}
