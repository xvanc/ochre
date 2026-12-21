//! `Deref` and `DerefMut`: `*x` on a struct or enum that implements them, and fields and
//! methods found through them (`s.len()` for `s: Spanned<[]u8>`).
//!
//! What's read through an impl is read through `deref` at first. Where the place turns
//! out to be changed (assigned, borrowed `&mut`, or the receiver of a `&mut self` method),
//! [`deref_mut_through`](FnCtxt::deref_mut_through) switches to `deref_mut`, as Rust does.

use crate::{
    ast::Mutability,
    diagnostics::Diag,
    hir::{DefKind, ExprId},
    span::Span,
    tcx::LangItem,
    ty::{Instance, Ty, TyKind},
    typeck::{Autoderef, FnCtxt},
};

/// How many steps auto-deref takes before giving up, against a `Deref` impl leading
/// back to its own type.
const MAX_STEPS: usize = 16;

impl FnCtxt<'_, '_> {
    /// The step through `ty`'s `Deref` impl (or `DerefMut` impl, if `m` is `Mut`), if it
    /// has one.
    pub(super) fn overloaded_deref(&self, ty: Ty, m: Mutability, span: Span) -> Option<Autoderef> {
        let tcx = self.tcx;
        let ty = self.resolve(ty);
        if !matches!(tcx.kind(ty), TyKind::Adt(_)) {
            return None;
        }
        let (item, name) = match m {
            Mutability::Const => (LangItem::Deref, "deref"),
            Mutability::Mut => (LangItem::DerefMut, "deref_mut"),
        };
        let tr = tcx.lang_item(item)?;
        let method = tcx
            .impl_items(ty, Some(&Instance::mono(tr)), span)
            .ok()?
            .into_iter()
            .find(|i| {
                matches!(tcx.hir.def(i.def).kind, DefKind::Fn(_)) && tcx.def_name(i.def) == name
            })?;
        let TyKind::FnPtr(sig) = tcx.kind(tcx.fn_ptr_ty(&method).ok()??) else {
            return None;
        };
        // A wrong signature is reported with the impl.
        matches!(tcx.kind(sig.ret), TyKind::Ref(rm, _) if rm == m).then_some(
            Autoderef::Overloaded {
                method,
                ret: sig.ret,
            },
        )
    }

    /// The types `ty` leads to through references and `Deref` impls, starting with itself,
    /// each with the steps there.
    pub(super) fn autoderef_steps(&self, ty: Ty, span: Span) -> Vec<(Ty, Vec<Autoderef>)> {
        let mut out = vec![(self.resolve(ty), vec![])];
        while out.len() <= MAX_STEPS {
            let (ty, steps) = out.last().expect("starts with one");
            let step = match self.kind(*ty) {
                TyKind::Ref(_, inner) => (self.resolve(inner), Autoderef::Ref),
                _ => match self.overloaded_deref(*ty, Mutability::Const, span) {
                    Some(step @ Autoderef::Overloaded { ret, .. }) => {
                        let TyKind::Ref(_, target) = self.kind(ret) else {
                            unreachable!("checked it returns a reference")
                        };
                        (self.resolve(target), step)
                    }
                    _ => break,
                },
            };
            let mut steps = steps.clone();
            steps.push(step.1);
            out.push((step.0, steps));
        }
        out
    }

    /// Records that `base` is read through `steps`, and that the methods they call are
    /// called.
    pub(super) fn record_autoderefs(&mut self, base: ExprId, steps: Vec<Autoderef>) {
        for step in &steps {
            if let Autoderef::Overloaded { method, .. } = step {
                self.note_called(method, self.span(base));
            }
        }
        self.r.autoderefs.insert(base, steps);
    }

    /// Notes that `method` is called, so it's checked if it's generic.
    fn note_called(&mut self, method: &Instance, span: Span) {
        if (!method.captures.is_empty() || !method.generics.is_empty())
            && !self.tcx.instance_has_opaque(method)
        {
            self.r.instances.push((method.clone(), span));
        }
    }

    /// `*base`, for a struct or enum `base`: through its `Deref` impl. The type of what it
    /// leads to, if it has one.
    pub(super) fn explicit_overloaded_deref(&mut self, base: ExprId, ty: Ty) -> Option<Ty> {
        let step = self.overloaded_deref(ty, Mutability::Const, self.span(base))?;
        let Autoderef::Overloaded { ret, .. } = &step else {
            unreachable!("an impl's step")
        };
        let TyKind::Ref(_, target) = self.kind(*ret) else {
            unreachable!("checked it returns a reference")
        };
        self.record_autoderefs(base, vec![step]);
        Some(target)
    }

    /// Changes the place `base` leads to through its [autoderefs](super::TypeckResults::autoderefs),
    /// which reads go through `deref`: each impl's step becomes `deref_mut`. The references
    /// along the way must be `&mut`, and `base` itself borrowable as `&mut` if an impl comes
    /// first. `assign` is whether the place is assigned, rather than borrowed.
    pub(super) fn deref_mut_through(&mut self, base: ExprId, assign: bool) {
        let span = self.span(base);
        let Some(steps) = self.r.autoderefs.get(&base).cloned() else {
            return;
        };
        let mut ty = self.resolve(
            self.r
                .expr_tys
                .get(&base)
                .copied()
                .unwrap_or_else(|| self.error_ty()),
        );
        let mut changed = Vec::with_capacity(steps.len());
        for (i, step) in steps.into_iter().enumerate() {
            match step {
                Autoderef::Ref => {
                    let TyKind::Ref(m, inner) = self.kind(ty) else {
                        unreachable!("a reference step")
                    };
                    if m == Mutability::Const {
                        let what = if assign {
                            "assign to"
                        } else {
                            "borrow as mutable"
                        };
                        self.emit(
                            Diag::error(format!("cannot {what} data behind a `&` reference"))
                                .code(if assign { "E0594" } else { "E0596" })
                                .primary(span, "")
                                .help("a `&mut` reference can be written through"),
                        );
                        return;
                    }
                    ty = self.resolve(inner);
                    changed.push(Autoderef::Ref);
                }
                Autoderef::Overloaded { .. } => {
                    let Some(step @ Autoderef::Overloaded { ret, .. }) =
                        self.overloaded_deref(ty, Mutability::Mut, span)
                    else {
                        let ty = self.ty_str(ty);
                        let msg = if assign {
                            format!("cannot assign to data in dereference of `{ty}`")
                        } else {
                            format!("cannot borrow data in dereference of `{ty}` as mutable")
                        };
                        self.emit(
                            Diag::error(msg)
                                .code(if assign { "E0594" } else { "E0596" })
                                .primary(span, "")
                                .note(format!("changing it through a dereference needs `DerefMut`, which `{ty}` doesn't implement")),
                        );
                        return;
                    };
                    // `deref_mut` borrows `base` itself.
                    if i == 0 {
                        self.check_borrow_mut(base);
                    }
                    let TyKind::Ref(_, target) = self.kind(ret) else {
                        unreachable!("checked it returns a reference")
                    };
                    ty = self.resolve(target);
                    changed.push(step);
                }
            }
        }
        self.record_autoderefs(base, changed);
    }
}
