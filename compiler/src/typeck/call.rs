//! Checking calls: of functions, methods, function pointers, variants, and builtins.

use std::collections::HashMap;

use crate::{
    ast::{Ident, Mutability},
    diagnostics::{Diag, ErrorReported},
    eval::{self, EvalResult, Evaluator, Value, plural},
    hir::{DefKind, ExprId, ExprKind, Param, PatId, WherePredicateKind},
    span::Span,
    symbol::Symbol,
    tcx::{LangItem, VariantKind},
    ty::{Instance, Ty, TyKind},
    typeck::{Autoderef, FnCtxt, Receiver},
};

/// A method call's receiver: the expression, and its type.
type Recv = (ExprId, Ty);

impl FnCtxt<'_, '_> {
    pub(super) fn check_call(
        &mut self,
        id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let callee_span = self.span(callee);
        // `base.method.<T>()` is handled like `base.method()`, with the `<..>` arguments
        // added once the method is found.
        let (target, generic_args) = match &hir.expr(callee).kind {
            ExprKind::Instantiate(target, generic_args) => (*target, Some(generic_args.as_slice())),
            _ => (callee, None),
        };

        // `base.name(..)`: a method, before a field of the same name, as in Rust. (A
        // type's or module's members are found by evaluating `base.name`.)
        if let ExprKind::Field(base, name) = hir.expr(target).kind {
            let mut base_ty = self.check_expr(base, None);
            // `Trait.name(..)`: the impl's method, for the type of the argument that's
            // `Self`.
            if self.kind(base_ty) == TyKind::Trait
                && let Some(Value::Trait(tr)) = self.r.consts.get(&base).cloned()
            {
                let ty = self.check_trait_call(
                    id,
                    callee,
                    target,
                    tr,
                    None,
                    name,
                    generic_args,
                    args,
                    expected,
                );
                self.forget_prechecked(args);
                return ty;
            }
            // `Wrapper.new(5u8)`, its `<..>` parameters left out: worked out from the
            // arguments, as a generic function's are.
            if self.kind(base_ty) == TyKind::Type
                && let Some(Value::Type(ty)) = self.r.consts.get(&base).cloned()
                && tcx.is_incomplete(ty)
            {
                match self.complete_for_call(ty, name.symbol, args, expected, self.span(id)) {
                    Ok(Some(complete)) => {
                        let ty = match tcx.assoc_candidates(complete, name.symbol, callee_span) {
                            Ok(candidates) if candidates.len() > 1 => {
                                match self.pick_by_args(
                                    candidates,
                                    false,
                                    complete,
                                    name,
                                    args,
                                    self.span(id),
                                ) {
                                    Some(inst) => self.check_picked(
                                        id,
                                        callee,
                                        target,
                                        inst,
                                        None,
                                        generic_args,
                                        args,
                                        expected,
                                    ),
                                    None => self.check_args_unknown(args),
                                }
                            }
                            _ => {
                                match self.eval(|ev| ev.type_member(complete, name, callee_span)) {
                                    Ok(Value::Fn(inst)) => self.check_picked(
                                        id,
                                        callee,
                                        target,
                                        inst,
                                        None,
                                        generic_args,
                                        args,
                                        expected,
                                    ),
                                    Ok(_) | Err(_) => self.check_args_unknown(args),
                                }
                            }
                        };
                        self.forget_prechecked(args);
                        return ty;
                    }
                    Ok(None) => {}
                    Err(_) => {
                        let ty = self.check_args_unknown(args);
                        self.forget_prechecked(args);
                        return ty;
                    }
                }
            }
            // `Type.name(..)` where a generic impl gives `Type` a `name` for any `<..>`
            // arguments of its trait: `u8.try_from(x)`, as `TryFrom.try_from(x)` for `u8`.
            // The arguments say which, among that trait's other impls too.
            if self.kind(base_ty) == TyKind::Type
                && let Some(Value::Type(ty)) = self.r.consts.get(&base).cloned()
                && let Ok(traits) = tcx.open_impl_traits(ty, name.symbol, callee_span)
                && let [tr] = traits[..]
                && matches!(tcx.assoc_candidates(ty, name.symbol, callee_span),
                    Ok(c) if c.iter().all(|(_, of)| of.as_ref().is_some_and(|of| of.def == tr)))
            {
                let tr = Instance::mono(tr);
                let ty = self.check_trait_call(
                    id,
                    callee,
                    target,
                    tr,
                    Some(ty),
                    name,
                    generic_args,
                    args,
                    expected,
                );
                self.forget_prechecked(args);
                return ty;
            }
            // `Type.name(..)` where impls of a generic trait for different parameters each
            // give `Type` a `name`: the arguments say which.
            if self.kind(base_ty) == TyKind::Type
                && let Some(Value::Type(ty)) = self.r.consts.get(&base).cloned()
                && let Ok(candidates) = tcx.assoc_candidates(ty, name.symbol, callee_span)
                && candidates.len() > 1
            {
                let ty = match self.pick_by_args(candidates, false, ty, name, args, self.span(id)) {
                    Some(inst) => self.check_picked(
                        id,
                        callee,
                        target,
                        inst,
                        None,
                        generic_args,
                        args,
                        expected,
                    ),
                    None => self.check_args_unknown(args),
                };
                self.forget_prechecked(args);
                return ty;
            }
            // A pattern type has its base type's methods, called on the value as that.
            let narrowed = self.resolve(base_ty);
            let mut as_base = false;
            if tcx.pattern_base(narrowed) != narrowed
                && matches!(self.find_method(base_ty, name, callee_span), Ok(c) if c.is_empty())
                && matches!(self.find_method(tcx.pattern_base(narrowed), name, callee_span), Ok(c) if !c.is_empty())
            {
                base_ty = self.convert_to_base(base, base_ty);
                as_base = true;
            }
            if !self.is_comptime_only(base_ty) {
                let Ok(mut candidates) = self.find_method(base_ty, name, callee_span) else {
                    return self.check_args_unknown(args);
                };
                // A method of what a `Deref` impl leads to.
                if candidates.is_empty()
                    && let Some((ty, steps, found)) =
                        self.method_through_deref(base_ty, name, callee_span)
                {
                    self.record_autoderefs(base, steps);
                    base_ty = ty;
                    candidates = found;
                }
                let found = if candidates.len() > 1 {
                    let picked =
                        self.pick_by_args(candidates, true, base_ty, name, args, self.span(id));
                    if picked.is_none() {
                        self.forget_prechecked(args);
                        return self.check_args_unknown(args);
                    }
                    picked
                } else {
                    candidates.pop().map(|(inst, _)| inst)
                };
                if let Some(mut inst) = found {
                    let def = hir.def(inst.def);
                    let what = || format!("method `{}` of `{}`", name.symbol, self.ty_str(base_ty));
                    if !self.check_visible(
                        def.vis,
                        "E0624",
                        what,
                        name.span,
                        def.name.map_or(def.span, |n| n.span),
                    ) {
                        return self.check_args_unknown(args);
                    }
                    if let Some(generic_args) = generic_args {
                        match self.eval(|ev| ev.instantiate(inst, generic_args, callee_span)) {
                            Ok(i) => inst = i,
                            Err(_) => return self.check_args_unknown(args),
                        }
                    }
                    let fn_ty = tcx.intern(TyKind::FnDef(inst.clone()));
                    self.r.expr_tys.insert(target, fn_ty);
                    self.r.expr_tys.insert(callee, fn_ty);
                    let ty = self.check_fn_call(id, inst, Some((base, base_ty)), args, expected);
                    self.forget_prechecked(args);
                    // It would change a copy, as the base type.
                    if as_base
                        && let Some(Receiver::Ref(Mutability::Mut)) = self.r.receivers.get(&id)
                    {
                        self.emit(
                            Diag::error(format!(
                                "`{}` can't change a `{}`: it takes `&mut self` of the base type, `{}`",
                                name.symbol,
                                self.ty_str(narrowed),
                                self.ty_str(base_ty)
                            ))
                            .primary(name.span, "")
                            .help("copy the value out, change it, and convert it back with `as`"),
                        );
                    }
                    return ty;
                }
                let field_ty = match self.find_field(base_ty, name, callee_span) {
                    Ok(ty) if generic_args.is_none() => {
                        // `s.f()`, calling a function stored in field `f`.
                        self.check_field_visible(base_ty, name, callee_span);
                        ty
                    }
                    Ok(_) | Err(_) => {
                        let ty = self
                            .find_field(base_ty, name, callee_span)
                            .unwrap_or_else(|ty| ty);
                        self.no_member(ty, name, callee_span, true);
                        return self.check_args_unknown(args);
                    }
                };
                self.r.expr_tys.insert(target, field_ty);
                return self.call_ty(id, callee, field_ty, args, expected);
            }
        }

        // `expected` lets `.Some(x)` find its enum.
        self.heads.insert(callee);
        let callee_ty = self.check_expr(callee, expected);
        self.call_ty(id, callee, callee_ty, args, expected)
    }

    /// `Trait.name(args)`, calling the method `name` of the impl of `Trait` for the type
    /// `Self` stands for: the type of the first argument for a parameter of type `Self`,
    /// `&Self` or `&mut Self` (less the references), or else, for a method returning
    /// `Self`, the type wanted of the result. Or `known_self`, if it's given.
    #[allow(clippy::too_many_arguments)]
    fn check_trait_call(
        &mut self,
        id: ExprId,
        callee: ExprId,
        target: ExprId,
        tr: Instance,
        known_self: Option<Ty>,
        name: Ident,
        generic_args: Option<&[ExprId]>,
        args: &[ExprId],
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let span = self.span(id);
        let trait_name = tcx.instance_name(&tr);
        let DefKind::Trait(t) = &hir.def(tr.def).kind else {
            unreachable!("a trait value is of a trait");
        };
        let item = t.items.iter().copied().find(|&item| {
            let d = hir.def(item);
            d.name.is_some_and(|n| n.symbol == name.symbol) && matches!(d.kind, DefKind::Fn(_))
        });
        let Some(item) = item else {
            self.emit(
                Diag::error(format!(
                    "cannot find method `{}` in trait `{trait_name}`",
                    name.symbol
                ))
                .code("E0576")
                .primary(name.span, format!("not a method of `{trait_name}`")),
            );
            return self.check_args_unknown(args);
        };
        let DefKind::Fn(f) = &hir.def(item).kind else {
            unreachable!("found a method");
        };
        if args.len() != f.params.len() {
            self.arity_error(
                "method",
                f.params.len(),
                args.len(),
                span,
                hir.def(item).name.map(|n| n.span),
            );
            return self.check_args_unknown(args);
        }

        // How many references a type expression puts around `Self`, if it's `Self`.
        fn self_refs(hir: &crate::hir::Hir, ty: ExprId) -> Option<usize> {
            match hir.expr(ty).kind {
                ExprKind::Name(_, crate::hir::Res::SelfTy(_)) => Some(0),
                ExprKind::AddrOf(_, inner) => self_refs(hir, inner).map(|n| n + 1),
                _ => None,
            }
        }
        let mut self_ty = known_self;
        for (param, &arg) in f.params.iter().zip(args) {
            if self_ty.is_some() {
                break;
            }
            if let Some(refs) = self_refs(hir, param.ty) {
                let arg_ty = self.check_expr(arg, None);
                self.prechecked.insert(arg, arg_ty);
                let mut ty = self.resolve(arg_ty);
                for _ in 0..refs {
                    match self.kind(ty) {
                        TyKind::Ref(_, pointee) => ty = self.resolve(pointee),
                        _ => break,
                    }
                }
                self_ty = Some(ty);
                break;
            }
        }
        if self_ty.is_none()
            && f.ret.is_some_and(|ret| self_refs(hir, ret) == Some(0))
            && let Some(expected) = expected
        {
            self_ty = Some(self.resolve(expected));
        }
        let self_ty = match self_ty {
            Some(ty) if matches!(self.kind(ty), TyKind::Error) => {
                return self.check_args_unknown(args);
            }
            Some(ty) if !self.has_vars(ty) && !self.is_untyped(ty) => ty,
            _ => {
                self.emit(
                    Diag::error(format!(
                        "can't tell which type's `{}` this calls",
                        name.symbol
                    ))
                    .code("E0790")
                    .primary(self.span(target), "")
                    .help(format!("name the type instead: `Type.{}(..)`", name.symbol)),
                );
                return self.check_args_unknown(args);
            }
        };

        // A generic trait without its `<..>` arguments, as `FromResidual` in `?`: what the
        // arguments' types make them, so impls that only their trait's arguments tell
        // apart can be found.
        let tr = match self.infer_trait_args(&tr, item, self_ty, args) {
            Some(complete) => complete,
            None => tr,
        };
        let Ok(mut candidates) = self.trait_candidates(self_ty, &tr, name, span) else {
            return self.check_args_unknown(args);
        };
        let inst = match candidates.len() {
            0 => {
                let ty = self.ty_str(self_ty);
                let trait_name = tcx.instance_name(&tr);
                let diag = match self.try_calls.get(&id) {
                    // What `x` gives back on failure isn't known: `x?` had an error.
                    Some(_) if tr.generics.len() < tcx.adt_generics(tr.def).len() => {
                        return self.check_args_unknown(args);
                    }
                    Some(&q) => self.try_error(q, args, self_ty, &tr),
                    None => Diag::error(format!(
                        "the trait bound `{ty}: {trait_name}` is not satisfied"
                    ))
                    .code("E0277")
                    .primary(span, format!("`{ty}` doesn't implement `{trait_name}`")),
                };
                self.emit(diag);
                return self.check_args_unknown(args);
            }
            1 => candidates.pop().map(|(inst, _)| inst),
            _ => self.pick_by_args(candidates, false, self_ty, name, args, span),
        };
        match inst {
            Some(inst) => {
                self.check_picked(id, callee, target, inst, None, generic_args, args, expected)
            }
            None => self.check_args_unknown(args),
        }
    }

    /// The error for `q`, a `?`, whose call (with `args`) of `tr`'s method for `self_ty`
    /// has no impl: `Try.branch(x)`, if `x` can't be used with `?`, or
    /// `FromResidual.from_residual(r)`, if what it gives back on failure can't be returned
    /// from the function.
    fn try_error(&self, q: ExprId, args: &[ExprId], self_ty: Ty, tr: &Instance) -> Diag {
        let tcx = self.tcx;
        let span = self.span(q);
        let ty = self.ty_str(self_ty);
        if tcx.lang_item(LangItem::Try) == Some(tr.def) {
            let operand = args.first().map_or(span, |&a| self.span(a));
            return Diag::error(format!("`?` can't be used on `{ty}`"))
                .code("E0277")
                .primary(operand, format!("this is `{ty}`"))
                .note(format!(
                    "`?` works on types that implement `{}`, like `Result` and `Option`",
                    tcx.instance_name(tr)
                ));
        }
        let residual = match tr.generics.first() {
            Some(Value::Type(r)) => Some(*r),
            _ => None,
        };
        let residual_str = residual.map_or_else(|| "this".to_string(), |r| self.ty_str(r));
        let diag = Diag::error(format!(
            "`?` can't return `{residual_str}` from a function returning `{ty}`"
        ))
        .code("E0277")
        .primary(span, "on failure, this returns early")
        .note(format!(
            "`{ty}` doesn't implement `{}`",
            tcx.instance_name(tr)
        ));
        // `Result.<!, E>` into `Result.<T, F>`: the errors differ.
        let same_kind = match (residual.map(|r| tcx.kind(r)), tcx.kind(self_ty)) {
            (Some(TyKind::Adt(a)), TyKind::Adt(b)) => a.def == b.def,
            _ => false,
        };
        if same_kind {
            diag.help("for a `Result`, `?` converts the error with `From`: implement it for the function's error type")
        } else {
            diag.help("the function needs to return a type `?` can return through, like `Result` or `Option`")
        }
    }

    /// For `tr`, a generic trait without some of its `<..>` arguments, the trait with them
    /// worked out from the types of `args`, the arguments of a call of its method `item`
    /// for `self_ty`: `FromResidual.from_residual(r)` is of `FromResidual<R>` with `R` the
    /// type of `r`. `None` if it has them all, or they can't all be worked out.
    fn infer_trait_args(
        &mut self,
        tr: &Instance,
        item: crate::hir::DefId,
        self_ty: Ty,
        args: &[ExprId],
    ) -> Option<Instance> {
        let tcx = self.tcx;
        let generics = tcx.adt_generics(tr.def);
        if tr.generics.len() >= generics.len() {
            return None;
        }
        let DefKind::Fn(f) = &tcx.hir.def(item).kind else {
            return None;
        };
        let missing = &generics[tr.generics.len()..];
        let inst = tcx.trait_item_instance(tr, item, Some(self_ty));
        let params: HashMap<PatId, Ty> = self
            .eval_in_callee(&inst, &HashMap::new(), |ev| {
                missing
                    .iter()
                    .map(|p| Ok((p.pat, ev.eval_type(p.ty)?)))
                    .collect()
            })
            .ok()?;
        let mut bound = HashMap::new();
        for (param, &arg) in f.params.iter().zip(args) {
            let arg_ty = match self.prechecked.get(&arg) {
                Some(&ty) => ty,
                None => {
                    let ty = self.check_expr(arg, None);
                    self.prechecked.insert(arg, ty);
                    ty
                }
            };
            let arg_ty = self.resolve(arg_ty);
            if self.has_vars(arg_ty)
                || self.is_untyped(arg_ty)
                || matches!(self.kind(arg_ty), TyKind::Error)
            {
                continue;
            }
            // A parameter whose type doesn't fit says nothing: the call reports it.
            let _ = self.eval_in_callee(&inst, &HashMap::new(), |ev| {
                ev.match_type(param.ty, arg_ty, &params, &mut bound)
            });
        }
        let mut values = tr.generics.to_vec();
        for p in missing {
            values.push(bound.remove(&p.pat)?);
        }
        Some(Instance {
            generics: values.into(),
            ..tr.clone()
        })
    }

    /// The items named `name` of `self_ty`'s impls of `tr`, each with its trait: of any
    /// instance of it if `tr` is a generic trait without its parameters (`Conv` for
    /// `Conv<u8>` and `Conv<u16>`), for the arguments to say which.
    fn trait_candidates(
        &self,
        self_ty: Ty,
        tr: &Instance,
        name: Ident,
        span: Span,
    ) -> Result<Vec<(Instance, Option<Instance>)>, ErrorReported> {
        let tcx = self.tcx;
        let complete = tr.generics.len() == tcx.adt_generics(tr.def).len();
        let mut candidates: Vec<(Instance, Option<Instance>)> = vec![];
        // The impl of `tr` itself, which may be one with parameters only its trait gives.
        if complete {
            for item in tcx.impl_items(self_ty, Some(tr), span)? {
                if tcx
                    .hir
                    .def(item.def)
                    .name
                    .is_some_and(|n| n.symbol == name.symbol)
                {
                    candidates.push((item, Some(tr.clone())));
                    break;
                }
            }
            return Ok(candidates);
        }
        for item in tcx.assoc_items(self_ty, span)? {
            if tcx
                .hir
                .def(item.def)
                .name
                .is_none_or(|n| n.symbol != name.symbol)
            {
                continue;
            }
            let Ok(Some(of)) = tcx.trait_of_item(&item, self_ty, span) else {
                continue;
            };
            if of.def == tr.def
                && (!complete || of == *tr)
                && !candidates.iter().any(|(_, t)| t.as_ref() == Some(&of))
            {
                candidates.push((item, Some(of)));
            }
        }
        Ok(candidates)
    }

    /// `a + b`, `-a`, or `a += b` (`id`, the operator `op`) on a struct or enum: a call of
    /// the method of the operator's trait `item` (`add` of `Add`), with `receiver` as `self`
    /// and `args` (the right-hand side) after it. Among impls for different `Rhs`, the
    /// argument's type picks.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_overloaded_op(
        &mut self,
        id: ExprId,
        item: LangItem,
        op: &str,
        receiver: ExprId,
        receiver_ty: Ty,
        args: &[ExprId],
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let span = self.span(id);
        let name = Ident {
            symbol: Symbol::new(&item.method().expect("an operator's trait")),
            span,
        };
        let tr = tcx.lang_item(item);
        let mut candidates = match tr {
            Some(tr) => match self.trait_candidates(receiver_ty, &Instance::mono(tr), name, span) {
                Ok(candidates) => candidates,
                Err(_) => return self.check_args_unknown(args),
            },
            None => vec![],
        };
        let inst = match candidates.len() {
            0 => {
                let ty = self.ty_str(receiver_ty);
                let (code, msg) = match item {
                    LangItem::Op(_) => (
                        "E0369",
                        format!("binary operation `{op}` cannot be applied to type `{ty}`"),
                    ),
                    LangItem::OpAssign(_) => (
                        "E0368",
                        format!(
                            "binary assignment operation `{op}=` cannot be applied to type `{ty}`"
                        ),
                    ),
                    _ => (
                        "E0600",
                        format!("cannot apply unary operator `{op}` to type `{ty}`"),
                    ),
                };
                let mut diag = Diag::error(msg).code(code).primary(span, "");
                if let Some(tr) = tr {
                    let tr = tcx.def_name(tr);
                    diag = diag.note(format!("`{ty}` doesn't implement `{tr}`, in `core.ops`"));
                }
                self.emit(diag);
                return self.check_args_unknown(args);
            }
            1 => candidates.pop().map(|(inst, _)| inst),
            _ => self.pick_by_args(candidates, true, receiver_ty, name, args, span),
        };
        let Some(inst) = inst else {
            self.forget_prechecked(args);
            return self.check_args_unknown(args);
        };
        let ty = self.check_fn_call(id, inst, Some((receiver, receiver_ty)), args, expected);
        self.forget_prechecked(args);
        ty
    }

    /// Checks the arguments of a call whose callee had an error (those not checked
    /// already).
    fn check_args_unknown(&mut self, args: &[ExprId]) -> Ty {
        for &arg in args {
            if self.prechecked.remove(&arg).is_none() {
                self.check_expr(arg, None);
            }
        }
        self.error_ty()
    }

    /// Drops what's left of `args` in [`prechecked`](Self::prechecked) once their call is
    /// checked.
    fn forget_prechecked(&mut self, args: &[ExprId]) {
        for arg in args {
            self.prechecked.remove(arg);
        }
    }

    /// Of `candidates`, items named `name` that impls of a generic trait for different
    /// parameters give `ty` (`From<u8>` and `From<u16>`), the one whose parameters the
    /// arguments' types fit, checking the arguments to see (as
    /// [`prechecked`](Self::prechecked)). For a method call (`receiver`), the first
    /// parameter is the receiver's. If none fits, or more than one does, it's reported.
    fn pick_by_args(
        &mut self,
        candidates: Vec<(Instance, Option<Instance>)>,
        receiver: bool,
        ty: Ty,
        name: Ident,
        args: &[ExprId],
        span: Span,
    ) -> Option<Instance> {
        let tcx = self.tcx;
        let mut arg_tys = Vec::with_capacity(args.len());
        for &arg in args {
            let ty = match self.prechecked.get(&arg) {
                Some(&ty) => ty,
                None => {
                    let ty = self.check_expr(arg, None);
                    self.prechecked.insert(arg, ty);
                    ty
                }
            };
            arg_tys.push(self.resolve(ty));
        }
        if arg_tys
            .iter()
            .any(|&t| matches!(self.kind(t), TyKind::Error))
        {
            return None;
        }
        let mut fits: Vec<(Instance, Option<Instance>)> = candidates
            .iter()
            .filter(|(inst, _)| {
                // A generic method's types aren't known yet: it may fit.
                let Ok(Some(sig)) = tcx.fn_ptr_ty(inst) else {
                    return true;
                };
                let TyKind::FnPtr(sig) = tcx.kind(sig) else {
                    return true;
                };
                let params = &sig.params[usize::from(receiver).min(sig.params.len())..];
                params.len() == args.len()
                    && arg_tys
                        .iter()
                        .zip(params.iter())
                        .all(|(&a, &p)| self.can_coerce(a, p))
            })
            .cloned()
            .collect();
        if fits.len() == 1 {
            return fits.pop().map(|(inst, _)| inst);
        }
        let ty_str = self.ty_str(ty);
        let tr_name = candidates
            .iter()
            .find_map(|(_, tr)| tr.as_ref())
            .map_or_else(String::new, |tr| tcx.def_name(tr.def));
        let arg_list: Vec<String> = arg_tys.iter().map(|&t| self.ty_str(t)).collect();
        let shown = if fits.is_empty() { &candidates } else { &fits };
        let mut diag = if fits.is_empty() {
            Diag::error(format!(
                "no impl of `{tr_name}` for `{ty_str}` has a `{}` that takes `({})`",
                name.symbol,
                arg_list.join(", ")
            ))
            .code("E0277")
            .primary(span, "")
        } else {
            Diag::error(format!(
                "can't tell which impl of `{tr_name}` for `{ty_str}` this `{}` is from",
                name.symbol
            ))
            .code("E0283")
            .primary(
                span,
                format!("`({})` fits more than one", arg_list.join(", ")),
            )
        };
        for (inst, tr) in shown {
            if let Some(tr) = tr {
                let def = tcx.hir.def(inst.def);
                diag = diag.secondary(
                    def.name.map_or(def.span, |n| n.span),
                    format!("in `{}`", tcx.instance_name(tr)),
                );
            }
        }
        let names: Vec<String> = shown
            .iter()
            .filter_map(|(_, tr)| tr.as_ref())
            .map(|tr| format!("`{}.{}(..)`", tcx.instance_name(tr), name.symbol))
            .collect();
        if !fits.is_empty() {
            diag = diag.help(format!(
                "give the arguments' types, or say which: {}",
                names.join(" or ")
            ));
        }
        self.emit(diag);
        None
    }

    /// The call `id` of `inst`, picked by [`pick_by_args`](Self::pick_by_args) for
    /// `target`, `base.name` (with `.<generic_args>`, making `callee`).
    #[allow(clippy::too_many_arguments)]
    fn check_picked(
        &mut self,
        id: ExprId,
        callee: ExprId,
        target: ExprId,
        mut inst: Instance,
        receiver: Option<Recv>,
        generic_args: Option<&[ExprId]>,
        args: &[ExprId],
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        if let Some(generic_args) = generic_args {
            let span = self.span(callee);
            match self.eval(|ev| ev.instantiate(inst, generic_args, span)) {
                Ok(i) => inst = i,
                Err(_) => return self.check_args_unknown(args),
            }
        }
        let fn_ty = tcx.intern(TyKind::FnDef(inst.clone()));
        self.r.expr_tys.insert(target, fn_ty);
        self.r.expr_tys.insert(callee, fn_ty);
        self.check_fn_call(id, inst, receiver, args, expected)
    }

    /// A call of `callee`, of type `callee_ty`.
    fn call_ty(
        &mut self,
        id: ExprId,
        callee: ExprId,
        callee_ty: Ty,
        args: &[ExprId],
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let span = self.span(id);
        match self.kind(callee_ty) {
            TyKind::FnDef(inst) => self.check_fn_call(id, inst, None, args, expected),
            TyKind::FnPtr(sig) => {
                if args.len() != sig.params.len() {
                    self.arity_error("function", sig.params.len(), args.len(), span, None);
                    return self.check_args_unknown(args);
                }
                for (&arg, &param) in args.iter().zip(sig.params.iter()) {
                    self.check_coerce(arg, param);
                }
                sig.ret
            }
            TyKind::VariantCtor(enum_ty, index) => {
                // A generic enum's `<..>` parameters may come from the arguments, as in
                // `Option.Some(5)`.
                let (enum_ty, arg_tys) = self.infer_adt(enum_ty, Some(index), args, expected, span);
                let Some(enum_ty) = enum_ty else {
                    return self.check_unchecked(args, &arg_tys);
                };
                let Ok(adt) = tcx.adt_fields(enum_ty, span) else {
                    return self.check_unchecked(args, &arg_tys);
                };
                let variant =
                    &adt.enum_info().expect("variants are of enums").variants[index as usize];
                if variant.kind == VariantKind::Struct {
                    self.emit(
                        Diag::error(format!("`{}` is a struct variant", variant.name.symbol))
                            .primary(span, "")
                            .help(format!(
                                "give its fields by name: `.{} {{ .. }}`",
                                variant.name.symbol
                            )),
                    );
                    return self.check_unchecked(args, &arg_tys);
                }
                if args.len() != variant.fields.len() {
                    self.emit(
                        Diag::error(format!(
                            "this variant takes {} but {} {} supplied",
                            plural(variant.fields.len(), "field"),
                            plural(args.len(), "field"),
                            if args.len() == 1 { "was" } else { "were" },
                        ))
                        .code("E0061")
                        .primary(span, "")
                        .secondary(variant.name.span, "variant defined here"),
                    );
                    return self.check_unchecked(args, &arg_tys);
                }
                let field_tys: Vec<Ty> = variant.fields.iter().map(|f| f.ty).collect();
                for ((&arg, field_ty), arg_ty) in args.iter().zip(field_tys).zip(arg_tys) {
                    self.check_field_arg(arg, arg_ty, field_ty);
                }
                enum_ty
            }
            // `P(1, 2)`, for a tuple struct `P`.
            TyKind::Type if matches!(self.r.consts.get(&callee), Some(Value::Type(ty)) if tcx.is_tuple_struct(*ty)) =>
            {
                let Some(&Value::Type(ty)) = self.r.consts.get(&callee) else {
                    unreachable!("matched above");
                };
                // A generic one's `<..>` parameters may come from the arguments, as in
                // `Wrapper(5)`.
                let (ty, arg_tys) = self.infer_adt(ty, None, args, expected, span);
                let Some(ty) = ty else {
                    return self.check_unchecked(args, &arg_tys);
                };
                let Ok(adt) = tcx.adt_fields(ty, span) else {
                    return self.check_unchecked(args, &arg_tys);
                };
                let fields = adt.struct_fields().expect("a tuple struct is a struct");
                // Building it names every field, so all must be visible.
                if !self.check_tuple_fields_visible(ty, fields, self.span(callee)) {
                    return self.check_unchecked(args, &arg_tys);
                }
                let field_tys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                if args.len() != field_tys.len() {
                    let mut diag = Diag::error(format!(
                        "this struct takes {} but {} {} supplied",
                        plural(field_tys.len(), "field"),
                        plural(args.len(), "field"),
                        if args.len() == 1 { "was" } else { "were" },
                    ))
                    .code("E0061")
                    .primary(span, "");
                    if let Some(name) = tcx.adt_name_span(ty) {
                        diag = diag.secondary(name, "struct defined here");
                    }
                    self.emit(diag);
                    return self.check_unchecked(args, &arg_tys);
                }
                for ((&arg, field_ty), arg_ty) in args.iter().zip(field_tys).zip(arg_tys) {
                    self.check_field_arg(arg, arg_ty, field_ty);
                }
                ty
            }
            TyKind::Builtin => match self.r.consts.get(&callee) {
                Some(Value::Builtin(name)) => {
                    let name = *name;
                    self.check_builtin(id, name.as_str(), args)
                }
                _ => self.check_args_unknown(args),
            },
            TyKind::Error => self.check_args_unknown(args),
            _ => {
                self.emit(
                    Diag::error(format!(
                        "expected function, found `{}`",
                        self.ty_str(callee_ty)
                    ))
                    .code("E0618")
                    .primary(self.span(callee), "call expression requires function"),
                );
                self.check_args_unknown(args)
            }
        }
    }

    fn arity_error(
        &self,
        what: &str,
        expected: usize,
        given: usize,
        span: Span,
        def_span: Option<Span>,
    ) {
        let mut diag = Diag::error(format!(
            "this {what} takes {} but {} {} supplied",
            plural(expected, "argument"),
            plural(given, "argument"),
            if given == 1 { "was" } else { "were" },
        ))
        .code("E0061")
        .primary(span, "");
        if let Some(def_span) = def_span {
            diag = diag.secondary(def_span, "function defined here");
        }
        self.emit(diag);
    }

    /// The method `name` of `ty`, or through a reference, of what it points to: what
    /// `value.name(..)` calls, before any field `name`.
    /// More than one if impls of a generic trait for different parameters each give one
    /// (see [`pick_by_args`](Self::pick_by_args)), each with its trait. An error if it's
    /// ambiguous otherwise, already reported.
    fn find_method(
        &self,
        ty: Ty,
        name: Ident,
        span: Span,
    ) -> Result<Vec<(Instance, Option<Instance>)>, ErrorReported> {
        let tcx = self.tcx;
        let ty = self.resolve(ty);
        if self.has_vars(ty) || matches!(tcx.kind(ty), TyKind::Error) {
            return Ok(vec![]);
        }
        let is_fn = |inst: &Instance| matches!(tcx.hir.def(inst.def).kind, DefKind::Fn(_));
        // Through any number of references, as `(&&a).len()`.
        let mut ty = ty;
        loop {
            let found: Vec<_> = tcx
                .assoc_candidates(ty, name.symbol, span)?
                .into_iter()
                .filter(|(inst, _)| is_fn(inst))
                .collect();
            if !found.is_empty() {
                return Ok(found);
            }
            match tcx.kind(ty) {
                TyKind::Ref(_, pointee) => ty = pointee,
                _ => return Ok(vec![]),
            }
        }
    }

    /// The method `name` of what `ty` leads to through a `Deref` impl (and references): the
    /// type it's found on, the steps there, and the candidates, as from
    /// [`find_method`](Self::find_method).
    #[allow(clippy::type_complexity)]
    fn method_through_deref(
        &self,
        ty: Ty,
        name: Ident,
        span: Span,
    ) -> Option<(Ty, Vec<Autoderef>, Vec<(Instance, Option<Instance>)>)> {
        for (ty, steps) in self.autoderef_steps(ty, span) {
            if !steps
                .iter()
                .any(|s| matches!(s, Autoderef::Overloaded { .. }))
            {
                continue;
            }
            let found = self.find_method(ty, name, span).ok()?;
            if !found.is_empty() {
                return Some((ty, steps, found));
            }
        }
        None
    }

    /// Runs `f` in an evaluator for the callee `inst`, with `bound` (its parameters known so
    /// far) bound.
    pub(super) fn eval_in_callee<T>(
        &self,
        inst: &Instance,
        bound: &HashMap<PatId, Value>,
        f: impl FnOnce(&mut Evaluator<'_, '_>) -> EvalResult<T>,
    ) -> Result<T, ErrorReported> {
        let mut ev = Evaluator::new(self.tcx, inst);
        for (&pat, value) in bound {
            ev.bind_local(pat, value.clone());
        }
        f(&mut ev)
    }

    /// A call of the function `inst`, with `receiver` as its first argument if it's a
    /// method call. Its `<..>` parameters not given with `.<..>` are worked out from the
    /// arguments' types, and its `const` arguments are evaluated.
    fn check_fn_call(
        &mut self,
        id: ExprId,
        inst: Instance,
        receiver: Option<Recv>,
        args: &[ExprId],
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let span = self.span(id);
        let def = hir.def(inst.def);
        let DefKind::Fn(f) = &def.kind else {
            unreachable!("function values are only made of functions");
        };
        let name = tcx.def_name(inst.def);
        // A trait's method on a `dyn` of it is called through the vtable, if it has a slot
        // there, or else as its default body for the `dyn` type, if it has one.
        if let Some(self_ty) = inst.self_ty
            && let TyKind::Dyn(_) = tcx.kind(self_ty)
            && f.body.is_none()
            && let Some(why) = tcx.not_dispatchable(inst.def)
        {
            let method = def.name.map_or(name.clone(), |n| n.symbol.to_string());
            self.emit(
                Diag::error(format!(
                    "`{method}` can't be called on a `{}`",
                    self.ty_str(self_ty)
                ))
                .code("E0038")
                .primary(span, "")
                .secondary(def.name.map_or(def.span, |n| n.span), "declared here")
                .note(format!("it has no slot in the vtable: {why}")),
            );
            return self.check_args_unknown(args);
        }
        let receivers = usize::from(receiver.is_some());
        if args.len() + receivers != f.params.len() {
            let what = if receiver.is_some() {
                "method"
            } else {
                "function"
            };
            self.arity_error(
                what,
                f.params.len().saturating_sub(receivers),
                args.len(),
                span,
                def.name.map(|n| n.span),
            );
            return self.check_args_unknown(args);
        }

        // The callee's parameters known so far, and its `<..>` parameters not yet known,
        // with their types.
        let mut bound: HashMap<PatId, Value> = HashMap::new();
        let mut unknown: HashMap<PatId, Ty> = HashMap::new();
        for param in &f.generics[inst.generics.len()..] {
            match self.eval_in_callee(&inst, &bound, |ev| ev.eval_type(param.ty)) {
                Ok(ty) => {
                    unknown.insert(param.pat, ty);
                }
                Err(_) => return self.check_args_unknown(args),
            }
        }
        let mentions = |this: &Self, param: &Param, unknown: &HashMap<PatId, Ty>| {
            !unknown.is_empty()
                && Evaluator::new(this.tcx, &inst).mentions_params(param.ty, unknown)
        };

        // Arguments that are untyped literals can't decide a type: they're coerced once the
        // others have.
        let mut deferred: Vec<(&Param, ExprId, Ty)> = vec![];
        let mut receiver = receiver;
        let mut args_iter = args.iter();
        for param in &f.params {
            if let Some((base, base_ty)) = receiver.take() {
                let Ok(param_ty) = self.eval_in_callee(&inst, &bound, |ev| ev.eval_type(param.ty))
                else {
                    return self.error_ty();
                };
                self.coerce_receiver(id, base, base_ty, param_ty);
                continue;
            }
            let arg = *args_iter.next().expect("counted above");
            let prechecked = self.prechecked.remove(&arg);
            if mentions(self, param, &unknown) && !param.is_const {
                let arg_ty = match prechecked {
                    Some(ty) => ty,
                    None => self.check_expr(arg, None),
                };
                let arg_ty = self.resolve(arg_ty);
                if self.is_untyped(arg_ty) || self.has_vars(arg_ty) {
                    deferred.push((param, arg, arg_ty));
                    continue;
                }
                if matches!(tcx.kind(arg_ty), TyKind::Error) {
                    return self.check_args_unknown(args_iter.as_slice());
                }
                let mut found = HashMap::new();
                let matched = self.eval_in_callee(&inst, &bound, |ev| {
                    ev.match_type(param.ty, arg_ty, &unknown, &mut found)
                });
                match matched {
                    Ok(true) => {}
                    Ok(false) => {
                        let diag = Diag::error(format!(
                            "`{}` doesn't fit this parameter's type",
                            self.ty_str(arg_ty)
                        ))
                        .code("E0308")
                        .primary(self.span(arg), "")
                        .secondary(self.span(param.ty), "the parameter's type");
                        self.emit(self.explain_unmatchable(diag, &inst, &name, param.ty, &unknown));
                        return self.check_args_unknown(args_iter.as_slice());
                    }
                    Err(_) => return self.check_args_unknown(args_iter.as_slice()),
                }
                for (pat, value) in found {
                    unknown.remove(&pat);
                    bound.insert(pat, value);
                }
                let Ok(param_ty) = self.eval_in_callee(&inst, &bound, |ev| ev.eval_type(param.ty))
                else {
                    return self.check_args_unknown(args_iter.as_slice());
                };
                self.coerce_or_report(arg, arg_ty, param_ty);
                continue;
            }
            if mentions(self, param, &unknown) {
                self.cant_work_out(&name, f, &unknown, span);
                return self.check_args_unknown(args_iter.as_slice());
            }
            let Ok(param_ty) = self.eval_in_callee(&inst, &bound, |ev| ev.eval_type(param.ty))
            else {
                return self.check_args_unknown(args_iter.as_slice());
            };
            if param.is_const {
                // Known while compiling, so the callee can use it in types. What the type
                // checker works out itself, as a literal or the name of a constant, is
                // checked here; the rest is worked out on its own.
                let value = if self.folds_in_typeck(arg) {
                    self.check_coerce(arg, param_ty);
                    self.const_value(arg)
                } else {
                    let value = self.const_expr_value(arg, Some(param_ty));
                    self.r.expr_tys.insert(arg, param_ty);
                    value
                };
                let value = value.and_then(|value| {
                    let arg_span = self.span(arg);
                    self.eval(|ev| ev.coerce(value, param_ty, arg_span))
                });
                let Ok(value) = value else {
                    return self.check_args_unknown(args_iter.as_slice());
                };
                self.r.consts.insert(arg, value.clone());
                bound.insert(param.pat, value);
                continue;
            }
            match prechecked {
                Some(arg_ty) => {
                    self.coerce_or_report(arg, arg_ty, param_ty);
                }
                None => {
                    self.check_coerce(arg, param_ty);
                }
            }
        }
        // What's left may be decided by the type wanted of the result: `let x: u32 =
        // zeroed();`.
        if !unknown.is_empty()
            && let Some(ret) = f.ret
            && let Some(expected) = expected.map(|t| self.resolve(t))
            && !self.has_vars(expected)
            && !self.is_comptime_only(expected)
            && !matches!(tcx.kind(expected), TyKind::Error)
            && Evaluator::new(tcx, &inst).mentions_params(ret, &unknown)
        {
            let mut found = HashMap::new();
            if let Ok(true) = self.eval_in_callee(&inst, &bound, |ev| {
                ev.match_type(ret, expected, &unknown, &mut found)
            }) {
                for (pat, value) in found {
                    unknown.remove(&pat);
                    bound.insert(pat, value);
                }
            }
        }
        for &(param, arg, arg_ty) in &deferred {
            // Nothing else decided it: an untyped literal or undecided variable gets its
            // default type, as `max(1, 2)` makes `T` an `i32`.
            if mentions(self, param, &unknown) {
                let defaulted = self.default_ty(arg_ty);
                let mut found = HashMap::new();
                let matched = self.eval_in_callee(&inst, &bound, |ev| {
                    ev.match_type(param.ty, defaulted, &unknown, &mut found)
                });
                match matched {
                    Ok(true) => {}
                    Ok(false) => {
                        let diag = Diag::error(format!(
                            "`{}` doesn't fit this parameter's type",
                            self.ty_str(defaulted)
                        ))
                        .code("E0308")
                        .primary(self.span(arg), "")
                        .secondary(self.span(param.ty), "the parameter's type");
                        self.emit(self.explain_unmatchable(diag, &inst, &name, param.ty, &unknown));
                        return self.error_ty();
                    }
                    Err(_) => return self.error_ty(),
                }
                for (pat, value) in found {
                    unknown.remove(&pat);
                    bound.insert(pat, value);
                }
            }
            let Ok(param_ty) = self.eval_in_callee(&inst, &bound, |ev| ev.eval_type(param.ty))
            else {
                return self.error_ty();
            };
            self.coerce_or_report(arg, arg_ty, param_ty);
        }
        if !unknown.is_empty() {
            self.cant_work_out(&name, f, &unknown, span);
            return self.error_ty();
        }

        // The whole instance: its `<..>` parameters, then its `const` ones.
        let mut generics: Vec<Value> = inst.generics.to_vec();
        for param in f.generics[inst.generics.len()..]
            .iter()
            .chain(f.params.iter().filter(|p| p.is_const))
        {
            generics.push(bound[&param.pat].clone());
        }
        let callee = Instance {
            generics: generics.into(),
            ..inst.clone()
        };

        // The `where` clause, and the return type, in the callee's frame.
        let checked = self.eval_in_callee(&callee, &HashMap::new(), |ev| {
            for pred in &f.where_clause {
                match &pred.kind {
                    WherePredicateKind::Cond(cond) => {
                        if !ev.eval_bool(*cond)? {
                            tcx.dcx.emit(
                                Diag::error("`where` clause not satisfied")
                                    .primary(span, "")
                                    .secondary(pred.span, "this is `false`"),
                            );
                            return Err(ErrorReported);
                        }
                    }
                    WherePredicateKind::Bound(ty, bounds) => {
                        let ty = ev.eval_type(*ty)?;
                        for &bound in bounds {
                            let tr = ev.eval_trait(bound, Some(ty))?;
                            if !tcx.implements(ty, &tr, pred.span)? {
                                tcx.dcx.emit(
                                    Diag::error(format!(
                                        "the trait bound `{}: {}` is not satisfied",
                                        tcx.ty_to_string(ty),
                                        tcx.instance_name(&tr)
                                    ))
                                    .code("E0277")
                                    .primary(span, "")
                                    .secondary(hir.expr(bound).span, "required by this bound"),
                                );
                                return Err(ErrorReported);
                            }
                        }
                    }
                }
            }
            match f.ret {
                Some(ret) => ev.eval_type(ret),
                None => Ok(tcx.types.unit),
            }
        });
        let Ok(ret) = checked else {
            return self.error_ty();
        };

        // One given an opaque type is checked as the instance it turns out to be, when it's
        // called. One without a body, a trait's method called through a `dyn`, has nothing
        // to check.
        if (!callee.captures.is_empty() || !callee.generics.is_empty())
            && f.body.is_some()
            && !tcx.instance_has_opaque(&callee)
        {
            self.r.instances.push((callee.clone(), span));
        }
        self.r.callees.insert(id, callee);
        ret
    }

    /// `diag`, for an argument that doesn't fit the type `param_ty` of a parameter of
    /// `name`, explained if that type uses `unknown` where they can't be found, as
    /// `IoResult(T)` does: what a function makes can't be undone to find what it was given.
    fn explain_unmatchable(
        &self,
        diag: Diag,
        inst: &Instance,
        name: &str,
        param_ty: ExprId,
        unknown: &HashMap<PatId, Ty>,
    ) -> Diag {
        let hir = self.tcx.hir;
        let Some(part) = Evaluator::new(self.tcx, inst).unmatchable(param_ty, unknown) else {
            return diag;
        };
        let diag = diag
            .note(format!(
                "`{name}`'s `<..>` parameters can't be found from this type: matching goes through `<..>`, pointers, references, arrays, slices, tuples and `@unsigned_int(N)`, but not other calls or arithmetic"
            ))
            .help(format!("give them, as in `{name}.<..>(..)`"));
        match &hir.expr(part).kind {
            ExprKind::Call(callee, _)
                if let ExprKind::Name(_, crate::hir::Res::Def(f)) = hir.expr(*callee).kind =>
            {
                let f = self.tcx.def_name(f);
                diag.help(format!(
                    "or make `{f}` an alias, which can be matched: `const {f}<T> = ..;`"
                ))
            }
            _ => diag,
        }
    }

    /// E0282 for a `<..>` parameter of `name` nothing worked out.
    fn cant_work_out(
        &self,
        name: &str,
        f: &crate::hir::Fn,
        unknown: &HashMap<PatId, Ty>,
        span: Span,
    ) {
        let hir = self.tcx.hir;
        let generic = f
            .generics
            .iter()
            .find(|g| unknown.contains_key(&g.pat))
            .expect("unknown ones are generics");
        let generic_name = hir.local_name(generic.pat).symbol;
        self.emit(
            Diag::error(format!(
                "can't work out `{generic_name}` for this call to `{name}`"
            ))
            .code("E0282")
            .primary(span, "")
            .secondary(generic.span, "declared here")
            .help(format!("give it with `{name}.<..>(..)`")),
        );
    }

    /// Passes `base`, of type `base_ty`, as a method's `self`, of type `param_ty`: as it
    /// is, by reference for `&self` (borrowing it), or by value through a reference.
    fn coerce_receiver(&mut self, call: ExprId, base: ExprId, base_ty: Ty, param_ty: Ty) {
        let tcx = self.tcx;
        let base_ty = self.resolve(base_ty);
        let receiver = if base_ty == param_ty {
            Some(Receiver::Value)
        } else if let TyKind::Ref(m, pointee) = tcx.kind(param_ty)
            && pointee == base_ty
        {
            if m == Mutability::Mut {
                if self.r.autoderefs.contains_key(&base) {
                    self.deref_mut_through(base, false);
                } else {
                    self.check_borrow_mut(base);
                }
            }
            Some(Receiver::Ref(m))
        } else if let TyKind::Ref(rm, pointee) = tcx.kind(base_ty) {
            if pointee == param_ty {
                Some(Receiver::Deref)
            } else if let TyKind::Ref(m, target) = tcx.kind(param_ty)
                && target == pointee
                && (m == Mutability::Const || rm == Mutability::Mut)
            {
                Some(Receiver::Value)
            } else {
                None
            }
        } else {
            None
        };
        match receiver {
            Some(receiver) => {
                self.r.receivers.insert(call, receiver);
            }
            None => self.mismatch(self.span(base), param_ty, base_ty),
        }
    }

    /// A call of the builtin `@name`.
    fn check_builtin(&mut self, id: ExprId, name: &str, args: &[ExprId]) -> Ty {
        let tcx = self.tcx;
        let span = self.span(id);
        let arity = eval::builtin_arity(name).expect("checked when the builtin was named");
        if args.len() != arity {
            self.emit(
                Diag::error(format!(
                    "`@{name}` takes {} but {} {} supplied",
                    plural(arity, "argument"),
                    plural(args.len(), "argument"),
                    if args.len() == 1 { "was" } else { "were" },
                ))
                .primary(span, ""),
            );
            return self.check_args_unknown(args);
        }
        let isize = tcx.intern(TyKind::Int(crate::hir::IntTy::ISIZE));
        match name {
            // Answered while compiling.
            // Asked as the code runs, of a type only known then.
            "sizeof" | "alignof" | "typename" | "implements" | "includes" if self.is_built(id) => {
                self.check_coerce(args[0], tcx.types.type_);
                match name {
                    "sizeof" | "alignof" => tcx.types.usize,
                    "typename" => tcx.types.str_ref,
                    "includes" => {
                        self.check_coerce(args[1], tcx.types.type_);
                        tcx.types.bool
                    }
                    _ => {
                        self.check_coerce(args[1], tcx.types.trait_);
                        tcx.types.bool
                    }
                }
            }
            "return_type" if self.is_built(id) => {
                self.check_expr(args[0], None);
                tcx.types.type_
            }
            "unsigned_int" | "signed_int" if self.is_built(id) => {
                self.check_coerce(args[0], tcx.int(crate::hir::IntTy::unsigned(16)));
                tcx.types.type_
            }
            "sizeof" | "alignof" | "typename" | "implements" | "includes" | "return_type"
            | "unsigned_int" | "signed_int" => match self.const_value(id) {
                Ok(value) => tcx.type_of_value(&value),
                Err(_) => self.error_ty(),
            },
            "typeof" => {
                let ty = self.check_expr(args[0], None);
                let ty = self.resolve(ty);
                if self.has_vars(ty) {
                    self.emit(
                        Diag::error("can't tell the type of this yet")
                            .primary(self.span(args[0]), "")
                            .help("give it a type"),
                    );
                    return self.error_ty();
                }
                self.r.consts.insert(id, Value::Type(ty));
                tcx.types.type_
            }
            // Only an error if it's reached while compiling.
            "compile_error" => {
                self.check_coerce(args[0], tcx.types.str_ref);
                tcx.types.never
            }
            "metadata" => {
                let ty = self.check_expr(args[0], None);
                let pointee = match self.kind(ty) {
                    TyKind::Ref(_, p) | TyKind::Ptr(_, p) => Some(self.kind(p)),
                    TyKind::Error => return self.error_ty(),
                    _ => None,
                };
                if !matches!(pointee, Some(TyKind::Slice(_) | TyKind::Str)) {
                    self.emit(
                        Diag::error(format!(
                            "`@metadata` takes a pointer to a slice or `str`, not `{}`",
                            self.ty_str(ty)
                        ))
                        .primary(self.span(args[0]), ""),
                    );
                }
                tcx.types.usize
            }
            "ptr_offset" => {
                let ty = self.raw_pointer_arg("ptr_offset", args[0]);
                self.check_coerce(args[1], isize);
                ty
            }
            "ptr_diff" => {
                self.raw_pointer_arg("ptr_diff", args[0]);
                self.raw_pointer_arg("ptr_diff", args[1]);
                isize
            }
            "ptr_read" | "volatile_read" => {
                let ptr = self.raw_pointer_arg(name, args[0]);
                match self.kind(ptr) {
                    TyKind::Ptr(_, pointee) => self.sized_pointee(name, pointee, args[0]),
                    _ => self.error_ty(),
                }
            }
            "ptr_write" | "volatile_write" => {
                let ptr = self.mut_pointer_arg(name, args[0]);
                match ptr.map(|p| self.kind(p)) {
                    Some(TyKind::Ptr(_, pointee)) => {
                        self.sized_pointee(name, pointee, args[0]);
                        self.check_coerce(args[1], pointee);
                    }
                    _ => {
                        self.check_expr(args[1], None);
                    }
                }
                tcx.types.unit
            }
            "drop_in_place" => {
                if let Some(ptr) = self.mut_pointer_arg(name, args[0])
                    && let TyKind::Ptr(_, pointee) = self.kind(ptr)
                    && let TyKind::Slice(_) | TyKind::Str = self.kind(pointee)
                {
                    self.emit(
                        Diag::error(format!(
                            "`@drop_in_place` can't drop a `{}` whole",
                            self.ty_str(pointee)
                        ))
                        .primary(self.span(args[0]), "")
                        .help("drop each element, with a pointer to it"),
                    );
                }
                tcx.types.unit
            }
            "sizeof_val" | "alignof_val" => {
                let ty = self.check_expr(args[0], None);
                if !matches!(
                    self.kind(ty),
                    TyKind::Ptr(..) | TyKind::Ref(..) | TyKind::Error
                ) {
                    self.emit(
                        Diag::error(format!(
                            "`@{name}` takes a pointer or reference, not `{}`",
                            self.ty_str(ty)
                        ))
                        .primary(self.span(args[0]), ""),
                    );
                }
                tcx.types.usize
            }
            "memcpy" | "memmove" => {
                self.mut_pointer_arg(name, args[0]);
                self.raw_pointer_arg(name, args[1]);
                self.check_coerce(args[2], tcx.types.usize);
                tcx.types.unit
            }
            "memset" => {
                self.mut_pointer_arg(name, args[0]);
                self.check_coerce(args[1], tcx.int(crate::hir::IntTy::unsigned(8)));
                self.check_coerce(args[2], tcx.types.usize);
                tcx.types.unit
            }
            "downcast" | "dyn_cast" => {
                let to = self.eval_type(args[0]);
                let from = self.dyn_pointer_arg(name, args[1]);
                let (Some((pointer, tr)), false) = (from, self.kind(to) == TyKind::Error) else {
                    return self.error_ty();
                };
                let ok = if name == "downcast" {
                    self.check_downcast(to, &tr, span)
                } else {
                    self.check_dyn_cast(to, span)
                };
                if !ok {
                    return self.error_ty();
                }
                let result = tcx.intern(match pointer {
                    TyKind::Ref(m, _) => TyKind::Ref(m, to),
                    TyKind::Ptr(m, _) => TyKind::Ptr(m, to),
                    _ => unreachable!("a pointer to a `dyn`"),
                });
                tcx.option_ty(result, span)
                    .unwrap_or_else(|_| self.error_ty())
            }
            "typename_of" => {
                self.dyn_pointer_arg(name, args[0]);
                tcx.types.str_ref
            }
            // Known now if the value is a constant, or the code only runs while compiling;
            // otherwise it depends on when the code runs.
            "is_constant" => {
                self.check_expr(args[0], None);
                if self.r.comptime_only || self.is_constant(args[0]) {
                    self.r.consts.insert(id, Value::Bool(true));
                }
                tcx.types.bool
            }
            "is_comptime" => {
                if self.r.comptime_only {
                    self.r.consts.insert(id, Value::Bool(true));
                }
                tcx.types.bool
            }
            "same_type" => {
                self.dyn_pointer_arg(name, args[0]);
                self.dyn_pointer_arg(name, args[1]);
                tcx.types.bool
            }
            _ => unreachable!("every builtin is handled"),
        }
    }

    /// Checks `arg`, which must be a reference or raw pointer to a `dyn`. Returns the
    /// pointer's type, with the trait.
    fn dyn_pointer_arg(&mut self, builtin: &str, arg: ExprId) -> Option<(TyKind, Instance)> {
        let ty = self.check_expr(arg, None);
        let ty = self.resolve(ty);
        let kind = self.kind(ty);
        if let TyKind::Ref(_, p) | TyKind::Ptr(_, p) = kind
            && let TyKind::Dyn(tr) = self.kind(p)
        {
            return Some((kind, tr));
        }
        if kind != TyKind::Error {
            self.emit(
                Diag::error(format!(
                    "`@{builtin}` takes a pointer to a `dyn`, not `{}`",
                    self.ty_str(ty)
                ))
                .primary(self.span(arg), ""),
            );
        }
        None
    }

    /// Checks `@downcast(to, d)`, `d` a pointer to a `dyn tr`: `to` must be a type a `dyn tr`
    /// can be.
    fn check_downcast(&mut self, to: Ty, tr: &Instance, span: Span) -> bool {
        let tcx = self.tcx;
        if let TyKind::Dyn(_) = self.kind(to) {
            self.emit(
                Diag::error(format!(
                    "`@downcast` gives a pointer to a type, not to `{}`",
                    self.ty_str(to)
                ))
                .primary(span, "")
                .help("`@dyn_cast` gives a pointer to another `dyn`"),
            );
            return false;
        }
        if !tcx.implements(to, tr, span).unwrap_or(true) {
            let (ty, tr) = (self.ty_str(to), tcx.instance_name(tr));
            self.emit(
                Diag::error(format!("`{ty}` doesn't implement `{tr}`"))
                    .code("E0277")
                    .primary(span, "")
                    .note(format!("so a `dyn {tr}` is never a `{ty}`")),
            );
            return false;
        }
        true
    }

    /// Checks `@dyn_cast(to, ..)`: `to` must be a `dyn` of a `#[queryable]` trait, saying
    /// only what its constants known while compiling are, which the type descriptor's keys
    /// hold.
    fn check_dyn_cast(&mut self, to: Ty, span: Span) -> bool {
        let tcx = self.tcx;
        let TyKind::Dyn(tr) = self.kind(to) else {
            self.emit(
                Diag::error(format!(
                    "`@dyn_cast` gives a pointer to a `dyn`, not to `{}`",
                    self.ty_str(to)
                ))
                .primary(span, "")
                .help("`@downcast` gives a pointer to a type"),
            );
            return false;
        };
        if !tcx.is_queryable(tr.def) {
            let name = tcx.def_name(tr.def);
            let d = tcx.hir.def(tr.def);
            self.emit(
                Diag::error(format!(
                    "`@dyn_cast` can't look for `{name}`, which isn't `#[queryable]`"
                ))
                .primary(span, "")
                .secondary(d.name.map_or(d.span, |n| n.span), "declared here")
                .help(format!(
                    "mark it `#[queryable]` so types' descriptors list their impls of `{name}`"
                )),
            );
            return false;
        }
        let Ok(comptime) = tcx.comptime_consts(&tr, to) else {
            return false;
        };
        if let Some((item, _)) = tr
            .bindings
            .iter()
            .find(|(item, _)| !comptime.contains(item))
        {
            let name = tcx
                .hir
                .def(*item)
                .name
                .expect("an associated constant is named")
                .symbol;
            self.emit(
                Diag::error(format!("`@dyn_cast` can't check what `{name}` is"))
                    .primary(span, "")
                    .note(format!("`{name}` is of a run-time type: it's in the vtable, not in the type descriptor's keys"))
                    .help(format!("leave `{name} = ..` out, and compare it after")),
            );
            return false;
        }
        true
    }

    /// Checks `arg`, which must be a raw pointer. Returns its type.
    /// The type of `arg`, which must be a `*mut` pointer, given to `@intrinsic`: `None`
    /// if it isn't (which is reported).
    fn mut_pointer_arg(&mut self, intrinsic: &str, arg: ExprId) -> Option<Ty> {
        let ty = self.raw_pointer_arg(intrinsic, arg);
        match self.kind(ty) {
            TyKind::Ptr(Mutability::Mut, _) => Some(ty),
            TyKind::Ptr(Mutability::Const, pointee) => {
                self.emit(
                    Diag::error(format!(
                        "`@{intrinsic}` writes through its pointer, so it must be `*mut`"
                    ))
                    .primary(self.span(arg), format!("this is `{}`", self.ty_str(ty)))
                    .help(format!(
                        "cast it, as in `p as *mut {}`",
                        self.ty_str(pointee)
                    )),
                );
                None
            }
            _ => None,
        }
    }

    /// `pointee`, what `arg` points to, which `@intrinsic` moves whole: it must be sized.
    fn sized_pointee(&mut self, intrinsic: &str, pointee: Ty, arg: ExprId) -> Ty {
        if self.tcx.is_unsized(pointee) {
            self.emit(
                Diag::error(format!(
                    "`@{intrinsic}` can't move a `{}`, which has no fixed size",
                    self.ty_str(pointee)
                ))
                .primary(self.span(arg), ""),
            );
            return self.error_ty();
        }
        pointee
    }

    fn raw_pointer_arg(&mut self, intrinsic: &str, arg: ExprId) -> Ty {
        let ty = self.check_expr(arg, None);
        match self.kind(ty) {
            TyKind::Ptr(..) | TyKind::Error => ty,
            _ => {
                self.emit(
                    Diag::error(format!(
                        "`@{intrinsic}` takes a raw pointer, not `{}`",
                        self.ty_str(ty)
                    ))
                    .primary(self.span(arg), ""),
                );
                self.error_ty()
            }
        }
    }
}
