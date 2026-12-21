//! Working out the `<..>` parameters of a generic struct or enum written without them, as
//! in `Option.Some(5)`, `Wrapper(x)`, or `Pair { a: 1, b: 2 }` (see
//! [`eval::generics`](crate::eval)): from the type the context wants, if that's an instance
//! of it, or else from the fields' types, as a generic function's are from its arguments',
//! or from their defaults. `Wrapper.new(x)` works out the type the same way, from the
//! parameters of the `new` that its impls give it.

use std::collections::HashMap;

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{Evaluator, Value},
    hir::{DefKind, ExprId, ExprKind, FieldInit, PatId},
    span::Span,
    symbol::Symbol,
    ty::{Instance, Ty, TyKind},
    typeck::FnCtxt,
};

impl FnCtxt<'_, '_> {
    /// `ty`, a struct or enum being made with `args` for the fields of its variant
    /// `variant` (if it's an enum), in order. See [`infer_generics`](Self::infer_generics).
    pub(super) fn infer_adt(
        &mut self,
        ty: Ty,
        variant: Option<u32>,
        args: &[ExprId],
        expected: Option<Ty>,
        span: Span,
    ) -> (Option<Ty>, Vec<Option<Ty>>) {
        let tcx = self.tcx;
        let TyKind::Adt(inst) = tcx.kind(ty) else {
            return (Some(ty), vec![None; args.len()]);
        };
        if !tcx.is_incomplete(ty) {
            return (Some(ty), vec![None; args.len()]);
        }
        let field_tys = tcx.field_ty_exprs(inst.def, variant);
        self.infer_generics(ty, args, &field_tys, expected, span)
    }

    /// `ty`, a struct or enum being given `args` for fields whose types, in its definition,
    /// are `field_tys` (paired in order). Without all its `<..>` parameters, it gets them
    /// from `expected`, if that's an instance of it, or else from the arguments' types:
    /// typed ones first, then the defaults of those still unknown, then untyped literals.
    ///
    /// Returns the type (`None` if there was an error, which has been reported), and the
    /// types of the arguments checked to work it out: the rest are left to be checked
    /// against their fields' types.
    pub(super) fn infer_generics(
        &mut self,
        ty: Ty,
        args: &[ExprId],
        field_tys: &[ExprId],
        expected: Option<Ty>,
        span: Span,
    ) -> (Option<Ty>, Vec<Option<Ty>>) {
        let tcx = self.tcx;
        let mut arg_tys: Vec<Option<Ty>> = vec![None; args.len()];
        if !tcx.is_incomplete(ty) {
            return (Some(ty), arg_tys);
        }
        let expected = expected
            .map(|t| self.resolve(t))
            .filter(|&t| !self.has_vars(t));
        if let Some(complete) = tcx.complete_from(ty, expected) {
            return (Some(complete), arg_tys);
        }
        let TyKind::Adt(inst) = tcx.kind(ty) else {
            unreachable!("only structs and enums are incomplete");
        };
        let missing = &tcx.adt_generics(inst.def)[inst.generics.len()..];

        // The parameters not known yet, with their types, and those found.
        let mut unknown = HashMap::new();
        for param in missing {
            let Ok(param_ty) =
                self.eval_in_callee(&inst, &HashMap::new(), |ev| ev.eval_type(param.ty))
            else {
                return (None, arg_tys);
            };
            unknown.insert(param.pat, param_ty);
        }
        let mut bound = HashMap::new();
        let mentions = |unknown: &HashMap<_, _>, field_ty| {
            Evaluator::new(tcx, &inst).mentions_params(field_ty, unknown)
        };

        // Untyped literals can't decide a type: they get their default types if nothing
        // else does, as in `Option.Some(5)`.
        let mut deferred = vec![];
        for (i, (&arg, &field_ty)) in args.iter().zip(field_tys).enumerate() {
            if !mentions(&unknown, field_ty) {
                continue;
            }
            let arg_ty = self.check_expr(arg, None);
            let arg_ty = self.resolve(arg_ty);
            arg_tys[i] = Some(arg_ty);
            if self.is_untyped(arg_ty) || self.has_vars(arg_ty) {
                deferred.push(i);
                continue;
            }
            if matches!(tcx.kind(arg_ty), TyKind::Error)
                || !self.match_field(&inst, arg, arg_ty, field_ty, &mut unknown, &mut bound)
            {
                return (None, arg_tys);
            }
        }
        // Then defaults, each worked out with the parameters before it: for
        // `Pair<T, U = T>`, `Pair { a: 1u8, b: 2 }` is a `Pair.<u8, u8>`.
        let mut so_far = inst.generics.to_vec();
        for param in missing {
            let value = match (bound.get(&param.pat), param.default) {
                (Some(value), _) => value.clone(),
                (None, Some(_)) => {
                    let partial = Instance {
                        generics: so_far.clone().into(),
                        ..inst.clone()
                    };
                    let Ok(value) = self.eval(|ev| ev.default_value(&partial, param, None, span))
                    else {
                        return (None, arg_tys);
                    };
                    unknown.remove(&param.pat);
                    bound.insert(param.pat, value.clone());
                    value
                }
                (None, None) => break,
            };
            so_far.push(value);
        }
        for i in deferred {
            let (arg, field_ty) = (args[i], field_tys[i]);
            if !mentions(&unknown, field_ty) {
                continue;
            }
            let arg_ty = arg_tys[i].expect("checked above");
            let defaulted = self.default_ty(arg_ty);
            if !self.match_field(&inst, arg, defaulted, field_ty, &mut unknown, &mut bound) {
                return (None, arg_tys);
            }
        }

        if missing.iter().any(|p| !bound.contains_key(&p.pat)) {
            let unknown = missing.iter().filter(|p| !bound.contains_key(&p.pat));
            let _ = self.eval(|ev| Err::<(), _>(ev.cant_tell_generics(ty, unknown, span)));
            return (None, arg_tys);
        }
        let mut generics = inst.generics.to_vec();
        generics.extend(missing.iter().map(|p| bound[&p.pat].clone()));
        let complete = tcx.intern(TyKind::Adt(Instance {
            generics: generics.into(),
            ..inst
        }));
        (Some(complete), arg_tys)
    }

    /// `target`, a struct or struct variant constructor about to be given `inits`. See
    /// [`infer_generics`](Self::infer_generics): the values checked for it come back with
    /// their types. `None` if there was an error, which has been reported, with every value
    /// checked.
    pub(super) fn infer_struct_lit(
        &mut self,
        target: Value,
        inits: &[FieldInit],
        expected: Option<Ty>,
        span: Span,
    ) -> (Option<Value>, HashMap<ExprId, Ty>) {
        let tcx = self.tcx;
        let (ty, variant) = match target {
            Value::Type(ty) if tcx.is_incomplete(ty) => (ty, None),
            Value::VariantCtor(ty, index) if tcx.is_incomplete(ty) => (ty, Some(index)),
            other => return (Some(other), HashMap::new()),
        };
        let TyKind::Adt(inst) = tcx.kind(ty) else {
            unreachable!("only structs and enums are incomplete");
        };
        // Each value, with the type of the field it's for. A name that isn't a field is
        // reported once the type is known.
        let fields = tcx.field_defs(inst.def, variant);
        let (values, field_tys): (Vec<ExprId>, Vec<ExprId>) = inits
            .iter()
            .filter_map(|init| {
                fields
                    .iter()
                    .find(|f| f.name.symbol == init.name.symbol)
                    .map(|f| (init.value, f.ty))
            })
            .unzip();
        let (ty, arg_tys) = self.infer_generics(ty, &values, &field_tys, expected, span);
        let checked: HashMap<ExprId, Ty> = values
            .iter()
            .zip(arg_tys)
            .filter_map(|(&value, ty)| Some((value, ty?)))
            .collect();
        let Some(ty) = ty else {
            for init in inits {
                if !checked.contains_key(&init.value) {
                    self.check_expr(init.value, None);
                }
            }
            return (None, checked);
        };
        let target = match variant {
            Some(index) => Value::VariantCtor(ty, index),
            None => Value::Type(ty),
        };
        (Some(target), checked)
    }

    /// Matches `arg_ty`, the type of `arg`, against `field_ty`, the type of the field it's
    /// for, in `inst`'s definition: what that makes of the parameters in `unknown` moves to
    /// `bound`. Whether it matched; if not, the error has been reported.
    fn match_field(
        &mut self,
        inst: &Instance,
        arg: ExprId,
        arg_ty: Ty,
        field_ty: ExprId,
        unknown: &mut HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> bool {
        let mut found = HashMap::new();
        let matched = self.eval_in_callee(inst, bound, |ev| {
            ev.match_type(field_ty, arg_ty, unknown, &mut found)
        });
        match matched {
            Ok(true) => {
                for (pat, value) in found {
                    unknown.remove(&pat);
                    bound.insert(pat, value);
                }
                true
            }
            Ok(false) => {
                self.emit(
                    Diag::error(format!(
                        "`{}` doesn't fit this field's type",
                        self.ty_str(arg_ty)
                    ))
                    .code("E0308")
                    .primary(self.span(arg), "")
                    .secondary(self.span(field_ty), "the field's type"),
                );
                false
            }
            Err(_) => false,
        }
    }

    /// Checks the arguments not checked yet (those without a type in `arg_tys`) of
    /// something that had an error.
    pub(super) fn check_unchecked(&mut self, args: &[ExprId], arg_tys: &[Option<Ty>]) -> Ty {
        for (&arg, ty) in args.iter().zip(arg_tys) {
            if ty.is_none() {
                self.check_expr(arg, None);
            }
        }
        self.error_ty()
    }

    /// Checks that `arg` fits `field_ty`: if it's been checked already, with type `arg_ty`,
    /// by coercing that.
    pub(super) fn check_field_arg(&mut self, arg: ExprId, arg_ty: Option<Ty>, field_ty: Ty) {
        match arg_ty {
            Some(arg_ty) => {
                self.coerce_or_report(arg, arg_ty, field_ty);
            }
            None => {
                self.check_coerce(arg, field_ty);
            }
        }
    }

    /// `ty.name(args)`, where `ty` is a generic struct or enum without all its `<..>`
    /// parameters, as in `Wrapper.new(5u8)`: `ty` completed by matching the types of the
    /// parameters of the `name` each impl gives it against the arguments' (checked to see,
    /// as [`prechecked`](Self::prechecked)), as a generic function's are worked out: typed
    /// arguments first, then the type wanted of the result, then untyped literals.
    ///
    /// `None` if no impl gives it a `name` (or it's a variant), and an error, reported, if
    /// what impls do can't be told apart or worked out.
    pub(super) fn complete_for_call(
        &mut self,
        ty: Ty,
        name: Symbol,
        args: &[ExprId],
        expected: Option<Ty>,
        span: Span,
    ) -> Result<Option<Ty>, ErrorReported> {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let TyKind::Adt(inst) = tcx.kind(ty) else {
            return Ok(None);
        };
        if !tcx.is_incomplete(ty) {
            return Ok(None);
        }
        // `Option.Some(5)` is made as any variant is.
        if let DefKind::Enum(e) = &hir.def(inst.def).kind
            && e.variants.iter().any(|v| v.name.symbol == name)
        {
            return Ok(None);
        }
        let impls = tcx.impls(span)?;
        let expected = expected
            .map(|t| self.resolve(t))
            .filter(|&t| !self.has_vars(t));
        let fits = |complete: Ty| {
            matches!(tcx.kind(complete), TyKind::Adt(c)
                if c.def == inst.def && c.captures == inst.captures && c.generics.starts_with(&inst.generics))
        };
        let item = |items: &[crate::hir::DefId]| {
            items.iter().find_map(|&item| match &hir.def(item).kind {
                DefKind::Fn(f) if hir.def(item).name.is_some_and(|n| n.symbol == name) => Some(f),
                _ => None,
            })
        };
        let mut found: Vec<Ty> = impls
            .concrete
            .iter()
            .filter(|h| fits(h.self_ty) && matches!(&hir.def(h.def).kind, DefKind::Impl(imp) if item(&imp.items).is_some()))
            .map(|h| h.self_ty)
            .collect();
        let mut unworked = false;
        let mut has_item = !found.is_empty();
        let mut arg_tys: Option<Vec<Ty>> = None;
        'impls: for &def in &impls.generic {
            let DefKind::Impl(imp) = &hir.def(def).kind else {
                continue;
            };
            let Some(f) = item(&imp.items) else { continue };
            if !tcx.captures(def).is_empty() {
                continue;
            }
            has_item = true;
            if f.params.len() != args.len() {
                continue;
            }
            let arg_tys = match &arg_tys {
                Some(tys) => tys.clone(),
                None => {
                    let mut tys = Vec::with_capacity(args.len());
                    for &arg in args {
                        let ty = match self.prechecked.get(&arg) {
                            Some(&ty) => ty,
                            None => {
                                let ty = self.check_expr(arg, None);
                                self.prechecked.insert(arg, ty);
                                ty
                            }
                        };
                        tys.push(self.resolve(ty));
                    }
                    arg_tys.insert(tys).clone()
                }
            };
            if arg_tys
                .iter()
                .any(|&t| matches!(tcx.kind(t), TyKind::Error))
            {
                return Err(ErrorReported);
            }
            let mut ev = Evaluator::new(tcx, &Instance::mono(def));
            let mut unknown = HashMap::new();
            for param in imp.params.iter().chain(&f.generics) {
                let Ok(param_ty) = ev.eval_type(param.ty) else {
                    continue 'impls;
                };
                unknown.insert(param.pat, param_ty);
            }
            let mut bound = HashMap::new();
            // The `<..>` arguments given, as `u8` in `Vec.<u8>.new()`.
            if let ExprKind::Instantiate(_, written) = &hir.expr(imp.self_ty).kind {
                for (&arg, value) in written.iter().zip(inst.generics.iter()) {
                    if let Value::Type(given) = value
                        && ev.mentions_params(arg, &unknown)
                        && !matches!(ev.match_type(arg, *given, &unknown, &mut bound), Ok(true))
                    {
                        continue 'impls;
                    }
                }
            }
            let mut deferred = vec![];
            for (param, &arg_ty) in f.params.iter().zip(&arg_tys) {
                if !ev.mentions_params(param.ty, &unknown) {
                    continue;
                }
                if self.is_untyped(arg_ty) || self.has_vars(arg_ty) {
                    deferred.push((param, arg_ty));
                    continue;
                }
                if !matches!(
                    ev.match_type(param.ty, arg_ty, &unknown, &mut bound),
                    Ok(true)
                ) {
                    continue 'impls;
                }
            }
            let open = |bound: &HashMap<PatId, Value>| -> HashMap<PatId, Ty> {
                unknown
                    .iter()
                    .filter(|(p, _)| !bound.contains_key(*p))
                    .map(|(&p, &t)| (p, t))
                    .collect()
            };
            if let (Some(ret), Some(expected)) = (f.ret, expected)
                && ev.mentions_params(ret, &open(&bound))
            {
                let mut with_ret = bound.clone();
                if matches!(
                    ev.match_type(ret, expected, &unknown, &mut with_ret),
                    Ok(true)
                ) {
                    bound = with_ret;
                }
            }
            for (param, arg_ty) in deferred {
                if !ev.mentions_params(param.ty, &open(&bound)) {
                    continue;
                }
                let defaulted = self.default_ty(arg_ty);
                if !matches!(
                    ev.match_type(param.ty, defaulted, &unknown, &mut bound),
                    Ok(true)
                ) {
                    continue 'impls;
                }
            }
            for param in &imp.params {
                let Some(value) = bound.get(&param.pat) else {
                    unworked = true;
                    continue 'impls;
                };
                ev.bind_local(param.pat, value.clone());
            }
            if let Ok(complete) = ev.eval_type(imp.self_ty)
                && fits(complete)
                && !found.contains(&complete)
            {
                found.push(complete);
            }
        }
        match found.len() {
            1 => Ok(found.pop()),
            0 if unworked => {
                // Those with defaults would follow from the rest.
                let missing = &tcx.adt_generics(inst.def)[inst.generics.len()..];
                let undefaulted: Vec<_> = missing.iter().filter(|p| p.default.is_none()).collect();
                let unknown: Vec<_> = if undefaulted.is_empty() {
                    missing.iter().collect()
                } else {
                    undefaulted
                };
                let _ = self.eval(|ev| Err::<(), _>(ev.cant_tell_generics(ty, unknown, span)));
                Err(ErrorReported)
            }
            0 if has_item => {
                let args: Vec<String> = arg_tys
                    .unwrap_or_default()
                    .iter()
                    .map(|&t| self.ty_str(t))
                    .collect();
                self.emit(
                    Diag::error(format!(
                        "no impl of `{}` has a `{name}` that takes `({})`",
                        self.ty_str(ty),
                        args.join(", ")
                    ))
                    .code("E0308")
                    .primary(span, ""),
                );
                Err(ErrorReported)
            }
            0 => Ok(None),
            _ => {
                let names: Vec<String> = found
                    .iter()
                    .map(|&t| format!("`{}.{name}`", self.ty_str(t)))
                    .collect();
                self.emit(
                    Diag::error(format!(
                        "can't tell which `{}` this `{name}` is for",
                        self.ty_str(ty)
                    ))
                    .code("E0283")
                    .primary(span, "")
                    .help(format!("say which: {}", names.join(" or "))),
                );
                Err(ErrorReported)
            }
        }
    }
}
