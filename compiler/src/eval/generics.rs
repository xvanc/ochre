//! Generic structs and enums: `Option.<u8>` is `Option` with its `<..>` parameter given.
//!
//! Plain `Option` is a value (of type `type`) but no type values can have: using it as one
//! is an error. Where it makes a value, as in `Option.Some(5)`, `Wrapper(5)`, or
//! `Pair { a: 1, b: 2 }`, its parameters are worked out: from the type the context wants if
//! that's an instance of it, or else from the fields' values, as a generic function's are
//! from its arguments.

use std::collections::HashMap;

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{EvalResult, Evaluator, Frame, Value, bind_param, plural},
    hir::{DefKind, ExprId, ExprKind, FieldInit, Param, PatId, Res},
    span::Span,
    ty::{Instance, Ty, TyKind},
};

impl<'tcx> Evaluator<'_, 'tcx> {
    /// The error for `ty`, a generic struct or enum without all its `<..>` parameters, used
    /// as a type.
    pub(crate) fn missing_generics(&self, ty: Ty, span: Span) -> ErrorReported {
        let tcx = self.tcx;
        let (inst, missing) = self.missing_params(ty);
        let name = tcx.def_name(inst.def);
        let all: Vec<String> = tcx
            .adt_generics(inst.def)
            .iter()
            .map(|p| self.param_name(p))
            .collect();
        self.report(
            Diag::error(format!(
                "missing {} for `{}`",
                plural(missing.len(), "`<..>` parameter"),
                self.ty_str(ty)
            ))
            .code("E0107")
            .primary(span, format!("expected `{}`", self.names(missing)))
            .help(format!("give them, as in `{name}.<{}>`", all.join(", "))),
        )
    }

    /// The error for `ty`, a generic struct or enum without all its `<..>` parameters, when
    /// `unknown`, some of those, can't be worked out from where it's used.
    pub(crate) fn cant_tell_generics<'p>(
        &self,
        ty: Ty,
        unknown: impl IntoIterator<Item = &'p Param>,
        span: Span,
    ) -> ErrorReported {
        let tcx = self.tcx;
        let (inst, _) = self.missing_params(ty);
        let name = tcx.def_name(inst.def);
        self.report(
            Diag::error(format!("can't work out `{}` for `{}`", self.names(unknown), self.ty_str(ty)))
                .code("E0282")
                .primary(span, "")
                .help(format!(
                    "give the type, as in `let x: {name}.<..> = ..`, or the parameters, as in `{name}.<..>`"
                )),
        )
    }

    /// `ty`'s instance, and the `<..>` parameters it lacks.
    fn missing_params(&self, ty: Ty) -> (Instance, &'tcx [Param]) {
        let TyKind::Adt(inst) = self.tcx.kind(ty) else {
            unreachable!("only structs and enums lack `<..>` parameters");
        };
        let missing = &self.tcx.adt_generics(inst.def)[inst.generics.len()..];
        (inst, missing)
    }

    fn param_name(&self, param: &Param) -> String {
        self.tcx.hir.local_name(param.pat).symbol.to_string()
    }

    /// `T`, or `T`, `U`: the names of `params`.
    fn names<'p>(&self, params: impl IntoIterator<Item = &'p Param>) -> String {
        params
            .into_iter()
            .map(|p| self.param_name(p))
            .collect::<Vec<_>>()
            .join("`, `")
    }

    /// Whether `ty` is a struct or enum with `<..>` parameters.
    pub(crate) fn is_generic_adt(&self, ty: Ty) -> bool {
        matches!(self.tcx.kind(ty), TyKind::Adt(inst) if !self.tcx.adt_generics(inst.def).is_empty())
    }

    /// `value`, if it's a generic struct or enum without all its `<..>` parameters (or a
    /// variant constructor of one), completed from `expected`, if that's an instance of it.
    pub(crate) fn complete_value(&self, value: Value, expected: Option<Ty>) -> Value {
        let complete = |ty| self.tcx.complete_from(ty, expected).unwrap_or(ty);
        match value {
            Value::Type(ty) => Value::Type(complete(ty)),
            Value::VariantCtor(ty, index) => Value::VariantCtor(complete(ty), index),
            other => other,
        }
    }

    /// `ty`, a generic struct or enum without all its `<..>` parameters, completed from
    /// `values`, given to fields whose types (in its definition) are `field_tys`:
    /// `Option.Some(5u8)` is an `Option.<u8>`. Typed values decide first, then a parameter
    /// still unknown gets its default, if it has one, so `Pair.<u8> { a: 1, b: 2 }` is a
    /// `Pair.<u8, u8>` for `Pair<T, U = T>`. Only then does an untyped literal decide, with
    /// its default type, as in a call: `Option.Some(5)` is an `Option.<i32>`.
    pub(crate) fn infer_generics(
        &mut self,
        ty: Ty,
        field_tys: &[ExprId],
        values: &[Value],
        span: Span,
    ) -> EvalResult<Ty> {
        let tcx = self.tcx;
        let (inst, missing) = self.missing_params(ty);
        let mut bound = HashMap::new();
        self.frames.push(Frame::new(tcx, &inst, Some(span)));
        let typed = self.match_fields(missing, field_tys, values, false, &mut bound, span);
        self.pop_frame();
        typed?;
        // Defaults, each worked out with the parameters before it.
        let mut generics = inst.generics.to_vec();
        for param in missing {
            let value = match (bound.get(&param.pat), param.default) {
                (Some(value), _) => value.clone(),
                (None, Some(_)) => {
                    let so_far = Instance {
                        generics: generics.clone().into(),
                        ..inst.clone()
                    };
                    let value = self.default_value(&so_far, param, None, span)?;
                    bound.insert(param.pat, value.clone());
                    value
                }
                (None, None) => break,
            };
            generics.push(value);
        }
        self.frames.push(Frame::new(tcx, &inst, Some(span)));
        let untyped = self.match_fields(missing, field_tys, values, true, &mut bound, span);
        self.pop_frame();
        untyped?;
        if missing.iter().any(|p| !bound.contains_key(&p.pat)) {
            let unknown = missing.iter().filter(|p| !bound.contains_key(&p.pat));
            return Err(self.cant_tell_generics(ty, unknown, span));
        }
        let mut generics = inst.generics.to_vec();
        generics.extend(missing.iter().map(|p| bound[&p.pat].clone()));
        Ok(tcx.intern(TyKind::Adt(Instance {
            generics: generics.into(),
            ..inst
        })))
    }

    /// `target`, a struct or struct variant constructor about to be given `inits`. Without
    /// all its `<..>` parameters, they're worked out from the values, which are evaluated
    /// for that: then they're returned too, in the order of `inits`.
    pub(crate) fn infer_struct_lit(
        &mut self,
        target: Value,
        inits: &[FieldInit],
        span: Span,
    ) -> EvalResult<(Value, Option<Vec<Value>>)> {
        let tcx = self.tcx;
        let (ty, variant) = match target {
            Value::Type(ty) if tcx.is_incomplete(ty) => (ty, None),
            Value::VariantCtor(ty, index) if tcx.is_incomplete(ty) => (ty, Some(index)),
            other => return Ok((other, None)),
        };
        let TyKind::Adt(inst) = tcx.kind(ty) else {
            unreachable!("only structs and enums are incomplete");
        };
        let fields = tcx.field_defs(inst.def, variant);
        let mut values = Vec::with_capacity(inits.len());
        let mut field_tys = Vec::with_capacity(inits.len());
        let mut matched = Vec::with_capacity(inits.len());
        for init in inits {
            let value = self.eval_const(init.value, None)?;
            // A name that isn't a field is reported once the type is known.
            if let Some(field) = fields.iter().find(|f| f.name.symbol == init.name.symbol) {
                field_tys.push(field.ty);
                matched.push(value.clone());
            }
            values.push(value);
        }
        let ty = self.infer_generics(ty, &field_tys, &matched, span)?;
        let target = match variant {
            Some(index) => Value::VariantCtor(ty, index),
            None => Value::Type(ty),
        };
        Ok((target, Some(values)))
    }

    /// Matches the types of `values` against `field_tys`, which use `params`, in the
    /// definition's frame, adding to `bound`: the typed values, or with `untyped`, the
    /// untyped ones. An untyped value is skipped if its field's type is known already: it's
    /// converted to it when the value is built.
    fn match_fields(
        &mut self,
        params: &[Param],
        field_tys: &[ExprId],
        values: &[Value],
        untyped: bool,
        bound: &mut HashMap<PatId, Value>,
        span: Span,
    ) -> EvalResult<()> {
        let tcx = self.tcx;
        let mut unknown = HashMap::new();
        for param in params {
            unknown.insert(param.pat, self.eval_type(param.ty)?);
        }
        for (&field_ty, value) in field_tys.iter().zip(values) {
            let value_ty = tcx.type_of_value(value);
            let ty = self.default_ty(value_ty);
            if (ty != value_ty) != untyped || !self.mentions_params(field_ty, &unknown) {
                continue;
            }
            if untyped {
                let open = unknown
                    .iter()
                    .filter(|(p, _)| !bound.contains_key(*p))
                    .map(|(&p, &t)| (p, t))
                    .collect();
                if !self.mentions_params(field_ty, &open) {
                    continue;
                }
            }
            if !self.match_type(field_ty, ty, &unknown, bound)? {
                return Err(self.report(
                    Diag::error(format!(
                        "`{}` doesn't fit this field's type",
                        self.ty_str(ty)
                    ))
                    .code("E0308")
                    .primary(span, "")
                    .secondary(tcx.hir.expr(field_ty).span, "the field's type"),
                ));
            }
        }
        Ok(())
    }

    /// `ty`, or if it's untyped, the type it gets when nothing else decides it: `i32` for
    /// an integer and `f64` for a float, as in Rust.
    pub(crate) fn default_ty(&self, ty: Ty) -> Ty {
        let tcx = self.tcx;
        match tcx.kind(ty) {
            TyKind::UntypedInt => tcx.intern(TyKind::Int(crate::hir::IntTy::signed(32))),
            TyKind::UntypedFloat => tcx.intern(TyKind::Float(crate::hir::FloatTy::F64)),
            TyKind::Tuple(tys) => {
                let tys = tys.iter().map(|&t| self.default_ty(t)).collect();
                tcx.intern(TyKind::Tuple(tys))
            }
            _ => ty,
        }
    }

    /// Whether `callee` names an alias, as `Result` in `Result<u8>`.
    pub(super) fn names_alias(&self, callee: ExprId) -> bool {
        let hir = self.tcx.hir;
        matches!(hir.expr(callee).kind, ExprKind::Name(_, Res::Def(def)) if matches!(hir.def(def).kind, DefKind::Alias { .. }))
    }

    /// The type the alias `inst` makes of `args`, with the parameters they leave out given
    /// their defaults.
    pub(crate) fn expand_alias(
        &mut self,
        inst: Instance,
        args: &[ExprId],
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        let DefKind::Alias { params, value } = &tcx.hir.def(inst.def).kind else {
            unreachable!("an alias");
        };
        let mut inst = self.instantiate(inst, args, span)?;
        if inst.generics.len() < params.len() {
            if !self.has_defaults(&inst) {
                let name = tcx.def_name(inst.def);
                let missing = &params[inst.generics.len()..];
                let missing: Vec<&Param> = missing.iter().filter(|p| p.default.is_none()).collect();
                return Err(self.report(
                    Diag::error(format!(
                        "missing {} for `{name}`",
                        plural(missing.len(), "`<..>` parameter")
                    ))
                    .code("E0107")
                    .primary(span, format!("expected `{}`", self.names(missing)))
                    .help(format!(
                        "give them, as in `{name}<{}>`",
                        self.names(params).replace("`, `", ", ")
                    )),
                ));
            }
            inst = self.fill_defaults(inst, None, span)?;
        }
        self.check_depth(span)?;
        self.frames.push(Frame::new(tcx, &inst, Some(span)));
        let ty = self.eval_type(*value);
        self.pop_frame();
        Ok(Value::Type(ty?))
    }

    /// Matches `Alias.<args>`, which uses `params`, against `ty`: what the alias stands for
    /// is matched against `ty`, which finds the alias's own parameters, and then each of
    /// `args` against what its parameter was found to be.
    pub(super) fn match_alias(
        &mut self,
        callee: ExprId,
        args: &[ExprId],
        ty: Ty,
        params: &HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> EvalResult<bool> {
        let tcx = self.tcx;
        let Value::Alias(inst) = self.eval_expr(callee, None)? else {
            return Ok(false);
        };
        let DefKind::Alias { params: own, .. } = &tcx.hir.def(inst.def).kind else {
            unreachable!("an alias");
        };
        if args.len() > own.len() {
            return Ok(false);
        }
        // The arguments that don't use `params` are known already.
        let mut known = vec![None; args.len()];
        for (i, &arg) in args.iter().enumerate() {
            if !self.mentions_params(arg, params) {
                known[i] = Some((self.eval_const(arg, None)?, tcx.hir.expr(arg).span));
            }
        }
        self.frames
            .push(Frame::new(tcx, &inst, Some(tcx.hir.expr(callee).span)));
        let found = self.match_alias_value(&inst, ty, known);
        self.pop_frame();
        let Some(found) = found? else {
            return Ok(false);
        };
        for (&arg, param) in args.iter().zip(own) {
            if !self.mentions_params(arg, params) {
                continue;
            }
            // A parameter what the alias stands for doesn't use can't be found.
            let Some(value) = found.get(&param.pat) else {
                return Ok(false);
            };
            if !self.match_arg(arg, value, params, bound)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// In the alias `inst`'s frame: matches what it stands for against `ty`, with `known`
    /// the values of the arguments already known, and checks those left out are the
    /// defaults. Gives what each of its parameters was found to be, or `None` if it doesn't
    /// match.
    fn match_alias_value(
        &mut self,
        inst: &Instance,
        ty: Ty,
        known: Vec<Option<(Value, Span)>>,
    ) -> EvalResult<Option<HashMap<PatId, Value>>> {
        let tcx = self.tcx;
        let DefKind::Alias { params: own, value } = &tcx.hir.def(inst.def).kind else {
            unreachable!("an alias");
        };
        let unknown: HashMap<PatId, Ty> = own.iter().map(|p| (p.pat, tcx.types.type_)).collect();
        // Each parameter's type, unless it depends on another's value.
        let mut own_tys = HashMap::new();
        for param in own {
            let ty = if self.mentions_params(param.ty, &unknown) {
                tcx.types.type_
            } else {
                self.eval_type(param.ty)?
            };
            own_tys.insert(param.pat, ty);
        }
        let given = known.len();
        let mut found = HashMap::new();
        for (param, arg) in own.iter().zip(known) {
            if let Some((value, span)) = arg {
                let value = self.coerce(value, own_tys[&param.pat], span)?;
                found.insert(param.pat, value);
            }
        }
        if !self.match_type(*value, ty, &own_tys, &mut found)? {
            return Ok(None);
        }
        // Those left out must be their defaults, worked out from the ones before them.
        for param in own.iter().skip(given) {
            let Some(default) = param.default else {
                continue;
            };
            for (&pat, value) in &found {
                self.bind_local(pat, value.clone());
            }
            let ty = own_tys[&param.pat];
            let span = tcx.hir.expr(default).span;
            let value = self.eval_const(default, Some(ty))?;
            let value = self.coerce(value, ty, span)?;
            if !bind_param(&mut found, param.pat, value) {
                return Ok(None);
            }
        }
        Ok(Some(found))
    }

    /// Matches `Name.<args>`, a generic struct or enum given its parameters in an impl's
    /// type, against `inst`: `Option.<T>` against `Option.<u8>` makes `T` `u8`.
    pub(super) fn match_instantiate(
        &mut self,
        callee: ExprId,
        args: &[ExprId],
        inst: &Instance,
        params: &HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> EvalResult<bool> {
        if self.mentions_params(callee, params) {
            return Ok(false);
        }
        let value = self.eval_expr(callee, None)?;
        let Some(TyKind::Adt(generic)) = self.as_type(&value).map(|t| self.tcx.kind(t)) else {
            return Ok(false);
        };
        let given = generic.generics.len();
        if generic.def != inst.def
            || generic.captures != inst.captures
            || !inst.generics.starts_with(&generic.generics)
            || given + args.len() > inst.generics.len()
        {
            return Ok(false);
        }
        for (&arg, value) in args.iter().zip(&inst.generics[given..]) {
            if !self.match_arg(arg, value, params, bound)? {
                return Ok(false);
            }
        }
        // `Vec.<T>` for `Vec<T, A = Global>` matches `Vec.<u8, Global>` but not
        // `Vec.<u8, Arena>`: what it leaves out must be the defaults.
        let written = given + args.len();
        if written < inst.generics.len() {
            let partial = Instance {
                generics: inst.generics[..written].to_vec().into(),
                ..inst.clone()
            };
            if !self.has_defaults(&partial) {
                return Ok(false);
            }
            let span = self.tcx.hir.expr(callee).span;
            return Ok(self.fill_defaults(partial, None, span)? == *inst);
        }
        Ok(true)
    }

    /// Matches `expr`, an impl's trait, as `FromResidual<Result<!, E>>`, against the trait
    /// `tr`, as [`match_instantiate`](Self::match_instantiate) does a type. `<..>`
    /// arguments it leaves to their defaults aren't matched: the impl's trait, worked out,
    /// is compared with `tr` afterwards.
    pub(super) fn match_trait(
        &mut self,
        expr: ExprId,
        tr: &Instance,
        params: &HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> EvalResult<bool> {
        let (callee, args) = match &self.tcx.hir.expr(expr).kind {
            ExprKind::Instantiate(callee, args) => (*callee, args.as_slice()),
            _ => (expr, &[][..]),
        };
        if self.mentions_params(callee, params) {
            return Ok(false);
        }
        let Value::Trait(generic) = self.eval_expr(callee, None)? else {
            return Ok(false);
        };
        let given = generic.generics.len();
        if generic.def != tr.def
            || generic.captures != tr.captures
            || !tr.generics.starts_with(&generic.generics)
            || given + args.len() > tr.generics.len()
        {
            return Ok(false);
        }
        for (&arg, value) in args.iter().zip(&tr.generics[given..]) {
            if !self.match_arg(arg, value, params, bound)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Matches `expr`, a `<..>` argument, against `value`: a type as a type, anything else
    /// (the value of a `const` parameter) by binding it or comparing.
    fn match_arg(
        &mut self,
        expr: ExprId,
        value: &Value,
        params: &HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> EvalResult<bool> {
        let tcx = self.tcx;
        if let Value::Type(ty) = value {
            return self.match_type(expr, *ty, params, bound);
        }
        let ty = tcx.type_of_value(value);
        if let ExprKind::Name(_, Res::Local(pat)) = tcx.hir.expr(expr).kind
            && let Some(&param_ty) = params.get(&pat)
        {
            return Ok(param_ty == ty && bind_param(bound, pat, value.clone()));
        }
        if self.mentions_params(expr, params) {
            return Ok(false);
        }
        let span = tcx.hir.expr(expr).span;
        let given = self.eval_expr(expr, Some(ty))?;
        Ok(self.coerce(given, ty, span)? == *value)
    }
}
