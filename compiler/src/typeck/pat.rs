//! Checking patterns.

use crate::{
    ast::{LiteralKind, Mutability},
    diagnostics::Diag,
    eval::Value,
    hir::{PatId, PatKind, PatPath, PathHead, visit},
    span::Span,
    tcx::{FieldInfo, VariantKind},
    ty::{InferTy, Ty, TyKind},
    typeck::{FnCtxt, Narrow, UnionPat},
};

/// How names in a pattern bind: copies, or (looking through a reference) references into
/// what it points to, as in the evaluator.
#[derive(Clone, Copy)]
enum BindMode {
    Copy,
    Ref(Mutability),
}

impl FnCtxt<'_, '_> {
    /// Checks the pattern `id` against a value of type `ty`, giving its names their types.
    pub(super) fn check_pat_top(&mut self, id: PatId, ty: Ty) {
        self.check_pat(id, ty, BindMode::Copy);
    }

    /// Checks the pattern of a `let`, parameter, or `for` (`what`), which must match every
    /// value: that's checked once the types are known (see `check_exhaustiveness`).
    pub(super) fn check_pat_irrefutable(&mut self, id: PatId, ty: Ty, what: &'static str) {
        self.check_pat_top(id, ty);
        self.irrefutable.push((id, ty, what));
    }

    /// Gives every name in `id` the error type, as what it matches has an error.
    fn bind_errors(&mut self, id: PatId) {
        let hir = self.tcx.hir;
        let error = self.error_ty();
        let mut bindings = vec![];
        visit::walk_pat(hir, id, &mut |node| {
            if let visit::Node::Pat(p) = node
                && let PatKind::Binding { canonical, .. } = hir.pat(p).kind
            {
                bindings.push(canonical);
            }
        });
        for b in bindings {
            self.r.local_tys.insert(b, error);
        }
    }

    fn pat_mismatch(&mut self, id: PatId, ty: Ty, found: &str) {
        let span = self.tcx.hir.pat(id).span;
        self.emit(Diag::error("mismatched types").code("E0308").primary(
            span,
            format!("expected `{}`, found {found}", self.ty_str(ty)),
        ));
        self.bind_errors(id);
    }

    fn check_pat(&mut self, id: PatId, ty: Ty, mode: BindMode) {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let pat = hir.pat(id);
        let span = pat.span;
        if matches!(self.kind(ty), TyKind::Error) {
            self.bind_errors(id);
            return;
        }
        match &pat.kind {
            PatKind::Wild | PatKind::Rest => return,
            PatKind::Binding {
                canonical,
                mutability,
                name,
            } => {
                let bound = match mode {
                    BindMode::Copy => ty,
                    BindMode::Ref(_) if *mutability == Mutability::Mut => {
                        self.emit(
                            Diag::error(format!(
                                "`mut {}` would bind a reference, which can't be `mut`",
                                name.symbol
                            ))
                            .primary(span, "this pattern looks through a reference")
                            .help(format!(
                                "to bind a copy that can be changed, write `&(mut {})`",
                                name.symbol
                            )),
                        );
                        self.error_ty()
                    }
                    BindMode::Ref(m) => tcx.intern(TyKind::Ref(m, ty)),
                };
                if *canonical == id {
                    self.r.local_tys.insert(id, bound);
                } else if let Some(&first) = self.r.local_tys.get(canonical)
                    && !self.unify(first, bound)
                {
                    self.emit(
                        Diag::error(format!(
                            "`{}` is bound with different types in different alternatives",
                            name.symbol
                        ))
                        .code("E0308")
                        .primary(span, format!("`{}` here", self.ty_str(bound)))
                        .secondary(
                            hir.pat(*canonical).span,
                            format!("`{}` here", self.ty_str(first)),
                        ),
                    );
                }
                return;
            }
            PatKind::Or(alts) => {
                for &alt in alts {
                    self.check_pat(alt, ty, mode);
                }
                return;
            }
            PatKind::As(inner, binding) => {
                self.check_pat(*inner, ty, mode);
                // On a union, `name` binds what `inner` narrows it to.
                let (peeled, peeled_mode) = self.peel_refs(ty, mode);
                let narrow = match tcx.union_members(peeled) {
                    Some(_) => self.narrowing(*inner, peeled),
                    None => None,
                };
                match narrow {
                    Some(Narrow::Member(_, member)) => {
                        self.r.as_pats.insert(id, narrow.expect("matched"));
                        self.check_pat(*binding, member, peeled_mode);
                    }
                    Some(Narrow::Union(smaller))
                        if peeled == self.shallow(ty) && matches!(mode, BindMode::Copy) =>
                    {
                        self.r.as_pats.insert(id, narrow.expect("matched"));
                        self.check_pat(*binding, smaller, mode);
                    }
                    _ => self.check_pat(*binding, ty, mode),
                }
                return;
            }
            PatKind::Ref(m, inner) => {
                match mode {
                    // `&` takes off the reference the pattern is already looking through.
                    BindMode::Ref(inherited) => {
                        if *m == Mutability::Mut && inherited == Mutability::Const {
                            self.emit(
                                Diag::error("`&mut` can't match through a `&` reference")
                                    .primary(span, ""),
                            );
                            self.bind_errors(id);
                            return;
                        }
                        self.check_pat(*inner, ty, BindMode::Copy);
                    }
                    BindMode::Copy => match self.kind(ty) {
                        TyKind::Ref(rm, pointee)
                            if !(*m == Mutability::Mut && rm == Mutability::Const) =>
                        {
                            self.check_pat(*inner, pointee, BindMode::Copy);
                        }
                        _ => {
                            let found = if *m == Mutability::Mut {
                                "a `&mut` pattern"
                            } else {
                                "a `&` pattern"
                            };
                            self.pat_mismatch(id, ty, found);
                        }
                    },
                }
                return;
            }
            _ => {}
        }

        // The rest look inside the value, through references to it; names inside then bind
        // references. (A `&str` is compared whole, as strings are.)
        let (ty, mode) = self.peel_refs(ty, mode);
        // A pattern type's values are matched as its base type's.
        let ty = tcx.pattern_base(self.shallow(ty));

        // On a union, the pattern is for one of its members, and matches that member's
        // value.
        if let Some(members) = tcx.union_members(ty) {
            let Some(found) = self.union_pat_member(id, ty, &members) else {
                self.bind_errors(id);
                return;
            };
            self.r.union_pats.insert(id, found);
            if !found.whole {
                self.check_pat(id, found.member, mode);
            }
            return;
        }

        match &pat.kind {
            PatKind::Wild
            | PatKind::Rest
            | PatKind::Binding { .. }
            | PatKind::Or(_)
            | PatKind::Ref(..)
            | PatKind::As(..) => {
                unreachable!("handled above")
            }
            PatKind::Literal(lit, _) => {
                let lit_ty = match &lit.kind {
                    LiteralKind::Bool(_) => tcx.types.bool,
                    LiteralKind::Char(_) => tcx.types.char,
                    LiteralKind::Str(_) => tcx.types.str_ref,
                    LiteralKind::ByteChar(_) => tcx.int(crate::hir::IntTy::unsigned(8)),
                    LiteralKind::Int(..) => tcx.types.untyped_int,
                    LiteralKind::Float(_) => unreachable!("the parser rejects float patterns"),
                    LiteralKind::ByteStr(_) | LiteralKind::CStr(_) => {
                        unreachable!("the parser rejects byte and C string patterns")
                    }
                };
                self.check_pat_value(id, ty, lit_ty);
            }
            PatKind::Path(path) => {
                let Some(value) = self.pat_path(path, ty) else {
                    return;
                };
                if let Value::VariantCtor(enum_ty, index) = value {
                    let name = self.tcx.variant_name(enum_ty, index);
                    self.emit(
                        Diag::error(format!(
                            "expected a unit variant, found `{name}`, which has fields"
                        ))
                        .code("E0533")
                        .primary(
                            path.span,
                            format!("write its fields, as in `.{name}(..)` or `.{name} {{ .. }}`"),
                        ),
                    );
                    return;
                }
                let value_ty = tcx.type_of_value(&value);
                self.r.pat_consts.insert(id, value);
                self.check_pat_value(id, ty, value_ty);
            }
            PatKind::Range(lo, hi, _) => {
                if !matches!(
                    self.kind(ty),
                    TyKind::Int(_) | TyKind::Char | TyKind::Infer(InferTy::Int(_))
                ) {
                    self.emit(
                        Diag::error(format!(
                            "range patterns only match integers and `char`s, not `{}`",
                            self.ty_str(ty)
                        ))
                        .primary(span, ""),
                    );
                    return;
                }
                for end in [lo, hi].into_iter().flatten() {
                    let end_ty = match &hir.pat(*end).kind {
                        PatKind::Literal(lit, _) => match lit.kind {
                            LiteralKind::Char(_) => tcx.types.char,
                            _ => tcx.types.untyped_int,
                        },
                        PatKind::Path(path) => match self.pat_path(path, ty) {
                            Some(value) => {
                                let t = tcx.type_of_value(&value);
                                self.r.pat_consts.insert(*end, value);
                                t
                            }
                            None => continue,
                        },
                        _ => unreachable!("range pattern ends are literals or paths"),
                    };
                    self.check_pat_value(*end, ty, end_ty);
                }
            }
            PatKind::TupleStruct(path, pats) => {
                let Some(value) = self.pat_path(path, ty) else {
                    self.bind_errors(id);
                    return;
                };
                // `P(a, b)`, for a tuple struct `P`.
                if let Value::Type(struct_ty) = value
                    && tcx.is_tuple_struct(struct_ty)
                {
                    if !self.unify(struct_ty, ty) {
                        self.pat_mismatch(id, ty, &format!("`{}`", tcx.ty_to_string(struct_ty)));
                        return;
                    }
                    let Ok(adt) = tcx.adt_fields(struct_ty, span) else {
                        self.bind_errors(id);
                        return;
                    };
                    let fields = adt.struct_fields().expect("a tuple struct is a struct");
                    // Matching it names every field, so all must be visible.
                    if !self.check_tuple_fields_visible(struct_ty, fields, path.span) {
                        self.bind_errors(id);
                        return;
                    }
                    let tys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                    self.check_positional(id, pats, &tys, "struct", mode);
                    return;
                }
                let Value::VariantCtor(enum_ty, index) = value else {
                    self.emit(
                        Diag::error(format!(
                            "expected a tuple variant or tuple struct, found `{}`",
                            tcx.value_to_string(&value)
                        ))
                        .primary(path.span, ""),
                    );
                    self.bind_errors(id);
                    return;
                };
                if !self.unify(enum_ty, ty) {
                    self.pat_mismatch(id, ty, &format!("`{}`", tcx.ty_to_string(enum_ty)));
                    return;
                }
                let Ok(adt) = tcx.adt_fields(enum_ty, span) else {
                    self.bind_errors(id);
                    return;
                };
                let variant =
                    &adt.enum_info().expect("variants are of enums").variants[index as usize];
                if variant.kind == VariantKind::Struct {
                    self.emit(
                        Diag::error(format!("`{}` is a struct variant", variant.name.symbol))
                            .primary(path.span, "use `{ .. }` to match it"),
                    );
                    self.bind_errors(id);
                    return;
                }
                let tys: Vec<Ty> = variant.fields.iter().map(|f| f.ty).collect();
                self.check_positional(id, pats, &tys, "variant", mode);
            }
            PatKind::Tuple(pats) => match self.kind(ty) {
                TyKind::Tuple(tys) => self.check_positional(id, pats, &tys, "tuple", mode),
                _ => self.pat_mismatch(id, ty, "a tuple pattern"),
            },
            PatKind::Struct(path, field_pats, has_rest) => {
                let Some(value) = self.pat_path(path, ty) else {
                    self.bind_errors(id);
                    return;
                };
                let (struct_ty, fields): (Ty, Vec<FieldInfo>) = match value {
                    Value::VariantCtor(enum_ty, index) => {
                        let Ok(adt) = tcx.adt_fields(enum_ty, span) else {
                            self.bind_errors(id);
                            return;
                        };
                        let variant = &adt.enum_info().expect("variants are of enums").variants
                            [index as usize];
                        if variant.kind != VariantKind::Struct {
                            self.emit(
                                Diag::error(format!(
                                    "`{}` is a tuple variant",
                                    variant.name.symbol
                                ))
                                .primary(path.span, "use `( .. )` to match it"),
                            );
                            self.bind_errors(id);
                            return;
                        }
                        (enum_ty, variant.fields.clone())
                    }
                    Value::Type(t) if tcx.is_struct(t) => match tcx.adt_fields(t, span) {
                        Ok(adt) => (
                            t,
                            adt.struct_fields().expect("checked it's a struct").to_vec(),
                        ),
                        Err(_) => {
                            self.bind_errors(id);
                            return;
                        }
                    },
                    other => {
                        self.emit(
                            Diag::error(format!(
                                "expected a struct or struct variant, found `{}`",
                                tcx.value_to_string(&other)
                            ))
                            .primary(path.span, ""),
                        );
                        self.bind_errors(id);
                        return;
                    }
                };
                if !self.unify(struct_ty, ty) {
                    self.pat_mismatch(id, ty, &format!("`{}`", tcx.ty_to_string(struct_ty)));
                    return;
                }
                let mut seen = vec![false; fields.len()];
                for field_pat in field_pats {
                    let Some(i) = fields
                        .iter()
                        .position(|f| f.name.symbol == field_pat.name.symbol)
                    else {
                        self.emit(
                            Diag::error(format!(
                                "`{}` has no field named `{}`",
                                self.ty_str(struct_ty),
                                field_pat.name.symbol
                            ))
                            .code("E0026")
                            .primary(field_pat.name.span, "unknown field"),
                        );
                        self.bind_errors(field_pat.pat);
                        continue;
                    };
                    seen[i] = true;
                    let what = || {
                        format!(
                            "field `{}` of `{}`",
                            field_pat.name.symbol,
                            self.ty_str(struct_ty)
                        )
                    };
                    self.check_visible(
                        fields[i].vis,
                        "E0451",
                        what,
                        field_pat.name.span,
                        fields[i].name.span,
                    );
                    self.check_pat(field_pat.pat, fields[i].ty, mode);
                }
                let missing: Vec<String> = fields
                    .iter()
                    .zip(&seen)
                    .filter(|(_, seen)| !**seen)
                    .map(|(f, _)| format!("`{}`", f.name.symbol))
                    .collect();
                if !missing.is_empty() && !has_rest {
                    self.emit(
                        Diag::error(format!("pattern does not mention {}", missing.join(", ")))
                            .code("E0027")
                            .primary(span, "")
                            .help("add the missing fields, or `..` to ignore them"),
                    );
                }
            }
        }
    }

    /// `ty` without the references a pattern looks through, and how names then bind.
    fn peel_refs(&self, ty: Ty, mode: BindMode) -> (Ty, BindMode) {
        let tcx = self.tcx;
        let (mut ty, mut mode) = (self.shallow(ty), mode);
        while let TyKind::Ref(m, pointee) = self.kind(ty) {
            if pointee == tcx.types.str {
                break;
            }
            ty = self.shallow(pointee);
            mode = match mode {
                BindMode::Ref(Mutability::Const) => BindMode::Ref(Mutability::Const),
                _ => BindMode::Ref(m),
            };
        }
        (ty, mode)
    }

    /// What `pat` (checked against the union `union`) narrows it to, if it allows only some
    /// of its members: each alternative of `pat` must be for one of them.
    fn narrowing(&self, pat: PatId, union: Ty) -> Option<Narrow> {
        fn collect(this: &FnCtxt<'_, '_>, pat: PatId, out: &mut Vec<(u32, Ty)>) -> bool {
            if let Some(found) = this.r.union_pats.get(&pat) {
                out.push((found.index, found.member));
                return true;
            }
            match &this.tcx.hir.pat(pat).kind {
                PatKind::Or(alts) => alts.iter().all(|&alt| collect(this, alt, out)),
                PatKind::As(inner, _) => collect(this, *inner, out),
                _ => false,
            }
        }
        let mut members = vec![];
        if !collect(self, pat, &mut members) {
            return None;
        }
        members.sort_by_key(|&(index, _)| index);
        members.dedup_by_key(|&mut (index, _)| index);
        match members.as_slice() {
            [(index, member)] => Some(Narrow::Member(*index, *member)),
            _ => {
                let smaller = self.tcx.union_ty(members.iter().map(|&(_, m)| m));
                (smaller != union).then_some(Narrow::Union(smaller))
            }
        }
    }

    /// The member of the union `union` (whose members are `members`) that the pattern `id`
    /// is written for, reported if there's no one such member.
    fn union_pat_member(&mut self, id: PatId, union: Ty, members: &[Ty]) -> Option<UnionPat> {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let pat = hir.pat(id);
        let span = pat.span;
        let found = |index: usize, whole: bool| UnionPat {
            index: index as u32,
            member: members[index],
            whole,
        };
        // The members of one kind; or of `def`, for a generic struct or enum named without
        // its parameters.
        let same_def = |a: Ty, b: Ty| match (tcx.kind(a), tcx.kind(b)) {
            (TyKind::Adt(x), TyKind::Adt(y)) => x.def == y.def,
            _ => false,
        };
        let by_type = |want: Ty| -> Vec<usize> {
            match members.iter().position(|&m| m == want) {
                Some(i) => vec![i],
                None if tcx.is_incomplete(want) => (0..members.len())
                    .filter(|&i| same_def(members[i], want))
                    .collect(),
                None => vec![],
            }
        };
        let int_members = || -> Vec<usize> {
            (0..members.len())
                .filter(|&i| matches!(tcx.kind(tcx.pattern_base(members[i])), TyKind::Int(_)))
                .collect()
        };
        let (candidates, whole, what): (Vec<usize>, bool, String) = match &pat.kind {
            PatKind::Literal(lit, _) => {
                let candidates = match lit.kind {
                    LiteralKind::Bool(_) => by_type(tcx.types.bool),
                    LiteralKind::Char(_) => by_type(tcx.types.char),
                    LiteralKind::Str(_) => by_type(tcx.types.str_ref),
                    LiteralKind::ByteChar(_) => by_type(tcx.int(crate::hir::IntTy::unsigned(8))),
                    _ => int_members(),
                };
                (candidates, false, "this literal".to_string())
            }
            PatKind::Range(lo, hi, _) => {
                let is_char = [lo, hi]
                    .into_iter()
                    .flatten()
                    .any(|&end| matches!(&hir.pat(end).kind, PatKind::Literal(lit, _) if matches!(lit.kind, LiteralKind::Char(_))));
                let candidates = if is_char {
                    by_type(tcx.types.char)
                } else {
                    int_members()
                };
                (candidates, false, "this range".to_string())
            }
            PatKind::Tuple(pats) => {
                let rest = pats
                    .iter()
                    .any(|&p| matches!(hir.pat(p).kind, PatKind::Rest));
                let given = pats.len() - usize::from(rest);
                let candidates = (0..members.len())
                    .filter(|&i| match tcx.kind(members[i]) {
                        TyKind::Tuple(tys) => {
                            if rest {
                                tys.len() >= given
                            } else {
                                tys.len() == given
                            }
                        }
                        _ => false,
                    })
                    .collect();
                (candidates, false, "a tuple".to_string())
            }
            PatKind::Path(path) | PatKind::TupleStruct(path, _) | PatKind::Struct(path, ..) => {
                let whole = matches!(pat.kind, PatKind::Path(_));
                match &path.head {
                    // `.Timeout`: the enums among the members with a variant of that name.
                    PathHead::Inferred => {
                        let name = path.members[0].symbol;
                        let candidates = (0..members.len())
                            .filter(|&i| {
                                tcx.is_enum(members[i])
                                    && tcx.adt_fields(members[i], span).is_ok_and(|adt| {
                                        adt.enum_info().is_some_and(|info| {
                                            info.variants.iter().any(|v| v.name.symbol == name)
                                        })
                                    })
                            })
                            .collect();
                        (candidates, false, format!("`.{name}`"))
                    }
                    PathHead::Name(..) => {
                        let value = self.pat_path(path, union)?;
                        match value {
                            Value::Type(t) => (by_type(t), whole, format!("`{}`", self.ty_str(t))),
                            Value::VariantCtor(enum_ty, index)
                            | Value::Variant(enum_ty, index, _) => {
                                let name = tcx.variant_name(enum_ty, index);
                                (
                                    by_type(enum_ty),
                                    false,
                                    format!("`{}.{name}`", self.ty_str(enum_ty)),
                                )
                            }
                            value => {
                                let ty = tcx.type_of_value(&value);
                                (
                                    by_type(ty),
                                    false,
                                    format!("`{}`", tcx.value_to_string(&value)),
                                )
                            }
                        }
                    }
                }
            }
            PatKind::Wild
            | PatKind::Rest
            | PatKind::Binding { .. }
            | PatKind::Or(_)
            | PatKind::Ref(..)
            | PatKind::As(..) => {
                unreachable!("these match the union itself")
            }
        };
        let union_str = self.ty_str(union);
        match candidates.as_slice() {
            [i] => Some(found(*i, whole)),
            [] => {
                let names: Vec<_> = members
                    .iter()
                    .map(|&m| format!("`{}`", self.ty_str(m)))
                    .collect();
                self.emit(
                    Diag::error(format!("{what} can't match a `{union_str}`"))
                        .code("E0308")
                        .primary(span, "it isn't a value of any of its members")
                        .note(format!("its members are {}", names.join(", "))),
                );
                None
            }
            many => {
                let mut names: Vec<_> = many
                    .iter()
                    .map(|&i| format!("`{}`", self.ty_str(members[i])))
                    .collect();
                let last = names.pop().expect("more than one");
                let example = self.ty_str(members[many[0]]);
                let help = match &pat.kind {
                    PatKind::Path(path)
                    | PatKind::TupleStruct(path, _)
                    | PatKind::Struct(path, ..)
                        if matches!(path.head, PathHead::Inferred) =>
                    {
                        format!(
                            "name the type, as in `{example}.{}`",
                            path.members[0].symbol
                        )
                    }
                    _ => format!("match the member first, as in `{example} as x`, then its value"),
                };
                self.emit(
                    Diag::error(format!(
                        "can't tell which member of `{union_str}` this pattern is for"
                    ))
                    .primary(
                        span,
                        format!("it could be for {} or {last}", names.join(", ")),
                    )
                    .help(help),
                );
                None
            }
        }
    }

    /// Checks that a literal or constant pattern of type `value_ty` can match a `ty`, and
    /// that an integer one fits it.
    fn check_pat_value(&mut self, id: PatId, ty: Ty, value_ty: Ty) {
        let tcx = self.tcx;
        let fits = match (tcx.kind(value_ty), self.kind(ty)) {
            (TyKind::UntypedInt, TyKind::Int(_) | TyKind::Infer(InferTy::Int(_))) => true,
            _ => self.unify(value_ty, ty),
        };
        if !fits {
            self.pat_mismatch(id, ty, &format!("`{}`", tcx.ty_to_string(value_ty)));
            return;
        }
        // An integer literal must fit the type.
        let resolved = self.shallow(ty);
        if value_ty == tcx.types.untyped_int && matches!(tcx.kind(resolved), TyKind::Int(_)) {
            let span = self.tcx.hir.pat(id).span;
            let value = self.eval(|ev| ev.pat_value(id, resolved));
            if let Ok(value) = value
                && let Ok(value) = self.eval(|ev| ev.coerce(value, resolved, span))
            {
                self.r.pat_consts.insert(id, value);
            }
        }
    }

    /// The value a path in a pattern names, matched against a `ty`.
    fn pat_path(&mut self, path: &PatPath, ty: Ty) -> Option<Value> {
        let ty = self.resolve(ty);
        self.eval(|ev| ev.pat_path_value(path, ty)).ok()
    }

    /// Checks `pats` against fields of types `tys`, in order. A `..` among them stands for
    /// any number of fields.
    fn check_positional(
        &mut self,
        id: PatId,
        pats: &[PatId],
        tys: &[Ty],
        what: &str,
        mode: BindMode,
    ) {
        let hir = self.tcx.hir;
        let (before, after) = match pats
            .iter()
            .position(|&p| matches!(hir.pat(p).kind, PatKind::Rest))
        {
            Some(rest) => (&pats[..rest], &pats[rest + 1..]),
            None => (pats, &[][..]),
        };
        let given = before.len() + after.len();
        let count = tys.len();
        let count_ok = if given == pats.len() {
            count == given
        } else {
            count >= given
        };
        if !count_ok {
            let span: Span = hir.pat(id).span;
            self.emit(
                Diag::error(format!(
                    "this pattern has {given} fields, but the {what} has {count}"
                ))
                .code("E0023")
                .primary(span, ""),
            );
            self.bind_errors(id);
            return;
        }
        let indices = (0..before.len())
            .zip(before)
            .chain((count - after.len()..count).zip(after));
        for (i, &p) in indices {
            self.check_pat(p, tys[i], mode);
        }
    }
}
