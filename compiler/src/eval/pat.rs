//! Matching patterns.
//!
//! A pattern is tested first, and its names are bound only once all of it has matched, so
//! one that fails partway moves nothing. A name bound by value moves what it binds out of
//! what's matched, unless that's `Copy`.

use std::cmp::Ordering;

use num_bigint::BigInt;

use crate::{
    ast::{LiteralKind, Mutability, RangeLimits},
    diagnostics::{Diag, ErrorReported},
    eval::{EvalResult, Evaluator, Value, drops::Path, place::Place},
    hir::{PatId, PatKind, PatPath, PathHead},
    span::Span,
    tcx::VariantKind,
    ty::{Ty, TyKind},
};

/// Integers compare by value whether they have a type yet or not.
fn same_value(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Int(_, x), Value::Int(_, y)) => x == y,
        _ => a == b,
    }
}

/// What a pattern is matched against: part of what's matched, at a path into it, or a
/// place in memory, as one reached through a reference, so that names can bind references
/// into it.
#[derive(Clone)]
enum Scrutinee {
    Value(Value, Path),
    Place(Place),
}

/// How names bind. A pattern that looks through a reference binds references to what's
/// inside, with the reference's mutability (the least, through several): matching an
/// `&mut Option(T)` with `.Some(x)` makes `x` a `&mut T`. `&pat` binds values instead.
#[derive(Clone, Copy)]
enum BindMode {
    Value,
    Ref(Mutability),
}

/// Where a name bound by value gets its value from.
#[derive(Clone)]
enum Source {
    /// The part of what's matched at this path.
    Path(Path),
    /// A place in memory.
    Place(Place),
}

/// A name a pattern binds, once all of it has matched.
struct Binding {
    local: PatId,
    value: Value,
    span: Span,
    /// Where a value bound by value comes from, which it's moved out of unless it's
    /// `Copy`. A reference moves nothing.
    source: Option<Source>,
}

impl Evaluator<'_, '_> {
    /// Whether `value`, a temporary, matches the pattern `id`, binding its names if so. A
    /// name bound by value moves what it binds out of `value`, or out of what a reference
    /// in it points to, unless that's `Copy`.
    pub(crate) fn match_value(&mut self, id: PatId, value: Value) -> EvalResult<bool> {
        let tcx = self.tcx;
        let mut bindings = vec![];
        if !self.match_in(
            id,
            Scrutinee::Value(value.clone(), vec![]),
            BindMode::Value,
            &mut bindings,
        )? {
            return Ok(false);
        }
        for b in bindings {
            let ty = tcx.type_of_value(&b.value);
            if !tcx.is_copy(ty, b.span) {
                match &b.source {
                    None => {}
                    Some(Source::Path(path)) => {
                        self.check_move_out_of_drop(&value, path, b.span)?
                    }
                    Some(Source::Place(place)) => self.move_out(place, ty, b.span)?,
                }
            }
            self.bind_local(b.local, b.value);
        }
        Ok(true)
    }

    fn scrutinee_value(&mut self, scrutinee: &Scrutinee, span: Span) -> EvalResult {
        match scrutinee {
            Scrutinee::Value(value, _) => Ok(value.clone()),
            Scrutinee::Place(place) => self.read_place(place, span),
        }
    }

    fn scrutinee_ty(&self, scrutinee: &Scrutinee) -> Ty {
        match scrutinee {
            Scrutinee::Value(value, _) => self.tcx.type_of_value(value),
            Scrutinee::Place(place) => place.ty,
        }
    }

    /// Field `i` of `value`, which `scrutinee` holds: of variant `variant` if it's an enum.
    fn field_scrutinee(
        &mut self,
        scrutinee: &Scrutinee,
        value: &Value,
        variant: Option<u32>,
        i: usize,
        span: Span,
    ) -> EvalResult<Scrutinee> {
        let tcx = self.tcx;
        match scrutinee {
            Scrutinee::Value(_, path) => match value {
                Value::Struct(_, fields) | Value::Variant(_, _, fields) | Value::Tuple(fields) => {
                    let mut path = path.clone();
                    path.push(i);
                    Ok(Scrutinee::Value(fields[i].clone(), path))
                }
                _ => unreachable!("checked to be a struct, variant, or tuple"),
            },
            Scrutinee::Place(Place {
                ptr, ty, access, ..
            }) => {
                let layout = tcx.layout_of(*ty, span)?;
                if let TyKind::Tuple(tys) = tcx.kind(*ty) {
                    return Ok(Scrutinee::Place(Place {
                        ptr: ptr.offset_by(layout.field_offsets[i]),
                        ty: tys[i],
                        meta: None,
                        access: *access,
                    }));
                }
                let adt = tcx.adt_fields(*ty, span)?;
                let (offset, field_ty) = match variant {
                    Some(v) => {
                        let info = adt.enum_info().expect("variants are of enums");
                        (
                            layout.variant_offsets[v as usize][i],
                            info.variants[v as usize].fields[i].ty,
                        )
                    }
                    None => {
                        let fields = adt.struct_fields().expect("checked to be a struct");
                        (layout.field_offsets[i], fields[i].ty)
                    }
                };
                Ok(Scrutinee::Place(Place {
                    ptr: ptr.offset_by(offset),
                    ty: field_ty,
                    meta: None,
                    access: *access,
                }))
            }
        }
    }

    /// Matches `pats` against the `count` fields of `value` (a tuple, or variant `variant`),
    /// in order. A `..` among them stands for any number of fields.
    #[allow(clippy::too_many_arguments)]
    fn match_positional(
        &mut self,
        pats: &[PatId],
        count: usize,
        what: &str,
        scrutinee: &Scrutinee,
        value: &Value,
        variant: Option<u32>,
        mode: BindMode,
        span: Span,
        bindings: &mut Vec<Binding>,
    ) -> EvalResult<bool> {
        let tcx = self.tcx;
        let (before, after) = match pats
            .iter()
            .position(|&p| matches!(tcx.hir.pat(p).kind, PatKind::Rest))
        {
            Some(rest) => (&pats[..rest], &pats[rest + 1..]),
            None => (pats, &[][..]),
        };
        let given = before.len() + after.len();
        let count_ok = if given == pats.len() {
            count == given
        } else {
            count >= given
        };
        if !count_ok {
            return Err(self.error(
                span,
                format!(
                    "this pattern has {} fields, but the {what} has {count}",
                    given
                ),
                "",
            ));
        }
        let indices = (0..before.len())
            .zip(before)
            .chain((count - after.len()..count).zip(after));
        for (i, &p) in indices {
            let field = self.field_scrutinee(scrutinee, value, variant, i, span)?;
            if !self.match_in(p, field, mode, bindings)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `scrutinee` matches the pattern `id`, adding the names it binds to
    /// `bindings` (some even if it doesn't).
    fn match_in(
        &mut self,
        id: PatId,
        scrutinee: Scrutinee,
        mode: BindMode,
        bindings: &mut Vec<Binding>,
    ) -> EvalResult<bool> {
        let tcx = self.tcx;
        let pat = tcx.hir.pat(id);
        let span = pat.span;
        match &pat.kind {
            PatKind::Wild | PatKind::Rest => return Ok(true),
            PatKind::Binding {
                canonical,
                mutability,
                name,
            } => {
                let (value, source) = match (mode, scrutinee) {
                    (BindMode::Value, Scrutinee::Value(value, path)) => {
                        (value, Some(Source::Path(path)))
                    }
                    (BindMode::Value, Scrutinee::Place(place)) => {
                        (self.read_place(&place, span)?, Some(Source::Place(place)))
                    }
                    (BindMode::Ref(_), _) if *mutability == Mutability::Mut => {
                        return Err(self.report(
                            Diag::error(format!(
                                "`mut {}` would bind a reference, which can't be `mut`",
                                name.symbol
                            ))
                            .primary(span, "this pattern looks through a reference")
                            .help(format!(
                                "to bind a copy that can be changed, write `&(mut {})`",
                                name.symbol
                            )),
                        ));
                    }
                    (BindMode::Ref(m), Scrutinee::Place(place)) => {
                        (self.address_of(place, m, span)?, None)
                    }
                    (BindMode::Ref(_), Scrutinee::Value(..)) => {
                        unreachable!("references are matched as places")
                    }
                };
                bindings.push(Binding {
                    local: *canonical,
                    value,
                    span,
                    source,
                });
                return Ok(true);
            }
            // What `inner` matched is bound whole. (A parameter's pattern, all that's matched
            // here, can't narrow a union: it must match every value.)
            PatKind::As(inner, binding) => {
                if !self.match_in(*inner, scrutinee.clone(), mode, bindings)? {
                    return Ok(false);
                }
                return self.match_in(*binding, scrutinee, mode, bindings);
            }
            PatKind::Or(alts) => {
                let before = bindings.len();
                for &alt in alts {
                    if self.match_in(alt, scrutinee.clone(), mode, bindings)? {
                        return Ok(true);
                    }
                    bindings.truncate(before);
                }
                return Ok(false);
            }
            PatKind::Ref(m, inner) => {
                let place = match mode {
                    // `&` takes off the reference the pattern is already looking through.
                    BindMode::Ref(inherited) => {
                        if *m == Mutability::Mut && inherited == Mutability::Const {
                            return Err(self.error(
                                span,
                                "`&mut` can't match through a `&` reference",
                                "",
                            ));
                        }
                        scrutinee
                    }
                    // Otherwise the value must be a reference.
                    BindMode::Value => {
                        let value = self.scrutinee_value(&scrutinee, span)?;
                        let ty = tcx.type_of_value(&value);
                        match tcx.kind(ty) {
                            TyKind::Ref(rm, _)
                                if !(*m == Mutability::Mut && rm == Mutability::Const) =>
                            {
                                Scrutinee::Place(self.deref_value(value, false, span)?)
                            }
                            _ => {
                                return Err(self.report(
                                    Diag::error("mismatched types").code("E0308").primary(
                                        span,
                                        format!(
                                            "expected `{}`, found a `{}` pattern",
                                            self.ty_str(ty),
                                            if *m == Mutability::Mut { "&mut" } else { "&" }
                                        ),
                                    ),
                                ));
                            }
                        }
                    }
                };
                return self.match_in(*inner, place, BindMode::Value, bindings);
            }
            _ => {}
        }

        // The rest look inside the value, through references to it; names inside then
        // bind references. (A `&str` is compared whole, as strings are.)
        let mut scrutinee = scrutinee;
        let mut mode = mode;
        loop {
            let ty = self.scrutinee_ty(&scrutinee);
            let TyKind::Ref(m, pointee) = tcx.kind(ty) else {
                break;
            };
            if pointee == tcx.types.str {
                break;
            }
            let value = self.scrutinee_value(&scrutinee, span)?;
            scrutinee = Scrutinee::Place(self.deref_value(value, false, span)?);
            mode = match mode {
                BindMode::Ref(Mutability::Const) => BindMode::Ref(Mutability::Const),
                _ => BindMode::Ref(m),
            };
        }
        let value = self.scrutinee_value(&scrutinee, span)?;
        let value = &value;
        let value_ty = tcx.type_of_value(value);

        match &pat.kind {
            PatKind::Wild
            | PatKind::Rest
            | PatKind::Binding { .. }
            | PatKind::Or(_)
            | PatKind::Ref(..)
            | PatKind::As(..) => unreachable!("handled above"),
            PatKind::Literal(..) | PatKind::Path(_) => {
                let expected = self.pat_value(id, value_ty)?;
                Ok(same_value(&expected, value))
            }
            PatKind::TupleStruct(path, pats) => {
                let (ty, index) = match self.pat_path_value(path, value_ty)? {
                    Value::VariantCtor(ty, index) => (ty, index),
                    Value::Type(ty) if tcx.is_tuple_struct(ty) => {
                        // Matching it names every field, so all must be visible.
                        let adt = tcx.adt_fields(ty, span)?;
                        for f in adt.struct_fields().expect("a tuple struct is a struct") {
                            let what =
                                || format!("field `{}` of `{}`", f.name.symbol, self.ty_str(ty));
                            self.check_visible(f.vis, "E0451", what, path.span, f.name.span)?;
                        }
                        let Value::Struct(vty, fields) = value else {
                            return Ok(false);
                        };
                        if *vty != ty {
                            return Ok(false);
                        }
                        return self.match_positional(
                            pats,
                            fields.len(),
                            "struct",
                            &scrutinee,
                            value,
                            None,
                            mode,
                            span,
                            bindings,
                        );
                    }
                    other => {
                        return Err(self.error(
                            path.span,
                            format!(
                                "expected a tuple variant or tuple struct, found `{}`",
                                self.value_str(&other)
                            ),
                            "",
                        ));
                    }
                };
                let Value::Variant(vty, vindex, fields) = value else {
                    return Ok(false);
                };
                if (*vty, *vindex) != (ty, index) {
                    return Ok(false);
                }
                self.match_positional(
                    pats,
                    fields.len(),
                    "variant",
                    &scrutinee,
                    value,
                    Some(index),
                    mode,
                    span,
                    bindings,
                )
            }
            PatKind::Tuple(pats) => {
                let Value::Tuple(elems) = value else {
                    return Err(self.report(
                        Diag::error("mismatched types").code("E0308").primary(
                            span,
                            format!(
                                "expected `{}`, found a tuple pattern",
                                self.ty_str(tcx.type_of_value(value))
                            ),
                        ),
                    ));
                };
                self.match_positional(
                    pats,
                    elems.len(),
                    "tuple",
                    &scrutinee,
                    value,
                    None,
                    mode,
                    span,
                    bindings,
                )
            }
            PatKind::Struct(path, field_pats, _) => {
                let (ty, variant, field_infos) = match self.pat_path_value(path, value_ty)? {
                    Value::VariantCtor(ty, index) => {
                        let adt = tcx.adt_fields(ty, span)?;
                        let variant = &adt.enum_info().expect("variants are of enums").variants
                            [index as usize];
                        if variant.kind != VariantKind::Struct {
                            return Err(self.error(
                                path.span,
                                format!("`{}` is a tuple variant", variant.name.symbol),
                                "use `( .. )` to match it",
                            ));
                        }
                        (ty, Some(index), variant.fields.clone())
                    }
                    Value::Type(ty) if tcx.is_struct(ty) => {
                        let adt = tcx.adt_fields(ty, span)?;
                        (
                            ty,
                            None,
                            adt.struct_fields().expect("checked it's a struct").to_vec(),
                        )
                    }
                    other => {
                        return Err(self.error(
                            path.span,
                            format!(
                                "expected a struct or struct variant, found `{}`",
                                self.value_str(&other)
                            ),
                            "",
                        ));
                    }
                };
                // Naming a field in a pattern reads it, so it must be visible here.
                for field_pat in field_pats {
                    if let Some(f) = field_infos
                        .iter()
                        .find(|f| f.name.symbol == field_pat.name.symbol)
                    {
                        let what = || format!("field `{}` of `{}`", f.name.symbol, self.ty_str(ty));
                        self.check_visible(f.vis, "E0451", what, field_pat.name.span, f.name.span)?;
                    }
                }
                match (value, variant) {
                    (Value::Struct(vty, _), None) if *vty == ty => {}
                    (Value::Variant(vty, vindex, _), Some(index))
                        if *vty == ty && *vindex == index => {}
                    _ => return Ok(false),
                }
                for field_pat in field_pats {
                    let Some(i) = field_infos
                        .iter()
                        .position(|f| f.name.symbol == field_pat.name.symbol)
                    else {
                        return Err(self.report(
                            Diag::error(format!(
                                "`{}` has no field named `{}`",
                                self.ty_str(ty),
                                field_pat.name.symbol
                            ))
                            .code("E0026")
                            .primary(field_pat.name.span, "unknown field"),
                        ));
                    };
                    let field = self.field_scrutinee(&scrutinee, value, variant, i, span)?;
                    if !self.match_in(field_pat.pat, field, mode, bindings)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            PatKind::Range(lo, hi, limits) => {
                let order = |a: &Value, b: &Value| match (a, b) {
                    (Value::Int(_, x), Value::Int(_, y)) => Some(x.cmp(y)),
                    (Value::Char(x), Value::Char(y)) => Some(x.cmp(y)),
                    _ => None,
                };
                if let Some(lo) = lo {
                    let lo = self.pat_value(*lo, value_ty)?;
                    match order(value, &lo) {
                        Some(Ordering::Less) => return Ok(false),
                        Some(_) => {}
                        None => return Err(self.range_pat_error(span, value)),
                    }
                }
                if let Some(hi) = hi {
                    let hi = self.pat_value(*hi, value_ty)?;
                    match (order(value, &hi), limits) {
                        (None, _) => return Err(self.range_pat_error(span, value)),
                        (Some(Ordering::Greater), _)
                        | (Some(Ordering::Equal), RangeLimits::HalfOpen) => {
                            return Ok(false);
                        }
                        _ => {}
                    }
                }
                Ok(true)
            }
        }
    }

    fn range_pat_error(&self, span: Span, value: &Value) -> ErrorReported {
        self.error(
            span,
            format!(
                "range patterns only match integers and `char`s, not `{}`",
                self.ty_str(self.tcx.type_of_value(value))
            ),
            "",
        )
    }

    /// The value a literal or path pattern stands for. `scrutinee` is the type of what's
    /// being matched, which gives `.Name` its enum.
    /// The pattern type `base is pat`: the values of `base`, an integer type or `char`, that
    /// `pat` matches. For now `pat` is made of ranges, literals, `_`, and `|`.
    pub(crate) fn pattern_type(&mut self, base: Ty, pat: PatId, span: Span) -> EvalResult<Ty> {
        let tcx = self.tcx;
        let (min, max) = match tcx.kind(base) {
            TyKind::Int(int) => tcx.int_range(int),
            TyKind::Char => (BigInt::ZERO, BigInt::from(u32::from(char::MAX))),
            _ => {
                return Err(self.report(
                    Diag::error(format!(
                        "`{}` can't be narrowed by a pattern",
                        self.ty_str(base)
                    ))
                    .primary(span, "")
                    .note("pattern types are made from integer types and `char`, for now"),
                ));
            }
        };
        let mut ranges = vec![];
        self.pattern_ranges(base, pat, &min, &max, &mut ranges)?;
        // Sorted, and joined where they overlap or touch.
        ranges.sort();
        let mut merged: Vec<(BigInt, BigInt)> = vec![];
        for (lo, hi) in ranges {
            match merged.last_mut() {
                Some((_, last)) if lo <= &*last + 1 => *last = hi.max(last.clone()),
                _ => merged.push((lo, hi)),
            }
        }
        match merged.as_slice() {
            [] => Err(self.report(
                Diag::error(format!(
                    "the pattern matches no value of `{}`",
                    self.ty_str(base)
                ))
                .primary(tcx.hir.pat(pat).span, "matches nothing"),
            )),
            // All of it: just the type.
            [(lo, hi)] if *lo == min && *hi == max => Ok(base),
            _ => Ok(tcx.intern(TyKind::Pattern(base, merged.into()))),
        }
    }

    /// Adds the ranges of `base`'s values `pat` matches to `out`.
    fn pattern_ranges(
        &mut self,
        base: Ty,
        pat: PatId,
        min: &BigInt,
        max: &BigInt,
        out: &mut Vec<(BigInt, BigInt)>,
    ) -> EvalResult<()> {
        let tcx = self.tcx;
        let span = tcx.hir.pat(pat).span;
        let end = |this: &mut Self, id: Option<PatId>| -> EvalResult<Option<BigInt>> {
            let Some(id) = id else { return Ok(None) };
            let n = match this.pat_value(id, base)? {
                Value::Int(_, n) => n,
                Value::Char(c) => BigInt::from(u32::from(c)),
                other => {
                    return Err(this.error(
                        tcx.hir.pat(id).span,
                        format!(
                            "expected a `{}`, found `{}`",
                            this.ty_str(base),
                            this.value_str(&other)
                        ),
                        "",
                    ));
                }
            };
            if n < *min || n > *max {
                return Err(this.error(
                    tcx.hir.pat(id).span,
                    format!("`{n}` isn't a `{}`", this.ty_str(base)),
                    format!("`{}` holds `{min}` to `{max}`", this.ty_str(base)),
                ));
            }
            Ok(Some(n))
        };
        match &tcx.hir.pat(pat).kind {
            PatKind::Wild => out.push((min.clone(), max.clone())),
            PatKind::Or(alts) => {
                for &alt in alts {
                    self.pattern_ranges(base, alt, min, max, out)?;
                }
            }
            PatKind::Literal(..) | PatKind::Path(_) => {
                let n = end(self, Some(pat))?.expect("given");
                out.push((n.clone(), n));
            }
            PatKind::Range(lo, hi, limits) => {
                let lo = end(self, *lo)?.unwrap_or_else(|| min.clone());
                let hi = match (end(self, *hi)?, limits) {
                    (None, _) => max.clone(),
                    (Some(hi), RangeLimits::Closed) => hi,
                    (Some(hi), RangeLimits::HalfOpen) => hi - 1,
                };
                // An empty range adds nothing; if nothing else does, that's reported.
                if lo <= hi {
                    out.push((lo, hi));
                }
            }
            _ => {
                return Err(self.report(
                    Diag::error("this pattern can't make a pattern type yet")
                        .primary(span, "")
                        .note("for now they're made of ranges, literals, `_`, and `|`"),
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn pat_value(&mut self, id: PatId, scrutinee: Ty) -> EvalResult {
        let tcx = self.tcx;
        match &tcx.hir.pat(id).kind {
            PatKind::Literal(lit, negated) => Ok(match &lit.kind {
                LiteralKind::Bool(b) => Value::Bool(*b),
                LiteralKind::Char(c) => Value::Char(*c),
                LiteralKind::Str(s) => Value::Str(*s),
                LiteralKind::ByteChar(b) => tcx.byte_value(*b),
                LiteralKind::ByteStr(_) | LiteralKind::CStr(_) => {
                    unreachable!("the parser rejects byte and C string patterns")
                }
                LiteralKind::Int(digits) => {
                    let n = self.parse_int(digits.as_str(), lit.span)?;
                    Value::Int(tcx.types.untyped_int, if *negated { -n } else { n })
                }
                LiteralKind::Float(_) => unreachable!("the parser rejects float patterns"),
            }),
            PatKind::Path(path) => self.pat_path_value(path, scrutinee),
            _ => unreachable!("range pattern ends are literals or paths"),
        }
    }

    /// What a path in a pattern names: `.Red` or `Color.Red` (a variant), or a constant.
    /// `scrutinee` is the type of what's being matched.
    pub(crate) fn pat_path_value(&mut self, path: &PatPath, scrutinee: Ty) -> EvalResult {
        let tcx = self.tcx;
        let (mut value, members) = match path.head {
            PathHead::Inferred => {
                let ty = scrutinee;
                if !tcx.is_enum(ty) {
                    return Err(self.error(
                        path.span,
                        format!(
                            "`.{}` needs an enum to match against, but this is a `{}`",
                            path.members[0].symbol,
                            self.ty_str(ty)
                        ),
                        "",
                    ));
                }
                (
                    self.type_member(ty, path.members[0], path.span)?,
                    &path.members[1..],
                )
            }
            PathHead::Name(name, res) => (
                self.eval_res(res, Some(scrutinee), name.span)?,
                &path.members[..],
            ),
        };
        // `Option.Some(x)` matching an `Option.<u8>` is the `Option.<u8>` one.
        value = self.complete_value(value, Some(scrutinee));
        for &member in members {
            value = self.member(value, member, path.span)?;
            value = self.complete_value(value, Some(scrutinee));
        }
        Ok(value)
    }
}
