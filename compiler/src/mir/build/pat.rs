//! Lowering patterns: the tests that decide whether a value matches, then the bindings.
//!
//! A pattern's tests run first, each going to the `fail` block if it doesn't hold, and its
//! names are bound once they've all passed. In an or-pattern, the names inside an
//! alternative are bound when that alternative has matched, as each binds them from its own
//! places.

use num_bigint::BigInt;

use crate::{
    ast::{Mutability, RangeLimits},
    eval::Value,
    hir::{PatId, PatKind},
    mir::{BinOp, BlockId, Operand, Place, Proj, Rvalue, TerminatorKind},
    span::Span,
    ty::{Ty, TyKind},
    typeck::Narrow,
};

use super::Builder;

/// How names bind, as in the type checker and evaluator: the value (copied, or moved out if
/// its type isn't `Copy`), or (for a pattern looking through a reference) references into
/// what it points to.
#[derive(Clone, Copy)]
enum BindMode {
    Value,
    Ref(Mutability),
}

pub(super) struct Binding {
    pat: PatId,
    place: Place,
    mode: BindMode,
    /// For `pat as name` narrowing a union to a smaller one: that union, which the value
    /// is converted to.
    into: Option<Ty>,
}

impl Builder<'_, '_> {
    /// Matches `place`, of type `ty`, against `pat`: on to the current block's successor
    /// if it matches, with its names bound, or to `fail` if not.
    pub(super) fn match_pat(&mut self, pat: PatId, place: Place, ty: Ty, fail: BlockId) {
        let mut bindings = vec![];
        self.test_pat(pat, place, ty, BindMode::Value, fail, &mut bindings);
        self.bind(bindings);
    }

    /// Like [`match_pat`](Self::match_pat), for a `match` arm with a guard. If the guard
    /// fails, the next arm gets the value as it was, so nothing may be moved out of it
    /// before then: the names that would move their values are left unbound, and while the
    /// guard runs they refer to where the values are. Returns those, for
    /// [`bind_after_guard`](Self::bind_after_guard).
    ///
    /// (Names inside an or-pattern are bound by each alternative, before the guard.)
    pub(super) fn match_pat_guarded(
        &mut self,
        pat: PatId,
        place: Place,
        ty: Ty,
        fail: BlockId,
    ) -> Vec<Binding> {
        let mut bindings = vec![];
        self.test_pat(pat, place, ty, BindMode::Value, fail, &mut bindings);
        let (later, now): (Vec<Binding>, Vec<Binding>) = bindings.into_iter().partition(|b| {
            matches!(b.mode, BindMode::Value)
                && !self
                    .tcx
                    .is_copy(self.place_ty(&b.place), self.tcx.hir.pat(b.pat).span)
        });
        self.bind(now);
        for b in &later {
            self.guard_places.insert(b.pat, b.place.clone());
        }
        later
    }

    /// Binds the names [`match_pat_guarded`](Self::match_pat_guarded) left, once the guard
    /// has passed.
    pub(super) fn bind_after_guard(&mut self, later: Vec<Binding>) {
        for b in &later {
            self.guard_places.remove(&b.pat);
        }
        self.bind(later);
    }

    fn bind(&mut self, bindings: Vec<Binding>) {
        for b in bindings {
            let span = self.tcx.hir.pat(b.pat).span;
            let local = self.var_local(b.pat);
            self.storage_live(local, span);
            if let Some(into) = b.into {
                let value = self.use_place(b.place, span);
                self.write_into_union(Some(&Place::local(local)), value, into, span);
                continue;
            }
            let rvalue = match b.mode {
                BindMode::Value => Rvalue::Use(self.use_place(b.place, span)),
                BindMode::Ref(m) => Rvalue::Ref(m, b.place),
            };
            self.assign(span, Place::local(local), rvalue);
        }
    }

    fn test_pat(
        &mut self,
        id: PatId,
        place: Place,
        ty: Ty,
        mode: BindMode,
        fail: BlockId,
        bindings: &mut Vec<Binding>,
    ) {
        let tcx = self.tcx;
        let pat = tcx.hir.pat(id);
        let span = pat.span;
        match &pat.kind {
            PatKind::Wild | PatKind::Rest => return,
            PatKind::Binding { canonical, .. } => {
                bindings.push(Binding {
                    pat: *canonical,
                    place,
                    mode,
                    into: None,
                });
                return;
            }
            PatKind::As(inner, binding) => {
                self.test_pat(*inner, place.clone(), ty, mode, fail, bindings);
                let PatKind::Binding { canonical, .. } = tcx.hir.pat(*binding).kind else {
                    unreachable!("`as` is followed by a name");
                };
                match self.r.as_pats.get(&id).copied() {
                    // The member's value, inside the union (through what references the
                    // pattern looks through).
                    Some(Narrow::Member(index, member)) => {
                        let (place, _, mode) = self.peel_refs(place, ty, mode);
                        let place = place.project(Proj::Downcast(index)).field(0, member);
                        bindings.push(Binding {
                            pat: canonical,
                            place,
                            mode,
                            into: None,
                        });
                    }
                    Some(Narrow::Union(smaller)) => bindings.push(Binding {
                        pat: canonical,
                        place,
                        mode,
                        into: Some(smaller),
                    }),
                    None => self.test_pat(*binding, place, ty, mode, fail, bindings),
                }
                return;
            }
            PatKind::Or(alts) => {
                let done = self.new_block();
                for (i, &alt) in alts.iter().enumerate() {
                    let last = i + 1 == alts.len();
                    let next = if last { fail } else { self.new_block() };
                    let mut alt_bindings = vec![];
                    self.test_pat(alt, place.clone(), ty, mode, next, &mut alt_bindings);
                    self.bind(alt_bindings);
                    self.goto(span, done);
                    if !last {
                        self.cur = next;
                    }
                }
                self.cur = done;
                return;
            }
            PatKind::Ref(_, inner) => {
                match mode {
                    // `&` takes off the reference the pattern is already looking through.
                    BindMode::Ref(_) => {
                        self.test_pat(*inner, place, ty, BindMode::Value, fail, bindings)
                    }
                    BindMode::Value => {
                        let TyKind::Ref(_, pointee) = tcx.kind(ty) else {
                            unreachable!("checked by the type checker");
                        };
                        self.test_pat(
                            *inner,
                            place.deref(),
                            pointee,
                            BindMode::Value,
                            fail,
                            bindings,
                        );
                    }
                }
                return;
            }
            _ => {}
        }

        // The rest look inside the value, through references to it; names inside then bind
        // references. (A `&str` is compared whole.)
        let (place, ty, mode) = self.peel_refs(place, ty, mode);
        // A pattern type's values are matched as its base type's, with the same bits.
        let ty = tcx.pattern_base(ty);

        // On a union: the member the pattern is for, and then its value.
        if tcx.union_members(ty).is_some()
            && let Some(found) = self.r.union_pats.get(&id).copied()
        {
            self.test_variant(place.clone(), ty, found.index, fail, span);
            if !found.whole {
                let place = place
                    .project(Proj::Downcast(found.index))
                    .field(0, found.member);
                self.test_pat(id, place, found.member, mode, fail, bindings);
            }
            return;
        }

        match &pat.kind {
            PatKind::Literal(..) | PatKind::Path(_) => {
                let Some(value) = self.pat_value(id, ty) else {
                    return;
                };
                match value {
                    Value::Variant(enum_ty, index, fields) if fields.is_empty() => {
                        self.test_variant(place, enum_ty, index, fail, span);
                    }
                    value => self.test_value(place, ty, value, fail, span),
                }
            }
            PatKind::Range(lo, hi, limits) => {
                if let Some(lo) = lo
                    && let Some(lo) = self.pat_value(*lo, ty)
                {
                    self.test_compare(place.clone(), BinOp::Ge, lo, fail, span);
                }
                if let Some(hi) = hi
                    && let Some(hi) = self.pat_value(*hi, ty)
                {
                    let op = if *limits == RangeLimits::Closed {
                        BinOp::Le
                    } else {
                        BinOp::Lt
                    };
                    self.test_compare(place, op, hi, fail, span);
                }
            }
            PatKind::TupleStruct(path, pats) => {
                let (enum_ty, index) = match self.eval(|ev| ev.pat_path_value(path, ty)) {
                    Some(Value::VariantCtor(enum_ty, index)) => (enum_ty, index),
                    // A tuple struct.
                    Some(Value::Type(struct_ty)) => {
                        let adt = tcx
                            .adt_fields(struct_ty, span)
                            .expect("checked by the type checker");
                        let tys: Vec<Ty> = adt
                            .struct_fields()
                            .expect("checked by the type checker")
                            .iter()
                            .map(|f| f.ty)
                            .collect();
                        self.test_positional(pats, place, &tys, mode, fail, bindings);
                        return;
                    }
                    _ => return,
                };
                self.test_variant(place.clone(), enum_ty, index, fail, span);
                let adt = tcx
                    .adt_fields(enum_ty, span)
                    .expect("checked by the type checker");
                let variant =
                    &adt.enum_info().expect("variants are of enums").variants[index as usize];
                let tys: Vec<Ty> = variant.fields.iter().map(|f| f.ty).collect();
                let place = place.project(Proj::Downcast(index));
                self.test_positional(pats, place, &tys, mode, fail, bindings);
            }
            PatKind::Tuple(pats) => {
                let TyKind::Tuple(tys) = tcx.kind(ty) else {
                    unreachable!("checked by the type checker");
                };
                self.test_positional(pats, place, &tys, mode, fail, bindings);
            }
            PatKind::Struct(path, field_pats, _) => {
                let (place, fields) = match self.eval(|ev| ev.pat_path_value(path, ty)) {
                    Some(Value::VariantCtor(enum_ty, index)) => {
                        self.test_variant(place.clone(), enum_ty, index, fail, span);
                        let adt = tcx
                            .adt_fields(enum_ty, span)
                            .expect("checked by the type checker");
                        let info = adt.enum_info().expect("variants are of enums");
                        (
                            place.project(Proj::Downcast(index)),
                            info.variants[index as usize].fields.clone(),
                        )
                    }
                    Some(Value::Type(struct_ty)) => {
                        let adt = tcx
                            .adt_fields(struct_ty, span)
                            .expect("checked by the type checker");
                        (
                            place,
                            adt.struct_fields()
                                .expect("checked by the type checker")
                                .to_vec(),
                        )
                    }
                    _ => return,
                };
                for field_pat in field_pats {
                    let i = fields
                        .iter()
                        .position(|f| f.name.symbol == field_pat.name.symbol)
                        .expect("checked by the type checker");
                    let field_ty = fields[i].ty;
                    let field = place.clone().field(i as u32, field_ty);
                    self.test_pat(field_pat.pat, field, field_ty, mode, fail, bindings);
                }
            }
            PatKind::Wild
            | PatKind::Rest
            | PatKind::Binding { .. }
            | PatKind::Or(_)
            | PatKind::Ref(..)
            | PatKind::As(..) => {
                unreachable!("handled above")
            }
        }
    }

    /// `place`, of type `ty`, through the references a pattern looks through, with its
    /// type there and how names then bind.
    fn peel_refs(&self, mut place: Place, mut ty: Ty, mut mode: BindMode) -> (Place, Ty, BindMode) {
        let tcx = self.tcx;
        while let TyKind::Ref(m, pointee) = tcx.kind(ty)
            && pointee != tcx.types.str
        {
            place = place.deref();
            ty = pointee;
            mode = match mode {
                BindMode::Ref(Mutability::Const) => BindMode::Ref(Mutability::Const),
                _ => BindMode::Ref(m),
            };
        }
        (place, ty, mode)
    }

    /// Matches `pats` against the fields of `place`, of types `tys`, in order. A `..` among
    /// them stands for any number of fields.
    fn test_positional(
        &mut self,
        pats: &[PatId],
        place: Place,
        tys: &[Ty],
        mode: BindMode,
        fail: BlockId,
        bindings: &mut Vec<Binding>,
    ) {
        let hir = self.tcx.hir;
        let (before, after) = match pats
            .iter()
            .position(|&p| matches!(hir.pat(p).kind, PatKind::Rest))
        {
            Some(rest) => (&pats[..rest], &pats[rest + 1..]),
            None => (pats, &[][..]),
        };
        let count = tys.len();
        let indices = (0..before.len())
            .zip(before)
            .chain((count - after.len()..count).zip(after));
        for (i, &p) in indices {
            let field = place.clone().field(i as u32, tys[i]);
            self.test_pat(p, field, tys[i], mode, fail, bindings);
        }
    }

    /// The value of a literal or path pattern, matched against a `ty`.
    fn pat_value(&mut self, id: PatId, ty: Ty) -> Option<Value> {
        if let Some(value) = self.r.pat_consts.get(&id) {
            return Some(value.clone());
        }
        let tcx = self.tcx;
        let span = tcx.hir.pat(id).span;
        self.eval(|ev| {
            let value = ev.pat_value(id, ty)?;
            match tcx.kind(ty) {
                // An integer literal, given the type.
                TyKind::Int(_) => ev.coerce(value, ty, span),
                _ => Ok(value),
            }
        })
    }

    /// Goes on if `place`, an enum of type `enum_ty`, holds variant `index`.
    fn test_variant(&mut self, place: Place, enum_ty: Ty, index: u32, fail: BlockId, span: Span) {
        let tcx = self.tcx;
        let adt = tcx
            .adt_fields(enum_ty, span)
            .expect("checked by the type checker");
        let info = adt.enum_info().expect("variants are of enums");
        if info.variants.len() == 1 {
            return;
        }
        let discr_ty = tcx.int(info.repr);
        let discr = self.temp(discr_ty, span);
        self.assign(span, Place::local(discr), Rvalue::Discriminant(place));
        let ok = self.new_block();
        self.terminate(
            span,
            TerminatorKind::SwitchInt {
                discr: Operand::Move(Place::local(discr)),
                targets: vec![(info.variants[index as usize].discr.clone(), ok)],
                otherwise: fail,
            },
        );
        self.cur = ok;
    }

    /// Goes on if `place`, of type `ty`, holds `value`.
    fn test_value(&mut self, place: Place, ty: Ty, value: Value, fail: BlockId, span: Span) {
        let n: Option<BigInt> = match (&value, self.tcx.kind(ty)) {
            (Value::Int(_, n), TyKind::Int(_)) => Some(n.clone()),
            (Value::Bool(b), TyKind::Bool) => Some(u8::from(*b).into()),
            (Value::Char(c), TyKind::Char) => Some(u32::from(*c).into()),
            _ => None,
        };
        let Some(n) = n else {
            // Anything else is compared with `==`.
            return self.test_compare(place, BinOp::Eq, value, fail, span);
        };
        let ok = self.new_block();
        self.terminate(
            span,
            TerminatorKind::SwitchInt {
                discr: Operand::Copy(place),
                targets: vec![(n, ok)],
                otherwise: fail,
            },
        );
        self.cur = ok;
    }

    /// Goes on if `place op value` holds.
    fn test_compare(&mut self, place: Place, op: BinOp, value: Value, fail: BlockId, span: Span) {
        let holds = self.temp(self.tcx.types.bool, span);
        let rvalue = Rvalue::BinaryOp(op, Operand::Copy(place), Operand::Const(value));
        self.assign(span, Place::local(holds), rvalue);
        let ok = self.new_block();
        self.branch(span, Operand::Move(Place::local(holds)), ok, fail);
        self.cur = ok;
    }
}
