//! Exhaustiveness: whether a `match`'s arms cover every value, and whether each arm can be
//! reached; and that the patterns of `let`, parameters, and `for` match every value.
//!
//! This is the usefulness algorithm (Maranget, "Warnings for pattern matching", as in
//! rustc). Patterns are lowered to a constructor and fields: a variant and its fields, a
//! struct, tuple, or reference and its fields, `true`, or a range of integers or `char`s.
//! A pattern is *useful* against earlier rows if some value matches it and none of them;
//! the arms are exhaustive if `_` isn't useful after them, and the value that shows it is
//! one they miss.
//!
//! Integer and `char` ranges are split where the patterns in a column start and end, so
//! that each piece is either wholly in or wholly out of each pattern: `0..=9 | 10..=255`
//! covers a `u8`.

use num_bigint::BigInt;
use num_traits::One;

use crate::{
    ast::{LiteralKind, RangeLimits},
    diagnostics::Diag,
    eval::Value,
    hir::{ExprKind, PatId, PatKind},
    tcx::VariantKind,
    ty::{Ty, TyKind},
    typeck::FnCtxt,
};

#[derive(Clone, Debug, PartialEq)]
enum Ctor {
    /// `_` or a name: matches anything.
    Wild,
    /// An or-pattern: its fields are the alternatives.
    Or,
    /// The one constructor of a struct, tuple, or reference.
    Single,
    Variant(u32),
    Bool(bool),
    /// Integers or `char`s from the first to the second, inclusive.
    Range(BigInt, BigInt),
    /// A value of a type whose values can't be listed, like a `&str`.
    Opaque(Value),
    /// In a missing value: one of a type whose values can't be listed, printed `_`.
    NonExhaustive,
}

/// A lowered pattern.
#[derive(Clone, Debug)]
struct Pat {
    ctor: Ctor,
    fields: Vec<Pat>,
    ty: Ty,
}

impl Pat {
    fn wild(ty: Ty) -> Pat {
        Pat {
            ctor: Ctor::Wild,
            fields: vec![],
            ty,
        }
    }
}

type Row = Vec<Pat>;

/// Whether the constructor `general` covers all of `specific`.
fn covers(general: &Ctor, specific: &Ctor) -> bool {
    match (general, specific) {
        (Ctor::Range(lo, hi), Ctor::Range(a, b)) => lo <= a && b <= hi,
        _ => general == specific,
    }
}

/// `rows` with every or-pattern at the start of a row replaced by a row per alternative.
fn expand_or(rows: &[Row]) -> Vec<Row> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        match row.first() {
            Some(head) if head.ctor == Ctor::Or => {
                for alt in &head.fields {
                    let mut alt_row = vec![alt.clone()];
                    alt_row.extend_from_slice(&row[1..]);
                    out.extend(expand_or(&[alt_row]));
                }
            }
            _ => out.push(row.clone()),
        }
    }
    out
}

impl FnCtxt<'_, '_> {
    /// Checks every `match`, `let`, parameter, and `for` pattern in the function. Called
    /// once the types are known, if checking found no mistakes.
    pub(super) fn check_exhaustiveness(&mut self) {
        let hir = self.tcx.hir;
        for (id, scrutinee_ty) in std::mem::take(&mut self.matches) {
            let ExprKind::Match(scrutinee, arms, _source) = &hir.expr(id).kind else {
                unreachable!("only `match`es are recorded");
            };
            let ty = self.resolve(scrutinee_ty);
            let mut rows: Vec<Row> = vec![];
            // The first arm (without a guard) that's just a name, which matches everything:
            // maybe meant as a constant.
            let mut catch_all: Option<PatId> = None;
            for arm in arms {
                let row = vec![self.lower_pat(arm.pat, ty, false)];
                // Warnings are given once, not for each instance of a generic function.
                if self.useful(&rows, &row).is_none() {
                    let mut diag = Diag::warning("unreachable pattern")
                        .primary(hir.pat(arm.pat).span, "no value can reach this");
                    diag = match catch_all {
                        Some(binding) => {
                            let name = hir.local_name(binding).symbol;
                            diag.secondary(hir.pat(binding).span, format!("`{name}` matches every value"))
                                .note(format!("no constant named `{name}` is in scope, so it binds what it matches"))
                                .help("if it's meant to be a constant, check its name or import it")
                        }
                        None => diag.note("the arms before it match every value it does"),
                    };
                    self.tcx.dcx.emit_once(diag);
                } else if let PatKind::Or(alts) = &hir.pat(arm.pat).kind {
                    // An alternative that the ones before it (or earlier arms) cover.
                    let mut before = rows.clone();
                    for (&alt, lowered) in alts.iter().zip(&row[0].fields) {
                        let alt_row = vec![lowered.clone()];
                        if self.useful(&before, &alt_row).is_none() {
                            self.tcx.dcx.emit_once(
                                Diag::warning("unreachable pattern")
                                    .primary(hir.pat(alt).span, "no value can reach this")
                                    .note("the patterns before it match every value it does"),
                            );
                        }
                        before.push(alt_row);
                    }
                }
                // An arm with a guard may not match what its pattern does.
                if arm.guard.is_none() {
                    rows.push(row);
                    if catch_all.is_none()
                        && matches!(hir.pat(arm.pat).kind, PatKind::Binding { .. })
                    {
                        catch_all = Some(arm.pat);
                    }
                }
            }
            let missing = self.missing(rows, ty);
            if !missing.is_empty() {
                let list = self.list(&missing);
                let what = if missing.len() == 1 {
                    "pattern"
                } else {
                    "patterns"
                };
                self.emit(
                    Diag::error(format!("non-exhaustive patterns: {list} not covered"))
                        .code("E0004")
                        .primary(
                            hir.expr(*scrutinee).span,
                            format!("{what} {list} not covered"),
                        )
                        .help(if missing.len() == 1 {
                            "add an arm for it, or a `_ => ..` arm for everything else"
                        } else {
                            "add arms for them, or a `_ => ..` arm for everything else"
                        }),
                );
            }
        }
        for (pat, ty, what) in std::mem::take(&mut self.irrefutable) {
            let ty = self.resolve(ty);
            let rows = vec![vec![self.lower_pat(pat, ty, false)]];
            let missing = self.missing(rows, ty);
            if !missing.is_empty() {
                let list = self.list(&missing);
                let which = if missing.len() == 1 {
                    "pattern"
                } else {
                    "patterns"
                };
                self.emit(
                    Diag::error(format!("refutable pattern in {what}: {list} not covered"))
                        .code("E0005")
                        .primary(hir.pat(pat).span, format!("{which} {list} not covered"))
                        .note(format!("a {what} must match every value"))
                        .help("to handle just some values, use `match`, or `if .. is ..`"),
                );
            }
        }
    }

    /// Up to four values of type `ty` that no row matches (the fourth only to tell there
    /// are more than three).
    fn missing(&self, mut rows: Vec<Row>, ty: Ty) -> Vec<Pat> {
        let mut missing = vec![];
        while missing.len() < 4 {
            let Some(mut witness) = self.useful(&rows, &[Pat::wild(ty)]) else {
                break;
            };
            let found = witness.remove(0);
            // Counted as covered from now on, to find the next.
            rows.push(vec![self.as_row(&found)]);
            missing.push(found);
            if contains_non_exhaustive(&missing[missing.len() - 1]) {
                break;
            }
        }
        missing
    }

    /// A missing value as a pattern to add to the rows: `_` for values that can't be listed.
    fn as_row(&self, pat: &Pat) -> Pat {
        match pat.ctor {
            Ctor::NonExhaustive => Pat::wild(pat.ty),
            _ => Pat {
                ctor: pat.ctor.clone(),
                fields: pat.fields.iter().map(|f| self.as_row(f)).collect(),
                ty: pat.ty,
            },
        }
    }

    /// "`a`, `b` and `c`", or with a fourth, "`a`, `b`, `c` and more".
    fn list(&self, missing: &[Pat]) -> String {
        let shown: Vec<String> = missing
            .iter()
            .take(3)
            .map(|p| format!("`{}`", self.pat_str(p)))
            .collect();
        match (shown.as_slice(), missing.len() > 3) {
            (_, true) => format!("{} and more", shown.join(", ")),
            ([one], false) => one.clone(),
            ([rest @ .., last], false) => format!("{} and {last}", rest.join(", ")),
            ([], false) => unreachable!("there's at least one"),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Lowering
    // -----------------------------------------------------------------------------------------

    /// The pattern `id` against a `ty`. `in_ref` is whether it's looking through a
    /// reference already, so that a `&` in it takes that reference off rather than matching
    /// one (see `check_pat`).
    fn lower_pat(&self, id: PatId, ty: Ty, in_ref: bool) -> Pat {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let ty = self.resolve(ty);
        let wild = Pat::wild(ty);
        match &hir.pat(id).kind {
            PatKind::Wild | PatKind::Rest | PatKind::Binding { .. } => return wild,
            PatKind::As(inner, _) => return self.lower_pat(*inner, ty, in_ref),
            PatKind::Or(alts) => {
                return Pat {
                    ctor: Ctor::Or,
                    fields: alts
                        .iter()
                        .map(|&alt| self.lower_pat(alt, ty, in_ref))
                        .collect(),
                    ty,
                };
            }
            PatKind::Ref(_, inner) => {
                if in_ref {
                    return self.lower_pat(*inner, ty, false);
                }
                return match tcx.kind(ty) {
                    TyKind::Ref(_, pointee) => Pat {
                        ctor: Ctor::Single,
                        fields: vec![self.lower_pat(*inner, pointee, false)],
                        ty,
                    },
                    _ => wild,
                };
            }
            _ => {}
        }
        // The rest look through references.
        if let TyKind::Ref(_, pointee) = tcx.kind(ty)
            && pointee != tcx.types.str
        {
            return Pat {
                ctor: Ctor::Single,
                fields: vec![self.lower_pat(id, pointee, true)],
                ty,
            };
        }
        // On a union: the variant of the member it's for, holding the pattern's own.
        if tcx.union_members(ty).is_some()
            && let Some(found) = self.r.union_pats.get(&id)
        {
            let field = if found.whole {
                Pat::wild(found.member)
            } else {
                self.lower_pat(id, found.member, in_ref)
            };
            return Pat {
                ctor: Ctor::Variant(found.index),
                fields: vec![field],
                ty,
            };
        }
        match &hir.pat(id).kind {
            PatKind::Literal(lit, _) => match lit.kind {
                LiteralKind::Bool(b) => Pat {
                    ctor: Ctor::Bool(b),
                    fields: vec![],
                    ty,
                },
                _ => match self.r.pat_consts.get(&id) {
                    Some(value) => self.value_pat(value.clone(), ty),
                    None => match self.eval(|ev| ev.pat_value(id, ty)) {
                        Ok(value) => self.value_pat(value, ty),
                        Err(_) => wild,
                    },
                },
            },
            PatKind::Path(_) => match self.r.pat_consts.get(&id) {
                Some(value) => self.value_pat(value.clone(), ty),
                None => wild,
            },
            PatKind::TupleStruct(path, pats) => match self.eval(|ev| ev.pat_path_value(path, ty)) {
                Ok(Value::VariantCtor(_, index)) => {
                    let tys = self.field_tys(&Ctor::Variant(index), ty);
                    Pat {
                        ctor: Ctor::Variant(index),
                        fields: self.lower_positional(pats, &tys, in_ref),
                        ty,
                    }
                }
                // A tuple struct.
                Ok(Value::Type(_)) => {
                    let tys = self.field_tys(&Ctor::Single, ty);
                    Pat {
                        ctor: Ctor::Single,
                        fields: self.lower_positional(pats, &tys, in_ref),
                        ty,
                    }
                }
                _ => wild,
            },
            PatKind::Tuple(pats) => {
                let tys = self.field_tys(&Ctor::Single, ty);
                Pat {
                    ctor: Ctor::Single,
                    fields: self.lower_positional(pats, &tys, in_ref),
                    ty,
                }
            }
            PatKind::Struct(path, field_pats, _) => {
                let ctor = match self.eval(|ev| ev.pat_path_value(path, ty)) {
                    Ok(Value::VariantCtor(_, index)) => Ctor::Variant(index),
                    Ok(Value::Type(_)) => Ctor::Single,
                    _ => return wild,
                };
                let names = self.field_names(&ctor, ty);
                let tys = self.field_tys(&ctor, ty);
                let fields = names
                    .iter()
                    .zip(&tys)
                    .map(|(name, &field_ty)| {
                        match field_pats.iter().find(|fp| fp.name.symbol.as_str() == name) {
                            Some(fp) => self.lower_pat(fp.pat, field_ty, in_ref),
                            None => Pat::wild(field_ty),
                        }
                    })
                    .collect();
                Pat { ctor, fields, ty }
            }
            PatKind::Range(lo, hi, limits) => {
                let Some(domain) = self.domain(ty) else {
                    return wild;
                };
                let end = |end: PatId| -> Option<BigInt> {
                    let value = match self.r.pat_consts.get(&end) {
                        Some(value) => value.clone(),
                        None => self.eval(|ev| ev.pat_value(end, ty)).ok()?,
                    };
                    value_int(&value)
                };
                let lo = match lo {
                    Some(lo) => end(*lo),
                    None => Some(domain[0].0.clone()),
                };
                let hi = match hi {
                    Some(hi) => end(*hi).map(|n| {
                        if *limits == RangeLimits::HalfOpen {
                            n - 1
                        } else {
                            n
                        }
                    }),
                    None => Some(domain[domain.len() - 1].1.clone()),
                };
                match (lo, hi) {
                    (Some(lo), Some(hi)) => Pat {
                        ctor: Ctor::Range(lo, hi),
                        fields: vec![],
                        ty,
                    },
                    _ => wild,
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

    /// `pats` against fields of types `tys`, in order, with a `..` among them standing for
    /// the fields it skips.
    fn lower_positional(&self, pats: &[PatId], tys: &[Ty], in_ref: bool) -> Vec<Pat> {
        let hir = self.tcx.hir;
        let (before, after) = match pats
            .iter()
            .position(|&p| matches!(hir.pat(p).kind, PatKind::Rest))
        {
            Some(rest) => (&pats[..rest], &pats[rest + 1..]),
            None => (pats, &[][..]),
        };
        let mut fields: Vec<Pat> = tys.iter().map(|&t| Pat::wild(t)).collect();
        if before.len() + after.len() > tys.len() {
            return fields;
        }
        for (i, &p) in before.iter().enumerate() {
            fields[i] = self.lower_pat(p, tys[i], in_ref);
        }
        let start = tys.len() - after.len();
        for (i, &p) in after.iter().enumerate() {
            fields[start + i] = self.lower_pat(p, tys[start + i], in_ref);
        }
        fields
    }

    /// The pattern a constant stands for.
    fn value_pat(&self, value: Value, ty: Ty) -> Pat {
        let ctor = match &value {
            Value::Variant(_, index, fields) if fields.is_empty() => Ctor::Variant(*index),
            Value::Bool(b) => Ctor::Bool(*b),
            _ => match value_int(&value) {
                Some(n) => Ctor::Range(n.clone(), n),
                None => Ctor::Opaque(value),
            },
        };
        Pat {
            ctor,
            fields: vec![],
            ty,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Constructors
    // -----------------------------------------------------------------------------------------

    /// The values of an integer or `char` type, as ranges.
    fn domain(&self, ty: Ty) -> Option<Vec<(BigInt, BigInt)>> {
        match self.tcx.kind(ty) {
            TyKind::Int(int) => {
                let (min, max) = self.tcx.int_range(int);
                Some(vec![(min, max)])
            }
            // Every scalar value but the surrogates.
            TyKind::Char => Some(vec![
                (BigInt::from(0), BigInt::from(0xD7FF)),
                (BigInt::from(0xE000), BigInt::from(0x10FFFF)),
            ]),
            // The base type's values the pattern matches.
            TyKind::Pattern(base, ranges) => {
                let mut out = vec![];
                for (lo, hi) in self.domain(base)? {
                    for (l, h) in ranges.iter() {
                        let (l, h) = (l.max(&lo), h.min(&hi));
                        if l <= h {
                            out.push((l.clone(), h.clone()));
                        }
                    }
                }
                out.sort();
                Some(out)
            }
            _ => None,
        }
    }

    /// The types of a value's fields under `ctor`, a constructor of `ty`.
    fn field_tys(&self, ctor: &Ctor, ty: Ty) -> Vec<Ty> {
        let tcx = self.tcx;
        let span = tcx.hir.def(self.inst.def).span;
        match (ctor, tcx.kind(ty)) {
            (Ctor::Single, TyKind::Tuple(tys)) => tys.to_vec(),
            (Ctor::Single, TyKind::Ref(_, pointee)) => vec![pointee],
            (Ctor::Single, TyKind::Adt(_)) => match tcx.adt_fields(ty, span) {
                Ok(adt) => adt
                    .struct_fields()
                    .map_or(vec![], |f| f.iter().map(|f| f.ty).collect()),
                Err(_) => vec![],
            },
            (Ctor::Variant(index), _) => match tcx.adt_fields(ty, span) {
                Ok(adt) => adt.enum_info().map_or(vec![], |info| {
                    info.variants[*index as usize]
                        .fields
                        .iter()
                        .map(|f| f.ty)
                        .collect()
                }),
                Err(_) => vec![],
            },
            _ => vec![],
        }
    }

    /// The names of the fields [`field_tys`](Self::field_tys) gives the types of.
    fn field_names(&self, ctor: &Ctor, ty: Ty) -> Vec<String> {
        let tcx = self.tcx;
        let span = tcx.hir.def(self.inst.def).span;
        let Ok(adt) = tcx.adt_fields(ty, span) else {
            return vec![];
        };
        let fields = match ctor {
            Ctor::Variant(index) => adt
                .enum_info()
                .map(|info| &info.variants[*index as usize].fields[..]),
            _ => adt.struct_fields(),
        };
        fields.map_or(vec![], |fields| {
            fields.iter().map(|f| f.name.symbol.to_string()).collect()
        })
    }

    /// Every constructor of `ty`, if they can be listed, with ranges split where `heads`
    /// (the patterns at the start of a column) start and end.
    fn all_ctors(&self, ty: Ty, heads: &[&Pat]) -> Option<Vec<Ctor>> {
        let tcx = self.tcx;
        if let Some(domain) = self.domain(ty) {
            return Some(split_ranges(&domain, heads));
        }
        let span = tcx.hir.def(self.inst.def).span;
        match tcx.kind(ty) {
            TyKind::Bool => Some(vec![Ctor::Bool(false), Ctor::Bool(true)]),
            TyKind::Never => Some(vec![]),
            TyKind::Tuple(_) => Some(vec![Ctor::Single]),
            TyKind::Ref(_, pointee) if pointee != tcx.types.str => Some(vec![Ctor::Single]),
            TyKind::Adt(_) if tcx.is_struct(ty) => Some(vec![Ctor::Single]),
            TyKind::Adt(_) => {
                let adt = tcx.adt_fields(ty, span).ok()?;
                let count = adt.enum_info()?.variants.len() as u32;
                Some((0..count).map(Ctor::Variant).collect())
            }
            _ => None,
        }
    }

    /// The pieces of `head`, a pattern in a column starting with `heads`, to look at one by
    /// one: for a range, the pieces it's split into.
    fn split(&self, head: &Pat, heads: &[&Pat]) -> Vec<Ctor> {
        match (&head.ctor, self.domain(head.ty)) {
            (Ctor::Range(..), Some(domain)) => {
                // Cut where `head` starts and ends too, so its pieces are inside it.
                let mut cuts_from = heads.to_vec();
                cuts_from.push(head);
                split_ranges(&domain, &cuts_from)
                    .into_iter()
                    .filter(|piece| covers(&head.ctor, piece))
                    .collect()
            }
            _ => vec![head.ctor.clone()],
        }
    }

    // -----------------------------------------------------------------------------------------
    // Usefulness
    // -----------------------------------------------------------------------------------------

    /// If some value matches the row `q` and none of `rows`, such a value, as a pattern
    /// per column. All rows have `q`'s length and column types.
    fn useful(&self, rows: &[Row], q: &[Pat]) -> Option<Vec<Pat>> {
        let Some(head) = q.first() else {
            return rows.is_empty().then(Vec::new);
        };
        if head.ctor == Ctor::Or {
            return head.fields.iter().find_map(|alt| {
                let mut alt_row = vec![alt.clone()];
                alt_row.extend_from_slice(&q[1..]);
                self.useful(rows, &alt_row)
            });
        }
        let rows = expand_or(rows);
        let ty = head.ty;
        let heads: Vec<&Pat> = rows
            .iter()
            .map(|r| &r[0])
            .filter(|p| p.ctor != Ctor::Wild)
            .collect();

        if head.ctor != Ctor::Wild {
            for piece in self.split(head, &heads) {
                let mut q2 = head.fields.clone();
                q2.extend_from_slice(&q[1..]);
                if let Some(w) = self.useful(&self.specialize(&rows, &piece, ty), &q2) {
                    return Some(self.rebuild(piece, ty, w));
                }
            }
            return None;
        }

        match self.all_ctors(ty, &heads) {
            Some(mut all) => {
                // A constructor with no values, as `.Ok` of `Result.<!, E>`, needs no arm.
                all.retain(|ctor| self.has_values(ctor, ty));
                let missing: Vec<&Ctor> = all
                    .iter()
                    .filter(|c| !heads.iter().any(|h| covers(&h.ctor, c)))
                    .collect();
                if missing.is_empty() {
                    // Every constructor is covered by some row: look inside each.
                    for ctor in &all {
                        let mut q2: Row = self
                            .field_tys(ctor, ty)
                            .into_iter()
                            .map(Pat::wild)
                            .collect();
                        q2.extend_from_slice(&q[1..]);
                        if let Some(w) = self.useful(&self.specialize(&rows, ctor, ty), &q2) {
                            return Some(self.rebuild(ctor.clone(), ty, w));
                        }
                    }
                    return None;
                }
                // A constructor no row names: only rows starting with `_` match it.
                let mut w = self.useful(&default_rows(&rows), &q[1..])?;
                let ctor = missing[0].clone();
                let fields = self
                    .field_tys(&ctor, ty)
                    .into_iter()
                    .map(Pat::wild)
                    .collect();
                w.insert(0, Pat { ctor, fields, ty });
                Some(w)
            }
            None => {
                let mut w = self.useful(&default_rows(&rows), &q[1..])?;
                w.insert(
                    0,
                    Pat {
                        ctor: Ctor::NonExhaustive,
                        fields: vec![],
                        ty,
                    },
                );
                Some(w)
            }
        }
    }

    /// Whether some value is made with `ctor`, a constructor of `ty`: not if one of its
    /// fields has a type with no values, like `!` or an empty enum.
    fn has_values(&self, ctor: &Ctor, ty: Ty) -> bool {
        let mut seen = Vec::new();
        self.field_tys(ctor, ty)
            .into_iter()
            .all(|t| self.inhabited(t, &mut seen))
    }

    /// Whether `ty` has values. A reference or pointer always does, as Rust has it: what
    /// it points to may not be checked. A type already being looked at, reached again
    /// through itself, is taken to have them.
    fn inhabited(&self, ty: Ty, seen: &mut Vec<Ty>) -> bool {
        let tcx = self.tcx;
        if seen.contains(&ty) {
            return true;
        }
        seen.push(ty);
        let span = tcx.hir.def(self.inst.def).span;
        let has = match tcx.kind(ty) {
            TyKind::Never => false,
            TyKind::Tuple(tys) => tys.iter().all(|&t| self.inhabited(t, seen)),
            TyKind::Array(elem, len) => len == 0 || self.inhabited(elem, seen),
            TyKind::Adt(_) => match tcx.adt_fields(ty, span) {
                Ok(adt) => match (adt.struct_fields(), adt.enum_info()) {
                    (Some(fields), _) => fields.iter().all(|f| self.inhabited(f.ty, seen)),
                    (None, Some(info)) => info
                        .variants
                        .iter()
                        .any(|v| v.fields.iter().all(|f| self.inhabited(f.ty, seen))),
                    (None, None) => true,
                },
                Err(_) => true,
            },
            _ => true,
        };
        seen.pop();
        has
    }

    /// The rows that match values made with `ctor`, a constructor of `ty`, with their first
    /// pattern replaced by its fields.
    fn specialize(&self, rows: &[Row], ctor: &Ctor, ty: Ty) -> Vec<Row> {
        let field_tys = self.field_tys(ctor, ty);
        rows.iter()
            .filter_map(|row| {
                let head = &row[0];
                let mut new: Row = if head.ctor == Ctor::Wild {
                    field_tys.iter().map(|&t| Pat::wild(t)).collect()
                } else if covers(&head.ctor, ctor) {
                    head.fields.clone()
                } else {
                    return None;
                };
                new.extend_from_slice(&row[1..]);
                Some(new)
            })
            .collect()
    }

    /// A value found for `ctor`'s fields and the columns after, as one for its column and
    /// the ones after.
    fn rebuild(&self, ctor: Ctor, ty: Ty, mut w: Vec<Pat>) -> Vec<Pat> {
        let arity = self.field_tys(&ctor, ty).len();
        let rest = w.split_off(arity);
        let mut out = vec![Pat {
            ctor,
            fields: w,
            ty,
        }];
        out.extend(rest);
        out
    }

    // -----------------------------------------------------------------------------------------
    // Printing
    // -----------------------------------------------------------------------------------------

    fn pat_str(&self, pat: &Pat) -> String {
        let tcx = self.tcx;
        let fields = |this: &Self| {
            pat.fields
                .iter()
                .map(|f| this.pat_str(f))
                .collect::<Vec<_>>()
        };
        match &pat.ctor {
            Ctor::Wild | Ctor::NonExhaustive => "_".to_string(),
            Ctor::Or => fields(self).join(" | "),
            Ctor::Bool(b) => b.to_string(),
            Ctor::Opaque(value) => tcx.value_to_string(value),
            Ctor::Range(lo, hi) => {
                let is_char = matches!(tcx.kind(tcx.pattern_base(pat.ty)), TyKind::Char);
                let show = |n: &BigInt| {
                    if is_char {
                        let c = u32::try_from(n)
                            .ok()
                            .and_then(char::from_u32)
                            .unwrap_or('?');
                        format!("{c:?}")
                    } else {
                        n.to_string()
                    }
                };
                let domain = self.domain(pat.ty).unwrap_or_default();
                let is_min = domain.first().is_some_and(|r| &r.0 == lo) && !is_char;
                let is_max = domain.last().is_some_and(|r| &r.1 == hi) && !is_char;
                match (lo == hi, is_min, is_max) {
                    (true, _, _) => show(lo),
                    (false, true, true) => "_".to_string(),
                    (false, true, false) => format!("..={}", show(hi)),
                    (false, false, true) => format!("{}..", show(lo)),
                    (false, false, false) => format!("{}..={}", show(lo), show(hi)),
                }
            }
            Ctor::Single => match tcx.kind(pat.ty) {
                TyKind::Tuple(_) => {
                    let fields = fields(self);
                    if fields.len() == 1 {
                        format!("({},)", fields[0])
                    } else {
                        format!("({})", fields.join(", "))
                    }
                }
                TyKind::Ref(..) => format!("&{}", fields(self)[0]),
                _ => format!("{} {}", self.ty_str(pat.ty), self.named_fields(pat)),
            },
            // A union's member: its pattern, or if that's `_`, the member's type. A variant is
            // named with its enum, as two members may have variants of one name.
            Ctor::Variant(_) if tcx.union_members(pat.ty).is_some() => match pat.fields[0].ctor {
                Ctor::Wild => self.ty_str(pat.fields[0].ty),
                Ctor::Variant(_) => format!(
                    "{}{}",
                    self.ty_str(pat.fields[0].ty),
                    self.pat_str(&pat.fields[0])
                ),
                _ => self.pat_str(&pat.fields[0]),
            },
            Ctor::Variant(index) => {
                let name = tcx.variant_name(pat.ty, *index);
                let span = tcx.hir.def(self.inst.def).span;
                let kind = tcx.adt_fields(pat.ty, span).ok().and_then(|adt| {
                    adt.enum_info()
                        .map(|info| info.variants[*index as usize].kind)
                });
                match kind {
                    Some(VariantKind::Tuple) => format!(".{name}({})", fields(self).join(", ")),
                    Some(VariantKind::Struct) => format!(".{name} {}", self.named_fields(pat)),
                    _ => format!(".{name}"),
                }
            }
        }
    }

    /// `{ a: .., .. }`: the fields of a struct or struct variant that aren't `_`.
    fn named_fields(&self, pat: &Pat) -> String {
        let names = self.field_names(&pat.ctor, pat.ty);
        let shown: Vec<String> = names
            .iter()
            .zip(&pat.fields)
            .map(|(name, f)| (name, self.pat_str(f)))
            .filter(|(_, f)| f != "_")
            .map(|(name, f)| format!("{name}: {f}"))
            .collect();
        match (shown.is_empty(), shown.len() < names.len()) {
            (true, _) => "{ .. }".to_string(),
            (false, true) => format!("{{ {}, .. }}", shown.join(", ")),
            (false, false) => format!("{{ {} }}", shown.join(", ")),
        }
    }
}

/// The rows starting with `_`, without it.
fn default_rows(rows: &[Row]) -> Vec<Row> {
    rows.iter()
        .filter(|r| r[0].ctor == Ctor::Wild)
        .map(|r| r[1..].to_vec())
        .collect()
}

fn contains_non_exhaustive(pat: &Pat) -> bool {
    pat.ctor == Ctor::NonExhaustive || pat.fields.iter().any(contains_non_exhaustive)
}

/// An integer or `char` constant's value as an integer.
fn value_int(value: &Value) -> Option<BigInt> {
    match value {
        Value::Int(_, n) => Some(n.clone()),
        Value::Char(c) => Some(BigInt::from(u32::from(*c))),
        _ => None,
    }
}

/// `domain` cut into pieces at every place a range among `heads` starts or ends after,
/// so each piece is wholly inside or outside each of them.
fn split_ranges(domain: &[(BigInt, BigInt)], heads: &[&Pat]) -> Vec<Ctor> {
    let mut cuts: Vec<BigInt> = vec![];
    for head in heads {
        if let Ctor::Range(lo, hi) = &head.ctor {
            cuts.push(lo.clone());
            cuts.push(hi + BigInt::one());
        }
    }
    cuts.sort();
    cuts.dedup();
    let mut pieces = vec![];
    for (lo, hi) in domain {
        let mut start = lo.clone();
        for cut in cuts.iter().filter(|&c| c > lo && c <= hi) {
            pieces.push(Ctor::Range(start.clone(), cut - BigInt::one()));
            start = cut.clone();
        }
        pieces.push(Ctor::Range(start, hi.clone()));
    }
    pieces
}
