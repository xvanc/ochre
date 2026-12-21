//! Trait fields: `irq: u32;` in a trait, which each impl maps to a field of the value,
//! `irq = self.cfg.irq;`. `x.irq` is then that place, read and written like a field.
//!
//! A mapping goes through fields only (no dereferences or indexing), so where the trait
//! field is in a value is the same for every value of the type: a `dyn` of the trait finds
//! it at the offset its vtable holds (see [`dyn_field_offset`](TyCtxt::dyn_field_offset)).
//!
//! A trait's associated constants are reached from a value the same way, `x.ID`: the
//! impl's value, or through a `dyn`, the one its vtable points to. They can't be written.

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{self, Evaluator, Value},
    hir::{DefId, DefKind, ExprKind, Res},
    span::Span,
    symbol::Symbol,
    tcx::{TyCtxt, VirtualSlot},
    ty::{Instance, Ty, TyKind},
};

/// What `x.name` is, when a trait gives it to `x`'s type.
#[derive(Clone, Debug)]
pub enum TraitMember {
    /// A field of a type with an impl of the trait: the fields the impl maps it to, each
    /// one's index with its type, from the value.
    Field(Vec<(u32, Ty)>),
    /// A field of a `dyn` of the trait (or of a subtrait): the vtable slot holding its
    /// offset in the value.
    DynField(VirtualSlot),
    /// An associated constant known while compiling: an impl's, or what a `dyn`'s
    /// `<ID = ..>` says.
    Const(Value),
    /// An associated constant of a `dyn` that only its vtable knows: the slot pointing to
    /// it.
    DynConst(VirtualSlot),
}

impl TyCtxt<'_> {
    /// The fields `map`, a mapping `name = self.a.b;` in an impl for `self_ty`, goes
    /// through: each one's index, with its type. A mapping that isn't a field of `self`, a
    /// field of one, and so on, is an error.
    pub fn field_map_path(
        &self,
        map: DefId,
        self_ty: Ty,
        span: Span,
    ) -> Result<Vec<(u32, Ty)>, ErrorReported> {
        let DefKind::FieldMap { self_pat, place } = self.hir.def(map).kind else {
            unreachable!("not a field mapping");
        };
        let mut names = vec![];
        let mut at = place;
        loop {
            match self.hir.expr(at).kind {
                ExprKind::Field(base, name) => {
                    names.push(name);
                    at = base;
                }
                ExprKind::Name(_, Res::Local(pat)) if pat == self_pat => break,
                _ => {
                    self.dcx.emit_once(
                        Diag::error("a trait field must be mapped to a field of `self`")
                            .primary(self.hir.expr(place).span, "")
                            .note("or to a field of one, and so on, so it's at the same offset in every value, where a `dyn` finds it"),
                    );
                    return Err(ErrorReported);
                }
            }
        }
        let mut ty = self_ty;
        let mut path = vec![];
        for name in names.into_iter().rev() {
            let found = match self.kind(ty) {
                TyKind::Tuple(tys) => eval::tuple_index(name, tys.len()).map(|i| (i, tys[i])),
                TyKind::Adt(_) if self.is_struct(ty) => {
                    let fields = self.adt_fields(ty, span)?;
                    let fields = fields.struct_fields().expect("checked it's a struct");
                    fields
                        .iter()
                        .position(|f| f.name.symbol == name.symbol)
                        .map(|i| (i, fields[i].ty))
                }
                _ => None,
            };
            let Some((i, field_ty)) = found else {
                self.dcx.emit_once(
                    Diag::error(format!(
                        "no field `{}` on type `{}`",
                        name.symbol,
                        self.ty_to_string(ty)
                    ))
                    .code("E0609")
                    .primary(name.span, "unknown field"),
                );
                return Err(ErrorReported);
            };
            path.push((u32::try_from(i).expect("fewer than 2^32 fields"), field_ty));
            ty = field_ty;
        }
        Ok(path)
    }

    /// The type of `item`, a field of the trait `tr`, with `Self` as `self_ty`.
    pub fn trait_field_ty(
        &self,
        tr: &Instance,
        item: DefId,
        self_ty: Ty,
    ) -> Result<Ty, ErrorReported> {
        let DefKind::TraitField { ty } = self.hir.def(item).kind else {
            unreachable!("not a trait field");
        };
        Evaluator::new(self, &self.trait_item_instance(tr, item, Some(self_ty))).eval_type(ty)
    }

    /// The fields of the trait `tr`, in declaration order: whose offsets its vtables hold.
    pub fn vtable_fields(&self, tr: DefId) -> Vec<DefId> {
        let DefKind::Trait(t) = &self.hir.def(tr).kind else {
            unreachable!("only traits have vtables");
        };
        t.items
            .iter()
            .copied()
            .filter(|&item| matches!(self.hir.def(item).kind, DefKind::TraitField { .. }))
            .collect()
    }

    /// The field or associated constant `name` a trait gives `ty`, with what it is and its
    /// type, if one does: an impl's, or for a `dyn`, the trait's (or a supertrait's).
    pub fn find_trait_member(
        &self,
        ty: Ty,
        name: Symbol,
        span: Span,
    ) -> Result<Option<(TraitMember, Ty)>, ErrorReported> {
        let named = |def: DefId| self.hir.def(def).name.is_some_and(|n| n.symbol == name);
        if let TyKind::Dyn(tr) = self.kind(ty) {
            for (t, path) in self.supertrait_paths(&tr, ty)? {
                let fields = self.vtable_fields(t.def);
                if let Some(at) = fields.iter().position(|&f| named(f)) {
                    let field_ty = self.trait_field_ty(&t, fields[at], ty)?;
                    let slot = self.vtable_fields_start(&t, ty)? + at;
                    return Ok(Some((
                        TraitMember::DynField(VirtualSlot { path, slot }),
                        field_ty,
                    )));
                }
                let DefKind::Trait(def) = &self.hir.def(t.def).kind else {
                    unreachable!("a supertrait is a trait");
                };
                let found = def.items.iter().copied().find(|&item| {
                    named(item) && matches!(self.hir.def(item).kind, DefKind::AssocConst { .. })
                });
                let Some(item) = found else { continue };
                let inst = self.trait_item_instance(&t, item, Some(ty));
                let const_ty = eval::assoc_const_ty(self, &inst)?;
                // What the `dyn` says it is, if it does.
                if let Some((_, value)) = tr.bindings.iter().find(|(d, _)| *d == item) {
                    return Ok(Some((TraitMember::Const(value.clone()), const_ty)));
                }
                if let Some(at) = self.vtable_consts(&t, ty)?.iter().position(|&c| c == item) {
                    let slot = self.vtable_consts_start(t.def) + at;
                    return Ok(Some((
                        TraitMember::DynConst(VirtualSlot { path, slot }),
                        const_ty,
                    )));
                }
                // Only known while compiling, and not said: an error.
                return self
                    .dyn_assoc_const(&inst, ty, span)
                    .map(|value| Some((TraitMember::Const(value), const_ty)));
            }
            return Ok(None);
        }
        let found: Vec<Instance> = self
            .impl_items(ty, None, span)?
            .into_iter()
            .filter(|item| {
                named(item.def)
                    && matches!(
                        self.hir.def(item.def).kind,
                        DefKind::FieldMap { .. } | DefKind::AssocConst { .. }
                    )
            })
            .collect();
        let Some(item) = self.one_trait_item(ty, name, found, span)? else {
            return Ok(None);
        };
        if let DefKind::AssocConst { .. } = self.hir.def(item.def).kind {
            let value = self.assoc_const_value(&item, ty, span)?;
            return Ok(Some((
                TraitMember::Const(value),
                eval::assoc_const_ty(self, &item)?,
            )));
        }
        let path = self.field_map_path(item.def, ty, span)?;
        let field_ty = path.last().map_or(ty, |&(_, t)| t);
        Ok(Some((TraitMember::Field(path), field_ty)))
    }

    /// The offset of the field the mapping `map` gives, in a value of type `ty`.
    pub fn field_map_offset(&self, map: DefId, ty: Ty, span: Span) -> Result<u64, ErrorReported> {
        let mut offset = 0;
        let mut at = ty;
        for (i, field_ty) in self.field_map_path(map, ty, span)? {
            offset += self.layout_of(at, span)?.field_offsets[i as usize];
            at = field_ty;
        }
        Ok(offset)
    }

    /// The offset of the trait field in `slot` (see [`VirtualSlot`]), in a value of type
    /// `ty`, whose vtable for `tr` the slot's path starts from: what that slot holds.
    pub fn dyn_field_offset(
        &self,
        ty: Ty,
        tr: &Instance,
        slot: &VirtualSlot,
        span: Span,
    ) -> Result<u64, ErrorReported> {
        let tr = self.follow_path(tr, &slot.path, ty)?;
        let field = self.vtable_fields(tr.def)[slot.slot - self.vtable_fields_start(&tr, ty)?];
        let name = self.hir.def(field).name.map(|n| n.symbol);
        let map = self
            .impl_items(ty, Some(&tr), span)?
            .into_iter()
            .find(|i| {
                self.hir.def(i.def).name.map(|n| n.symbol) == name
                    && matches!(self.hir.def(i.def).kind, DefKind::FieldMap { .. })
            })
            .expect("an impl of a trait maps all its fields");
        self.field_map_offset(map.def, ty, span)
    }

    /// The value `ty`'s impl of `tr` gives the trait's associated constant `item`, one of
    /// [`vtable_consts`](Self::vtable_consts), with the impl's (or the trait's default)
    /// item and the constant's type.
    pub fn vtable_const_value(
        &self,
        ty: Ty,
        tr: &Instance,
        item: DefId,
        span: Span,
    ) -> Result<(Instance, Value, Ty), ErrorReported> {
        let name = self.hir.def(item).name.map(|n| n.symbol);
        let found = self.impl_items(ty, Some(tr), span)?.into_iter().find(|i| {
            self.hir.def(i.def).name.map(|n| n.symbol) == name
                && matches!(self.hir.def(i.def).kind, DefKind::AssocConst { .. })
        });
        let Some(inst) = found else {
            unreachable!("an impl of a trait has all its constants, or the trait's defaults");
        };
        let value = self.assoc_const_value(&inst, ty, span)?;
        let const_ty = eval::assoc_const_ty(self, &self.trait_item_instance(tr, item, Some(ty)))?;
        Ok((inst, value, const_ty))
    }

    /// The value of the associated constant in `slot` (see [`VirtualSlot`]), for a value
    /// of type `ty`, whose vtable for `tr` the slot's path starts from: what that slot
    /// points to.
    pub fn dyn_const_value(
        &self,
        ty: Ty,
        tr: &Instance,
        slot: &VirtualSlot,
        span: Span,
    ) -> Result<(Value, Ty), ErrorReported> {
        let tr = self.follow_path(tr, &slot.path, ty)?;
        let item = self.vtable_consts(&tr, ty)?[slot.slot - self.vtable_consts_start(tr.def)];
        let (_, value, const_ty) = self.vtable_const_value(ty, &tr, item, span)?;
        Ok((value, const_ty))
    }

    /// Checks `map`, an impl's mapping for `ty` of the trait `tr`'s field `field`: that it
    /// goes through fields only, to one of the field's type.
    pub(super) fn check_field_map(&self, map: DefId, ty: Ty, tr: &Instance, field: DefId) {
        let span = self.hir.def(map).span;
        let Ok(path) = self.field_map_path(map, ty, span) else {
            return;
        };
        let found = path.last().map_or(ty, |&(_, t)| t);
        let Ok(expected) = self.trait_field_ty(tr, field, ty) else {
            return;
        };
        if found != expected {
            let DefKind::FieldMap { place, .. } = self.hir.def(map).kind else {
                unreachable!("a field mapping");
            };
            let name = self
                .hir
                .def(field)
                .name
                .expect("a trait field is named")
                .symbol;
            let field_span = self
                .hir
                .def(field)
                .name
                .map_or(self.hir.def(field).span, |n| n.span);
            self.dcx.emit(
                Diag::error(format!(
                    "trait field `{name}` is mapped to a field of the wrong type"
                ))
                .code("E0308")
                .primary(
                    self.hir.expr(place).span,
                    format!(
                        "expected `{}`, found `{}`",
                        self.ty_to_string(expected),
                        self.ty_to_string(found)
                    ),
                )
                .secondary(field_span, "field in trait"),
            );
        }
    }
}
