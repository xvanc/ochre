//! Ownership while compiling: dropping values, and what can't be moved.
//!
//! Code runs as MIR, which follows the rules in [`mir::drops`](crate::mir::drops); what's
//! here is for values put together while compiling, and for the parameter patterns of
//! functions specialised on their arguments:
//!
//! - Dropping a value runs its type's `drop`, if it has a `Drop` impl, and then drops its
//!   fields in order.
//! - Moving out of what's behind a reference or pointer is an error, as is moving part of a
//!   value out of one with a `Drop` impl.
//! - A global's or constant's value is kept, so it's never dropped.

use crate::{
    ast::Mutability,
    diagnostics::Diag,
    eval::{
        AllocKind, EvalResult, Evaluator, Pointer, Value,
        place::{Access, Place},
    },
    span::Span,
    tcx::AdtFields,
    ty::{Ty, TyKind},
};

/// Where a part of a value is: at each level, the index of a field, of a tuple's or
/// variant's field, or of an element. `[1, 0]` is `x.1.0`.
pub(crate) type Path = Vec<usize>;

/// The part of `value` at `path`.
fn value_at<'v>(value: &'v Value, path: &[usize]) -> &'v Value {
    path.iter().fold(value, |value, &i| match value {
        Value::Struct(_, fields)
        | Value::Tuple(fields)
        | Value::Variant(_, _, fields)
        | Value::Array(_, fields) => &fields[i],
        _ => unreachable!("paths go through structs, tuples, variants, and arrays"),
    })
}

impl Evaluator<'_, '_> {
    // -----------------------------------------------------------------------------------------
    // Dropping
    // -----------------------------------------------------------------------------------------

    /// Drops `value`: runs its type's `drop`, if it has a `Drop` impl, then drops its fields
    /// in order.
    pub(crate) fn drop_value(&mut self, value: Value, span: Span) -> EvalResult<()> {
        let tcx = self.tcx;
        let ty = tcx.type_of_value(&value);
        if !tcx.needs_drop(ty, span) {
            return Ok(());
        }
        let value = if tcx.has_drop_impl(ty, span) {
            // `drop` takes `&mut self`, so the value is put in memory for it, and read back
            // after, as `drop` may have changed it.
            let layout = tcx.layout_of(ty, span)?;
            let alloc =
                tcx.memory
                    .borrow_mut()
                    .allocate(layout.size, layout.align, true, AllocKind::Temp);
            let ptr = Pointer::new(alloc, 0);
            let result = self
                .write_value(ptr, ty, &value, span)
                .and_then(|()| self.call_drop(ty, ptr, span))
                .and_then(|()| self.read_value(ptr, ty, span));
            tcx.memory.borrow_mut().free(alloc);
            result?
        } else {
            value
        };
        if let Value::Struct(_, fields)
        | Value::Tuple(fields)
        | Value::Variant(_, _, fields)
        | Value::Array(_, fields) = value
        {
            for field in fields {
                self.drop_value(field, span)?;
            }
        }
        Ok(())
    }

    /// Drops the `ty` in memory at `ptr`, less the parts moved out of it, which are
    /// uninitialized.
    pub(crate) fn drop_mem(&mut self, ptr: Pointer, ty: Ty, span: Span) -> EvalResult<()> {
        let tcx = self.tcx;
        if !tcx.needs_drop(ty, span) {
            return Ok(());
        }
        let layout = tcx.layout_of(ty, span)?;
        if layout.size > 0 && !tcx.memory.borrow().any_init(ptr, layout.size) {
            return Ok(());
        }
        if tcx.has_drop_impl(ty, span) {
            self.call_drop(ty, ptr, span)?;
        }
        match tcx.kind(ty) {
            TyKind::Tuple(tys) => {
                for (&ty, &offset) in tys.iter().zip(&layout.field_offsets) {
                    self.drop_mem(ptr.offset_by(offset), ty, span)?;
                }
            }
            TyKind::Array(elem, len) => {
                let size = tcx.layout_of(elem, span)?.size;
                for i in 0..len {
                    self.drop_mem(ptr.offset_by(i * size), elem, span)?;
                }
            }
            TyKind::Adt(_) => match &*tcx.adt_fields(ty, span)? {
                AdtFields::Struct(fields) => {
                    for (field, &offset) in fields.iter().zip(&layout.field_offsets) {
                        self.drop_mem(ptr.offset_by(offset), field.ty, span)?;
                    }
                }
                AdtFields::Enum(info) => {
                    let index = self.read_variant(ptr, ty, info, span)?;
                    for (field, &offset) in info.variants[index]
                        .fields
                        .iter()
                        .zip(&layout.variant_offsets[index])
                    {
                        self.drop_mem(ptr.offset_by(offset), field.ty, span)?;
                    }
                }
            },
            _ => {}
        }
        Ok(())
    }

    /// Runs the `drop` of `ty`'s `Drop` impl on the `ty` at `ptr`.
    fn call_drop(&mut self, ty: Ty, ptr: Pointer, span: Span) -> EvalResult<()> {
        let tcx = self.tcx;
        let Some(inst) = tcx.drop_method(ty, span)? else {
            return Ok(());
        };
        let receiver = Value::Ptr(tcx.intern(TyKind::Ref(Mutability::Mut, ty)), ptr, None);
        self.call_mir(inst, vec![receiver], span)?;
        Ok(())
    }

    // -----------------------------------------------------------------------------------------
    // Moving
    // -----------------------------------------------------------------------------------------

    /// Checks that the `ty` at `place`, which is behind a reference or pointer, can be moved
    /// out: it can't.
    pub(crate) fn move_out(&mut self, place: &Place, ty: Ty, span: Span) -> EvalResult<()> {
        let behind = match place.access {
            Access::Ref(Mutability::Const) => "a `&` reference",
            Access::Ref(Mutability::Mut) => "a `&mut` reference",
            Access::Ptr(_) => "a pointer",
        };
        Err(self.report(
            Diag::error(format!("cannot move out of a value behind {behind}"))
                .code("E0507")
                .primary(
                    span,
                    format!(
                        "move occurs because the value has type `{}`, which doesn't implement `Copy`",
                        self.ty_str(ty)
                    ),
                )
                .note("moving it would leave it without a value while something else still has it"),
        ))
    }

    /// Checks that moving the part of `value` at `path` out of it leaves no `drop` without
    /// all of what it needs: none of what it's in may have a `Drop` impl.
    pub(crate) fn check_move_out_of_drop(
        &self,
        value: &Value,
        path: &[usize],
        span: Span,
    ) -> EvalResult<()> {
        let tcx = self.tcx;
        let tys: Vec<Ty> = (0..=path.len())
            .map(|n| tcx.type_of_value(value_at(value, &path[..n])))
            .collect();
        let (&part, outer) = tys.split_last().expect("there's what's moved");
        let Some(&ty) = outer.iter().find(|&&ty| tcx.has_drop_impl(ty, span)) else {
            return Ok(());
        };
        Err(self.report(
            Diag::error(format!(
                "cannot move out of type `{}`, which implements the `Drop` trait",
                self.ty_str(ty)
            ))
            .code("E0509")
            .primary(
                span,
                format!(
                    "move occurs because the value has type `{}`, which doesn't implement `Copy`",
                    self.ty_str(part)
                ),
            )
            .note("its `drop` needs all of it, so no part can be moved out"),
        ))
    }
}
