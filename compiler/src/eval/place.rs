//! Places: what a reference or pointer points to, for patterns to look through.

use crate::{
    ast::{Ident, Mutability},
    diagnostics::Diag,
    eval::{EvalResult, Evaluator, Pointer, Value},
    span::Span,
    ty::{Ty, TyKind},
};

/// The index `name` names in a tuple of `len` elements: `0` for `t.0`.
pub(crate) fn tuple_index(name: Ident, len: usize) -> Option<usize> {
    name.symbol
        .as_str()
        .parse::<usize>()
        .ok()
        .filter(|&i| i < len)
}

/// A `ty` in memory, reached through a reference or pointer.
#[derive(Clone)]
pub(crate) struct Place {
    pub(crate) ptr: Pointer,
    pub(crate) ty: Ty,
    /// The length, for a slice or `str`.
    pub(crate) meta: Option<u64>,
    /// How it was reached, which decides whether it can be written to.
    pub(crate) access: Access,
}

/// How a place in memory was reached.
#[derive(Clone, Copy)]
pub(crate) enum Access {
    /// Through a reference.
    Ref(Mutability),
    /// Through a raw pointer.
    Ptr(Mutability),
}

impl Evaluator<'_, '_> {
    /// The place `value` points to: `*value`, or with `raw`, `value->*`.
    pub(crate) fn deref_value(&mut self, value: Value, raw: bool, span: Span) -> EvalResult<Place> {
        let tcx = self.tcx;
        match value {
            Value::Ptr(ty, ptr, meta) => {
                let (access, pointee) = match tcx.kind(ty) {
                    TyKind::Ref(m, pointee) => (Access::Ref(m), pointee),
                    TyKind::Ptr(m, pointee) => {
                        if !raw {
                            return Err(self.report(
                                Diag::error(format!(
                                    "`*` can't dereference the raw pointer type `{}`",
                                    self.ty_str(ty)
                                ))
                                .primary(span, "")
                                .help("use `->*` (or `->field`) for raw pointers"),
                            ));
                        }
                        (Access::Ptr(m), pointee)
                    }
                    _ => unreachable!("pointer values have pointer types"),
                };
                Ok(Place {
                    ptr,
                    ty: pointee,
                    meta,
                    access,
                })
            }
            Value::Str(s) => {
                let alloc = tcx.memory.borrow_mut().str_alloc(s);
                Ok(Place {
                    ptr: Pointer::new(alloc, 0),
                    ty: tcx.types.str,
                    meta: Some(s.as_str().len() as u64),
                    access: Access::Ref(Mutability::Const),
                })
            }
            other => Err(self.report(
                Diag::error(format!(
                    "type `{}` cannot be dereferenced",
                    self.ty_str(tcx.type_of_value(&other))
                ))
                .code("E0614")
                .primary(span, ""),
            )),
        }
    }

    /// The value at `place`.
    pub(crate) fn read_place(&mut self, place: &Place, span: Span) -> EvalResult {
        self.read_value(place.ptr, place.ty, span)
    }

    /// `&place` or `&mut place`.
    pub(crate) fn address_of(&mut self, place: Place, m: Mutability, span: Span) -> EvalResult {
        let tcx = self.tcx;
        if m == Mutability::Mut {
            let diag = match place.access {
                Access::Ref(Mutability::Const) => {
                    Diag::error("cannot borrow data behind a `&` reference as mutable")
                }
                Access::Ptr(Mutability::Const) => {
                    Diag::error("cannot borrow data behind a read-only `*` pointer as mutable")
                }
                Access::Ref(Mutability::Mut) | Access::Ptr(Mutability::Mut) => {
                    return Ok(Value::Ptr(
                        tcx.intern(TyKind::Ref(m, place.ty)),
                        place.ptr,
                        place.meta,
                    ));
                }
            };
            return Err(self.report(diag.code("E0596").primary(span, "cannot borrow as mutable")));
        }
        Ok(Value::Ptr(
            tcx.intern(TyKind::Ref(m, place.ty)),
            place.ptr,
            place.meta,
        ))
    }
}
