//! Values in memory: writing a value as the bytes it has at run time, and reading it back.
//!
//! Integers are little-endian two's complement, filling their whole storage: a `u3` is one
//! byte, sign- or zero-extended. A pointer is its offset, with a relocation saying what
//! it points into; a pointer to a slice or `str` is followed by its length. Struct and enum
//! padding is left uninitialized. An enum is the variant's fields, where
//! [`Layout::variant_offsets`](crate::tcx::Layout) says, and its tag (the discriminant), or
//! with no tag, the value standing for the variant in the niche it uses (see
//! [`TagEncoding`]).

use num_bigint::{BigInt, Sign};

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{
        AllocId, AllocKind, EvalResult, Evaluator, MemError, Pointer, Value, meta_vtable,
        vtable_meta,
    },
    hir::DefId,
    span::Span,
    tcx::{AdtFields, EnumInfo, TagEncoding},
    ty::{Instance, Ty, TyKind},
};

/// `n` as `size` bytes of little-endian two's complement. `n` must fit.
fn int_bytes(n: &BigInt, size: u64) -> Vec<u8> {
    let mut bytes = n.to_signed_bytes_le();
    let fill = if n.sign() == Sign::Minus { 0xff } else { 0 };
    bytes.resize(size as usize, fill);
    bytes
}

impl Evaluator<'_, '_> {
    /// Writes `value`, of type `ty`, at `ptr`.
    pub(crate) fn write_value(
        &mut self,
        ptr: Pointer,
        ty: Ty,
        value: &Value,
        span: Span,
    ) -> EvalResult<()> {
        let tcx = self.tcx;
        let layout = tcx.layout_of(ty, span)?;
        let result = match (tcx.kind(ty), value) {
            (TyKind::Pattern(base, _), _) => return self.write_value(ptr, base, value, span),
            (TyKind::FnDef(_), _) => Ok(()),
            (TyKind::Tuple(tys), Value::Tuple(values)) => {
                self.mem(tcx.memory.borrow_mut().write_uninit(ptr, layout.size), span)?;
                for ((&ty, value), offset) in tys.iter().zip(values).zip(&layout.field_offsets) {
                    self.write_value(ptr.offset_by(*offset), ty, value, span)?;
                }
                Ok(())
            }
            (TyKind::Bool, Value::Bool(b)) => {
                tcx.memory.borrow_mut().write_bytes(ptr, &[u8::from(*b)], 1)
            }
            (TyKind::Char, Value::Char(c)) => {
                tcx.memory
                    .borrow_mut()
                    .write_bytes(ptr, &u32::from(*c).to_le_bytes(), layout.align)
            }
            (TyKind::Int(_), Value::Int(_, n)) => {
                tcx.memory
                    .borrow_mut()
                    .write_bytes(ptr, &int_bytes(n, layout.size), layout.align)
            }
            (TyKind::Float(_), Value::Float(_, bits)) => {
                let bytes = &bits.to_le_bytes()[..layout.size as usize];
                tcx.memory
                    .borrow_mut()
                    .write_bytes(ptr, bytes, layout.align)
            }
            (TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee), Value::Ptr(_, target, meta)) => {
                let mut mem = tcx.memory.borrow_mut();
                mem.write_ptr(ptr, *target).and_then(|()| match meta {
                    Some(len) if self.is_fat(pointee) => mem.write_bytes(
                        ptr.offset_by(layout.size / 2),
                        &len.to_le_bytes(),
                        layout.align,
                    ),
                    // A pointer to the vtable.
                    Some(meta) if matches!(tcx.kind(pointee), TyKind::Dyn(_)) => mem.write_ptr(
                        ptr.offset_by(layout.size / 2),
                        Pointer::new(meta_vtable(*meta), 0),
                    ),
                    _ => Ok(()),
                })
            }
            (TyKind::Ref(_, pointee), Value::Str(s)) if pointee == tcx.types.str => {
                let mut mem = tcx.memory.borrow_mut();
                let alloc = mem.str_alloc(*s);
                let len = s.as_str().len() as u64;
                mem.write_ptr(ptr, Pointer::new(alloc, 0)).and_then(|()| {
                    mem.write_bytes(
                        ptr.offset_by(layout.size / 2),
                        &len.to_le_bytes(),
                        layout.align,
                    )
                })
            }
            (TyKind::Array(elem, _), Value::Array(_, values)) => {
                let size = tcx.layout_of(elem, span)?.size;
                for (i, value) in values.iter().enumerate() {
                    self.write_value(ptr.offset_by(i as u64 * size), elem, value, span)?;
                }
                Ok(())
            }
            (TyKind::Adt(_), Value::Struct(_, values)) => {
                self.mem(tcx.memory.borrow_mut().write_uninit(ptr, layout.size), span)?;
                let fields = tcx.adt_fields(ty, span)?;
                let fields = fields
                    .struct_fields()
                    .expect("struct values are of structs");
                for ((field, value), offset) in fields.iter().zip(values).zip(&layout.field_offsets)
                {
                    self.write_value(ptr.offset_by(*offset), field.ty, value, span)?;
                }
                Ok(())
            }
            (TyKind::Adt(_), Value::Variant(_, index, values)) => {
                self.mem(tcx.memory.borrow_mut().write_uninit(ptr, layout.size), span)?;
                let adt = tcx.adt_fields(ty, span)?;
                let info = adt.enum_info().expect("variant values are of enums");
                let variant = &info.variants[*index as usize];
                let offsets = &layout.variant_offsets[*index as usize];
                for ((field, value), offset) in variant.fields.iter().zip(values).zip(offsets) {
                    self.write_value(ptr.offset_by(*offset), field.ty, value, span)?;
                }
                // Then which variant it is, which may be stored in a field's niche.
                match &layout.tag {
                    TagEncoding::Direct => {
                        let tag = tcx.int_layout(info.repr);
                        tcx.memory.borrow_mut().write_bytes(
                            ptr,
                            &int_bytes(&variant.discr, tag.size),
                            tag.align,
                        )
                    }
                    TagEncoding::Niche { dataful, .. } if *dataful == *index => Ok(()),
                    TagEncoding::Niche {
                        dataful,
                        niche,
                        first,
                    } => {
                        let rank = u128::from(*index - u32::from(*index > *dataful));
                        let value = first.wrapping_add(rank) & niche.mask();
                        let bytes = &value.to_le_bytes()[..niche.size as usize];
                        tcx.memory.borrow_mut().write_bytes(
                            ptr.offset_by(niche.offset),
                            bytes,
                            niche.size,
                        )
                    }
                }
            }
            (TyKind::FnPtr(_), Value::Fn(inst)) => {
                let mut mem = tcx.memory.borrow_mut();
                let alloc = mem.fn_alloc(inst);
                mem.write_ptr(ptr, Pointer::new(alloc, 0))
            }
            _ => return Err(self.mismatch(span, ty, value)),
        };
        self.mem(result, span)
    }

    /// Whether a pointer to `pointee` carries a length.
    fn is_fat(&self, pointee: Ty) -> bool {
        matches!(self.tcx.kind(pointee), TyKind::Str | TyKind::Slice(_))
    }

    /// Reads a `ty` at `ptr`.
    pub(crate) fn read_value(&mut self, ptr: Pointer, ty: Ty, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let layout = tcx.layout_of(ty, span)?;
        let read_bytes =
            |this: &Self, ptr: Pointer, size: u64, align: u64| -> EvalResult<Vec<u8>> {
                let mem = tcx.memory.borrow();
                let bytes = mem.read_bytes(ptr, size, align).map(<[u8]>::to_vec);
                drop(mem);
                this.mem(bytes, span)
            };
        Ok(match tcx.kind(ty) {
            // A value of the base type, as it is everywhere while compiling, if it's one
            // the pattern matches.
            TyKind::Pattern(base, _) => {
                let value = self.read_value(ptr, base, span)?;
                if !tcx.pattern_type_has(ty, &value) {
                    return Err(self.error(
                        span,
                        format!(
                            "invalid value: `{}` isn't a `{}`",
                            self.value_str(&value),
                            self.ty_str(ty)
                        ),
                        "",
                    ));
                }
                value
            }
            TyKind::Tuple(tys) => {
                let mut values = Vec::with_capacity(tys.len());
                for (&ty, offset) in tys.iter().zip(&layout.field_offsets) {
                    values.push(self.read_value(ptr.offset_by(*offset), ty, span)?);
                }
                Value::Tuple(values)
            }
            TyKind::Never => {
                return Err(self.error(span, "read a value of type `!`, which has no values", ""));
            }
            TyKind::FnDef(inst) => Value::Fn(inst),
            TyKind::Bool => match read_bytes(self, ptr, 1, 1)?[0] {
                0 => Value::Bool(false),
                1 => Value::Bool(true),
                b => {
                    return Err(self.error(
                        span,
                        format!("invalid value: `{b}` isn't a `bool`"),
                        "",
                    ));
                }
            },
            TyKind::Char => {
                let bytes = read_bytes(self, ptr, 4, layout.align)?;
                let n = u32::from_le_bytes(bytes.try_into().expect("read 4 bytes"));
                match char::from_u32(n) {
                    Some(c) => Value::Char(c),
                    None => {
                        return Err(self.error(
                            span,
                            format!("invalid value: `{n:#x}` isn't a `char`"),
                            "",
                        ));
                    }
                }
            }
            TyKind::Int(int) => {
                let bytes = read_bytes(self, ptr, layout.size, layout.align)?;
                Value::Int(
                    ty,
                    self.wrap(int, BigInt::from_bytes_le(Sign::Plus, &bytes)),
                )
            }
            // Every bit pattern is a float, NaNs included.
            TyKind::Float(f) => {
                let bytes = read_bytes(self, ptr, layout.size, layout.align)?;
                let mut buf = [0u8; 16];
                buf[..bytes.len()].copy_from_slice(&bytes);
                Value::Float(f, u128::from_le_bytes(buf))
            }
            TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) => {
                let target = self.mem(tcx.memory.borrow().read_ptr(ptr), span)?;
                let meta = if self.is_fat(pointee) {
                    let bytes = read_bytes(
                        self,
                        ptr.offset_by(layout.size / 2),
                        layout.size / 2,
                        layout.align,
                    )?;
                    Some(u64::from_le_bytes(bytes.try_into().expect("read 8 bytes")))
                } else if let TyKind::Dyn(_) = tcx.kind(pointee) {
                    let vtable = self.mem(
                        tcx.memory.borrow().read_ptr(ptr.offset_by(layout.size / 2)),
                        span,
                    )?;
                    match vtable.alloc {
                        Some(alloc)
                            if vtable.offset == 0
                                && tcx.memory.borrow().vtable_at(alloc).is_some() =>
                        {
                            Some(vtable_meta(alloc))
                        }
                        _ => {
                            let msg = format!(
                                "this `{}` doesn't point to a vtable",
                                tcx.ty_to_string(ty)
                            );
                            return Err(self.error(span, msg, ""));
                        }
                    }
                } else {
                    None
                };
                // A whole string literal reads back as one.
                if ty == tcx.types.str_ref
                    && let Some(alloc) = target.alloc
                    && let AllocKind::Str(s) = tcx.memory.borrow().get(alloc).kind
                    && target.offset == 0
                    && meta == Some(s.as_str().len() as u64)
                {
                    return Ok(Value::Str(s));
                }
                Value::Ptr(ty, target, meta)
            }
            TyKind::Array(elem, len) => {
                let size = tcx.layout_of(elem, span)?.size;
                let mut values = Vec::with_capacity(len as usize);
                for i in 0..len {
                    values.push(self.read_value(ptr.offset_by(i * size), elem, span)?);
                }
                Value::Array(elem, values)
            }
            TyKind::Adt(_) => match &*tcx.adt_fields(ty, span)? {
                AdtFields::Struct(fields) => {
                    let mut values = Vec::with_capacity(fields.len());
                    for (field, offset) in fields.iter().zip(&layout.field_offsets) {
                        values.push(self.read_value(ptr.offset_by(*offset), field.ty, span)?);
                    }
                    Value::Struct(ty, values)
                }
                AdtFields::Enum(info) => {
                    let index = self.read_variant(ptr, ty, info, span)?;
                    let variant = &info.variants[index];
                    let mut values = Vec::with_capacity(variant.fields.len());
                    for (field, offset) in variant.fields.iter().zip(&layout.variant_offsets[index])
                    {
                        values.push(self.read_value(ptr.offset_by(*offset), field.ty, span)?);
                    }
                    Value::Variant(ty, index as u32, values)
                }
            },
            TyKind::FnPtr(_) => {
                let target = self.mem(tcx.memory.borrow().read_ptr(ptr), span)?;
                match tcx.memory.borrow().fn_at(target) {
                    Some(inst) => Value::Fn(inst.clone()),
                    None => {
                        return Err(self.error(
                            span,
                            "this function pointer doesn't point to a function while compiling",
                            "",
                        ));
                    }
                }
            }
            _ => unreachable!("`layout_of` fails for types that can't be in memory"),
        })
    }

    /// Which variant the enum `ty` (described by `info`) at `ptr` is: the index of the one
    /// whose discriminant its tag holds, or that its niche says.
    pub(crate) fn read_variant(
        &mut self,
        ptr: Pointer,
        ty: Ty,
        info: &EnumInfo,
        span: Span,
    ) -> EvalResult<usize> {
        let tcx = self.tcx;
        let layout = tcx.layout_of(ty, span)?;
        if let TagEncoding::Niche {
            dataful,
            niche,
            first,
        } = &layout.tag
        {
            let at = ptr.offset_by(niche.offset);
            let ptr_size = u64::from(tcx.target.ptr_bits / 8);
            // A pointer stored there points to something, so it's never one of the values.
            let raw = if niche.size == ptr_size {
                match self.mem(tcx.memory.borrow().read_ptr(at), span)? {
                    Pointer { alloc: Some(_), .. } => return Ok(*dataful as usize),
                    p => u128::from(p.offset),
                }
            } else {
                let bytes = self.mem(
                    tcx.memory
                        .borrow()
                        .read_bytes(at, niche.size, niche.size)
                        .map(<[u8]>::to_vec),
                    span,
                )?;
                let mut word = [0; 16];
                word[..bytes.len()].copy_from_slice(&bytes);
                u128::from_le_bytes(word)
            };
            let rank = raw.wrapping_sub(*first) & niche.mask();
            let others = info.variants.len() as u128 - 1;
            return Ok(if rank < others {
                let rank = rank as usize;
                rank + usize::from(rank >= *dataful as usize)
            } else {
                *dataful as usize
            });
        }
        let tag = tcx.int_layout(info.repr);
        let bytes = self.mem(
            tcx.memory
                .borrow()
                .read_bytes(ptr, tag.size, tag.align)
                .map(<[u8]>::to_vec),
            span,
        )?;
        let discr = self.wrap(info.repr, BigInt::from_bytes_le(Sign::Plus, &bytes));
        match info.variants.iter().position(|v| v.discr == discr) {
            Some(index) => Ok(index),
            None => Err(self.error(
                span,
                format!(
                    "invalid value: `{discr}` isn't a discriminant of `{}`",
                    self.ty_str(ty)
                ),
                "",
            )),
        }
    }

    /// The read-only allocation holding global `def`'s value, made the first time its
    /// address is taken.
    pub(crate) fn global_alloc(&mut self, def: DefId, span: Span) -> EvalResult<AllocId> {
        let tcx = self.tcx;
        if let Some(&alloc) = tcx.memory.borrow().globals.get(&def) {
            return Ok(alloc);
        }
        let value = tcx.eval_def(def, span)?;
        let ty = tcx.global_ty(def, span)?;
        let layout = tcx.layout_of(ty, span)?;
        // `#[align(N)]` on the `static` itself.
        let align = layout.align.max(tcx.align_attr(def).unwrap_or(1));
        let alloc =
            tcx.memory
                .borrow_mut()
                .allocate(layout.size, align, true, AllocKind::Global(def));
        self.write_value(Pointer::new(alloc, 0), ty, &value, span)?;
        let mut mem = tcx.memory.borrow_mut();
        mem.get_mut(alloc).mutable = false;
        mem.globals.insert(def, alloc);
        Ok(alloc)
    }

    /// Keeps the memory `value` points to, now that it's the value of `inst`, a global or
    /// a [`ConstExpr`](crate::ty::ConstExpr): it'll be emitted with it. It becomes
    /// read-only while compiling. A pointer to memory that no longer exists is an error.
    pub(crate) fn intern(&mut self, value: &Value, inst: &Instance, span: Span) -> EvalResult<()> {
        let tcx = self.tcx;
        let def = inst.def;
        let whose = tcx.describe_instance(inst);
        let mut roots = vec![];
        collect_allocs(value, &mut roots);
        let reachable = tcx.memory.borrow().reachable(roots);
        for alloc in reachable {
            let (live, kind) = {
                let mem = tcx.memory.borrow();
                (mem.get(alloc).live, mem.get(alloc).kind)
            };
            if !live {
                let name = tcx.alloc_name(alloc);
                let mut diag = Diag::error(format!(
                    "the value of {whose} points to `{name}`, which no longer exists"
                ))
                .primary(span, "");
                if let AllocKind::Local { func, .. } = kind {
                    diag = diag.note(match tcx.hir.def(func).kind {
                        _ if inst.expr.is_some() && func == def => {
                            format!("`{name}` was a local variable of {whose}, which has been worked out")
                        }
                        crate::hir::DefKind::Fn(_) => {
                            format!("`{name}` was a local variable of `{}`, which has returned", tcx.def_name(func))
                        }
                        _ => format!("`{name}` was a local variable of `{}`'s value, which has been worked out", tcx.def_name(func)),
                    });
                }
                return Err(self.report(diag));
            }
            if matches!(kind, AllocKind::Local { .. } | AllocKind::Temp) {
                {
                    let mut mem = tcx.memory.borrow_mut();
                    let a = mem.get_mut(alloc);
                    a.kind = AllocKind::Interned(def);
                    a.mutable = false;
                }
                for frame in &mut self.frames {
                    frame.allocs.retain(|&a| a != alloc);
                }
            }
        }
        Ok(())
    }

    /// Turns a memory error into a diagnostic.
    pub(crate) fn mem<T>(&self, result: Result<T, MemError>, span: Span) -> EvalResult<T> {
        result.map_err(|err| self.mem_error(err, span))
    }

    fn mem_error(&self, err: MemError, span: Span) -> ErrorReported {
        let tcx = self.tcx;
        let diag = match err {
            MemError::NoAlloc(0) => Diag::error("null pointer dereference").primary(span, ""),
            MemError::NoAlloc(addr) => Diag::error(format!("address {addr:#x} can't be accessed while compiling"))
                .primary(span, "")
                .note("a pointer made from an integer only points to memory at run time"),
            MemError::Dead(alloc) => {
                let name = tcx.alloc_name(alloc);
                let mut diag = Diag::error(format!("dangling pointer: `{name}` no longer exists")).primary(span, "");
                if let AllocKind::Local { func, .. } = tcx.memory.borrow().get(alloc).kind {
                    diag = diag.note(format!(
                        "`{name}` was a local variable of `{}`, which has returned",
                        tcx.def_name(func)
                    ));
                }
                diag
            }
            MemError::OutOfBounds { alloc, offset, size } => {
                let alloc_size = tcx.memory.borrow().get(alloc).size();
                Diag::error("out-of-bounds pointer use")
                    .primary(span, "")
                    .note(format!(
                        "this accesses {size} bytes at offset {offset} of `{}`, which is {alloc_size} bytes",
                        tcx.alloc_name(alloc)
                    ))
            }
            MemError::Misaligned { alloc, offset, align } => Diag::error("misaligned pointer use")
                .primary(span, "")
                .note(format!(
                    "this needs {align}-byte alignment, but points to offset {offset} of `{}`, aligned to {}",
                    tcx.alloc_name(alloc),
                    tcx.memory.borrow().get(alloc).align
                )),
            MemError::ReadOnly(alloc) => match tcx.memory.borrow().get(alloc).kind {
                AllocKind::Global(def) => Diag::error(format!("can't modify static `{}` while compiling", tcx.def_name(def)))
                    .primary(span, "")
                    .note("statics get their first value while compiling, and change only at run time"),
                AllocKind::Str(_) => Diag::error("can't modify a string literal").primary(span, ""),
                _ => Diag::error(format!("can't modify `{}` while compiling", tcx.alloc_name(alloc)))
                    .primary(span, "")
                    .note("memory a static points to is fixed once the static has its value"),
            },
            MemError::Uninit { alloc, offset } => Diag::error("reading uninitialized memory")
                .primary(span, "")
                .note(format!("byte {offset} of `{}` was never written", tcx.alloc_name(alloc))),
            MemError::PointerBytes { alloc, offset } => {
                Diag::error("can't read part of a pointer as plain bytes while compiling")
                    .primary(span, "")
                    .note(format!(
                        "offset {offset} of `{}` holds a pointer, whose address is only chosen when the program is linked",
                        tcx.alloc_name(alloc)
                    ))
            }
        };
        self.report(diag)
    }
}

/// The allocations pointers in `value` point into.
fn collect_allocs(value: &Value, out: &mut Vec<AllocId>) {
    match value {
        Value::Ptr(_, ptr, _) => out.extend(ptr.alloc),
        Value::Struct(_, values)
        | Value::Variant(_, _, values)
        | Value::Array(_, values)
        | Value::Tuple(values) => {
            for value in values {
                collect_allocs(value, out);
            }
        }
        _ => {}
    }
}
