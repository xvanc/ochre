//! Running a function's MIR while compiling.
//!
//! Each local lives in its own allocation, as it would on the stack at run time: it's made
//! when the local comes into scope ([`StorageLive`](StatementKind::StorageLive), or when
//! it's first used, for those without one) and freed when it goes out of scope or the
//! function returns, so a pointer to it that outlives it dangles. Values move in and out of
//! memory with [`write_value`](Evaluator::write_value) and
//! [`read_value`](Evaluator::read_value), so what's read through a pointer is what the
//! target would see.
//!
//! The checks the MIR spells out are what catch mistakes: an [`Assert`](TerminatorKind::Assert)
//! that fails is the error, with the message the HIR evaluator gives for the same mistake.
//! Arithmetic itself wraps, as the MIR says.

use std::collections::HashMap;

use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};

use crate::{
    ast::{BinOpKind, UnOpKind},
    diagnostics::{Diag, ErrorReported},
    eval::{
        AllocId, AllocKind, EvalResult, Evaluator, Frame, Pointer, Value, float, meta_vtable,
        ops::{compare, float_binop, is_comparison, values_equal},
        vtable_meta,
    },
    hir::{DefKind, IntTy},
    index::{Idx, IndexVec},
    mir::{
        AggregateKind, AssertMsg, BinOp, Body, Build, CastKind, Local, Operand, Place, Proj,
        RETURN_PLACE, Rvalue, START_BLOCK, StatementKind, TerminatorKind, UnOp,
    },
    span::Span,
    symbol::Symbol,
    tcx::TyCtxt,
    ty::{Instance, Opaque, Ty, TyKind},
};

/// A function's MIR as it runs: where each local is, if it's in scope.
struct MirFrame<'b> {
    body: &'b Body,
    locals: IndexVec<Local, Option<AllocId>>,
    /// The values of locals of types that only exist while compiling, like `type`, which
    /// have no layout to be in memory with.
    values: IndexVec<Local, Option<Value>>,
    /// The type each [opaque type](TyKind::Opaque) is, from its last
    /// [snapshot](StatementKind::Snapshot).
    opaques: HashMap<Opaque, Ty>,
}

impl MirFrame<'_> {
    /// `ty` with its opaque types replaced by the types they are now.
    fn subst(&self, tcx: &TyCtxt<'_>, ty: Ty) -> Ty {
        if self.opaques.is_empty() {
            return ty;
        }
        tcx.map_ty(ty, &mut |t| match tcx.kind(t) {
            TyKind::Opaque(opaque) => self.opaques.get(&opaque).copied(),
            _ => None,
        })
    }

    /// `value` with the opaque types in it replaced, as [`subst`](Self::subst) does.
    fn subst_value(&self, tcx: &TyCtxt<'_>, value: &Value) -> Value {
        if self.opaques.is_empty() {
            return value.clone();
        }
        tcx.map_value(value, &mut |t| match tcx.kind(t) {
            TyKind::Opaque(opaque) => self.opaques.get(&opaque).copied(),
            _ => None,
        })
    }
}

/// A [`Place`], worked out: in memory, or part of a local held as a value.
enum Loc {
    Mem(PlaceRef),
    Val(ValPlace),
}

/// Part of a local held as a value: the fields (or elements) to follow into it.
struct ValPlace {
    local: Local,
    path: Vec<usize>,
    ty: Ty,
    variant: Option<u32>,
}

/// The part of `value` at `path`.
fn value_at<'v>(value: &'v Value, path: &[usize]) -> &'v Value {
    path.iter().fold(value, |value, &i| match value {
        Value::Tuple(vs)
        | Value::Struct(_, vs)
        | Value::Variant(_, _, vs)
        | Value::Array(_, vs) => &vs[i],
        other => unreachable!("a field of `{other:?}`"),
    })
}

fn value_at_mut<'v>(value: &'v mut Value, path: &[usize]) -> &'v mut Value {
    path.iter().fold(value, |value, &i| match value {
        Value::Tuple(vs)
        | Value::Struct(_, vs)
        | Value::Variant(_, _, vs)
        | Value::Array(_, vs) => &mut vs[i],
        other => unreachable!("a field of `{other:?}`"),
    })
}

/// A [`Place`] in memory.
#[derive(Clone, Copy)]
struct PlaceRef {
    ptr: Pointer,
    ty: Ty,
    /// The length, for a slice or `str` reached through a pointer.
    meta: Option<u64>,
    /// After a [`Downcast`](Proj::Downcast), the variant whose fields come next.
    variant: Option<u32>,
}

/// The operator for [`ops`](super::ops)' helpers.
fn ast_op(op: BinOp) -> BinOpKind {
    match op {
        BinOp::Add => BinOpKind::Add,
        BinOp::Sub => BinOpKind::Sub,
        BinOp::Mul => BinOpKind::Mul,
        BinOp::Div => BinOpKind::Div,
        BinOp::Rem => BinOpKind::Rem,
        BinOp::BitAnd => BinOpKind::And,
        BinOp::BitOr => BinOpKind::Or,
        BinOp::BitXor => BinOpKind::Xor,
        BinOp::Shl => BinOpKind::Shl,
        BinOp::Shr => BinOpKind::Shr,
        BinOp::Eq => BinOpKind::Eq,
        BinOp::Ne => BinOpKind::Ne,
        BinOp::Lt => BinOpKind::Lt,
        BinOp::Le => BinOpKind::Le,
        BinOp::Gt => BinOpKind::Gt,
        BinOp::Ge => BinOpKind::Ge,
    }
}

impl Evaluator<'_, '_> {
    /// For a call of a trait's method on a `dyn` of it (see
    /// [`virtual_slot`](TyCtxt::virtual_slot)), the method of the type the vtable is for,
    /// with `self` pointing at the value as that type. Any other call stays as it is.
    fn devirtualize(
        &self,
        inst: Instance,
        mut args: Vec<Value>,
        span: Span,
    ) -> EvalResult<(Instance, Vec<Value>)> {
        let tcx = self.tcx;
        if tcx.virtual_slot(&inst).is_none() {
            return Ok((inst, args));
        }
        let Some(Value::Ptr(ptr_ty, ptr, Some(meta))) = args.first().cloned() else {
            unreachable!("a virtual call's `self` is a pointer to a `dyn`");
        };
        let Some((ty, tr)) = tcx.memory.borrow().vtable_at(meta_vtable(meta)).cloned() else {
            unreachable!("a pointer to a `dyn` points to a vtable");
        };
        let callee = tcx.virtual_callee(&inst, ty, &tr, span)?;
        let this = match tcx.kind(ptr_ty) {
            TyKind::Ref(m, _) => tcx.intern(TyKind::Ref(m, ty)),
            TyKind::Ptr(m, _) => tcx.intern(TyKind::Ptr(m, ty)),
            _ => unreachable!("a virtual call's `self` is a pointer"),
        };
        args[0] = Value::Ptr(this, ptr, None);
        Ok((callee, args))
    }

    /// Calls `inst`, a whole instance (as MIR names its callees: with its `const` arguments
    /// among its parameters), with the values of the other parameters, and runs its MIR.
    pub(crate) fn call_mir(&mut self, inst: Instance, args: Vec<Value>, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let (inst, args) = self.devirtualize(inst, args, span)?;
        let DefKind::Fn(f) = &tcx.hir.def(inst.def).kind else {
            unreachable!("only functions are called");
        };
        if f.body.is_none() {
            return Err(self.report(
                Diag::error(format!(
                    "`{}` can't be called while compiling: it has no body",
                    tcx.def_name(inst.def)
                ))
                .primary(span, "")
                .note("`extern` functions and trait method declarations can only be called at run time"),
            ));
        }
        self.check_depth(span)?;
        // One that only runs while compiling is specialised on all its arguments.
        let comptime_only = tcx.typeck(&inst, span)?.comptime_only;
        let (inst, args) = if !args.is_empty() && comptime_only {
            let generics: Vec<Value> = inst.generics.iter().cloned().chain(args).collect();
            (
                Instance {
                    generics: generics.into(),
                    ..inst
                },
                vec![],
            )
        } else {
            (inst, args)
        };
        self.frames.push(Frame::new(tcx, &inst, Some(span)));
        let result = (|| {
            self.check_where(f)?;
            let body = tcx.mir(&inst, span)?;
            self.run_mir(&body, args, span)
        })();
        self.pop_frame();
        result
    }

    /// Runs `body` in the innermost frame, which is its function's, with `args` as its
    /// arguments, and returns what it returns. Its locals' memory belongs to the frame, so
    /// it's freed when the frame ends.
    pub(crate) fn run_mir(&mut self, body: &Body, args: Vec<Value>, span: Span) -> EvalResult {
        let mut cx = MirFrame {
            body,
            locals: body.locals.iter().map(|_| None).collect(),
            values: body.locals.iter().map(|_| None).collect(),
            opaques: HashMap::new(),
        };
        for (i, value) in args.into_iter().enumerate() {
            let local = Local::new(i + 1);
            let loc = self.place(&mut cx, &Place::local(local), span)?;
            self.write(&mut cx, &loc, value, span)?;
        }
        let mut block = START_BLOCK;
        loop {
            let data = &body.blocks[block];
            for stmt in &data.stmts {
                self.step(stmt.span)?;
                match &stmt.kind {
                    StatementKind::Assign(place, rvalue) => {
                        self.assign(&mut cx, place, rvalue, stmt.span)?
                    }
                    StatementKind::StorageLive(local) => {
                        self.free_local(&mut cx, *local);
                        // One of an opaque type is made when it's first used, as its type may
                        // only be known from a snapshot taken after this.
                        if !self.is_value_local(&cx, *local)
                            && !self.tcx.has_opaque(body.locals[*local].ty)
                        {
                            self.local_ptr(&mut cx, *local, stmt.span)?;
                        }
                    }
                    StatementKind::StorageDead(local) => self.free_local(&mut cx, *local),
                    StatementKind::Snapshot(opaque, operand) => {
                        let value = self.operand(&mut cx, operand, stmt.span)?;
                        let Some(ty) = self.as_type(&value) else {
                            unreachable!("an opaque type is a snapshot of a type, not `{value:?}`");
                        };
                        cx.opaques.insert(*opaque, ty);
                    }
                }
            }
            let term = &data.terminator;
            let span = term.span;
            self.step(span)?;
            block = match &term.kind {
                TerminatorKind::Goto(target) => *target,
                TerminatorKind::SwitchInt {
                    discr,
                    targets,
                    otherwise,
                } => {
                    let n = match self.operand(&mut cx, discr, span)? {
                        Value::Int(_, n) => n,
                        Value::Bool(b) => BigInt::from(u8::from(b)),
                        Value::Char(c) => BigInt::from(u32::from(c)),
                        other => unreachable!("switching on `{other:?}`"),
                    };
                    targets
                        .iter()
                        .find(|(value, _)| *value == n)
                        .map_or(*otherwise, |&(_, target)| target)
                }
                TerminatorKind::Return => {
                    let loc = self.place(&mut cx, &Place::local(RETURN_PLACE), span)?;
                    return self.read(&cx, &loc, span);
                }
                TerminatorKind::Unreachable => {
                    return Err(self.error(span, "entered unreachable code", ""));
                }
                TerminatorKind::Call {
                    func,
                    args,
                    dest,
                    target,
                } => {
                    let func = self.operand(&mut cx, func, span)?;
                    let args = args
                        .iter()
                        .map(|arg| self.operand(&mut cx, arg, span))
                        .collect::<EvalResult<Vec<_>>>()?;
                    let value = match func {
                        Value::Fn(inst) => self.call_mir(inst, args, span)?,
                        Value::Builtin(name) => self.mir_builtin(name, args, span)?,
                        other => {
                            return Err(self.error(
                                span,
                                format!(
                                    "`{}` can't be called while compiling yet",
                                    self.value_str(&other)
                                ),
                                "",
                            ));
                        }
                    };
                    let Some(target) = target else {
                        return Err(self.error(span, "a function returning `!` returned", ""));
                    };
                    let dest = self.place(&mut cx, dest, span)?;
                    self.write(&mut cx, &dest, value, span)?;
                    *target
                }
                TerminatorKind::Assert {
                    cond,
                    expected,
                    msg,
                    target,
                } => {
                    let Value::Bool(cond) = self.operand(&mut cx, cond, span)? else {
                        unreachable!("an assertion's condition is a `bool`");
                    };
                    if cond != *expected {
                        return Err(self.assert_failed(&mut cx, msg, span));
                    }
                    *target
                }
                TerminatorKind::Drop { place, target } => {
                    // Values that only exist while compiling have nothing to drop.
                    if let Loc::Mem(place) = self.place(&mut cx, place, span)? {
                        self.drop_mem(place.ptr, place.ty, span)?;
                    }
                    *target
                }
            };
        }
    }

    /// Where `local` is, making its allocation if it has none yet.
    fn local_ptr(
        &mut self,
        cx: &mut MirFrame<'_>,
        local: Local,
        span: Span,
    ) -> EvalResult<Pointer> {
        if let Some(alloc) = cx.locals[local] {
            return Ok(Pointer::new(alloc, 0));
        }
        let tcx = self.tcx;
        let decl = &cx.body.locals[local];
        let layout = tcx.layout_of(cx.subst(tcx, decl.ty), span)?;
        let kind = match decl.var {
            Some(var) => AllocKind::Local {
                name: var.name,
                func: cx.body.inst.def,
            },
            None => AllocKind::Temp,
        };
        let alloc = tcx
            .memory
            .borrow_mut()
            .allocate(layout.size, layout.align, true, kind);
        self.frame().allocs.push(alloc);
        cx.locals[local] = Some(alloc);
        Ok(Pointer::new(alloc, 0))
    }

    /// Ends `local`'s scope: pointers to it dangle from here on.
    fn free_local(&mut self, cx: &mut MirFrame<'_>, local: Local) {
        cx.values[local] = None;
        if let Some(alloc) = cx.locals[local].take() {
            self.tcx.memory.borrow_mut().free(alloc);
        }
    }

    /// Whether `local` is held as a value rather than in memory.
    fn is_value_local(&self, cx: &MirFrame<'_>, local: Local) -> bool {
        self.tcx
            .is_comptime_only(cx.subst(self.tcx, cx.body.locals[local].ty))
    }

    fn place(&mut self, cx: &mut MirFrame<'_>, place: &Place, span: Span) -> EvalResult<Loc> {
        let tcx = self.tcx;
        let ty = cx.subst(tcx, cx.body.locals[place.local].ty);
        let mut projections = place.projection.iter();
        let mut p = if self.is_value_local(cx, place.local) {
            // Followed as a value until it reaches through a pointer.
            let mut v = ValPlace {
                local: place.local,
                path: vec![],
                ty,
                variant: None,
            };
            loop {
                match projections.next() {
                    None => return Ok(Loc::Val(v)),
                    Some(&Proj::Field(index, ty)) => {
                        v.path.push(index as usize);
                        v.ty = cx.subst(tcx, ty);
                        v.variant = None;
                    }
                    Some(&Proj::Downcast(variant)) => v.variant = Some(variant),
                    Some(Proj::DynField(..) | Proj::DynConst(..)) => {
                        unreachable!("a `dyn` is only reached through a pointer")
                    }
                    Some(&Proj::Index(local)) => {
                        let index = self.read_index(cx, local, span)?;
                        let TyKind::Array(elem, _) = tcx.kind(v.ty) else {
                            unreachable!("indexing a `{}`", tcx.ty_to_string(v.ty));
                        };
                        v.path.push(index as usize);
                        v.ty = elem;
                    }
                    Some(Proj::Deref) => {
                        let (TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee)) = tcx.kind(v.ty)
                        else {
                            unreachable!("dereferencing a `{}`", tcx.ty_to_string(v.ty));
                        };
                        let value = self.read(cx, &Loc::Val(v), span)?;
                        let (ptr, meta) = self.pointer_parts(&value);
                        break PlaceRef {
                            ptr,
                            ty: pointee,
                            meta,
                            variant: None,
                        };
                    }
                }
            }
        } else {
            PlaceRef {
                ptr: self.local_ptr(cx, place.local, span)?,
                ty,
                meta: None,
                variant: None,
            }
        };
        for proj in projections {
            p = match *proj {
                Proj::Deref => {
                    let (TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee)) = tcx.kind(p.ty) else {
                        unreachable!("dereferencing a `{}`", tcx.ty_to_string(p.ty));
                    };
                    let value = self.read_value(p.ptr, p.ty, span)?;
                    let (ptr, meta) = self.pointer_parts(&value);
                    PlaceRef {
                        ptr,
                        ty: pointee,
                        meta,
                        variant: None,
                    }
                }
                Proj::Field(index, ty) => {
                    let layout = tcx.layout_of(p.ty, span)?;
                    let offset = match p.variant {
                        Some(variant) => layout.variant_offsets[variant as usize][index as usize],
                        None => layout.field_offsets[index as usize],
                    };
                    PlaceRef {
                        ptr: p.ptr.offset_by(offset),
                        ty: cx.subst(tcx, ty),
                        meta: None,
                        variant: None,
                    }
                }
                Proj::Downcast(variant) => PlaceRef {
                    variant: Some(variant),
                    ..p
                },
                // At the offset the vtable holds, for the type it's of.
                Proj::DynField(ref slot, ty) => {
                    let meta = p.meta.expect("a `dyn` place has a vtable");
                    let (value_ty, tr) = tcx
                        .memory
                        .borrow()
                        .vtable_at(meta_vtable(meta))
                        .cloned()
                        .expect("a vtable");
                    let offset = tcx.dyn_field_offset(value_ty, &tr, slot, span)?;
                    PlaceRef {
                        ptr: p.ptr.offset_by(offset),
                        ty: cx.subst(tcx, ty),
                        meta: None,
                        variant: None,
                    }
                }
                // The impl's value, for the type the vtable is of, put in read-only memory
                // that lasts as long as the frame (or, if the frame's value points to it, as
                // long as that).
                Proj::DynConst(ref slot, _) => {
                    let meta = p.meta.expect("a `dyn` place has a vtable");
                    let (value_ty, tr) = tcx
                        .memory
                        .borrow()
                        .vtable_at(meta_vtable(meta))
                        .cloned()
                        .expect("a vtable");
                    let (value, ty) = tcx.dyn_const_value(value_ty, &tr, slot, span)?;
                    let layout = tcx.layout_of(ty, span)?;
                    let alloc = tcx.memory.borrow_mut().allocate(
                        layout.size,
                        layout.align,
                        true,
                        AllocKind::Temp,
                    );
                    self.frame().allocs.push(alloc);
                    let ptr = Pointer::new(alloc, 0);
                    self.write_value(ptr, ty, &value, span)?;
                    tcx.memory.borrow_mut().get_mut(alloc).mutable = false;
                    PlaceRef {
                        ptr,
                        ty,
                        meta: None,
                        variant: None,
                    }
                }
                Proj::Index(local) => {
                    let index = self.read_index(cx, local, span)?;
                    let (TyKind::Array(elem, _) | TyKind::Slice(elem)) = tcx.kind(p.ty) else {
                        unreachable!("indexing a `{}`", tcx.ty_to_string(p.ty));
                    };
                    let size = tcx.layout_of(elem, span)?.size;
                    PlaceRef {
                        ptr: p.ptr.offset_by(index * size),
                        ty: elem,
                        meta: None,
                        variant: None,
                    }
                }
            };
        }
        Ok(Loc::Mem(p))
    }

    /// The value of `local`, a `usize` index.
    fn read_index(&mut self, cx: &mut MirFrame<'_>, local: Local, span: Span) -> EvalResult<u64> {
        let ptr = self.local_ptr(cx, local, span)?;
        let Value::Int(_, index) = self.read_value(ptr, self.tcx.types.usize, span)? else {
            unreachable!("an index is a `usize`");
        };
        Ok(index.to_u64().expect("a `usize` fits in a `u64`"))
    }

    /// The value at `loc`.
    fn read(&mut self, cx: &MirFrame<'_>, loc: &Loc, span: Span) -> EvalResult {
        match loc {
            Loc::Mem(p) => self.read_value(p.ptr, p.ty, span),
            Loc::Val(v) => match &cx.values[v.local] {
                Some(value) => Ok(value_at(value, &v.path).clone()),
                None => Err(self.error(span, "read a variable that has no value", "")),
            },
        }
    }

    /// Stores `value` at `loc`.
    fn write(
        &mut self,
        cx: &mut MirFrame<'_>,
        loc: &Loc,
        value: Value,
        span: Span,
    ) -> EvalResult<()> {
        match loc {
            Loc::Mem(p) => self.write_value(p.ptr, p.ty, &value, span),
            Loc::Val(v) => {
                match &mut cx.values[v.local] {
                    Some(whole) => *value_at_mut(whole, &v.path) = value,
                    slot @ None if v.path.is_empty() => *slot = Some(value),
                    None => {
                        return Err(self.error(
                            span,
                            "assigned part of a variable that has no value",
                            "",
                        ));
                    }
                }
                Ok(())
            }
        }
    }

    /// The place in memory `loc` must be, as something whose address is used.
    fn in_memory(&self, loc: Loc, span: Span) -> EvalResult<PlaceRef> {
        match loc {
            Loc::Mem(p) => Ok(p),
            Loc::Val(v) => Err(self.error(
                span,
                format!(
                    "a `{}` only exists while compiling, so it has no address",
                    self.ty_str(v.ty)
                ),
                "",
            )),
        }
    }

    /// Where a pointer value points, and its length if it has one.
    fn pointer_parts(&self, value: &Value) -> (Pointer, Option<u64>) {
        match value {
            Value::Ptr(_, ptr, meta) => (*ptr, *meta),
            // A whole string literal.
            Value::Str(s) => {
                let alloc = self.tcx.memory.borrow_mut().str_alloc(*s);
                (Pointer::new(alloc, 0), Some(s.as_str().len() as u64))
            }
            other => unreachable!("`{other:?}` isn't a pointer"),
        }
    }

    fn operand(&mut self, cx: &mut MirFrame<'_>, operand: &Operand, span: Span) -> EvalResult {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let loc = self.place(cx, place, span)?;
                self.read(cx, &loc, span)
            }
            Operand::Const(value) => Ok(cx.subst_value(self.tcx, value)),
        }
    }

    fn assign(
        &mut self,
        cx: &mut MirFrame<'_>,
        place: &Place,
        rvalue: &Rvalue,
        span: Span,
    ) -> EvalResult<()> {
        let dest_ty = cx.subst(self.tcx, place.ty(self.tcx, &cx.body.locals).ty);
        let mut value = self.rvalue(cx, rvalue, dest_ty, span)?;
        // A tuple of types where a type is wanted is a tuple type, as `(a, b)` returned as a
        // `type` is.
        if dest_ty == self.tcx.types.type_
            && let Value::Tuple(_) = value
        {
            let Some(ty) = self.as_type(&value) else {
                unreachable!("the type checker allows only a tuple of types as a type");
            };
            value = Value::Type(ty);
        }
        let dest = self.place(cx, place, span)?;
        self.write(cx, &dest, value, span)
    }

    /// The value of `rvalue`, which is to be stored in a `dest_ty`.
    fn rvalue(
        &mut self,
        cx: &mut MirFrame<'_>,
        rvalue: &Rvalue,
        dest_ty: Ty,
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        Ok(match rvalue {
            Rvalue::Use(operand) => self.operand(cx, operand, span)?,
            Rvalue::Ref(m, place) => {
                let loc = self.place(cx, place, span)?;
                let p = self.in_memory(loc, span)?;
                Value::Ptr(tcx.intern(TyKind::Ref(*m, p.ty)), p.ptr, p.meta)
            }
            Rvalue::Global(def) => {
                let alloc = self.global_alloc(*def, span)?;
                Value::Ptr(dest_ty, Pointer::new(alloc, 0), None)
            }
            Rvalue::BinaryOp(op, l, r) => {
                let l = self.operand(cx, l, span)?;
                let r = self.operand(cx, r, span)?;
                self.mir_binop(*op, &l, &r, span)?.0
            }
            Rvalue::CheckedBinaryOp(op, l, r) => {
                let l = self.operand(cx, l, span)?;
                let r = self.operand(cx, r, span)?;
                let (value, overflowed) = self.mir_binop(*op, &l, &r, span)?;
                Value::Tuple(vec![value, Value::Bool(overflowed)])
            }
            Rvalue::UnaryOp(op, operand) => match (op, self.operand(cx, operand, span)?) {
                (UnOp::Neg, Value::Int(ty, n)) => {
                    let TyKind::Int(int) = tcx.kind(ty) else {
                        unreachable!("an integer of an integer type");
                    };
                    Value::Int(ty, self.wrap(int, -n))
                }
                (UnOp::Neg, Value::Float(f, bits)) => Value::Float(f, float::neg(f, bits)),
                (UnOp::Not, value) => self.unop(UnOpKind::Not, value, span)?,
                (op, value) => unreachable!("`{op:?}` of `{value:?}`"),
            },
            Rvalue::Cast(kind, operand, ty) => {
                let value = self.operand(cx, operand, span)?;
                self.mir_cast(*kind, value, cx.subst(tcx, *ty), span)?
            }
            Rvalue::Aggregate(kind, operands) => {
                let values = operands
                    .iter()
                    .map(|operand| self.operand(cx, operand, span))
                    .collect::<EvalResult<Vec<_>>>()?;
                match kind {
                    AggregateKind::Tuple => Value::Tuple(values),
                    AggregateKind::Array(elem) => Value::Array(cx.subst(tcx, *elem), values),
                    AggregateKind::Adt(ty, None) => Value::Struct(cx.subst(tcx, *ty), values),
                    AggregateKind::Adt(ty, Some(variant)) => {
                        Value::Variant(cx.subst(tcx, *ty), *variant, values)
                    }
                }
            }
            Rvalue::Repeat(operand, n) => {
                let value = self.operand(cx, operand, span)?;
                let TyKind::Array(elem, _) = tcx.kind(dest_ty) else {
                    unreachable!("`[x; n]` is an array");
                };
                Value::Array(elem, vec![value; *n as usize])
            }
            Rvalue::Build(build, operands) => {
                let values = operands
                    .iter()
                    .map(|operand| self.operand(cx, operand, span))
                    .collect::<EvalResult<Vec<_>>>()?;
                self.build(build, values, span)?
            }
            Rvalue::Discriminant(place) => {
                let loc = self.place(cx, place, span)?;
                let ty = match &loc {
                    Loc::Mem(p) => p.ty,
                    Loc::Val(v) => v.ty,
                };
                let adt = tcx.adt_fields(ty, span)?;
                let info = adt.enum_info().expect("only enums have discriminants");
                let index = match &loc {
                    Loc::Mem(p) => self.read_variant(p.ptr, p.ty, info, span)?,
                    Loc::Val(_) => match self.read(cx, &loc, span)? {
                        Value::Variant(_, index, _) => index as usize,
                        other => unreachable!("the discriminant of `{other:?}`"),
                    },
                };
                Value::Int(tcx.int(info.repr), info.variants[index].discr.clone())
            }
            Rvalue::Len(place) => {
                let len = match self.place(cx, place, span)? {
                    Loc::Mem(p) => match tcx.kind(p.ty) {
                        TyKind::Array(_, len) => len,
                        _ => p
                            .meta
                            .expect("a slice is reached through a pointer with its length"),
                    },
                    Loc::Val(v) => match tcx.kind(v.ty) {
                        TyKind::Array(_, len) => len,
                        _ => unreachable!("the length of a `{}`", tcx.ty_to_string(v.ty)),
                    },
                };
                Value::Int(tcx.types.usize, BigInt::from(len))
            }
        })
    }

    /// What [`Rvalue::Build`] builds from `values`.
    fn build(&mut self, build: &Build, values: Vec<Value>, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let ty = |this: &Self, value: &Value| {
            this.as_type(value).ok_or_else(|| {
                this.error(
                    span,
                    format!("expected a type, found `{}`", this.value_str(value)),
                    "not a type",
                )
            })
        };
        let ty = match (build, values.as_slice()) {
            (Build::PtrTy(m), [pointee]) => TyKind::Ptr(*m, ty(self, pointee)?),
            (Build::RefTy(m), [pointee]) => TyKind::Ref(*m, ty(self, pointee)?),
            (Build::SliceTy, [elem]) => TyKind::Slice(ty(self, elem)?),
            (Build::UnionTy, members) => {
                let mut tys = Vec::with_capacity(members.len());
                for member in members {
                    let member = ty(self, member)?;
                    tys.push(self.union_member(member, span)?);
                }
                return Ok(Value::Type(tcx.union_ty(tys)));
            }
            (Build::ArrayTy, [Value::Int(_, len), elem]) => {
                let len = len.to_u64().expect("a `usize` fits in a `u64`");
                TyKind::Array(ty(self, elem)?, len)
            }
            (Build::Instantiate, [base, args @ ..]) => {
                let Some(TyKind::Adt(inst)) = self.as_type(base).map(|t| tcx.kind(t)) else {
                    unreachable!(
                        "the type checker allows `.<..>` only on generic structs and enums here"
                    );
                };
                let inst = self.instantiate_values(inst, args.to_vec(), span)?;
                TyKind::Adt(inst)
            }
            (Build::Item(def), captures) => {
                let inst = Instance::new(*def, captures.to_vec().into());
                return Ok(self.item_value(inst));
            }
            (build, values) => unreachable!("`{build:?}` of {values:?}"),
        };
        Ok(Value::Type(tcx.intern(ty)))
    }

    /// Whether `l == r`: field by field, floats as IEEE says, and references by what they
    /// point to (a `&str` or `&[]T` by its elements). Raw pointers are equal if their
    /// addresses and lengths are.
    fn values_eq(&mut self, l: &Value, r: &Value, span: Span) -> EvalResult<bool> {
        let tcx = self.tcx;
        let all = |this: &mut Self, xs: &[Value], ys: &[Value]| -> EvalResult<bool> {
            for (x, y) in xs.iter().zip(ys) {
                if !this.values_eq(x, y, span)? {
                    return Ok(false);
                }
            }
            Ok(xs.len() == ys.len())
        };
        match (l, r) {
            (Value::Tuple(xs), Value::Tuple(ys))
            | (Value::Struct(_, xs), Value::Struct(_, ys))
            | (Value::Array(_, xs), Value::Array(_, ys)) => all(self, xs, ys),
            (Value::Variant(_, i, xs), Value::Variant(_, j, ys)) => {
                Ok(i == j && all(self, xs, ys)?)
            }
            (Value::Str(a), Value::Str(b)) => Ok(a == b),
            (Value::Ptr(..) | Value::Str(_), Value::Ptr(..) | Value::Str(_)) => {
                let ((a, a_len), (b, b_len)) = (self.pointer_parts(l), self.pointer_parts(r));
                let TyKind::Ref(_, pointee) = tcx.kind(tcx.type_of_value(l)) else {
                    return Ok(a == b && a_len == b_len);
                };
                let (elem, len) = match tcx.kind(pointee) {
                    TyKind::Str => (tcx.int(IntTy::unsigned(8)), a_len),
                    TyKind::Slice(elem) => (elem, a_len),
                    _ => {
                        let (x, y) = (
                            self.read_value(a, pointee, span)?,
                            self.read_value(b, pointee, span)?,
                        );
                        return self.values_eq(&x, &y, span);
                    }
                };
                if a_len != b_len {
                    return Ok(false);
                }
                let size = tcx.layout_of(elem, span)?.size;
                for i in 0..len.expect("a pointer to a slice has a length") {
                    let x = self.read_value(a.offset_by(i * size), elem, span)?;
                    let y = self.read_value(b.offset_by(i * size), elem, span)?;
                    if !self.values_eq(&x, &y, span)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(values_equal(l, r)),
        }
    }

    /// `l op r`, wrapping, and whether it overflowed: whether the exact result didn't fit,
    /// or for a shift, whether the amount was the type's width or more (it's taken modulo
    /// the width).
    fn mir_binop(
        &mut self,
        op: BinOp,
        l: &Value,
        r: &Value,
        span: Span,
    ) -> EvalResult<(Value, bool)> {
        let tcx = self.tcx;
        let kind = ast_op(op);
        if is_comparison(kind) {
            let result = match (l, r) {
                (Value::Int(_, a), Value::Int(_, b)) => compare(kind, a.cmp(b)),
                (Value::Bool(a), Value::Bool(b)) => compare(kind, a.cmp(b)),
                (Value::Char(a), Value::Char(b)) => compare(kind, a.cmp(b)),
                (Value::Float(f, a), Value::Float(_, b)) => {
                    let Some(Value::Bool(result)) = float_binop(kind, *f, *a, *b) else {
                        unreachable!("floats compare to a `bool`");
                    };
                    result
                }
                _ if matches!(op, BinOp::Eq | BinOp::Ne) => {
                    self.values_eq(l, r, span)? == (op == BinOp::Eq)
                }
                (Value::Ptr(..) | Value::Str(_), Value::Ptr(..) | Value::Str(_)) => {
                    let ((a, _), (b, _)) = (self.pointer_parts(l), self.pointer_parts(r));
                    match op {
                        _ if a.alloc == b.alloc => compare(kind, a.offset.cmp(&b.offset)),
                        _ => {
                            return Err(self.error(
                                span,
                                "can't compare pointers into different variables while compiling",
                                "",
                            ));
                        }
                    }
                }
                _ => unreachable!("`{op:?}` on `{l:?}` and `{r:?}`"),
            };
            return Ok((Value::Bool(result), false));
        }
        match (l, r) {
            (Value::Int(ty, a), Value::Int(_, b)) => {
                let TyKind::Int(int) = tcx.kind(*ty) else {
                    unreachable!("an integer of an integer type");
                };
                let bits = BigInt::from(tcx.int_bits(int));
                if matches!(op, BinOp::Shl | BinOp::Shr) {
                    let overflowed = b.sign() == num_bigint::Sign::Minus || *b >= bits;
                    let amount = (((b % &bits) + &bits) % &bits)
                        .to_usize()
                        .expect("less than the width");
                    let n = if op == BinOp::Shl {
                        a << amount
                    } else {
                        a >> amount
                    };
                    return Ok((Value::Int(*ty, self.wrap(int, n)), overflowed));
                }
                let exact = match op {
                    BinOp::Add => a + b,
                    BinOp::Sub => a - b,
                    BinOp::Mul => a * b,
                    // Both round toward zero; the MIR has checked for zero already.
                    BinOp::Div | BinOp::Rem if b.is_zero() => {
                        return Err(self.error(span, "attempt to divide by zero", ""));
                    }
                    BinOp::Div => a / b,
                    BinOp::Rem => a % b,
                    BinOp::BitAnd => a & b,
                    BinOp::BitOr => a | b,
                    BinOp::BitXor => a ^ b,
                    _ => unreachable!("handled above"),
                };
                let wrapped = self.wrap(int, exact.clone());
                let overflowed = wrapped != exact;
                Ok((Value::Int(*ty, wrapped), overflowed))
            }
            (Value::Float(f, a), Value::Float(_, b)) => Ok((
                float_binop(kind, *f, *a, *b).expect("an operator floats have"),
                false,
            )),
            (Value::Bool(a), Value::Bool(b)) => {
                let result = match op {
                    BinOp::BitAnd => a & b,
                    BinOp::BitOr => a | b,
                    BinOp::BitXor => a ^ b,
                    _ => unreachable!("`{op:?}` on `bool`s"),
                };
                Ok((Value::Bool(result), false))
            }
            _ => unreachable!("`{op:?}` on `{l:?}` and `{r:?}`"),
        }
    }

    fn mir_cast(&self, kind: CastKind, value: Value, ty: Ty, span: Span) -> EvalResult {
        let tcx = self.tcx;
        match kind {
            CastKind::IntToInt
            | CastKind::IntToFloat
            | CastKind::FloatToInt
            | CastKind::FloatToFloat => self.cast(value, ty, span),
            CastKind::IntToPtr => self.cast(value, ty, span),
            // While compiling, a pointer to a function is the function; and a value of a
            // pattern type is one of its base type.
            CastKind::ReifyFnPointer | CastKind::Retype => Ok(value),
            CastKind::PtrToInt if matches!(value, Value::Fn(_)) => Err(self.error(
                span,
                "a function's address isn't known while compiling",
                "it's decided when the program is linked",
            )),
            CastKind::PtrToInt => {
                let from = tcx.type_of_value(&value);
                let (ptr, meta) = self.pointer_parts(&value);
                self.cast(Value::Ptr(from, ptr, meta), ty, span)
            }
            CastKind::PtrToPtr => {
                let (ptr, meta) = self.pointer_parts(&value);
                let (TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee)) = tcx.kind(ty) else {
                    unreachable!("a pointer cast to a pointer type");
                };
                let meta = if tcx.is_unsized(pointee) { meta } else { None };
                Ok(Value::Ptr(ty, ptr, meta))
            }
            CastKind::Unsize => {
                let (ptr, _) = self.pointer_parts(&value);
                let from = tcx.type_of_value(&value);
                let (TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee)) = tcx.kind(from) else {
                    unreachable!("unsizing a pointer");
                };
                if let TyKind::Ref(_, to) | TyKind::Ptr(_, to) = tcx.kind(ty)
                    && let TyKind::Dyn(tr) = tcx.kind(to)
                {
                    // From a `dyn Sub` to a `dyn Super`: the vtable for the supertrait.
                    if let TyKind::Dyn(sub) = tcx.kind(pointee) {
                        let (_, meta) = self.pointer_parts(&value);
                        let meta = meta.expect("a pointer to a `dyn` has a vtable");
                        let (value_ty, from) = tcx
                            .memory
                            .borrow()
                            .vtable_at(meta_vtable(meta))
                            .cloned()
                            .expect("a vtable");
                        let path = tcx
                            .upcast_path(&sub, &tr, pointee)
                            .expect("typeck checked the upcast");
                        let to = tcx.follow_path(&from, &path, value_ty)?;
                        let vtable = tcx.memory.borrow_mut().vtable_alloc(value_ty, &to);
                        return Ok(Value::Ptr(ty, ptr, Some(vtable_meta(vtable))));
                    }
                    // To a `dyn Trait`: the vtable for the value's type.
                    let vtable = tcx
                        .memory
                        .borrow_mut()
                        .vtable_alloc(pointee, &tr.without_bindings());
                    return Ok(Value::Ptr(ty, ptr, Some(vtable_meta(vtable))));
                }
                let TyKind::Array(_, len) = tcx.kind(pointee) else {
                    unreachable!("unsizing a pointer to an array");
                };
                Ok(Value::Ptr(ty, ptr, Some(len)))
            }
        }
    }

    /// A call of `@name`. The builtins answered while compiling (`@sizeof` and the like)
    /// are constants in the MIR, except in a function that only runs while compiling,
    /// where their arguments may only be known as it runs.
    fn mir_builtin(&mut self, name: Symbol, args: Vec<Value>, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let ty = |this: &Self, value: &Value| {
            this.as_type(value).ok_or_else(|| {
                this.error(
                    span,
                    format!("expected a type, found `{}`", this.value_str(value)),
                    "not a type",
                )
            })
        };
        match (name.as_str(), args.as_slice()) {
            (name @ ("sizeof" | "alignof"), [t]) => {
                let layout = tcx.layout_of(ty(self, t)?, span)?;
                let n = if name == "sizeof" { layout.size } else { layout.align };
                Ok(Value::Int(tcx.types.usize, BigInt::from(n)))
            }
            ("typename", [t]) => Ok(Value::Str(Symbol::new(&self.ty_str(ty(self, t)?)))),
            ("implements", [t, Value::Trait(tr)]) => Ok(Value::Bool(tcx.implements(ty(self, t)?, tr, span)?)),
            ("includes", [u, t]) => Ok(Value::Bool(tcx.includes(ty(self, u)?, ty(self, t)?))),
            ("return_type", [f]) => self.return_type(f, span).map(Value::Type),
            (name @ ("unsigned_int" | "signed_int"), [width]) => {
                self.int_type(name == "signed_int", width, span).map(Value::Type)
            }
            ("compile_error", [Value::Str(msg)]) => Err(self.error(span, msg.as_str(), "")),
            ("metadata", [value]) => {
                let (_, meta) = self.pointer_parts(value);
                let len = meta.expect("`@metadata` takes a pointer to a slice or `str`");
                Ok(Value::Int(tcx.types.usize, BigInt::from(len)))
            }
            ("ptr_offset", [Value::Ptr(ty, ptr, meta), Value::Int(_, delta)]) => {
                self.offset_pointer(*ty, *ptr, *meta, delta.clone(), span)
            }
            ("ptr_diff", [Value::Ptr(_, a, _), Value::Ptr(_, b, _)]) => self.pointer_distance(*a, *b, span),
            // What it's for, a device, isn't there while compiling.
            (name @ ("volatile_read" | "volatile_write"), _) => Err(self.report(
                Diag::error(format!("`@{name}` can't run while compiling"))
                    .primary(span, "")
                    .note("it's for memory something else sees or changes, as a device's registers, which only exists at run time"),
            )),
            ("drop_in_place", [p]) => {
                let (ptr, _) = self.pointer_parts(p);
                let ty = self.value_pointee(p);
                self.drop_mem(ptr, ty, span)?;
                Ok(Value::UNIT)
            }
            (name @ ("sizeof_val" | "alignof_val"), [p]) => {
                let (_, meta) = self.pointer_parts(p);
                let pointee = tcx.pointee(tcx.type_of_value(p)).expect("checked to be a pointer");
                let (size, align) = match tcx.kind(pointee) {
                    TyKind::Str => (meta.expect("a `str` pointer has a length"), 1),
                    TyKind::Slice(elem) => {
                        let layout = tcx.layout_of(elem, span)?;
                        (layout.size * meta.expect("a slice pointer has a length"), layout.align)
                    }
                    _ => {
                        let layout = tcx.layout_of(self.value_pointee(p), span)?;
                        (layout.size, layout.align)
                    }
                };
                let n = if name == "sizeof_val" { size } else { align };
                Ok(Value::Int(tcx.types.usize, BigInt::from(n)))
            }
            (name @ ("memcpy" | "memmove"), [dst, src, Value::Int(_, n)]) => {
                let ((dst, _), (src, _)) = (self.pointer_parts(dst), self.pointer_parts(src));
                let n = n.to_u64().expect("a `usize` fits in a `u64`");
                if name == "memcpy" && dst.alloc.is_some() && dst.alloc == src.alloc && dst.offset < src.offset + n && src.offset < dst.offset + n {
                    return Err(self.report(
                        Diag::error("`@memcpy`'s source and destination overlap")
                            .primary(span, "")
                            .help("use `@memmove`, which allows that"),
                    ));
                }
                let result = tcx.memory.borrow_mut().copy(src, dst, n);
                self.mem(result, span)?;
                Ok(Value::UNIT)
            }
            ("memset", [dst, Value::Int(_, byte), Value::Int(_, n)]) => {
                let (dst, _) = self.pointer_parts(dst);
                let byte = byte.to_u8().expect("a `u8`");
                let n = n.to_u64().expect("a `usize` fits in a `u64`");
                let result = tcx.memory.borrow_mut().fill(dst, byte, n);
                self.mem(result, span)?;
                Ok(Value::UNIT)
            }
            // What the vtable is for says what a `dyn` is, with no type descriptor.
            (name @ ("downcast" | "dyn_cast"), [to, value @ Value::Ptr(ptr_ty, ptr, _)]) => {
                let to = ty(self, to)?;
                let value_ty = self.dyn_value_ty(value);
                let result_ty = tcx.intern(match tcx.kind(*ptr_ty) {
                    TyKind::Ref(m, _) => TyKind::Ref(m, to),
                    TyKind::Ptr(m, _) => TyKind::Ptr(m, to),
                    _ => unreachable!("a pointer to a `dyn`"),
                });
                let found = if name == "downcast" {
                    (value_ty == to).then_some(Value::Ptr(result_ty, *ptr, None))
                } else {
                    let TyKind::Dyn(tr) = tcx.kind(to) else {
                        unreachable!("`@dyn_cast` to a `dyn`");
                    };
                    if tcx.implements(value_ty, &tr, span)? {
                        let vtable = tcx.memory.borrow_mut().vtable_alloc(value_ty, &tr.without_bindings());
                        Some(Value::Ptr(result_ty, *ptr, Some(vtable_meta(vtable))))
                    } else {
                        None
                    }
                };
                let option = tcx.option_ty(result_ty, span)?;
                let (some, none) = tcx.option_variants(option, span)?;
                Ok(match found {
                    Some(p) => Value::Variant(option, some, vec![p]),
                    None => Value::Variant(option, none, vec![]),
                })
            }
            ("typename_of", [value]) => Ok(Value::Str(Symbol::new(&tcx.ty_to_string(self.dyn_value_ty(value))))),
            ("is_constant" | "is_comptime", []) => Ok(Value::Bool(true)),
            ("same_type", [a, b]) => Ok(Value::Bool(self.dyn_value_ty(a) == self.dyn_value_ty(b))),
            (name, args) => unreachable!("`@{name}` called with {args:?}"),
        }
    }

    /// The type of what the pointer `ptr` points to: through a `dyn`, the value's own.
    fn value_pointee(&self, ptr: &Value) -> Ty {
        let tcx = self.tcx;
        let pointee = tcx.pointee(tcx.type_of_value(ptr)).expect("a pointer");
        match tcx.kind(pointee) {
            TyKind::Dyn(_) => self.dyn_value_ty(ptr),
            _ => pointee,
        }
    }

    /// The type of the value `ptr`, a pointer to a `dyn`, points to: the one its vtable is
    /// for.
    fn dyn_value_ty(&self, ptr: &Value) -> Ty {
        let (_, meta) = self.pointer_parts(ptr);
        let meta = meta.expect("a pointer to a `dyn` has a vtable");
        let (ty, _) = self
            .tcx
            .memory
            .borrow()
            .vtable_at(meta_vtable(meta))
            .cloned()
            .expect("a vtable");
        ty
    }

    /// The error for a failed assertion: its message, with the values it shows.
    fn assert_failed(
        &mut self,
        cx: &mut MirFrame<'_>,
        msg: &AssertMsg,
        span: Span,
    ) -> ErrorReported {
        let tcx = self.tcx;
        let mut values = vec![];
        for operand in msg.operands() {
            match self.operand(cx, operand, span) {
                Ok(value) => values.push(value),
                Err(flow) => return flow,
            }
        }
        let mut text = msg.template();
        for value in &values {
            text = text.replacen("{}", &self.value_str(value), 1);
        }
        let mut diag = Diag::error(text).primary(span, "");
        // As the HIR evaluator says it: with the type's range.
        if let AssertMsg::Overflow(op, ..) = msg
            && !matches!(op, BinOp::Shl | BinOp::Shr)
            && let Some(Value::Int(ty, _)) = values.first()
            && let TyKind::Int(int) = tcx.kind(*ty)
        {
            diag = diag.note(format!(
                "`{}`'s range is `{}`",
                self.ty_str(*ty),
                self.range_str(int)
            ));
        }
        self.report(diag)
    }
}
