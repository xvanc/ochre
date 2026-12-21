//! One function's LLVM IR, from its MIR.

use std::fmt::Write as _;

use num_bigint::BigInt;

use crate::{
    ast::Mutability,
    codegen::{Cx, Emit, FnAbi, Pass, Repr, Scalar, float_lit, int_lit},
    eval::{Pointer, Value, meta_vtable},
    index::Idx,
    mir::{
        AggregateKind, BinOp, Body, CastKind, Local, Operand, Place, Proj, RETURN_PLACE, Rvalue,
        StatementKind, TerminatorKind, UnOp,
    },
    span::Span,
    symbol::Symbol,
    tcx::{VTABLE_HEADER, VirtualSlot},
    ty::{Instance, Ty, TyKind},
};

/// Adds the definition of `body`'s function to the module.
pub(super) fn define(cx: &mut Cx<'_, '_>, body: &Body) {
    let mut fx = FnCx {
        cx,
        body,
        out: String::new(),
        next: 0,
        span: body.span,
        slots: vec![],
        panics: false,
        block: "start".to_string(),
    };
    fx.define();
    let out = fx.out;
    cx.fns.push('\n');
    cx.fns.push_str(&out);
}

/// A value in a register, or where it is.
#[derive(Clone, Debug)]
enum Imm {
    /// A value of a type with no size.
    Zst,
    /// A scalar: an LLVM value or constant, as written in an instruction.
    Scalar(String),
    /// A value in memory, at this address.
    Mem(String),
    /// What something that couldn't be compiled (and was reported) gives.
    Poison,
}

impl Imm {
    /// The scalar, as an operand of an instruction.
    fn val(&self) -> &str {
        match self {
            Imm::Scalar(v) => v,
            _ => "poison",
        }
    }
}

/// A place: where it is, and for a slice or `str` reached through a pointer, its length.
struct PlaceRef {
    addr: String,
    meta: Option<String>,
    ty: Ty,
    /// After a `Downcast`, which variant's fields the place holds.
    variant: Option<u32>,
}

struct FnCx<'c, 'a, 'tcx> {
    cx: &'c mut Cx<'a, 'tcx>,
    body: &'c Body,
    out: String,
    /// The number of the last temporary, `%tN`.
    next: u32,
    /// What's being compiled, for errors.
    span: Span,
    /// Each local's address: its stack slot, or for the return value in memory, the pointer
    /// the caller gave.
    slots: Vec<String>,
    /// Whether an assertion can fail, which jumps to the `panic` block.
    panics: bool,
    /// The LLVM block being written, for a `phi` after it.
    block: String,
}

impl Emit for FnCx<'_, '_, '_> {
    fn ins(&mut self, text: String) {
        self.out.push_str("  ");
        self.out.push_str(&text);
        self.out.push('\n');
    }

    fn val(&mut self, text: String) -> String {
        self.next += 1;
        let name = format!("%t{}", self.next);
        self.ins(format!("{name} = {text}"));
        name
    }
}

impl FnCx<'_, '_, '_> {
    fn define(&mut self) {
        let tcx = self.cx.tcx;
        let body = self.body;
        let inst = &body.inst;
        let c_abi = self.cx.is_c_abi(inst.def);
        let params: Vec<Ty> = (1..=body.arg_count)
            .map(|i| body.locals[Local::new(i)].ty)
            .collect();
        let ret_ty = body.locals[RETURN_PLACE].ty;
        let abi = self.cx.fn_abi(&params, ret_ty, c_abi, body.span);
        let name = self.cx.symbol(inst);

        let mut list = vec![];
        if let Pass::Indirect = abi.ret {
            list.push("ptr %ret".to_string());
        }
        for (i, pass) in abi.params.iter().enumerate() {
            if let Some(param) = pass.param() {
                list.push(format!("{param} %a{}", i + 1));
            }
        }
        let linkage = if c_abi || tcx.is_no_mangle(inst.def) {
            ""
        } else {
            "internal "
        };
        let _ = writeln!(self.out, "; {}", tcx.instance_name(inst));
        let mut attrs = String::new();
        if ret_ty == tcx.types.never {
            attrs.push_str(" noreturn");
        }
        if let Some(section) = tcx.link_section(inst.def) {
            let _ = write!(
                attrs,
                " section \"{}\"",
                super::escape(section.as_str().as_bytes())
            );
            self.cx.used.push(name.clone());
        }
        if let Some(align) = tcx.align_attr(inst.def) {
            let _ = write!(attrs, " align {align}");
        }
        let _ = writeln!(
            self.out,
            "define {linkage}{} {name}({}){attrs} {{",
            abi.ret(),
            list.join(", ")
        );
        self.out.push_str("start:\n");

        for (local, decl) in body.locals.iter_enumerated() {
            if local == RETURN_PLACE && matches!(abi.ret, Pass::Indirect) {
                self.slots.push("%ret".to_string());
                continue;
            }
            let layout = self.cx.layout(decl.ty, decl.span);
            let slot = format!("%_{}", local.index());
            self.ins(format!(
                "{slot} = alloca [{} x i8], align {}",
                layout.size, layout.align
            ));
            self.slots.push(slot);
        }
        for (i, pass) in abi.params.iter().enumerate() {
            let local = Local::new(i + 1);
            let ty = body.locals[local].ty;
            let arg = format!("%a{}", i + 1);
            let slot = self.slots[local.index()].clone();
            match pass {
                Pass::Ignore => {}
                Pass::Direct { .. } => self.store(Imm::Scalar(arg), &slot, ty),
                Pass::Indirect => self.store(Imm::Mem(arg), &slot, ty),
            }
        }
        self.ins("br label %bb0".to_string());

        for (id, block) in body.blocks.iter_enumerated() {
            self.label(format!("bb{}", id.index()));
            for stmt in &block.stmts {
                self.span = stmt.span;
                match &stmt.kind {
                    StatementKind::Assign(place, rvalue) => {
                        let dest = self.place(place);
                        self.assign(&dest, rvalue);
                    }
                    StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {}
                    StatementKind::Snapshot(..) => {
                        unreachable!(
                            "only functions that only run while compiling have opaque types"
                        )
                    }
                }
            }
            self.span = block.terminator.span;
            self.terminator(&block.terminator.kind, &abi.ret);
        }
        if self.panics {
            self.label("panic".to_string());
            self.trap();
        }
        self.out.push_str("}\n");
    }

    // -----------------------------------------------------------------------------------------
    // Helpers
    // -----------------------------------------------------------------------------------------

    /// Starts the block `name`.
    fn label(&mut self, name: String) {
        let _ = writeln!(self.out, "{name}:");
        self.block = name;
    }

    fn unsupported(&mut self, what: &str) -> Imm {
        self.cx.unsupported(self.span, what);
        Imm::Poison
    }

    fn repr(&mut self, ty: Ty) -> Repr {
        self.cx.repr(ty, self.span)
    }

    fn scalar(&mut self, ty: Ty) -> Option<Scalar> {
        match self.repr(ty) {
            Repr::Scalar(scalar) => Some(scalar),
            _ => None,
        }
    }

    fn llvm_ty(&self, scalar: Scalar) -> String {
        scalar.llvm(self.cx.ptr_bits())
    }

    fn usize_ty(&self) -> String {
        format!("i{}", self.cx.ptr_bits())
    }

    fn fat_ty(&self) -> String {
        Scalar::FatPtr.llvm(self.cx.ptr_bits())
    }

    /// `addr` plus `offset` bytes.
    fn offset(&mut self, addr: &str, offset: u64) -> String {
        if offset == 0 {
            return addr.to_string();
        }
        let usize = self.usize_ty();
        self.val(format!(
            "getelementptr inbounds i8, ptr {addr}, {usize} {offset}"
        ))
    }

    fn trap(&mut self) {
        self.cx.declare("llvm.trap", || {
            "declare void @llvm.trap() cold noreturn nounwind\n".to_string()
        });
        self.ins("call void @llvm.trap()".to_string());
        self.ins("unreachable".to_string());
    }

    /// The value of type `ty` at `addr`.
    fn load(&mut self, addr: &str, ty: Ty) -> Imm {
        match self.repr(ty) {
            Repr::Zst => Imm::Zst,
            Repr::Mem => Imm::Mem(addr.to_string()),
            Repr::Scalar(scalar) => {
                let align = self.cx.layout(ty, self.span).align;
                let mem = scalar.mem(self.cx.ptr_bits());
                let v = self.val(format!("load {mem}, ptr {addr}, align {align}"));
                if scalar == Scalar::Bool {
                    return Imm::Scalar(self.val(format!("trunc i8 {v} to i1")));
                }
                Imm::Scalar(v)
            }
        }
    }

    /// Stores `imm`, of type `ty`, at `addr`.
    fn store(&mut self, imm: Imm, addr: &str, ty: Ty) {
        let layout = self.cx.layout(ty, self.span);
        match imm {
            Imm::Zst | Imm::Poison => {}
            Imm::Scalar(v) => {
                let Some(scalar) = self.scalar(ty) else {
                    unreachable!("a scalar of a type that isn't one");
                };
                let v = if scalar == Scalar::Bool {
                    self.val(format!("zext i1 {v} to i8"))
                } else {
                    v
                };
                let mem = scalar.mem(self.cx.ptr_bits());
                self.ins(format!(
                    "store {mem} {v}, ptr {addr}, align {}",
                    layout.align
                ));
            }
            Imm::Mem(src) => {
                if layout.size == 0 || src == addr {
                    return;
                }
                let usize = self.usize_ty();
                let name = format!("llvm.memcpy.p0.p0.{usize}");
                self.cx.declare(&name, || {
                    format!("declare void @{name}(ptr, ptr, {usize}, i1)\n")
                });
                let align = layout.align;
                self.ins(format!(
                    "call void @{name}(ptr align {align} {addr}, ptr align {align} {src}, {usize} {}, i1 false)",
                    layout.size
                ));
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Places and operands
    // -----------------------------------------------------------------------------------------

    fn place(&mut self, place: &Place) -> PlaceRef {
        let tcx = self.cx.tcx;
        let mut p = PlaceRef {
            addr: self.slots[place.local.index()].clone(),
            meta: None,
            ty: self.body.locals[place.local].ty,
            variant: None,
        };
        for proj in &place.projection {
            p = match *proj {
                Proj::Deref => {
                    let pointee = match tcx.kind(p.ty) {
                        TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) => pointee,
                        _ => unreachable!("dereferencing a `{}`", tcx.ty_to_string(p.ty)),
                    };
                    let ptr = self.load(&p.addr, p.ty);
                    let (addr, meta) = if let Some(scalar) = self.scalar(p.ty)
                        && scalar.is_wide()
                    {
                        let wide = self.llvm_ty(scalar);
                        let addr = self.val(format!("extractvalue {wide} {}, 0", ptr.val()));
                        let meta = self.val(format!("extractvalue {wide} {}, 1", ptr.val()));
                        (addr, Some(meta))
                    } else {
                        (ptr.val().to_string(), None)
                    };
                    PlaceRef {
                        addr,
                        meta,
                        ty: pointee,
                        variant: None,
                    }
                }
                Proj::Field(index, ty) => {
                    let layout = self.cx.layout(p.ty, self.span);
                    let offsets = match p.variant {
                        Some(variant) => &layout.variant_offsets[variant as usize],
                        None => &layout.field_offsets,
                    };
                    let addr = self.offset(&p.addr, offsets[index as usize]);
                    PlaceRef {
                        addr,
                        meta: None,
                        ty,
                        variant: None,
                    }
                }
                Proj::Downcast(variant) => PlaceRef {
                    variant: Some(variant),
                    ..p
                },
                // At the offset the vtable holds.
                Proj::DynField(ref slot, ty) => {
                    let vtable = p.meta.clone().expect("a `dyn` place has a vtable");
                    let vtable = self.follow_path(vtable, &slot.path);
                    let usize = self.usize_ty();
                    let at = self.val(format!(
                        "getelementptr inbounds ptr, ptr {vtable}, {usize} {}",
                        slot.slot
                    ));
                    let align = self.cx.ptr_bits() / 8;
                    let offset = self.val(format!(
                        "load {usize}, ptr {at}, align {align}, !invariant.load !{{}}"
                    ));
                    let addr = self.val(format!(
                        "getelementptr inbounds i8, ptr {}, {usize} {offset}",
                        p.addr
                    ));
                    PlaceRef {
                        addr,
                        meta: None,
                        ty,
                        variant: None,
                    }
                }
                // What the vtable's slot points to.
                Proj::DynConst(ref slot, ty) => {
                    let vtable = p.meta.clone().expect("a `dyn` place has a vtable");
                    let vtable = self.follow_path(vtable, &slot.path);
                    let addr = self.vtable_slot(&vtable, slot.slot);
                    PlaceRef {
                        addr,
                        meta: None,
                        ty,
                        variant: None,
                    }
                }
                Proj::Index(local) => {
                    let elem = match tcx.kind(p.ty) {
                        TyKind::Array(elem, _) | TyKind::Slice(elem) => elem,
                        _ => unreachable!("indexing a `{}`", tcx.ty_to_string(p.ty)),
                    };
                    let index_ty = self.body.locals[local].ty;
                    let index = self.load(&self.slots[local.index()].clone(), index_ty);
                    let size = self.cx.layout(elem, self.span).size;
                    let usize = self.usize_ty();
                    let offset = self.val(format!("mul nuw {usize} {}, {size}", index.val()));
                    let addr = self.val(format!(
                        "getelementptr inbounds i8, ptr {}, {usize} {offset}",
                        p.addr
                    ));
                    PlaceRef {
                        addr,
                        meta: None,
                        ty: elem,
                        variant: None,
                    }
                }
            };
        }
        p
    }

    fn operand_ty(&self, op: &Operand) -> Ty {
        let tcx = self.cx.tcx;
        match op {
            Operand::Copy(place) | Operand::Move(place) => place.ty(tcx, &self.body.locals).ty,
            Operand::Const(value) => tcx.type_of_value(value),
        }
    }

    fn operand(&mut self, op: &Operand) -> Imm {
        match op {
            Operand::Copy(place) | Operand::Move(place) => {
                let p = self.place(place);
                self.load(&p.addr, p.ty)
            }
            Operand::Const(value) => {
                let ty = self.operand_ty(op);
                self.constant(value, ty)
            }
        }
    }

    /// Where the operand's value is: its place, or for a constant, a global holding it.
    fn operand_addr(&mut self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(place) | Operand::Move(place) => Some(self.place(place).addr),
            Operand::Const(value) => {
                let ty = self.operand_ty(op);
                let inst = self.body.inst.clone();
                self.cx.const_global(value, ty, &inst, self.span)
            }
        }
    }

    fn constant(&mut self, value: &Value, ty: Ty) -> Imm {
        let scalar = match self.repr(ty) {
            Repr::Zst => return Imm::Zst,
            Repr::Mem => {
                let inst = self.body.inst.clone();
                return match self.cx.const_global(value, ty, &inst, self.span) {
                    Some(global) => Imm::Mem(global),
                    None => Imm::Poison,
                };
            }
            Repr::Scalar(scalar) => scalar,
        };
        match (value, scalar) {
            (Value::Int(_, n), Scalar::Int { bits, .. }) => Imm::Scalar(int_lit(n, bits)),
            (Value::Bool(b), _) => Imm::Scalar(b.to_string()),
            (Value::Char(c), _) => Imm::Scalar(u32::from(*c).to_string()),
            (Value::Float(float, bits), _) => Imm::Scalar(float_lit(*float, *bits)),
            (Value::Str(s), _) => Imm::Scalar(self.str_constant(*s)),
            (Value::Ptr(_, ptr, meta), Scalar::Ptr | Scalar::FatPtr | Scalar::DynPtr) => {
                let Some(addr) = self.cx.pointer(*ptr, self.span) else {
                    return Imm::Poison;
                };
                match meta {
                    Some(meta) if scalar == Scalar::DynPtr => {
                        let vtable = Pointer::new(meta_vtable(*meta), 0);
                        let Some(vtable) = self.cx.pointer(vtable, self.span) else {
                            return Imm::Poison;
                        };
                        Imm::Scalar(format!("{{ ptr {addr}, ptr {vtable} }}"))
                    }
                    Some(len) => {
                        Imm::Scalar(format!("{{ ptr {addr}, {} {len} }}", self.usize_ty()))
                    }
                    None => Imm::Scalar(addr),
                }
            }
            _ => self.unsupported("this kind of constant"),
        }
    }

    /// A `&str` constant: `{ ptr @str.0, i64 5 }`.
    fn str_constant(&mut self, s: Symbol) -> String {
        let global = self.cx.str_global(s);
        format!(
            "{{ ptr {global}, {} {} }}",
            self.usize_ty(),
            s.as_str().len()
        )
    }

    // -----------------------------------------------------------------------------------------
    // Statements
    // -----------------------------------------------------------------------------------------

    fn assign(&mut self, dest: &PlaceRef, rvalue: &Rvalue) {
        match rvalue {
            Rvalue::CheckedBinaryOp(op, a, b) => {
                let (result, overflowed) = self.checked_binop(*op, a, b);
                let layout = self.cx.layout(dest.ty, self.span);
                let ty = self.operand_ty(a);
                let addr = self.offset(&dest.addr, layout.field_offsets[0]);
                self.store(result, &addr, ty);
                let addr = self.offset(&dest.addr, layout.field_offsets[1]);
                self.store(overflowed, &addr, self.cx.tcx.types.bool);
            }
            Rvalue::Aggregate(kind, ops) => {
                let offsets = match kind {
                    AggregateKind::Tuple | AggregateKind::Adt(_, None) => {
                        self.cx.layout(dest.ty, self.span).field_offsets.clone()
                    }
                    AggregateKind::Array(elem) => {
                        let size = self.cx.layout(*elem, self.span).size;
                        (0..ops.len() as u64).map(|i| i * size).collect()
                    }
                    AggregateKind::Adt(_, Some(variant)) => {
                        self.cx.layout(dest.ty, self.span).variant_offsets[*variant as usize]
                            .clone()
                    }
                };
                for (op, offset) in ops.iter().zip(offsets) {
                    let (imm, ty) = (self.operand(op), self.operand_ty(op));
                    let addr = self.offset(&dest.addr, offset);
                    self.store(imm, &addr, ty);
                }
                // Then which variant it is, which may be stored in a field's niche.
                if let AggregateKind::Adt(_, Some(variant)) = kind
                    && let Some(tag) = self.cx.tag_info(dest.ty, self.span)
                {
                    tag.write(self, &dest.addr, *variant);
                }
            }
            Rvalue::Repeat(op, n) => self.repeat(dest, op, *n),
            _ => {
                let imm = self.rvalue(rvalue);
                self.store(imm, &dest.addr, dest.ty);
            }
        }
    }

    /// `[value; n]` into `dest`: one store if `n` is 1, else a loop over the elements,
    /// which LLVM turns into a `memset` where it can.
    fn repeat(&mut self, dest: &PlaceRef, op: &Operand, n: u64) {
        let ty = self.operand_ty(op);
        let size = self.cx.layout(ty, self.span).size;
        let imm = self.operand(op);
        if n == 0 || size == 0 {
            return;
        }
        if n == 1 {
            return self.store(imm, &dest.addr, ty);
        }
        self.next += 1;
        let (head, end) = (
            format!("repeat{}", self.next),
            format!("repeat{}.end", self.next),
        );
        let usize = self.usize_ty();
        let (before, i, next) = (
            self.block.clone(),
            format!("%{head}.i"),
            format!("%{head}.next"),
        );
        self.ins(format!("br label %{head}"));
        self.label(head.clone());
        self.ins(format!(
            "{i} = phi {usize} [ 0, %{before} ], [ {next}, %{head} ]"
        ));
        let offset = self.val(format!("mul nuw {usize} {i}, {size}"));
        let addr = self.val(format!(
            "getelementptr inbounds i8, ptr {}, {usize} {offset}",
            dest.addr
        ));
        self.store(imm, &addr, ty);
        self.ins(format!("{next} = add nuw {usize} {i}, 1"));
        let done = self.val(format!("icmp eq {usize} {next}, {n}"));
        self.ins(format!("br i1 {done}, label %{end}, label %{head}"));
        self.label(end);
    }

    fn rvalue(&mut self, rvalue: &Rvalue) -> Imm {
        let tcx = self.cx.tcx;
        match rvalue {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::Ref(_, place) => {
                let p = self.place(place);
                Imm::Scalar(self.place_ptr(p))
            }
            Rvalue::BinaryOp(op, a, b) => self.binop(*op, a, b),
            Rvalue::UnaryOp(op, a) => self.unop(*op, a),
            Rvalue::Cast(kind, op, to) => self.cast(*kind, op, *to),
            Rvalue::Len(place) => {
                let p = self.place(place);
                match (tcx.kind(p.ty), p.meta) {
                    (TyKind::Array(_, n), _) => Imm::Scalar(n.to_string()),
                    (_, Some(meta)) => Imm::Scalar(meta),
                    _ => unreachable!("the length of a `{}`", tcx.ty_to_string(p.ty)),
                }
            }
            Rvalue::Global(def) => {
                let inst = self.body.inst.clone();
                match self.cx.global(*def, &inst, self.span) {
                    Some(global) => Imm::Scalar(global),
                    None => Imm::Poison,
                }
            }
            Rvalue::Discriminant(place) => {
                let p = self.place(place);
                match self.cx.tag_info(p.ty, self.span) {
                    Some(tag) => Imm::Scalar(tag.read(self, &p.addr)),
                    None => Imm::Poison,
                }
            }
            Rvalue::Build(..) => {
                unreachable!("only functions that only run while compiling build types")
            }
            Rvalue::CheckedBinaryOp(..) | Rvalue::Aggregate(..) | Rvalue::Repeat(..) => {
                unreachable!("handled by `assign`")
            }
        }
    }

    /// `{ addr, len }`
    fn fat_ptr(&mut self, addr: &str, len: &str) -> String {
        self.wide_ptr(Scalar::FatPtr, addr, len)
    }

    /// `{ addr, meta }`, a pointer of the wide kind `scalar`: `meta` is a length or a
    /// vtable.
    fn wide_ptr(&mut self, scalar: Scalar, addr: &str, meta: &str) -> String {
        let (wide, meta_ty) = (self.llvm_ty(scalar), scalar.meta_llvm(self.cx.ptr_bits()));
        let half = self.val(format!("insertvalue {wide} poison, ptr {addr}, 0"));
        self.val(format!("insertvalue {wide} {half}, {meta_ty} {meta}, 1"))
    }

    /// A pointer to the place `p`, with its metadata if it has any.
    fn place_ptr(&mut self, p: PlaceRef) -> String {
        match p.meta {
            Some(meta) => {
                let scalar = if matches!(self.cx.tcx.kind(p.ty), TyKind::Dyn(_)) {
                    Scalar::DynPtr
                } else {
                    Scalar::FatPtr
                };
                self.wide_ptr(scalar, &p.addr, &meta)
            }
            None => p.addr,
        }
    }

    /// The address in a pointer, thin or wide.
    fn thin(&mut self, ptr: &Imm, scalar: Scalar) -> String {
        if scalar.is_wide() {
            let wide = self.llvm_ty(scalar);
            self.val(format!("extractvalue {wide} {}, 0", ptr.val()))
        } else {
            ptr.val().to_string()
        }
    }

    // -----------------------------------------------------------------------------------------
    // Operators
    // -----------------------------------------------------------------------------------------

    fn binop(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Imm {
        let ty = self.operand_ty(a);
        // References compare what they point to, and aggregates field by field: with the
        // type's `==` function, given where the two values are.
        let plain = match self.repr(ty) {
            Repr::Scalar(Scalar::Int { .. } | Scalar::Bool | Scalar::Float(_)) => true,
            Repr::Scalar(Scalar::Ptr) => !matches!(self.cx.tcx.kind(ty), TyKind::Ref(..)),
            _ => false,
        };
        if matches!(op, BinOp::Eq | BinOp::Ne) && !plain {
            let (Some(x), Some(y)) = (self.operand_addr(a), self.operand_addr(b)) else {
                return Imm::Poison;
            };
            let eq = self.cx.eq_fn(ty, self.span);
            let same = self.val(format!("call i1 {eq}(ptr {x}, ptr {y})"));
            return Imm::Scalar(if op == BinOp::Eq {
                same
            } else {
                self.val(format!("xor i1 {same}, true"))
            });
        }
        let (av, bv) = (self.operand(a), self.operand(b));
        let Some(scalar) = self.scalar(ty) else {
            return self.unsupported(&format!(
                "`{}` on `{}`",
                op.symbol(),
                self.cx.tcx.ty_to_string(ty)
            ));
        };
        let lt = self.llvm_ty(scalar);
        let signed = match scalar {
            Scalar::Float(_) => {
                let instr = match op {
                    BinOp::Add => "fadd",
                    BinOp::Sub => "fsub",
                    BinOp::Mul => "fmul",
                    BinOp::Div => "fdiv",
                    BinOp::Rem => "frem",
                    BinOp::Eq => "fcmp oeq",
                    BinOp::Ne => "fcmp une",
                    BinOp::Lt => "fcmp olt",
                    BinOp::Le => "fcmp ole",
                    BinOp::Gt => "fcmp ogt",
                    BinOp::Ge => "fcmp oge",
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                        unreachable!("`{}` on a float", op.symbol())
                    }
                };
                return Imm::Scalar(self.val(format!("{instr} {lt} {}, {}", av.val(), bv.val())));
            }
            Scalar::FatPtr | Scalar::DynPtr => {
                let ty = self.cx.tcx.ty_to_string(ty);
                return self.unsupported(&format!("comparing `{ty}`s"));
            }
            Scalar::Int { signed, .. } => signed,
            Scalar::Bool | Scalar::Ptr => false,
        };
        let b = match op {
            BinOp::Shl | BinOp::Shr => self.shift_amount(bv, b, scalar),
            _ => bv.val().to_string(),
        };
        let pick = |s: &'static str, u: &'static str| if signed { s } else { u };
        let instr = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => pick("sdiv", "udiv"),
            BinOp::Rem => pick("srem", "urem"),
            BinOp::BitAnd => "and",
            BinOp::BitOr => "or",
            BinOp::BitXor => "xor",
            BinOp::Shl => "shl",
            BinOp::Shr => pick("ashr", "lshr"),
            BinOp::Eq => "icmp eq",
            BinOp::Ne => "icmp ne",
            BinOp::Lt => pick("icmp slt", "icmp ult"),
            BinOp::Le => pick("icmp sle", "icmp ule"),
            BinOp::Gt => pick("icmp sgt", "icmp ugt"),
            BinOp::Ge => pick("icmp sge", "icmp uge"),
        };
        Imm::Scalar(self.val(format!("{instr} {lt} {}, {b}", av.val())))
    }

    /// A shift's amount, `b`, made the width of the value shifted, which LLVM wants. The MIR
    /// checks that it's less than that width first.
    fn shift_amount(&mut self, bv: Imm, b: &Operand, shifted: Scalar) -> String {
        let b_ty = self.operand_ty(b);
        let (Some(Scalar::Int { bits: from, .. }), Scalar::Int { bits: to, .. }) =
            (self.scalar(b_ty), shifted)
        else {
            return bv.val().to_string();
        };
        match from.cmp(&to) {
            std::cmp::Ordering::Equal => bv.val().to_string(),
            std::cmp::Ordering::Greater => self.val(format!("trunc i{from} {} to i{to}", bv.val())),
            std::cmp::Ordering::Less => self.val(format!("zext i{from} {} to i{to}", bv.val())),
        }
    }

    /// `(result, overflowed)`: the result wrapped, and whether that changed it.
    fn checked_binop(&mut self, op: BinOp, a: &Operand, b: &Operand) -> (Imm, Imm) {
        let ty = self.operand_ty(a);
        let Some(Scalar::Int { bits, signed }) = self.scalar(ty) else {
            let ty = self.cx.tcx.ty_to_string(ty);
            return (
                self.unsupported(&format!("checked arithmetic on `{ty}`")),
                Imm::Poison,
            );
        };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let (av, bv) = (self.operand(a), self.operand(b));
                let name = format!(
                    "llvm.{}{}.with.overflow.i{bits}",
                    if signed { "s" } else { "u" },
                    match op {
                        BinOp::Add => "add",
                        BinOp::Sub => "sub",
                        _ => "mul",
                    }
                );
                let pair = format!("{{ i{bits}, i1 }}");
                self.cx.declare(&name, || {
                    format!("declare {pair} @{name}(i{bits}, i{bits})\n")
                });
                let r = self.val(format!(
                    "call {pair} @{name}(i{bits} {}, i{bits} {})",
                    av.val(),
                    bv.val()
                ));
                let result = self.val(format!("extractvalue {pair} {r}, 0"));
                let overflowed = self.val(format!("extractvalue {pair} {r}, 1"));
                (Imm::Scalar(result), Imm::Scalar(overflowed))
            }
            // Too big a shift overflows; the result doesn't matter then, as the assertion
            // after fails.
            BinOp::Shl | BinOp::Shr => {
                let result = self.binop(op, a, b);
                let b_ty = self.operand_ty(b);
                let amount = self.operand(b);
                let Some(Scalar::Int { bits: b_bits, .. }) = self.scalar(b_ty) else {
                    unreachable!("a shift by a `{}`", self.cx.tcx.ty_to_string(b_ty));
                };
                // Unsigned, so a negative amount is too big too.
                let overflowed = if b_bits >= 17 || u32::from(bits) < (1u32 << b_bits) {
                    let limit = int_lit(&BigInt::from(bits), b_bits);
                    self.val(format!("icmp uge i{b_bits} {}, {limit}", amount.val()))
                } else {
                    "false".to_string()
                };
                (result, Imm::Scalar(overflowed))
            }
            _ => (
                self.unsupported(&format!("checked `{}`", op.symbol())),
                Imm::Poison,
            ),
        }
    }

    fn unop(&mut self, op: UnOp, a: &Operand) -> Imm {
        let ty = self.operand_ty(a);
        let av = self.operand(a);
        let Some(scalar) = self.scalar(ty) else {
            return self.unsupported(&format!(
                "this operator on `{}`",
                self.cx.tcx.ty_to_string(ty)
            ));
        };
        let lt = self.llvm_ty(scalar);
        Imm::Scalar(match (op, scalar) {
            (UnOp::Neg, Scalar::Float(_)) => self.val(format!("fneg {lt} {}", av.val())),
            (UnOp::Neg, _) => self.val(format!("sub {lt} 0, {}", av.val())),
            (UnOp::Not, Scalar::Bool) => self.val(format!("xor i1 {}, true", av.val())),
            (UnOp::Not, _) => self.val(format!("xor {lt} {}, -1", av.val())),
        })
    }

    fn cast(&mut self, kind: CastKind, op: &Operand, to: Ty) -> Imm {
        let from = self.operand_ty(op);
        // The function is zero-sized: its type says which it is.
        if let CastKind::ReifyFnPointer = kind {
            let TyKind::FnDef(inst) = self.cx.tcx.kind(from) else {
                unreachable!("only functions become function pointers");
            };
            return Imm::Scalar(self.cx.fn_ref(&inst, self.span).0);
        }
        let v = self.operand(op);
        // The same bits.
        if let CastKind::Retype = kind {
            return v;
        }
        let (Some(fs), Some(ts)) = (self.scalar(from), self.scalar(to)) else {
            let (from, to) = (self.cx.tcx.ty_to_string(from), self.cx.tcx.ty_to_string(to));
            return self.unsupported(&format!("casting `{from}` to `{to}`"));
        };
        let (fl, tl) = (self.llvm_ty(fs), self.llvm_ty(ts));
        let int = |s: Scalar| match s {
            Scalar::Int { bits, signed } => (bits, signed),
            Scalar::Bool => (1, false),
            _ => unreachable!("not an integer: {s:?}"),
        };
        let float_bits = |s: Scalar| match s {
            Scalar::Float(float) => float.bits(),
            _ => unreachable!("not a float: {s:?}"),
        };
        let x = v.val().to_string();
        Imm::Scalar(match kind {
            CastKind::IntToInt => {
                let ((fb, signed), (tb, _)) = (int(fs), int(ts));
                match fb.cmp(&tb) {
                    std::cmp::Ordering::Equal => x,
                    std::cmp::Ordering::Greater => self.val(format!("trunc {fl} {x} to {tl}")),
                    std::cmp::Ordering::Less if signed => {
                        self.val(format!("sext {fl} {x} to {tl}"))
                    }
                    std::cmp::Ordering::Less => self.val(format!("zext {fl} {x} to {tl}")),
                }
            }
            CastKind::IntToFloat => {
                let instr = if int(fs).1 { "sitofp" } else { "uitofp" };
                self.val(format!("{instr} {fl} {x} to {tl}"))
            }
            // Saturating, as in Rust: out of range gives the nearest end, NaN gives 0.
            CastKind::FloatToInt => {
                let (bits, signed) = int(ts);
                let Scalar::Float(float) = fs else {
                    unreachable!("not a float")
                };
                let suffix = format!("f{}", float.bits());
                let name = format!(
                    "llvm.fpto{}i.sat.i{bits}.{suffix}",
                    if signed { "s" } else { "u" }
                );
                let ret = format!("i{bits}");
                self.cx
                    .declare(&name, || format!("declare {ret} @{name}({fl})\n"));
                self.val(format!("call i{bits} @{name}({fl} {x})"))
            }
            CastKind::FloatToFloat => match float_bits(fs).cmp(&float_bits(ts)) {
                std::cmp::Ordering::Equal => x,
                std::cmp::Ordering::Less => self.val(format!("fpext {fl} {x} to {tl}")),
                std::cmp::Ordering::Greater => self.val(format!("fptrunc {fl} {x} to {tl}")),
            },
            CastKind::PtrToPtr if fs.is_wide() && !ts.is_wide() => self.thin(&v, fs),
            CastKind::PtrToPtr => x,
            CastKind::Unsize => {
                let tcx = self.cx.tcx;
                let pointee = |ty: Ty| match tcx.kind(ty) {
                    TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) => pointee,
                    _ => unreachable!("unsizing something other than a pointer"),
                };
                match (tcx.kind(pointee(from)), tcx.kind(pointee(to))) {
                    (TyKind::Array(_, len), _) => self.fat_ptr(&x, &len.to_string()),
                    // A `dyn Sub` to a `dyn Super`: the supertrait's vtable.
                    (TyKind::Dyn(sub), TyKind::Dyn(tr)) => {
                        let path = tcx
                            .upcast_path(&sub, &tr, pointee(from))
                            .expect("typeck checked the upcast");
                        let ty = self.llvm_ty(Scalar::DynPtr);
                        let data = self.val(format!("extractvalue {ty} {x}, 0"));
                        let vtable = self.val(format!("extractvalue {ty} {x}, 1"));
                        let vtable = self.follow_path(vtable, &path);
                        self.wide_ptr(Scalar::DynPtr, &data, &vtable)
                    }
                    (_, TyKind::Dyn(tr)) => {
                        let vtable = self.cx.vtable(pointee(from), &tr, self.span);
                        self.wide_ptr(Scalar::DynPtr, &x, &vtable)
                    }
                    _ => unreachable!("unsizing a pointer to something other than an array"),
                }
            }
            CastKind::PtrToInt => {
                let ptr = self.thin(&v, fs);
                self.val(format!("ptrtoint ptr {ptr} to {tl}"))
            }
            CastKind::IntToPtr => self.val(format!("inttoptr {fl} {x} to ptr")),
            CastKind::ReifyFnPointer | CastKind::Retype => unreachable!("handled above"),
        })
    }

    // -----------------------------------------------------------------------------------------
    // Terminators
    // -----------------------------------------------------------------------------------------

    fn terminator(&mut self, kind: &TerminatorKind, ret: &Pass) {
        match kind {
            TerminatorKind::Goto(target) => self.ins(format!("br label %bb{}", target.index())),
            TerminatorKind::SwitchInt {
                discr,
                targets,
                otherwise,
            } => {
                let ty = self.operand_ty(discr);
                let v = self.operand(discr);
                let Some(scalar @ (Scalar::Int { .. } | Scalar::Bool)) = self.scalar(ty) else {
                    unreachable!("switching on a `{}`", self.cx.tcx.ty_to_string(ty));
                };
                let bits = match scalar {
                    Scalar::Int { bits, .. } => bits,
                    _ => 1,
                };
                let cases: Vec<String> = targets
                    .iter()
                    .map(|(value, block)| {
                        format!(
                            "i{bits} {}, label %bb{}",
                            int_lit(value, bits),
                            block.index()
                        )
                    })
                    .collect();
                self.ins(format!(
                    "switch i{bits} {}, label %bb{} [{}]",
                    v.val(),
                    otherwise.index(),
                    cases.join(" ")
                ));
            }
            TerminatorKind::Return => match ret {
                Pass::Direct { ty, .. } => {
                    let ret_ty = self.body.locals[RETURN_PLACE].ty;
                    let v = self.load(&self.slots[RETURN_PLACE.index()].clone(), ret_ty);
                    self.ins(format!("ret {ty} {}", v.val()));
                }
                Pass::Ignore | Pass::Indirect => self.ins("ret void".to_string()),
            },
            TerminatorKind::Unreachable => self.ins("unreachable".to_string()),
            TerminatorKind::Call {
                func,
                args,
                dest,
                target,
            } => {
                match func {
                    Operand::Const(Value::Fn(inst)) => self.call(inst, args, dest),
                    Operand::Const(Value::Builtin(name)) => self.builtin(*name, args, dest),
                    // A function's own type names it.
                    _ => match self.cx.tcx.kind(self.operand_ty(func)) {
                        TyKind::FnDef(inst) => self.call(&inst, args, dest),
                        _ => self.call_ptr(func, args, dest),
                    },
                }
                match target {
                    Some(target) => self.ins(format!("br label %bb{}", target.index())),
                    None => self.ins("unreachable".to_string()),
                }
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                let c = self.operand(cond);
                let ok = format!("label %bb{}", target.index());
                let (then, otherwise) = if *expected {
                    (ok, "label %panic".to_string())
                } else {
                    ("label %panic".to_string(), ok)
                };
                self.ins(format!("br i1 {}, {then}, {otherwise}", c.val()));
                self.panics = true;
            }
            TerminatorKind::Drop { place, target } => {
                let ty = place.ty(self.cx.tcx, &self.body.locals).ty;
                if self.cx.tcx.needs_drop(ty, self.span) {
                    let p = self.place(place);
                    let drop = self.cx.drop_fn(ty, self.span);
                    self.ins(format!("call void {drop}(ptr {})", p.addr));
                }
                self.ins(format!("br label %bb{}", target.index()));
            }
        }
    }

    /// A call of the function `inst`.
    fn call(&mut self, inst: &Instance, args: &[Operand], dest: &Place) {
        if let Some(slot) = self.cx.tcx.virtual_slot(inst) {
            return self.virtual_call(slot, args, dest);
        }
        let (name, abi) = self.cx.fn_ref(inst, self.span);
        let c_abi = self.cx.is_c_abi(inst.def);
        self.emit_call(name, abi, c_abi, args, dest);
    }

    /// A call of a trait's method on a `dyn` of it, or of a subtrait: of the function
    /// `slot` says, from the vtable `self` comes with, given `self` without it.
    fn virtual_call(&mut self, slot: VirtualSlot, args: &[Operand], dest: &Place) {
        let tcx = self.cx.tcx;
        let (receiver, rest) = args.split_first().expect("a virtual call has `self`");
        let wide = self.operand(receiver);
        let ty = self.llvm_ty(Scalar::DynPtr);
        let data = self.val(format!("extractvalue {ty} {}, 0", wide.val()));
        let vtable = self.val(format!("extractvalue {ty} {}, 1", wide.val()));
        let vtable = self.follow_path(vtable, &slot.path);
        let callee = self.vtable_slot(&vtable, slot.slot);
        // `self` is a thin pointer to the value, of whatever type it is.
        let thin = tcx.intern(TyKind::Ptr(Mutability::Const, tcx.types.unit));
        let mut imms = vec![(thin, Imm::Scalar(data))];
        imms.extend(rest.iter().map(|a| (self.operand_ty(a), self.operand(a))));
        self.emit_call_imms(callee, None, false, imms, dest);
    }

    /// The pointer in slot `slot` of `vtable`. A vtable never changes, which LLVM is told,
    /// so loads from one can be shared.
    fn vtable_slot(&mut self, vtable: &str, slot: usize) -> String {
        let usize = self.usize_ty();
        let at = self.val(format!(
            "getelementptr inbounds ptr, ptr {vtable}, {usize} {slot}"
        ));
        let align = self.cx.ptr_bits() / 8;
        self.val(format!(
            "load ptr, ptr {at}, align {align}, !invariant.load !{{}}"
        ))
    }

    /// The vtable reached from `vtable` through the supertraits' vtables `path` names (see
    /// [`VirtualSlot::path`]).
    fn follow_path(&mut self, mut vtable: String, path: &[usize]) -> String {
        for &i in path {
            vtable = self.vtable_slot(&vtable, VTABLE_HEADER + i);
        }
        vtable
    }

    /// A call through the function pointer `func`, whose type says its ABI.
    fn call_ptr(&mut self, func: &Operand, args: &[Operand], dest: &Place) {
        let TyKind::FnPtr(sig) = self.cx.tcx.kind(self.operand_ty(func)) else {
            unreachable!("only functions and function pointers are called");
        };
        let callee = self.operand(func);
        let Imm::Scalar(callee) = callee else {
            self.unsupported("this function pointer");
            return;
        };
        self.emit_call(callee, None, sig.abi.is_some(), args, dest);
    }

    /// A call of `callee`, a function or a pointer to one: as `abi` says if it's known
    /// already, or else as the arguments' types say, with the C ABI if `c_abi`.
    fn emit_call(
        &mut self,
        callee: String,
        abi: Option<FnAbi>,
        c_abi: bool,
        args: &[Operand],
        dest: &Place,
    ) {
        let imms = args
            .iter()
            .map(|a| (self.operand_ty(a), self.operand(a)))
            .collect();
        self.emit_call_imms(callee, abi, c_abi, imms, dest);
    }

    /// Like [`emit_call`](Self::emit_call), with the arguments' values and types.
    fn emit_call_imms(
        &mut self,
        callee: String,
        abi: Option<FnAbi>,
        c_abi: bool,
        args: Vec<(Ty, Imm)>,
        dest: &Place,
    ) {
        let dest = self.place(dest);
        let abi = match abi {
            Some(abi) => abi,
            None => {
                let arg_tys: Vec<Ty> = args.iter().map(|(ty, _)| *ty).collect();
                self.cx.fn_abi(&arg_tys, dest.ty, c_abi, self.span)
            }
        };
        let name = callee;

        let mut list = vec![];
        if let Pass::Indirect = abi.ret {
            list.push(format!("ptr {}", dest.addr));
        }
        for ((_, v), pass) in args.into_iter().zip(&abi.params) {
            match (pass.param(), v) {
                (None, _) => {}
                (Some(param), Imm::Scalar(v)) => list.push(format!("{param} {v}")),
                (Some(_), Imm::Mem(addr)) => list.push(format!("ptr {addr}")),
                (Some(param), Imm::Zst | Imm::Poison) => list.push(format!("{param} poison")),
            }
        }
        let call = format!("call {} {name}({})", abi.ret(), list.join(", "));
        match abi.ret {
            Pass::Direct { .. } => {
                let v = self.val(call);
                self.store(Imm::Scalar(v), &dest.addr, dest.ty);
            }
            Pass::Ignore | Pass::Indirect => self.ins(call),
        }
    }

    /// The intrinsics `core` is built on, for what can't be worked out while compiling.
    fn builtin(&mut self, name: Symbol, args: &[Operand], dest: &Place) {
        let dest = self.place(dest);
        let usize = self.usize_ty();
        let fat = self.fat_ty();
        let result = match name.as_str() {
            // `!`: running into one at run time is a bug the compiler couldn't see.
            "compile_error" => {
                self.trap();
                // The block's `unreachable` follows; start an unreachable block for it.
                self.next += 1;
                self.label(format!("dead{}", self.next));
                return;
            }
            "metadata" => {
                let p = self.operand(&args[0]);
                Imm::Scalar(self.val(format!("extractvalue {fat} {}, 1", p.val())))
            }
            "ptr_offset" => {
                let ty = self.operand_ty(&args[0]);
                let (p, n) = (self.operand(&args[0]), self.operand(&args[1]));
                let scalar = self.scalar(ty).expect("a pointer is a scalar");
                let thin = self.thin(&p, scalar);
                let moved = self.val(format!("getelementptr i8, ptr {thin}, {usize} {}", n.val()));
                if scalar.is_wide() {
                    let wide = self.llvm_ty(scalar);
                    Imm::Scalar(self.val(format!("insertvalue {wide} {}, ptr {moved}, 0", p.val())))
                } else {
                    Imm::Scalar(moved)
                }
            }
            "ptr_diff" => {
                let mut ints = vec![];
                for arg in &args[..2] {
                    let ty = self.operand_ty(arg);
                    let p = self.operand(arg);
                    let scalar = self.scalar(ty).expect("a pointer is a scalar");
                    let thin = self.thin(&p, scalar);
                    ints.push(self.val(format!("ptrtoint ptr {thin} to {usize}")));
                }
                Imm::Scalar(self.val(format!("sub {usize} {}, {}", ints[0], ints[1])))
            }
            "downcast" | "dyn_cast" => return self.dyn_query(name.as_str(), args, &dest),
            "drop_in_place" => {
                self.drop_in_place(&args[0]);
                return;
            }
            "volatile_read" => {
                let addr = self.thin_operand(&args[0]);
                match self.volatile_scalar(dest.ty, "volatile_read") {
                    Some(scalar) => {
                        let align = self.cx.layout(dest.ty, self.span).align;
                        let mem = scalar.mem(self.cx.ptr_bits());
                        let v = self.val(format!("load volatile {mem}, ptr {addr}, align {align}"));
                        if scalar == Scalar::Bool {
                            Imm::Scalar(self.val(format!("trunc i8 {v} to i1")))
                        } else {
                            Imm::Scalar(v)
                        }
                    }
                    None => Imm::Poison,
                }
            }
            "volatile_write" => {
                let addr = self.thin_operand(&args[0]);
                let ty = self.operand_ty(&args[1]);
                if let Some(scalar) = self.volatile_scalar(ty, "volatile_write") {
                    let v = self.operand(&args[1]).val().to_string();
                    let v = if scalar == Scalar::Bool {
                        self.val(format!("zext i1 {v} to i8"))
                    } else {
                        v
                    };
                    let align = self.cx.layout(ty, self.span).align;
                    let mem = scalar.mem(self.cx.ptr_bits());
                    self.ins(format!(
                        "store volatile {mem} {v}, ptr {addr}, align {align}"
                    ));
                }
                return;
            }
            "sizeof_val" | "alignof_val" => {
                let size = name.as_str() == "sizeof_val";
                Imm::Scalar(self.size_of_val(&args[0], size))
            }
            "memcpy" | "memmove" | "memset" => {
                let dst = self.thin_operand(&args[0]);
                let n = self.operand(&args[2]);
                let call = if name.as_str() == "memset" {
                    let byte = self.operand(&args[1]);
                    let intrinsic = format!("llvm.memset.p0.{usize}");
                    self.cx.declare(&intrinsic, || {
                        format!("declare void @{intrinsic}(ptr, i8, {usize}, i1)\n")
                    });
                    format!(
                        "call void @{intrinsic}(ptr {dst}, i8 {}, {usize} {}, i1 false)",
                        byte.val(),
                        n.val()
                    )
                } else {
                    let src = self.thin_operand(&args[1]);
                    let intrinsic = format!("llvm.{name}.p0.p0.{usize}");
                    self.cx.declare(&intrinsic, || {
                        format!("declare void @{intrinsic}(ptr, ptr, {usize}, i1)\n")
                    });
                    format!(
                        "call void @{intrinsic}(ptr {dst}, ptr {src}, {usize} {}, i1 false)",
                        n.val()
                    )
                };
                self.ins(call);
                return;
            }
            "typename_of" => {
                let (_, desc) = self.dyn_descriptor(&args[0]);
                let name_ptr = self.descriptor_field(&desc, 2, "ptr");
                let len = self.descriptor_field(&desc, 3, &usize);
                let with_ptr = self.val(format!("insertvalue {fat} poison, ptr {name_ptr}, 0"));
                Imm::Scalar(self.val(format!("insertvalue {fat} {with_ptr}, {usize} {len}, 1")))
            }
            // Run here, the code isn't running while compiling, and the value wasn't a
            // constant (or typeck would have answered).
            "is_constant" | "is_comptime" => Imm::Scalar("false".to_string()),
            "same_type" => {
                let (_, a) = self.dyn_descriptor(&args[0]);
                let (_, b) = self.dyn_descriptor(&args[1]);
                let same_ptr = self.val(format!("icmp eq ptr {a}, {b}"));
                let (b_lo, b_hi) = (
                    self.descriptor_field(&b, 0, "i64"),
                    self.descriptor_field(&b, 1, "i64"),
                );
                let same_hash = self.has_hash(&a, &b_lo, &b_hi);
                Imm::Scalar(self.val(format!("or i1 {same_ptr}, {same_hash}")))
            }
            other => self.unsupported(&format!("`@{other}` at run time")),
        };
        self.store(result, &dest.addr, dest.ty);
    }

    /// The scalar `ty` is, for `@name`, which reads or writes it in one access; reported if
    /// it isn't one.
    fn volatile_scalar(&mut self, ty: Ty, name: &str) -> Option<Scalar> {
        let scalar = self.scalar(ty);
        if scalar.is_none_or(|s| s.is_wide()) {
            let ty = self.cx.tcx.ty_to_string(ty);
            self.cx.error(self.span, format!("`@{name}` takes a pointer to an integer, float, `bool`, `char` or thin pointer, not to `{ty}`"));
            return None;
        }
        scalar
    }

    /// The address the pointer `op` holds, without a length or vtable.
    fn thin_operand(&mut self, op: &Operand) -> String {
        let ty = self.operand_ty(op);
        let p = self.operand(op);
        let scalar = self.scalar(ty).expect("a pointer is a scalar");
        self.thin(&p, scalar)
    }

    /// The length or vtable a pointer to an unsized value holds.
    fn pointer_meta(&mut self, op: &Operand) -> String {
        let ty = self.operand_ty(op);
        let p = self.operand(op);
        let scalar = self.scalar(ty).expect("a pointer is a scalar");
        let wide = self.llvm_ty(scalar);
        self.val(format!("extractvalue {wide} {}, 1", p.val()))
    }

    /// `@sizeof_val(p)`, or with `size` false, `@alignof_val(p)`.
    fn size_of_val(&mut self, op: &Operand, size: bool) -> String {
        let tcx = self.cx.tcx;
        let usize = self.usize_ty();
        let pointee = tcx
            .pointee(self.operand_ty(op))
            .expect("checked to be a pointer");
        match tcx.kind(pointee) {
            TyKind::Str if size => self.pointer_meta(op),
            TyKind::Str => "1".to_string(),
            TyKind::Slice(elem) => {
                let layout = self.cx.layout(elem, self.span);
                if !size {
                    return layout.align.to_string();
                }
                let len = self.pointer_meta(op);
                self.val(format!("mul {usize} {len}, {}", layout.size))
            }
            // Slots 2 and 3 of the vtable.
            TyKind::Dyn(_) => {
                let vtable = self.pointer_meta(op);
                let slot = if size { 2 } else { 3 };
                let at = self.val(format!(
                    "getelementptr inbounds ptr, ptr {vtable}, {usize} {slot}"
                ));
                let align = self.cx.ptr_bits() / 8;
                self.val(format!(
                    "load {usize}, ptr {at}, align {align}, !invariant.load !{{}}"
                ))
            }
            _ => {
                let layout = self.cx.layout(pointee, self.span);
                (if size { layout.size } else { layout.align }).to_string()
            }
        }
    }

    /// `@drop_in_place(p)`: the drop glue of what `p` points to, through its vtable for a
    /// `dyn` (where it's null if there's nothing to drop).
    fn drop_in_place(&mut self, op: &Operand) {
        let tcx = self.cx.tcx;
        let pointee = tcx
            .pointee(self.operand_ty(op))
            .expect("checked to be a pointer");
        let addr = self.thin_operand(op);
        if let TyKind::Dyn(_) = tcx.kind(pointee) {
            let vtable = self.pointer_meta(op);
            let glue = self.vtable_slot(&vtable, 1);
            let some = self.val(format!("icmp ne ptr {glue}, null"));
            self.next += 1;
            let (call, done) = (
                format!("drop{}", self.next),
                format!("dropped{}", self.next),
            );
            self.ins(format!("br i1 {some}, label %{call}, label %{done}"));
            self.label(call);
            self.ins(format!("call void {glue}(ptr {addr})"));
            self.ins(format!("br label %{done}"));
            self.label(done);
        } else if tcx.needs_drop(pointee, self.span) {
            let glue = self.cx.drop_fn(pointee, self.span);
            self.ins(format!("call void {glue}(ptr {addr})"));
        }
    }

    /// The address a pointer to a `dyn` holds, and the type descriptor its vtable points
    /// to.
    fn dyn_descriptor(&mut self, ptr: &Operand) -> (String, String) {
        let ty = self.operand_ty(ptr);
        let p = self.operand(ptr);
        let scalar = self.scalar(ty).expect("a pointer is a scalar");
        let wide = self.llvm_ty(scalar);
        let addr = self.val(format!("extractvalue {wide} {}, 0", p.val()));
        let vtable = self.val(format!("extractvalue {wide} {}, 1", p.val()));
        let desc = self.vtable_slot(&vtable, 0);
        (addr, desc)
    }

    /// Field `index` of the type descriptor `desc` (see
    /// [`DESCRIPTOR_HEADER`](crate::tcx::DESCRIPTOR_HEADER)), of LLVM
    /// type `ty`. Field 7, and an index into it, is an entry.
    fn descriptor_field(&mut self, desc: &str, index: usize, ty: &str) -> String {
        let desc_ty = self.cx.descriptor_ty();
        let at = self.val(format!(
            "getelementptr inbounds {desc_ty}, ptr {desc}, i32 0, i32 {index}"
        ));
        self.val(format!(
            "load {ty}, ptr {at}, align 8, !invariant.load !{{}}"
        ))
    }

    /// Whether the type descriptor `desc` holds the hash `lo`, `hi` (LLVM `i64` values).
    fn has_hash(&mut self, desc: &str, lo: &str, hi: &str) -> String {
        let (a_lo, a_hi) = (
            self.descriptor_field(desc, 0, "i64"),
            self.descriptor_field(desc, 1, "i64"),
        );
        let same_lo = self.val(format!("icmp eq i64 {a_lo}, {lo}"));
        let same_hi = self.val(format!("icmp eq i64 {a_hi}, {hi}"));
        self.val(format!("and i1 {same_lo}, {same_hi}"))
    }

    /// `@downcast(S, d)` or `@dyn_cast(dyn B, d)` into `dest`, an `Option`: `Some` with
    /// `d` as a pointer to `S` if the type descriptor `d`'s vtable points to has `S`'s hash
    /// (it's of `S`), or with `d`'s address and the vtable for `B` from the descriptor's
    /// entry with `B`'s key; else `None`.
    fn dyn_query(&mut self, name: &str, args: &[Operand], dest: &PlaceRef) {
        let tcx = self.cx.tcx;
        let Operand::Const(Value::Type(to)) = &args[0] else {
            unreachable!("`@{name}`'s first argument is a type");
        };
        let (addr, desc) = self.dyn_descriptor(&args[1]);
        let halves = |hash: u128| (hash as u64 as i64, (hash >> 64) as u64 as i64);
        self.next += 1;
        let n = self.next;
        let (some, none, end) = (
            format!("query{n}.some"),
            format!("query{n}.none"),
            format!("query{n}.end"),
        );
        let payload = if name == "downcast" {
            let (lo, hi) = halves(tcx.type_hash(*to));
            let same = self.has_hash(&desc, &lo.to_string(), &hi.to_string());
            self.ins(format!("br i1 {same}, label %{some}, label %{none}"));
            self.label(some);
            addr
        } else {
            // The entries, one by one, until one has the key.
            let TyKind::Dyn(tr) = tcx.kind(*to) else {
                unreachable!("`@dyn_cast` to a `dyn`");
            };
            let Ok(key) = tcx.dyn_query_key(&tr, *to) else {
                self.cx.failed = true;
                return;
            };
            let (lo, hi) = halves(key);
            let usize = self.usize_ty();
            let desc_ty = self.cx.descriptor_ty();
            let count = self.descriptor_field(&desc, 6, &usize);
            let (head, body) = (format!("query{n}.head"), format!("query{n}.body"));
            let (before, i, next) = (
                self.block.clone(),
                format!("%query{n}.i"),
                format!("%query{n}.next"),
            );
            self.ins(format!("br label %{head}"));
            self.label(head.clone());
            self.ins(format!(
                "{i} = phi {usize} [ 0, %{before} ], [ {next}, %{body} ]"
            ));
            let done = self.val(format!("icmp eq {usize} {i}, {count}"));
            self.ins(format!("br i1 {done}, label %{none}, label %{body}"));
            self.label(body);
            let field = |this: &mut Self, f: usize, ty: &str| {
                let at = this.val(format!("getelementptr inbounds {desc_ty}, ptr {desc}, i32 0, i32 7, {usize} {i}, i32 {f}"));
                this.val(format!(
                    "load {ty}, ptr {at}, align 8, !invariant.load !{{}}"
                ))
            };
            let (e_lo, e_hi) = (field(self, 0, "i64"), field(self, 1, "i64"));
            let same_lo = self.val(format!("icmp eq i64 {e_lo}, {lo}"));
            let same_hi = self.val(format!("icmp eq i64 {e_hi}, {hi}"));
            let same = self.val(format!("and i1 {same_lo}, {same_hi}"));
            self.ins(format!("{next} = add nuw {usize} {i}, 1"));
            self.ins(format!("br i1 {same}, label %{some}, label %{head}"));
            self.label(some);
            let vtable = field(self, 2, "ptr");
            let with_addr = self.val(format!("insertvalue {{ ptr, ptr }} poison, ptr {addr}, 0"));
            self.val(format!(
                "insertvalue {{ ptr, ptr }} {with_addr}, ptr {vtable}, 1"
            ))
        };
        let Ok((some_variant, none_variant)) = tcx.option_variants(dest.ty, self.span) else {
            self.cx.failed = true;
            return;
        };
        let TyKind::Adt(option) = tcx.kind(dest.ty) else {
            unreachable!("`@{name}` gives an `Option`");
        };
        let Some(Value::Type(ptr_ty)) = option.generics.first().cloned() else {
            unreachable!("an `Option` of a pointer");
        };
        let offset = self.cx.layout(dest.ty, self.span).variant_offsets[some_variant as usize][0];
        let at = self.offset(&dest.addr, offset);
        self.store(Imm::Scalar(payload), &at, ptr_ty);
        let tag = self.cx.tag_info(dest.ty, self.span);
        if let Some(tag) = &tag {
            tag.write(self, &dest.addr, some_variant);
        }
        self.ins(format!("br label %{end}"));
        self.label(none);
        if let Some(tag) = &tag {
            tag.write(self, &dest.addr, none_variant);
        }
        self.ins(format!("br label %{end}"));
        self.label(end);
    }
}
