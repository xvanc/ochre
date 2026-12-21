//! Prints MIR, for `--mir` and tests:
//!
//! ```text
//! fn add(a@_1: u32, b@_2: u32): u32 {
//!     let _3: (u32, bool);
//!
//!     bb0: {
//!         _3 = checked_add(copy _1, copy _2);
//!         assert(!move _3.1, "attempt to compute `{} + {}`, which would overflow", copy _1, copy _2) -> bb1;
//!     }
//!
//!     bb1: {
//!         _0 = move _3.0;
//!         return;
//!     }
//! }
//! ```
//!
//! `_0` is the return value. A variable's local is shown with its name where it's declared,
//! as `x@_4`, like the HIR printer's names.

use std::fmt::Write;

use crate::{
    ast::Mutability,
    eval::Value,
    index::Idx,
    mir::{
        AggregateKind, Body, Build, CastKind, Local, Operand, Place, PlaceTy, Proj, Rvalue,
        StatementKind, TerminatorKind, UnOp,
    },
    tcx::TyCtxt,
    ty::TyKind,
};

/// `body`, in the format above.
pub fn print(tcx: &TyCtxt<'_>, body: &Body) -> String {
    let p = Printer { tcx, body };
    let mut out = String::new();
    let params: Vec<String> = (1..=body.arg_count)
        .map(|i| p.decl(Local::new(i)))
        .collect();
    let _ = write!(
        out,
        "fn {}({})",
        tcx.instance_name(&body.inst),
        params.join(", ")
    );
    let ret = body.locals[crate::mir::RETURN_PLACE].ty;
    if ret != tcx.types.unit {
        let _ = write!(out, ": {}", tcx.ty_to_string(ret));
    }
    out.push_str(" {\n");
    for i in body.arg_count + 1..body.locals.len() {
        let local = Local::new(i);
        let mutable = body.locals[local].var.is_some_and(|v| v.mutable);
        let _ = writeln!(
            out,
            "    let {}{};",
            if mutable { "mut " } else { "" },
            p.decl(local)
        );
    }
    for (id, block) in body.blocks.iter_enumerated() {
        // A blank line between blocks, and after the locals if there are any.
        if id != crate::mir::START_BLOCK || body.locals.len() > body.arg_count + 1 {
            out.push('\n');
        }
        let _ = writeln!(out, "    {id}: {{");
        for stmt in &block.stmts {
            let _ = writeln!(out, "        {};", p.statement(&stmt.kind));
        }
        let _ = writeln!(out, "        {};", p.terminator(&block.terminator.kind));
        out.push_str("    }\n");
    }
    out.push_str("}\n");
    out
}

struct Printer<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    body: &'a Body,
}

impl Printer<'_, '_> {
    /// `x@_4: u32`, or for a temporary, `_4: u32`.
    fn decl(&self, local: Local) -> String {
        let decl = &self.body.locals[local];
        let ty = self.tcx.ty_to_string(decl.ty);
        match decl.var {
            Some(var) => format!("{}@{local}: {ty}", var.name),
            None => format!("{local}: {ty}"),
        }
    }

    fn statement(&self, kind: &StatementKind) -> String {
        match kind {
            StatementKind::Assign(place, rvalue) => {
                format!("{} = {}", self.place(place), self.rvalue(rvalue))
            }
            StatementKind::StorageLive(local) => format!("storage_live({local})"),
            StatementKind::StorageDead(local) => format!("storage_dead({local})"),
            StatementKind::Snapshot(opaque, op) => {
                let ty = self.tcx.intern(crate::ty::TyKind::Opaque(*opaque));
                format!(
                    "opaque({}) = {}",
                    self.tcx.ty_to_string(ty),
                    self.operand(op)
                )
            }
        }
    }

    fn terminator(&self, kind: &TerminatorKind) -> String {
        match kind {
            TerminatorKind::Goto(target) => format!("goto -> {target}"),
            TerminatorKind::SwitchInt {
                discr,
                targets,
                otherwise,
            } => {
                let mut arms: Vec<String> =
                    targets.iter().map(|(n, b)| format!("{n}: {b}")).collect();
                arms.push(format!("otherwise: {otherwise}"));
                format!("switch({}) -> [{}]", self.operand(discr), arms.join(", "))
            }
            TerminatorKind::Return => "return".to_string(),
            TerminatorKind::Unreachable => "unreachable".to_string(),
            TerminatorKind::Drop { place, target } => {
                format!("drop({}) -> {target}", self.place(place))
            }
            TerminatorKind::Call {
                func,
                args,
                dest,
                target,
            } => {
                let func = match func {
                    Operand::Const(Value::Fn(inst)) => self.tcx.instance_name(inst),
                    Operand::Const(Value::Builtin(name)) => format!("@{name}"),
                    other => self.operand(other),
                };
                let args: Vec<String> = args.iter().map(|a| self.operand(a)).collect();
                let target = match target {
                    Some(target) => target.to_string(),
                    None => "!".to_string(),
                };
                format!(
                    "{} = {func}({}) -> {target}",
                    self.place(dest),
                    args.join(", ")
                )
            }
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target,
            } => {
                let mut parts = vec![format!(
                    "{}{}",
                    if *expected { "" } else { "!" },
                    self.operand(cond)
                )];
                parts.push(format!("{:?}", msg.template()));
                parts.extend(msg.operands().into_iter().map(|o| self.operand(o)));
                format!("assert({}) -> {target}", parts.join(", "))
            }
        }
    }

    fn place(&self, place: &Place) -> String {
        let tcx = self.tcx;
        let mut s = place.local.to_string();
        let mut place_ty = PlaceTy {
            ty: self.body.locals[place.local].ty,
            variant: None,
        };
        for (i, proj) in place.projection.iter().enumerate() {
            s = match *proj {
                Proj::Deref => format!("(*{s})"),
                Proj::Field(index, _) => format!("{s}.{}", self.field_name(place_ty, index)),
                Proj::Downcast(variant) => {
                    format!("({s} as {})", tcx.variant_name(place_ty.ty, variant))
                }
                Proj::Index(local) => format!("{s}[{local}]"),
                // The field at the offset in a vtable slot, after going through
                // supertraits' vtables: `(*d).vtable[2.7]`; or the constant the slot
                // points to: `*(*d).vtable[2.7]`.
                Proj::DynField(ref slot, _) | Proj::DynConst(ref slot, _) => {
                    let path: Vec<String> = slot
                        .path
                        .iter()
                        .map(|i| i.to_string())
                        .chain([slot.slot.to_string()])
                        .collect();
                    let deref = if matches!(proj, Proj::DynConst(..)) {
                        "*"
                    } else {
                        ""
                    };
                    format!("{deref}{s}.vtable[{}]", path.join("."))
                }
            };
            let prefix = Place {
                local: place.local,
                projection: place.projection[..=i].to_vec(),
            };
            place_ty = prefix.ty(tcx, &self.body.locals);
        }
        s
    }

    /// The name of field `index` of what `place_ty` is: `x`, or of a tuple, `0`.
    fn field_name(&self, place_ty: PlaceTy, index: u32) -> String {
        let tcx = self.tcx;
        if let TyKind::Adt(_) = tcx.kind(place_ty.ty)
            && let Ok(fields) = tcx.adt_fields(place_ty.ty, self.body.span)
        {
            let fields = match (&*fields, place_ty.variant) {
                (crate::tcx::AdtFields::Struct(fields), _) => fields,
                (crate::tcx::AdtFields::Enum(info), Some(v)) => &info.variants[v as usize].fields,
                (crate::tcx::AdtFields::Enum(_), None) => return index.to_string(),
            };
            return fields[index as usize].name.symbol.to_string();
        }
        index.to_string()
    }

    fn operand(&self, op: &Operand) -> String {
        match op {
            Operand::Copy(place) => format!("copy {}", self.place(place)),
            Operand::Move(place) => format!("move {}", self.place(place)),
            Operand::Const(value) => format!("const {}", self.constant(value)),
        }
    }

    /// A number with its type, as `5_u32`; anything else as it's written.
    fn constant(&self, value: &Value) -> String {
        let tcx = self.tcx;
        match value {
            Value::Int(..) | Value::Float(..) => {
                let ty = tcx.type_of_value(value);
                format!("{}_{}", tcx.value_to_string(value), tcx.ty_to_string(ty))
            }
            _ => tcx.value_to_string(value),
        }
    }

    fn operands(&self, ops: &[Operand]) -> String {
        ops.iter()
            .map(|o| self.operand(o))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn rvalue(&self, rvalue: &Rvalue) -> String {
        let tcx = self.tcx;
        match rvalue {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::Ref(m, place) => {
                let m = if *m == crate::ast::Mutability::Mut {
                    "mut "
                } else {
                    ""
                };
                format!("&{m}{}", self.place(place))
            }
            Rvalue::Global(def) => format!("global({})", tcx.hir.def_path(*def)),
            Rvalue::BinaryOp(op, a, b) => {
                format!("{}({}, {})", op.name(), self.operand(a), self.operand(b))
            }
            Rvalue::CheckedBinaryOp(op, a, b) => {
                format!(
                    "checked_{}({}, {})",
                    op.name(),
                    self.operand(a),
                    self.operand(b)
                )
            }
            Rvalue::UnaryOp(op, a) => {
                let name = match op {
                    UnOp::Neg => "neg",
                    UnOp::Not => "not",
                };
                format!("{name}({})", self.operand(a))
            }
            Rvalue::Cast(kind, op, ty) => {
                let kind = match kind {
                    CastKind::IntToInt => "int_to_int",
                    CastKind::IntToFloat => "int_to_float",
                    CastKind::FloatToInt => "float_to_int",
                    CastKind::FloatToFloat => "float_to_float",
                    CastKind::PtrToPtr => "ptr_to_ptr",
                    CastKind::Unsize => "unsize",
                    CastKind::PtrToInt => "ptr_to_int",
                    CastKind::IntToPtr => "int_to_ptr",
                    CastKind::ReifyFnPointer => "reify_fn_pointer",
                    CastKind::Retype => "retype",
                };
                format!("{} as {} ({kind})", self.operand(op), tcx.ty_to_string(*ty))
            }
            Rvalue::Aggregate(kind, ops) => match kind {
                AggregateKind::Tuple if ops.len() == 1 => format!("({},)", self.operand(&ops[0])),
                AggregateKind::Tuple => format!("({})", self.operands(ops)),
                AggregateKind::Array(_) => format!("[{}]", self.operands(ops)),
                AggregateKind::Adt(ty, variant) => {
                    let mut name = tcx.ty_to_string(*ty);
                    // `(bool | u8).u8(..)`, the variant of a union.
                    if tcx.union_members(*ty).is_some() {
                        name = format!("({name})");
                    }
                    let place_ty = PlaceTy {
                        ty: *ty,
                        variant: *variant,
                    };
                    if let Some(v) = variant {
                        name = format!("{name}.{}", tcx.variant_name(*ty, *v));
                    }
                    let fields: Vec<String> = ops
                        .iter()
                        .enumerate()
                        .map(|(i, o)| (self.field_name(place_ty, i as u32), self.operand(o)))
                        .map(|(n, o)| {
                            if n.parse::<u32>().is_ok() {
                                o
                            } else {
                                format!("{n}: {o}")
                            }
                        })
                        .collect();
                    let positional =
                        ops.is_empty() || self.field_name(place_ty, 0).parse::<u32>().is_ok();
                    match (positional, fields.is_empty()) {
                        (_, true) => name,
                        (true, false) => format!("{name}({})", fields.join(", ")),
                        (false, false) => format!("{name} {{ {} }}", fields.join(", ")),
                    }
                }
            },
            Rvalue::Repeat(op, n) => format!("[{}; {n}]", self.operand(op)),
            Rvalue::Discriminant(place) => format!("discriminant({})", self.place(place)),
            Rvalue::Len(place) => format!("len({})", self.place(place)),
            Rvalue::Build(build, ops) => {
                let ops: Vec<_> = ops.iter().map(|o| self.operand(o)).collect();
                let m = |m: &Mutability| if *m == Mutability::Mut { "mut " } else { "" };
                match build {
                    Build::PtrTy(mt) => format!("ptr_ty({}{})", m(mt), ops.join(", ")),
                    Build::RefTy(mt) => format!("ref_ty({}{})", m(mt), ops.join(", ")),
                    Build::SliceTy => format!("slice_ty({})", ops.join(", ")),
                    Build::UnionTy => format!("union_ty({})", ops.join(", ")),
                    Build::ArrayTy => format!("array_ty({})", ops.join(", ")),
                    Build::Instantiate => format!("instantiate({})", ops.join(", ")),
                    Build::Item(def) => {
                        format!("item({}, {})", self.tcx.def_name(*def), ops.join(", "))
                    }
                }
            }
        }
    }
}
