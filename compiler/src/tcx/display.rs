//! Types and values as they're written in source, for messages.

use num_bigint::BigInt;

use crate::{
    ast::{Mutability, RangeLimits, byte_str_to_string},
    eval::{AllocId, AllocKind, Value},
    hir::{DefId, DefKind, ExprKind, Hir, VariantData},
    tcx::TyCtxt,
    ty::{InferTy, Instance, Opaque, Ty, TyKind},
};

impl TyCtxt<'_> {
    pub fn ty_to_string(&self, ty: Ty) -> String {
        match self.kind(ty) {
            TyKind::Tuple(tys) => {
                let tys: Vec<_> = tys.iter().map(|&t| self.ty_to_string(t)).collect();
                tuple_string(&tys)
            }
            TyKind::Pattern(base, ranges) => {
                let value = |n: &BigInt| match self.kind(base) {
                    TyKind::Char => match u32::try_from(n).ok().and_then(char::from_u32) {
                        Some(c) => format!("{c:?}"),
                        None => format!("'\\u{{{n:x}}}'"),
                    },
                    _ => n.to_string(),
                };
                let (min, max) = match self.kind(base) {
                    TyKind::Int(int) => self.int_range(int),
                    _ => (BigInt::ZERO, BigInt::from(u32::from(char::MAX))),
                };
                let parts: Vec<String> = ranges
                    .iter()
                    .map(|(lo, hi)| match (lo == hi, *lo == min, *hi == max) {
                        (true, ..) => value(lo),
                        (_, true, _) => format!("..={}", value(hi)),
                        (_, _, true) => format!("{}..", value(lo)),
                        _ => format!("{}..={}", value(lo), value(hi)),
                    })
                    .collect();
                format!("{} is {}", self.ty_to_string(base), parts.join(" | "))
            }
            TyKind::Never => "!".to_string(),
            TyKind::Bool => "bool".to_string(),
            TyKind::Char => "char".to_string(),
            TyKind::Str => "str".to_string(),
            TyKind::Int(int) => int.name(),
            TyKind::UntypedInt => "{integer}".to_string(),
            TyKind::Float(float) => float.name().to_string(),
            TyKind::UntypedFloat => "{float}".to_string(),
            TyKind::Type => "type".to_string(),
            TyKind::Trait => "trait".to_string(),
            TyKind::Module => "module".to_string(),
            TyKind::Builtin => "builtin".to_string(),
            TyKind::VariantCtor(enum_ty, index) => {
                format!(
                    "{}.{}",
                    self.ty_to_string(enum_ty),
                    self.variant_name(enum_ty, index)
                )
            }
            TyKind::Range(int) => format!("Range({})", self.ty_to_string(int)),
            TyKind::Ref(m, pointee) => {
                format!("&{}{}", mut_prefix(m), self.ty_operand_string(pointee))
            }
            TyKind::Ptr(m, pointee) => {
                format!("*{}{}", mut_prefix(m), self.ty_operand_string(pointee))
            }
            TyKind::Slice(elem) => format!("[]{}", self.ty_operand_string(elem)),
            TyKind::Array(elem, len) => format!("[{len}]{}", self.ty_operand_string(elem)),
            TyKind::FnPtr(sig) => {
                let mut s = String::new();
                if let Some(abi) = sig.abi {
                    s.push_str("extern ");
                    if !abi.as_str().is_empty() {
                        s.push_str(&format!("{:?} ", abi.as_str()));
                    }
                }
                let params: Vec<_> = sig.params.iter().map(|&p| self.ty_to_string(p)).collect();
                s.push_str(&format!("fn({})", params.join(", ")));
                if sig.ret != self.types.unit {
                    s.push_str(&format!(": {}", self.ty_to_string(sig.ret)));
                }
                s
            }
            TyKind::FnDef(inst) => format!("fn {}", self.instance_name(&inst)),
            TyKind::Adt(_) if let Some(members) = self.union_members(ty) => {
                // A member that would take the `|`s after it is in parentheses.
                let members: Vec<_> = members
                    .into_iter()
                    .map(|m| match self.kind(m) {
                        TyKind::Pattern(..) => format!("({})", self.ty_to_string(m)),
                        TyKind::FnPtr(sig) if sig.ret != self.types.unit => {
                            format!("({})", self.ty_to_string(m))
                        }
                        _ => self.ty_to_string(m),
                    })
                    .collect();
                members.join(" | ")
            }
            TyKind::Adt(inst) => self.instance_name(&inst),
            TyKind::Dyn(inst) => format!("dyn {}", self.instance_name(&inst)),
            // Named after the local, or for a snapshot of an expression, after the local it
            // is or `{type}`.
            TyKind::Opaque(Opaque::Local(pat)) => self.hir.local_name(pat).symbol.to_string(),
            TyKind::Opaque(Opaque::Expr(id)) => match self.hir.expr(id).kind {
                ExprKind::Name(name, _) => name.symbol.to_string(),
                _ => "{type}".to_string(),
            },
            TyKind::Infer(InferTy::Int(_)) => "{integer}".to_string(),
            TyKind::Infer(InferTy::Float(_)) => "{float}".to_string(),
            TyKind::Error => "{error}".to_string(),
        }
    }

    /// `ty` as what `&`, `*` or `[]` applies to: a union in parentheses, as `&(A | B)`.
    fn ty_operand_string(&self, ty: Ty) -> String {
        match self.union_members(ty) {
            Some(_) => format!("({})", self.ty_to_string(ty)),
            None => self.ty_to_string(ty),
        }
    }

    /// A definition's name, followed by the values it captured: `Vec(u8)` for the struct
    /// returned by `Vec(u8)`. An anonymous definition is named after the function it's in.
    pub fn instance_name(&self, inst: &Instance) -> String {
        if inst.expr.is_some() {
            let owner = Instance::mono(inst.def);
            return format!("{{const}} in {}", self.instance_name(&owner));
        }
        let def = self.hir.def(inst.def);
        let list = |values: &[Value]| {
            values
                .iter()
                .map(|v| self.value_to_string(v))
                .collect::<Vec<_>>()
                .join(", ")
        };
        // The captured values, after the name of `anon`, an anonymous definition: as a call,
        // `Vec(u8)`, if they're just the parameters of the function it's in; otherwise each
        // named, `Ring(N = 4)`, as that uses `Ring`'s `N` but not its `T`.
        let args = |anon: DefId| {
            if inst.captures.is_empty() {
                return String::new();
            }
            let captures = self.captures(inst.def);
            let params: Vec<_> = match self.hir.def(anon).parent.map(|p| &self.hir.def(p).kind) {
                Some(DefKind::Fn(f)) => f.generics.iter().chain(&f.params).map(|p| p.pat).collect(),
                _ => vec![],
            };
            if *captures == *params {
                return format!("({})", list(&inst.captures));
            }
            let named: Vec<_> = captures
                .iter()
                .zip(inst.captures.iter())
                .map(|(&pat, v)| {
                    format!(
                        "{} = {}",
                        self.hir.local_name(pat).symbol,
                        self.value_to_string(v)
                    )
                })
                .collect();
            format!("({})", named.join(", "))
        };

        // An item of a module made by a function is named through it: `Ring(u8, 16).Buf`.
        let mut path = vec![];
        let mut through = None;
        if def.name.is_some() {
            let mut item = inst.def;
            while let Some(parent) = self.hir.def(item).parent
                && parent != Hir::ROOT
                && matches!(self.hir.def(parent).kind, DefKind::Mod { .. })
            {
                path.push(
                    self.hir
                        .def(item)
                        .name
                        .expect("a module's items are named")
                        .symbol
                        .to_string(),
                );
                if self.hir.def(parent).name.is_none() {
                    through = Some(parent);
                    break;
                }
                item = parent;
            }
        }
        let mut name = match (through, def.name) {
            (Some(module), _) => {
                path.reverse();
                format!(
                    "{}{}.{}",
                    self.anonymous_name(module),
                    args(module),
                    path.join(".")
                )
            }
            (None, None) => format!("{}{}", self.anonymous_name(inst.def), args(inst.def)),
            // With its module's path: `net.tcp.Conn`.
            (None, Some(_)) => format!("{}{}", self.hir.def_path(inst.def), args(inst.def)),
        };
        // A trait's default method, for a type: `Show.twice(Self = A)`.
        if let Some(self_ty) = inst.self_ty {
            if let Some(tr) = def.parent
                && matches!(self.hir.def(tr).kind, DefKind::Trait(_))
                && self.hir.def(tr).name.is_some()
                && let Some(item) = def.name
            {
                name = format!("{}.{}", self.hir.def_path(tr), item.symbol);
            }
            name = format!("{name}(Self = {})", self.ty_to_string(self_ty));
        }
        // A trait's `<..>` parameters, then what it says its associated constants are:
        // `Iterator.<Item = u8>`.
        // A struct's or enum's left out where they're its defaults: `Vec.<u8>` for
        // `Vec.<u8, Global>`, given `Vec<T, A = Global>`.
        let mut shown = inst.generics.len();
        if matches!(def.kind, DefKind::Struct(_) | DefKind::Enum(_)) {
            while shown > 0 {
                let so_far = Instance {
                    generics: inst.generics[..shown - 1].to_vec().into(),
                    ..inst.clone()
                };
                if self.generic_default(&so_far).as_ref() != Some(&inst.generics[shown - 1]) {
                    break;
                }
                shown -= 1;
            }
        }
        let mut given: Vec<String> = inst.generics[..shown]
            .iter()
            .map(|v| self.value_to_string(v))
            .collect();
        given.extend(inst.bindings.iter().map(|(item, v)| {
            let item = self
                .hir
                .def(*item)
                .name
                .expect("an associated constant is named")
                .symbol;
            format!("{item} = {}", self.value_to_string(v))
        }));
        if !given.is_empty() {
            name = format!("{name}.<{}>", given.join(", "));
        }
        name
    }

    /// An anonymous definition is named after the function it's in.
    fn anonymous_name(&self, def: DefId) -> String {
        let d = self.hir.def(def);
        match d.parent.map(|p| self.hir.def(p)) {
            Some(parent) if matches!(parent.kind, DefKind::Fn(_)) && parent.name.is_some() => {
                parent.name.unwrap().symbol.to_string()
            }
            _ => format!("<anonymous {}>", d.kind.descr()),
        }
    }

    /// The name of variant `index` of `enum_ty`, without evaluating anything.
    pub fn variant_name(&self, enum_ty: Ty, index: u32) -> String {
        if let Some(members) = self.union_members(enum_ty)
            && let Some(&member) = members.get(index as usize)
        {
            return self.ty_to_string(member);
        }
        if let TyKind::Adt(inst) = self.kind(enum_ty)
            && let DefKind::Enum(e) = &self.hir.def(inst.def).kind
            && let Some(variant) = e.variants.get(index as usize)
        {
            return variant.name.symbol.to_string();
        }
        format!("<variant {index}>")
    }

    /// Field names of variant `index`, if it's a struct variant.
    fn variant_field_names(&self, enum_ty: Ty, index: u32) -> Option<Vec<String>> {
        if let TyKind::Adt(inst) = self.kind(enum_ty)
            && let DefKind::Enum(e) = &self.hir.def(inst.def).kind
            && let Some(variant) = e.variants.get(index as usize)
            && let VariantData::Struct(fields) = &variant.data
        {
            return Some(fields.iter().map(|f| f.name.symbol.to_string()).collect());
        }
        None
    }

    pub fn value_to_string(&self, value: &Value) -> String {
        match value {
            Value::Tuple(values) => {
                let values: Vec<_> = values.iter().map(|v| self.value_to_string(v)).collect();
                tuple_string(&values)
            }
            Value::Bool(b) => b.to_string(),
            Value::Char(c) => format!("{c:?}"),
            Value::Int(_, n) => n.to_string(),
            Value::Float(float, bits) => crate::eval::float::to_string(*bits, *float),
            Value::UntypedFloat(r) => crate::eval::float::rational_to_string(r),
            Value::Str(s) => format!("{:?}", s.as_str()),
            Value::Type(ty) => self.ty_to_string(*ty),
            Value::Fn(inst) => format!("fn {}", self.instance_name(inst)),
            Value::Trait(inst) => self.instance_name(inst),
            Value::Module(inst) => format!("mod {}", self.instance_name(inst)),
            Value::Alias(inst) => self.instance_name(inst),
            Value::Builtin(name) => format!("@{name}"),
            Value::Struct(ty, fields) if self.is_tuple_struct(*ty) => {
                let fields: Vec<_> = fields.iter().map(|f| self.value_to_string(f)).collect();
                format!("{}({})", self.ty_to_string(*ty), fields.join(", "))
            }
            Value::Struct(ty, fields) => {
                let names: Vec<String> = match self.kind(*ty) {
                    TyKind::Adt(inst) => match &self.hir.def(inst.def).kind {
                        DefKind::Struct(s) => {
                            s.fields.iter().map(|f| f.name.symbol.to_string()).collect()
                        }
                        _ => vec![],
                    },
                    _ => vec![],
                };
                format!(
                    "{} {}",
                    self.ty_to_string(*ty),
                    self.fields_to_string(&names, fields)
                )
            }
            // A union's value is shown as its member's.
            Value::Variant(ty, _, fields) if self.union_members(*ty).is_some() => {
                self.value_to_string(&fields[0])
            }
            Value::Variant(ty, index, fields) => {
                let mut s = format!(
                    "{}.{}",
                    self.ty_to_string(*ty),
                    self.variant_name(*ty, *index)
                );
                if let Some(names) = self.variant_field_names(*ty, *index) {
                    s.push(' ');
                    s.push_str(&self.fields_to_string(&names, fields));
                } else if !fields.is_empty() {
                    let fields: Vec<_> = fields.iter().map(|f| self.value_to_string(f)).collect();
                    s.push_str(&format!("({})", fields.join(", ")));
                }
                s
            }
            Value::VariantCtor(ty, index) => {
                format!(
                    "{}.{}",
                    self.ty_to_string(*ty),
                    self.variant_name(*ty, *index)
                )
            }
            Value::Array(_, values) => {
                let values: Vec<_> = values.iter().map(|v| self.value_to_string(v)).collect();
                format!(".{{ {} }}", values.join(", "))
            }
            Value::Range(_, lo, hi, limits) => {
                let lo = lo.as_ref().map(|n| n.to_string()).unwrap_or_default();
                let hi = hi.as_ref().map(|n| n.to_string()).unwrap_or_default();
                let op = if *limits == RangeLimits::Closed {
                    "..="
                } else {
                    ".."
                };
                format!("{lo}{op}{hi}")
            }
            Value::Ptr(ty, ptr, meta) => {
                let Some(alloc) = ptr.alloc else {
                    return format!("{:#x} as {}", ptr.offset, self.ty_to_string(*ty));
                };
                let m = match self.kind(*ty) {
                    TyKind::Ref(m, _) | TyKind::Ptr(m, _) => m,
                    _ => Mutability::Const,
                };
                let mut s = format!("&{}{}", mut_prefix(m), self.alloc_name(alloc));
                if ptr.offset != 0 {
                    s = format!("({s} + {})", ptr.offset);
                }
                if let Some(len) = meta {
                    s.push_str(&format!("[..{len}]"));
                }
                s
            }
            Value::BoundMethod(inst, receiver) => {
                format!(
                    "{}.{}",
                    self.value_to_string(receiver),
                    self.instance_name(inst)
                )
            }
        }
    }

    /// What an allocation holds, for messages: `x`, `BUF`, `<temporary>`.
    pub fn alloc_name(&self, alloc: AllocId) -> String {
        match self.memory.borrow().get(alloc).kind {
            AllocKind::Local { name, .. } => name.to_string(),
            AllocKind::Temp => "<temporary>".to_string(),
            AllocKind::Global(def) => self.def_name(def),
            AllocKind::Interned(def) => format!("<data of {}>", self.def_name(def)),
            AllocKind::Str(s) => format!("{:?}", s.as_str()),
            AllocKind::Bytes { bytes, c_str } => byte_str_to_string(bytes, c_str),
            AllocKind::Fn(_) => {
                let inst = self
                    .memory
                    .borrow()
                    .fn_at(crate::eval::Pointer::new(alloc, 0))
                    .cloned();
                format!(
                    "fn {}",
                    inst.map_or_else(String::new, |inst| self.instance_name(&inst))
                )
            }
            AllocKind::Vtable(_) => {
                let (ty, tr) = self
                    .memory
                    .borrow()
                    .vtable_at(alloc)
                    .cloned()
                    .expect("a vtable");
                format!(
                    "<vtable of {} for {}>",
                    self.instance_name(&tr),
                    self.ty_to_string(ty)
                )
            }
        }
    }

    fn fields_to_string(&self, names: &[String], values: &[Value]) -> String {
        let fields: Vec<_> = names
            .iter()
            .zip(values)
            .map(|(name, value)| format!("{name}: {}", self.value_to_string(value)))
            .collect();
        if fields.is_empty() {
            "{}".to_string()
        } else {
            format!("{{ {} }}", fields.join(", "))
        }
    }
}

/// `()`, `(a,)`, `(a, b)`.
fn tuple_string(elems: &[String]) -> String {
    match elems {
        [one] => format!("({one},)"),
        _ => format!("({})", elems.join(", ")),
    }
}

fn mut_prefix(m: Mutability) -> &'static str {
    if m == Mutability::Mut { "mut " } else { "" }
}
