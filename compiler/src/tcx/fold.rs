//! Replacing types inside types and values: how an [opaque type](TyKind::Opaque) becomes
//! the type it stands for as the code runs.

use crate::{
    eval::Value,
    tcx::TyCtxt,
    ty::{ConstExpr, FnSig, Instance, Ty, TyKind},
};

impl TyCtxt<'_> {
    /// `ty` with each type in it that `f` gives a replacement for replaced, deepest last:
    /// `f` sees a type before what's inside it.
    pub fn map_ty(&self, ty: Ty, f: &mut dyn FnMut(Ty) -> Option<Ty>) -> Ty {
        if let Some(new) = f(ty) {
            return new;
        }
        let kind = match self.kind(ty) {
            TyKind::Tuple(tys) => TyKind::Tuple(tys.iter().map(|&t| self.map_ty(t, f)).collect()),
            TyKind::VariantCtor(t, i) => TyKind::VariantCtor(self.map_ty(t, f), i),
            TyKind::Range(t) => TyKind::Range(self.map_ty(t, f)),
            TyKind::Ref(m, t) => TyKind::Ref(m, self.map_ty(t, f)),
            TyKind::Ptr(m, t) => TyKind::Ptr(m, self.map_ty(t, f)),
            TyKind::Slice(t) => TyKind::Slice(self.map_ty(t, f)),
            TyKind::Array(t, n) => TyKind::Array(self.map_ty(t, f), n),
            TyKind::FnPtr(sig) => TyKind::FnPtr(FnSig {
                abi: sig.abi,
                params: sig.params.iter().map(|&t| self.map_ty(t, f)).collect(),
                ret: self.map_ty(sig.ret, f),
            }),
            TyKind::FnDef(inst) => TyKind::FnDef(self.map_instance(&inst, f)),
            TyKind::Adt(inst) => TyKind::Adt(self.map_instance(&inst, f)),
            TyKind::Dyn(inst) => TyKind::Dyn(self.map_instance(&inst, f)),
            _ => return ty,
        };
        self.intern(kind)
    }

    /// `inst` with the types in the values it captures and is given replaced, as
    /// [`map_ty`](Self::map_ty) does.
    pub fn map_instance(&self, inst: &Instance, f: &mut dyn FnMut(Ty) -> Option<Ty>) -> Instance {
        Instance {
            def: inst.def,
            captures: inst.captures.iter().map(|v| self.map_value(v, f)).collect(),
            generics: inst.generics.iter().map(|v| self.map_value(v, f)).collect(),
            expr: inst.expr.map(|c| ConstExpr {
                expected: c.expected.map(|t| self.map_ty(t, f)),
                ..c
            }),
            self_ty: inst.self_ty.map(|t| self.map_ty(t, f)),
            bindings: inst
                .bindings
                .iter()
                .map(|(d, v)| (*d, self.map_value(v, f)))
                .collect(),
        }
    }

    /// `value` with the types in it replaced, as [`map_ty`](Self::map_ty) does.
    pub fn map_value(&self, value: &Value, f: &mut dyn FnMut(Ty) -> Option<Ty>) -> Value {
        let values = |this: &Self, vs: &[Value], f: &mut dyn FnMut(Ty) -> Option<Ty>| {
            vs.iter().map(|v| this.map_value(v, f)).collect()
        };
        match value {
            Value::Tuple(vs) => Value::Tuple(values(self, vs, f)),
            Value::Type(t) => Value::Type(self.map_ty(*t, f)),
            Value::Fn(inst) => Value::Fn(self.map_instance(inst, f)),
            Value::Trait(inst) => Value::Trait(self.map_instance(inst, f)),
            Value::Module(inst) => Value::Module(self.map_instance(inst, f)),
            Value::Alias(inst) => Value::Alias(self.map_instance(inst, f)),
            Value::Struct(t, vs) => Value::Struct(self.map_ty(*t, f), values(self, vs, f)),
            Value::Variant(t, i, vs) => Value::Variant(self.map_ty(*t, f), *i, values(self, vs, f)),
            Value::VariantCtor(t, i) => Value::VariantCtor(self.map_ty(*t, f), *i),
            Value::Array(t, vs) => Value::Array(self.map_ty(*t, f), values(self, vs, f)),
            Value::Ptr(t, ptr, meta) => Value::Ptr(self.map_ty(*t, f), *ptr, *meta),
            Value::BoundMethod(inst, v) => {
                Value::BoundMethod(self.map_instance(inst, f), Box::new(self.map_value(v, f)))
            }
            Value::Bool(_)
            | Value::Char(_)
            | Value::Int(..)
            | Value::Float(..)
            | Value::UntypedFloat(_)
            | Value::Str(_)
            | Value::Builtin(_)
            | Value::Range(..) => value.clone(),
        }
    }

    /// Whether `ty` is or holds an [opaque type](TyKind::Opaque).
    pub fn has_opaque(&self, ty: Ty) -> bool {
        let mut found = false;
        self.map_ty(ty, &mut |t| {
            found |= matches!(self.kind(t), TyKind::Opaque(_));
            found.then_some(t)
        });
        found
    }

    /// Whether `inst` captures or is given an [opaque type](TyKind::Opaque).
    pub fn instance_has_opaque(&self, inst: &Instance) -> bool {
        let mut found = false;
        self.map_instance(inst, &mut |t| {
            found |= matches!(self.kind(t), TyKind::Opaque(_));
            found.then_some(t)
        });
        found
    }
}
