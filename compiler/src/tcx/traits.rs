//! What the compiler itself knows about some traits: which types are `Copy`, which have a
//! `Drop` impl, and which traits the operators call.
//!
//! These traits are *lang items*: `core` marks them `#[lang(copy)]`, `#[lang(add)]`, and
//! so on, and the compiler finds them by that mark rather than by name. So is `Option`,
//! `#[lang(option)]`.

use std::collections::HashMap;

use crate::{
    ast::BinOpKind,
    diagnostics::{Diag, ErrorReported},
    eval::Value,
    hir::{AttrArgs, DefId, DefKind, ExprKind},
    span::Span,
    symbol::Symbol,
    tcx::{AdtFields, ImplHeader, TyCtxt},
    ty::{Instance, Ty, TyKind},
};

/// The traits (and the one enum) the compiler knows about, by their `#[lang(..)]` name.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LangItem {
    /// `enum Option<T> { Some(T), None }`: what `@downcast` and `@dyn_cast` give.
    Option,
    /// A marker: values of the type are copied when used, rather than moved.
    Copy,
    /// `fn drop(&mut self)`, run when a value goes away.
    Drop,
    /// `a + b` and the like, for a struct or enum `a`: `Add`, with `fn add(self, rhs: Rhs)`.
    Op(BinOpKind),
    /// `a += b` and the like: `AddAssign`, with `fn add_assign(&mut self, rhs: Rhs)`.
    OpAssign(BinOpKind),
    /// `*a`, and fields and methods found through it: `fn deref(&self): &Self.Target`.
    Deref,
    /// `*a` where it's changed: `fn deref_mut(&mut self): &mut Self.Target`.
    DerefMut,
    /// `-a`: `fn neg(self)`.
    Neg,
    /// `!a`: `fn not(self)`.
    Not,
    Try,
    FromResidual,
}

/// The operators that can be overloaded, with their traits' `#[lang(..)]` names (which
/// are their methods' names too) and their traits' names.
const OPS: [(BinOpKind, &str, &str); 10] = [
    (BinOpKind::Add, "add", "Add"),
    (BinOpKind::Sub, "sub", "Sub"),
    (BinOpKind::Mul, "mul", "Mul"),
    (BinOpKind::Div, "div", "Div"),
    (BinOpKind::Rem, "rem", "Rem"),
    (BinOpKind::And, "bitand", "BitAnd"),
    (BinOpKind::Or, "bitor", "BitOr"),
    (BinOpKind::Xor, "bitxor", "BitXor"),
    (BinOpKind::Shl, "shl", "Shl"),
    (BinOpKind::Shr, "shr", "Shr"),
];

impl LangItem {
    fn all() -> impl Iterator<Item = LangItem> {
        [
            LangItem::Option,
            LangItem::Copy,
            LangItem::Drop,
            LangItem::Deref,
            LangItem::DerefMut,
            LangItem::Neg,
            LangItem::Not,
            LangItem::Try,
            LangItem::FromResidual,
        ]
        .into_iter()
        .chain(
            OPS.iter()
                .flat_map(|&(op, ..)| [LangItem::Op(op), LangItem::OpAssign(op)]),
        )
    }

    /// Its `#[lang(..)]` name.
    pub fn name(self) -> String {
        match self {
            LangItem::Option => "option".into(),
            LangItem::Copy => "copy".into(),
            LangItem::Drop => "drop".into(),
            LangItem::Deref => "deref".into(),
            LangItem::DerefMut => "deref_mut".into(),
            LangItem::Neg => "neg".into(),
            LangItem::Not => "not".into(),
            LangItem::Op(op) => op_names(op).0.into(),
            LangItem::OpAssign(op) => format!("{}_assign", op_names(op).0),
            LangItem::Try => "try".into(),
            LangItem::FromResidual => "from_residual".into(),
        }
    }

    fn from_name(name: &str) -> Option<LangItem> {
        LangItem::all().find(|item| item.name() == name)
    }

    pub fn trait_name(self) -> String {
        match self {
            LangItem::Option => "Option".into(),
            LangItem::Copy => "Copy".into(),
            LangItem::Drop => "Drop".into(),
            LangItem::Deref => "Deref".into(),
            LangItem::DerefMut => "DerefMut".into(),
            LangItem::Neg => "Neg".into(),
            LangItem::Not => "Not".into(),
            LangItem::Op(op) => op_names(op).1.into(),
            LangItem::OpAssign(op) => format!("{}Assign", op_names(op).1),
            LangItem::Try => "Try".into(),
            LangItem::FromResidual => "FromResidual".into(),
        }
    }

    /// For an operator's trait, the method the operator calls, as `add` for `+`.
    pub fn method(self) -> Option<String> {
        match self {
            LangItem::Option
            | LangItem::Copy
            | LangItem::Drop
            | LangItem::Deref
            | LangItem::DerefMut
            | LangItem::Try
            | LangItem::FromResidual => None,
            _ => Some(self.name()),
        }
    }
}

/// The `#[lang(..)]` and trait names for `op`, which can be overloaded.
fn op_names(op: BinOpKind) -> (&'static str, &'static str) {
    let &(_, lang, name) = OPS
        .iter()
        .find(|&&(o, ..)| o == op)
        .expect("an operator that can be overloaded");
    (lang, name)
}

/// Whether `op` can be overloaded: arithmetic, bitwise operators, and shifts, but not
/// comparisons or `&&` and `||`.
pub fn is_overloadable(op: BinOpKind) -> bool {
    OPS.iter().any(|&(o, ..)| o == op)
}

impl TyCtxt<'_> {
    /// The trait `core` marks as `item`, if it does.
    pub fn lang_item(&self, item: LangItem) -> Option<DefId> {
        self.lang_items
            .get_or_init(|| {
                let mut items = HashMap::new();
                for (def, d) in self.hir.defs.iter_enumerated() {
                    for attr in &d.attrs {
                        if attr.name.symbol.as_str() != "lang" || !self.in_core(def) {
                            continue;
                        }
                        if let AttrArgs::List(args) = &attr.args
                            && let [arg] = args[..]
                            && let ExprKind::Name(name, _) = self.hir.expr(arg).kind
                            && let Some(item) = LangItem::from_name(name.symbol.as_str())
                        {
                            items.insert(item, def);
                        }
                    }
                }
                items
            })
            .get(&item)
            .copied()
    }

    /// The lang item `def` is, if it's one.
    pub fn lang_item_of(&self, def: DefId) -> Option<LangItem> {
        LangItem::all().find(|&item| self.lang_item(item) == Some(def))
    }

    /// Whether the builtin type `ty` implements `tr`, an operator's trait, as the compiler
    /// provides with no impl: arithmetic for numbers, `-` for signed integers and floats,
    /// `!` and the bitwise operators for integers and `bool`, each with `Rhs` the same type,
    /// and shifts for integers, by any integer type. The trait's `Output` is the type
    /// itself.
    pub fn builtin_implements(&self, ty: Ty, tr: &Instance) -> bool {
        let Some(item) = self.lang_item_of(tr.def) else {
            return false;
        };
        // A union is `Copy` if each member is: nothing else can say so, as no impl can
        // name it.
        if matches!(item, LangItem::Copy)
            && let Some(members) = self.union_members(ty)
        {
            return members.iter().all(|&m| self.is_copy(m, Span::DUMMY));
        }
        let kind = self.kind(ty);
        let int = matches!(kind, TyKind::Int(_));
        let float = matches!(kind, TyKind::Float(_));
        let bool_ = kind == TyKind::Bool;
        let rhs = match tr.generics.first() {
            Some(Value::Type(rhs)) => Some(*rhs),
            _ => None,
        };
        match item {
            LangItem::Neg => float || matches!(kind, TyKind::Int(int) if int.signed),
            LangItem::Not => int || bool_,
            LangItem::Op(op) | LangItem::OpAssign(op) => match op {
                BinOpKind::Shl | BinOpKind::Shr => {
                    int && rhs.is_some_and(|rhs| matches!(self.kind(rhs), TyKind::Int(_)))
                }
                BinOpKind::And | BinOpKind::Or | BinOpKind::Xor => {
                    (int || bool_) && rhs == Some(ty)
                }
                _ => (int || float) && rhs == Some(ty),
            },
            LangItem::Option
            | LangItem::Copy
            | LangItem::Drop
            | LangItem::Deref
            | LangItem::DerefMut
            | LangItem::Try
            | LangItem::FromResidual => false,
        }
    }

    /// `ty.name`, for a builtin type, if it's an associated constant of an operator trait
    /// the compiler implements for `ty`: `i32.Output` is `i32`.
    pub fn builtin_assoc(&self, ty: Ty, name: Symbol) -> Option<Value> {
        LangItem::all().find_map(|item| {
            let def = self.lang_item(item)?;
            let DefKind::Trait(t) = &self.hir.def(def).kind else {
                return None;
            };
            let has_item = t.items.iter().any(|&i| {
                let d = self.hir.def(i);
                matches!(d.kind, DefKind::AssocConst { .. })
                    && d.name.is_some_and(|n| n.symbol == name)
            });
            let generics: Vec<Value> = t.generics.iter().map(|_| Value::Type(ty)).collect();
            let tr = Instance {
                generics: generics.into(),
                ..Instance::mono(def)
            };
            (has_item && self.builtin_implements(ty, &tr)).then_some(Value::Type(ty))
        })
    }

    /// Whether `ty` implements the lang item trait `item`.
    fn implements_lang(&self, ty: Ty, item: LangItem, span: Span) -> bool {
        let Some(tr) = self.lang_item(item) else {
            return false;
        };
        self.implements(ty, &Instance::mono(tr), span)
            .unwrap_or(false)
    }

    /// Whether values of `ty` are copied when used, rather than moved. Builtin types are,
    /// and arrays and tuples of them, and references of both kinds (there's no borrow
    /// checker for a `&mut` to be unique for); a struct or enum is if it implements `Copy`.
    /// What exists only while compiling, like types, is copied too.
    pub fn is_copy(&self, ty: Ty, span: Span) -> bool {
        if let Some(&known) = self.copy_cache.borrow().get(&ty) {
            return known;
        }
        let copy = match self.kind(ty) {
            TyKind::Tuple(tys) => tys.iter().all(|&t| self.is_copy(t, span)),
            TyKind::Pattern(base, _) => self.is_copy(base, span),
            TyKind::Array(elem, _) => self.is_copy(elem, span),
            TyKind::Adt(_) => {
                // If there's no `core` with a `Copy`, there's nothing to move for.
                self.lang_item(LangItem::Copy).is_none()
                    || self.implements_lang(ty, LangItem::Copy, span)
            }
            // Nothing is known about an opaque type, so it may need moving.
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(_) | TyKind::Opaque(_) => false,
            TyKind::Never
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::UntypedInt
            | TyKind::Float(_)
            | TyKind::UntypedFloat
            | TyKind::Type
            | TyKind::Trait
            | TyKind::Module
            | TyKind::Builtin
            | TyKind::VariantCtor(..)
            | TyKind::Range(_)
            | TyKind::Ref(..)
            | TyKind::Ptr(..)
            | TyKind::FnPtr(_)
            | TyKind::FnDef(_)
            | TyKind::Infer(_)
            | TyKind::Error => true,
        };
        self.copy_cache.borrow_mut().insert(ty, copy);
        copy
    }

    /// Whether `ty` has a `Drop` impl of its own (not just fields that do).
    pub fn has_drop_impl(&self, ty: Ty, span: Span) -> bool {
        matches!(self.kind(ty), TyKind::Adt(_)) && self.implements_lang(ty, LangItem::Drop, span)
    }

    /// The `drop` method of `ty`'s `Drop` impl, if it has one.
    pub fn drop_method(&self, ty: Ty, span: Span) -> Result<Option<Instance>, ErrorReported> {
        let Some(tr) = self.lang_item(LangItem::Drop) else {
            return Ok(None);
        };
        let items = self.impl_items(ty, Some(&Instance::mono(tr)), span)?;
        Ok(items.into_iter().find(|item| {
            let def = self.hir.def(item.def);
            matches!(def.kind, DefKind::Fn(_))
                && def.name.is_some_and(|n| n.symbol.as_str() == "drop")
        }))
    }

    /// Whether dropping a value of `ty` does anything: whether it has a `Drop` impl, or
    /// holds something that does. References and pointers don't own what they point to.
    pub fn needs_drop(&self, ty: Ty, span: Span) -> bool {
        if let Some(&known) = self.needs_drop_cache.borrow().get(&ty) {
            return known;
        }
        // A type can only hold itself through a pointer, which stops the search; this is in
        // case of a mistake that's being reported.
        self.needs_drop_cache.borrow_mut().insert(ty, false);
        let needs = match self.kind(ty) {
            TyKind::Tuple(tys) => tys.iter().any(|&t| self.needs_drop(t, span)),
            TyKind::Array(elem, n) => n > 0 && self.needs_drop(elem, span),
            TyKind::Adt(_) => {
                self.has_drop_impl(ty, span)
                    || self
                        .adt_fields(ty, span)
                        .is_ok_and(|fields| match &*fields {
                            AdtFields::Struct(fields) => {
                                fields.iter().any(|f| self.needs_drop(f.ty, span))
                            }
                            AdtFields::Enum(info) => info
                                .variants
                                .iter()
                                .flat_map(|v| &v.fields)
                                .any(|f| self.needs_drop(f.ty, span)),
                        })
            }
            // Dropped as whatever it turns out to be, which may need it.
            TyKind::Opaque(_) => true,
            _ => false,
        };
        self.needs_drop_cache.borrow_mut().insert(ty, needs);
        needs
    }

    /// Checks an impl of `Copy` or `Drop`: `Copy` only for a type whose fields are all
    /// `Copy` and that has no `Drop` impl, and `Drop` only for structs and enums.
    pub(super) fn check_lang_impl(&self, header: &ImplHeader) {
        let Some(tr) = &header.of_trait else { return };
        if self.builtin_implements(header.self_ty, tr) {
            let DefKind::Impl(imp) = &self.hir.def(header.def).kind else {
                unreachable!("an impl header is of an impl");
            };
            let ty = self.ty_to_string(header.self_ty);
            let tr_name = self.instance_name(tr);
            self.dcx.emit(
                Diag::error(format!(
                    "conflicting implementations of trait `{tr_name}` for type `{ty}`"
                ))
                .code("E0119")
                .primary(self.hir.expr(imp.self_ty).span, "")
                .note(format!(
                    "the compiler implements `{tr_name}` for `{ty}` itself"
                )),
            );
            return;
        }
        let item = [LangItem::Copy, LangItem::Drop]
            .into_iter()
            .find(|&item| self.lang_item(item) == Some(tr.def));
        let Some(item) = item else { return };
        let DefKind::Impl(imp) = &self.hir.def(header.def).kind else {
            unreachable!("an impl header is of an impl");
        };
        let self_span = self.hir.expr(imp.self_ty).span;
        let ty = header.self_ty;
        let ty_name = self.ty_to_string(ty);
        if !matches!(self.kind(ty), TyKind::Adt(_)) {
            // Builtin types are `Copy` or not as the language says.
            self.dcx.emit(
                Diag::error(format!(
                    "the `{}` trait may only be implemented for structs and enums",
                    item.trait_name()
                ))
                .code(if item == LangItem::Drop {
                    "E0120"
                } else {
                    "E0206"
                })
                .primary(self_span, format!("`{ty_name}` isn't a struct or enum")),
            );
            return;
        }
        if item != LangItem::Copy {
            return;
        }
        if self.has_drop_impl(ty, self_span) {
            self.dcx.emit(
                Diag::error(format!("the trait `Copy` cannot be implemented for `{ty_name}`"))
                    .code("E0184")
                    .primary(self_span, "it has a `Drop` impl")
                    .note("a copy would be dropped as well as the original, so whatever `drop` frees would be freed twice"),
            );
            return;
        }
        let Ok(fields) = self.adt_fields(ty, self_span) else {
            return;
        };
        let fields: Vec<_> = match &*fields {
            AdtFields::Struct(fields) => fields.iter().collect(),
            AdtFields::Enum(info) => info.variants.iter().flat_map(|v| &v.fields).collect(),
        };
        let not_copy: Vec<_> = fields
            .into_iter()
            .filter(|f| !self.is_copy(f.ty, f.span))
            .collect();
        if not_copy.is_empty() {
            return;
        }
        let mut diag = Diag::error(format!(
            "the trait `Copy` cannot be implemented for `{ty_name}`"
        ))
        .code("E0204")
        .primary(self_span, "");
        for field in not_copy {
            diag = diag.secondary(
                field.span,
                format!(
                    "this field's type, `{}`, isn't `Copy`",
                    self.ty_to_string(field.ty)
                ),
            );
        }
        self.dcx.emit(diag);
    }
}
