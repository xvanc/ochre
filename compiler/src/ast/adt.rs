use crate::{
    ast::{Attribute, Expr, FnParam, Ident, P, Ty},
    span::Span,
};

/// `struct { field: Ty, ... }`, or a tuple struct, `struct(Ty, ...)`.
///
/// Types are values, so a struct definition is an expression. `struct Foo { ... }` is sugar for
/// `const Foo = struct { ... }`, and keeps the name here for diagnostics and RTTI.
#[derive(Debug)]
pub struct StructDef {
    pub name: Option<Ident>,
    /// The `<..>` parameters, given with `Name.<..>`: `struct Pair<T> { a: T, b: T }`.
    pub generics: Vec<FnParam>,
    /// A tuple struct's fields are named `0`, `1`, and so on.
    pub fields: Vec<FieldDef>,
    pub tuple: bool,
    pub span: Span,
}

#[derive(Debug)]
pub struct FieldDef {
    pub attrs: Vec<Attribute>,
    /// Private, to the module the struct is in, if `None`. Only a struct's fields can have
    /// one: an enum variant's are as visible as the enum.
    pub vis: Option<Vis>,
    pub name: Ident,
    pub ty: P<Ty>,
    pub span: Span,
}

/// `pub`, or `pub(in path)`, on a field or an impl's item. (A module's items are wrapped in
/// [`ExprKind::Pub`](super::ExprKind::Pub) instead, as `pub` can come before any of them.)
#[derive(Debug)]
pub struct Vis {
    /// The `path` of `pub(in path)`, or `@root` or `@super` for `pub(@root)` or `pub(@super)`.
    pub restriction: Option<Vec<Ident>>,
    pub span: Span,
}

/// `enum: Repr { variants }`
///
/// `enum Foo { .. }` is sugar for `const Foo = enum { .. }`, like `struct`.
#[derive(Debug)]
pub struct EnumDef {
    pub name: Option<Ident>,
    /// The `<..>` parameters, as a struct's: `enum Option<T> { Some(T), None }`.
    pub generics: Vec<FnParam>,
    /// The discriminant's integer type, as in `enum: u8 { .. }`.
    pub repr: Option<P<Ty>>,
    pub variants: Vec<Variant>,
    pub span: Span,
}

/// `Name`, `Name(T, U)`, or `Name { a: T }`, optionally followed by `= discriminant`.
#[derive(Debug)]
pub struct Variant {
    pub attrs: Vec<Attribute>,
    pub name: Ident,
    pub data: VariantData,
    pub discriminant: Option<P<Expr>>,
    pub span: Span,
}

#[derive(Debug)]
pub enum VariantData {
    Unit,
    Tuple(Vec<P<Ty>>),
    Struct(Vec<FieldDef>),
}

/// One field of a struct literal: `name: value`, or the shorthand `name` for `name: name`.
#[derive(Debug)]
pub struct FieldInit {
    pub name: Ident,
    pub value: P<Expr>,
    pub is_shorthand: bool,
    pub span: Span,
}
