use crate::{
    ast::{Expr, Ident, P},
    span::Span,
};

/// `#[name]`, `#[name(args, ..)]`, or `#[name = value]`.
///
/// Attributes can go on any expression, and so on any definition: `#[no_mangle] fn f() {}`
/// attaches to the `const f = fn() {}` that the definition is sugar for. They can also go on
/// struct fields, enum variants, and trait and impl items.
#[derive(Debug)]
pub struct Attribute {
    pub name: Ident,
    pub args: AttrArgs,
    pub span: Span,
}

#[derive(Debug)]
pub enum AttrArgs {
    /// `#[no_mangle]`
    None,
    /// `#[repr(C, packed)]`, `#[align(4096)]`. The arguments are ordinary expressions.
    List(Vec<P<Expr>>),
    /// `#[link_section = ".text.boot"]`
    Value(P<Expr>),
}
