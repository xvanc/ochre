use crate::{
    ast::{Block, Expr, Ident, P, Pat, Ty},
    span::Span,
    symbol::Symbol,
};

/// `fn(params): ret where .. { body }`
///
/// Functions are values, so a function definition is an expression. `fn foo(..) { .. }` is
/// sugar for `const foo = fn(..) { .. }`, and keeps the name here for diagnostics and symbols.
///
/// Generics come in two kinds. `const` parameters are passed like any other argument:
/// `fn Vec(const T: type): type { struct { .. } }` is used as `Vec(u8)`. Parameters in
/// `<..>` are worked out from the arguments' types instead: `fn max<T: Ord>(a: T, b: T): T`
/// is used as `max(x, y)`, or `max.<u8>(x, y)` to give them.
#[derive(Debug)]
pub struct FnDef {
    /// `extern ["abi"] fn`: the calling convention, for functions called from or exported
    /// to assembly or other languages.
    pub abi: Option<Abi>,
    /// `const fn`: the `const`. A promise that the function can run while compiling,
    /// checked where it's defined.
    pub constness: Option<Span>,
    pub name: Option<Ident>,
    /// The `<..>` parameters, all `const`. A bound written there, as in `<T: Ord>`, is
    /// in `where_clause`.
    pub generics: Vec<FnParam>,
    pub params: Vec<FnParam>,
    pub ret: Option<P<Ty>>,
    pub where_clause: Vec<WherePredicate>,
    pub body: Option<Block>,
    pub span: Span,
}

/// `[const] name: Ty`. The name is required in a function definition and optional in a
/// function type (`fn(len: usize): u8` or `fn(usize): u8`).
#[derive(Debug)]
pub struct FnParam {
    pub is_const: bool,
    /// `name`, or any pattern, as in `(x, y): (u8, u8)`. Only a function type may leave
    /// it out.
    pub pat: Option<Pat>,
    pub ty: P<Ty>,
    /// `<Rhs = Self>`: a struct's, enum's, or trait's `<..>` parameter's value when it's
    /// left out.
    pub default: Option<P<Expr>>,
    pub span: Span,
}

/// The `extern ["abi"]` before a function, function type, or extern block.
#[derive(Clone, Copy, Debug)]
pub struct Abi {
    /// The ABI string, as in `extern "x86-interrupt"`. `None` for plain `extern`, which means
    /// the C ABI.
    pub name: Option<Symbol>,
    pub span: Span,
}

/// One item of a `where` clause.
#[derive(Debug)]
pub struct WherePredicate {
    pub kind: WherePredicateKind,
    pub span: Span,
}

#[derive(Debug)]
pub enum WherePredicateKind {
    /// `Ty: Trait + Trait`. Generic code is checked against these where it's defined.
    Bound(P<Ty>, Vec<P<Ty>>),
    /// A `bool` evaluated at compile time, such as `N > 0` or `@sizeof(T) <= 64`. Checked
    /// each time the generic is used with concrete arguments.
    Cond(P<Expr>),
}
