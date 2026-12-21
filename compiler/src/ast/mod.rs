mod adt;
mod attr;
mod expr;
mod r#fn;
mod literal;
mod module;
mod pat;
mod traits;

pub use self::{adt::*, attr::*, expr::*, r#fn::*, literal::*, module::*, pat::*, traits::*};

use crate::{span::Span, symbol::Symbol};

pub type P<T> = Box<T>;

#[allow(non_snake_case)]
pub fn P<T>(value: T) -> P<T> {
    P::new(value)
}

/// A type. Types are values, so a type is just an expression that is evaluated at compile
/// time. This alias only documents where one is expected.
///
/// The syntax that only makes sense for types is in [`ExprKind`](crate::ast::ExprKind):
/// `PtrTy`, `SliceTy`, `ArrayTy`, `DynTy`, `UnionTy` and `FnTy`. `&T` is parsed as `AddrOf`, and
/// becomes a reference type when its operand evaluates to a type.
pub type Ty = Expr;

#[derive(Clone, Copy, Debug)]
pub struct Ident {
    pub span: Span,
    pub symbol: Symbol,
}

impl Ident {
    pub const fn new(symbol: Symbol, span: Span) -> Ident {
        Self { span, symbol }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Mutability {
    Const,
    Mut,
}

#[derive(Debug)]
pub struct Stmt {
    pub span: Span,
    pub kind: StmtKind,
}

#[derive(Debug)]
pub enum StmtKind {
    Expr(P<Expr>),
    Semi(P<Expr>),
}

#[derive(Debug)]
pub struct Block {
    pub span: Span,
    pub stmts: Vec<Stmt>,
}
