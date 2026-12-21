use crate::{
    ast::{Ident, Stmt},
    span::Span,
};

/// `mod name;`, `mod name { .. }`, or `mod { .. }`.
#[derive(Debug)]
pub struct ModDef {
    /// `None` for an anonymous `mod { .. }` expression.
    pub name: Option<Ident>,
    /// The items. `None` for `mod name;` until the module's file is loaded (see
    /// [`crate::package`]), which fills it in.
    pub body: Option<Vec<Stmt>>,
    pub span: Span,
}

/// What follows `use`: `net.tcp`, `net.tcp as t`, `net.*`, `net.{tcp, udp as u}`, and
/// paths starting with `@root` or `@super`.
#[derive(Debug)]
pub struct UseTree {
    /// The path before the tree's end. `@root` and `@super` appear here as identifiers
    /// with the symbols [`sym::AtRoot`](crate::symbol::sym::AtRoot) and
    /// [`sym::AtSuper`](crate::symbol::sym::AtSuper), which no plain name can have.
    pub prefix: Vec<Ident>,
    pub kind: UseTreeKind,
    pub span: Span,
}

#[derive(Debug)]
pub enum UseTreeKind {
    /// The path names one item, imported under its own name or the one after `as`.
    Simple(Option<Ident>),
    /// `path.{a, b.c}`: each tree, relative to the path.
    Nested(Vec<UseTree>),
    /// `path.*`: every public item.
    Glob,
}
