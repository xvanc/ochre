use crate::{
    ast::{Attribute, Expr, FnDef, FnParam, Ident, P, Ty, Vis, WherePredicate},
    span::Span,
};

/// `trait: Super + Other { items }`
///
/// Like structs, traits are values: `trait Foo { .. }` is sugar for `const Foo = trait { .. }`,
/// and keeps the name here for diagnostics and RTTI.
#[derive(Debug)]
pub struct TraitDef {
    pub name: Option<Ident>,
    /// `trait From<T>`: given with the trait, `From<u8>`. Like a struct's, they can't have
    /// bounds.
    pub generics: Vec<FnParam>,
    pub supertraits: Vec<P<Ty>>,
    pub items: Vec<TraitItem>,
    pub span: Span,
}

#[derive(Debug)]
pub struct TraitItem {
    pub attrs: Vec<Attribute>,
    pub kind: TraitItemKind,
}

#[derive(Debug)]
pub enum TraitItemKind {
    /// A method signature, with or without a default body.
    Fn(FnDef),
    /// `const NAME: Ty [= default];`: a per-type value, stored in the vtable.
    Const(AssocConst),
    /// `name: Ty;`: a per-object field. Each impl maps it to a field of the implementing
    /// type, and the vtable stores its offset.
    Field(TraitField),
}

/// `impl[<params>] [Trait for] Ty [where ..] { items }`
///
/// A generic impl takes its own parameters, found by matching its type:
/// `impl<T: Debug> Debug for Vec(T) { .. }`. As with a function's, a bound written in
/// `<..>` is in `where_clause`.
#[derive(Debug)]
pub struct ImplDef {
    pub params: Vec<FnParam>,
    pub of_trait: Option<P<Ty>>,
    pub self_ty: P<Ty>,
    pub where_clause: Vec<WherePredicate>,
    pub items: Vec<ImplItem>,
    pub span: Span,
}

#[derive(Debug)]
pub struct ImplItem {
    pub attrs: Vec<Attribute>,
    /// Private, to the module the impl is in, if `None`. A trait impl's items have none:
    /// they're as visible as the trait.
    pub vis: Option<Vis>,
    pub kind: ImplItemKind,
}

#[derive(Debug)]
pub enum ImplItemKind {
    Fn(FnDef),
    /// `const NAME: Ty = value;`
    Const(AssocConst),
    /// `name = self.path.to.field;`: maps a trait field to a stored field of the
    /// implementing type.
    FieldMap(FieldMap),
}

/// `const NAME: Ty [= value];`. The value is required in an impl, optional (a default)
/// in a trait.
#[derive(Debug)]
pub struct AssocConst {
    pub name: Ident,
    /// Left out in an impl of a trait, `const Item = u8;`: the trait's item gives it.
    pub ty: Option<P<Ty>>,
    /// `const Item: type where Item: Debug;`: what every impl's value must satisfy. The
    /// item's own name is in scope.
    pub where_clause: Vec<WherePredicate>,
    pub value: Option<P<Expr>>,
    pub span: Span,
}

/// `name: Ty;` in a trait.
#[derive(Debug)]
pub struct TraitField {
    pub name: Ident,
    pub ty: P<Ty>,
    pub span: Span,
}

/// `name = place;` in an impl. The type checker verifies `place` is a stored field of
/// `Self` reachable at a fixed offset (no pointer hops, no computed values).
#[derive(Debug)]
pub struct FieldMap {
    pub name: Ident,
    pub place: P<Expr>,
    pub span: Span,
}
