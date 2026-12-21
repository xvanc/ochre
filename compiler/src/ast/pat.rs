use crate::{
    ast::{Ident, Literal, Mutability, RangeLimits},
    span::Span,
};

#[derive(Debug)]
pub struct Pat {
    pub span: Span,
    pub kind: PatKind,
}

#[derive(Debug)]
pub enum PatKind {
    /// `_`
    Wild,
    /// `name` or `mut name`. A bare name is always a new binding; a variant or constant
    /// is always written as a path with a dot (`Color.Red` or `.Red`).
    Binding(Mutability, Ident),
    /// `5`, `'a'`, `"s"`, `true`, `-1`
    Literal(Literal, /* negated */ bool),
    /// `Color.Red` or `.Red`: a unit variant or a constant.
    Path(PatPath),
    /// `.Rgb(r, g, b)`, possibly with `..` among the fields.
    TupleStruct(PatPath, Vec<Pat>),
    /// `.Point { x, y: 0, .. }`
    Struct(PatPath, Vec<FieldPat>, /* has_rest */ bool),
    /// `a | b`
    Or(Vec<Pat>),
    /// `1..=5`, `'a'..='z'`, `0..`, `..=9`. The ends are literal or path patterns.
    Range(Option<Box<Pat>>, Option<Box<Pat>>, RangeLimits),
    /// `..` inside a tuple-struct pattern.
    Rest,
    /// `(pat)`
    Paren(Box<Pat>),
    /// `()`, `(a,)`, `(a, b, ..)`
    Tuple(Vec<Pat>),
    /// `&pat` or `&mut pat`: matches through a reference, and names inside bind copies
    /// rather than references.
    Ref(Mutability, Box<Pat>),
    /// `pat as name` or `pat as mut name`: matches `pat`, and binds what it matched. On a
    /// union, that's narrowed to what `pat` allows: `IoError as e` binds the `IoError`.
    As(Box<Pat>, Mutability, Ident),
}

/// `a.b.C`, or `.C` where the type is inferred from what is being matched.
#[derive(Debug)]
pub struct PatPath {
    /// Whether the path begins with `.`, leaving the type to be inferred.
    pub inferred: bool,
    pub segments: Vec<Ident>,
    pub span: Span,
}

/// `name: pat`, or the shorthand `name` for `name: name`.
#[derive(Debug)]
pub struct FieldPat {
    pub name: Ident,
    pub pat: Pat,
    pub is_shorthand: bool,
    pub span: Span,
}
