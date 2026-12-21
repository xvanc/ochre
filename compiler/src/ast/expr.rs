use crate::{
    ast::{
        Abi, Attribute, Block, EnumDef, FieldInit, FnDef, FnParam, Ident, ImplDef, Literal, ModDef,
        Mutability, P, Pat, StructDef, TraitDef, Ty, UseTree,
    },
    span::{Span, Spanned},
};

#[derive(Debug)]
pub struct Expr {
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Debug)]
pub enum ExprKind {
    /// `{ ... }` or `'label: { ... }`
    Block(Block, Option<Label>),
    Ident(Ident),
    /// `.name`: a member of a type inferred from context, as in `let c: Color = .Red`.
    InferredMember(Ident),
    /// `@name`: a compiler built-in, such as `@sizeof`. `@sizeof(T)` is a call on it.
    Builtin(Ident),
    /// `const { .. }`: evaluated at compile time.
    Comptime(Block),
    /// `#[attr] expr`
    Attributed(Vec<Attribute>, P<Expr>),
    /// `extern ["abi"] { fn decl(); .. }`: declarations of functions defined elsewhere.
    ExternBlock(Option<Abi>, Vec<FnDef>),
    /// `pub item`: an item of a module that's visible outside it. `pub(in path) item` is
    /// visible only inside the module `path`, which must contain it; `pub(@root)` and
    /// `pub(@super)` are short for `pub(in @root)` and `pub(in @super)`.
    Pub(Option<Vec<Ident>>, P<Expr>),
    /// `mod name;`, `mod name { .. }`, or `mod { .. }`.
    Mod(ModDef),
    /// `use path;`
    Use(UseTree),
    Literal(Literal),
    /// `let pat [: ty] [= init]`. Evaluates to `()`.
    Let(P<Local>),
    /// `const NAME [: ty] = value`: a definition, worked out while compiling. Named
    /// definitions are sugar for one: `fn foo() {}` is `const foo = fn() {}`.
    Const(P<ConstDef>),
    /// `static [mut] NAME [: ty] = value`: one global place in memory.
    Static(P<StaticDef>),
    Field(P<Expr>, Ident),
    /// `expr?`
    Try(P<Expr>),

    /// `break ['label] [value]`
    Break(Option<Label>, Option<P<Expr>>),
    /// `continue ['label]`
    Continue(Option<Label>),
    /// `return [value]`
    Return(Option<P<Expr>>),
    /// `defer expr`: runs `expr` when the enclosing block is left, however it's left.
    Defer(P<Expr>),
    Fn(FnDef),
    /// `if cond { ... } [else (if ... | { ... })]`
    If(P<Expr>, Block, Option<P<Expr>>),
    /// `['label:] while cond { ... } [else (if ... | { ... })]`
    While(P<Expr>, Block, Option<P<Expr>>, Option<Label>),
    /// `['label:] loop { ... }`
    Loop(Block, Option<Label>),
    /// `['label:] for pat in iter { ... } [else (if ... | { ... })]`. Like `while`, the
    /// `else` gives the loop's value when it finishes without `break`.
    For(P<Pat>, P<Expr>, Block, Option<P<Expr>>, Option<Label>),
    /// `a..b`, `a..=b`, `a..`, `..b`, `..=b`, `..`
    Range(Option<P<Expr>>, Option<P<Expr>>, RangeLimits),
    /// `match scrutinee { arms }`
    Match(P<Expr>, Vec<Arm>),
    /// `expr is pat`: true if `expr` matches `pat`, binding its names where it's true.
    Is(P<Expr>, P<Pat>),

    Paren(P<Expr>),
    /// `()`, `(a,)`, `(a, b)`. A tuple of types is a tuple type: `(u8, u16)`. `()` is the
    /// unit value, and as a type, the unit type.
    Tuple(Vec<P<Expr>>),
    /// `!`, the never type, the type of expressions that never finish, like `return`.
    /// Only parsed in a type position.
    NeverTy,

    /// `callee(args...)`. A method call `a.f(x)` is `Call(Field(a, f), [x])`.
    Call(P<Expr>, Vec<P<Expr>>),
    /// `f.<T, 4>`: a generic function with its first `<..>` parameters given, rather than
    /// inferred from the arguments.
    Instantiate(P<Expr>, Vec<P<Ty>>),
    /// `Item = u8` among a trait's `<..>`, as in `Iterator<Item = u8>`: what the trait's
    /// associated constant `Item` is. Only parsed there.
    AssocBinding(Ident, P<Ty>),
    /// `base[index]`
    Index(P<Expr>, P<Expr>),
    /// `expr as ty`
    Cast(P<Expr>, P<Ty>),
    /// `&expr` / `&mut expr`. If `expr` evaluates to a type, this is the reference type
    /// `&T` / `&mut T` (non-null and aligned, but no lifetimes).
    AddrOf(Mutability, P<Expr>),
    /// `p->*`: built-in raw pointer dereference, never overloaded. `p->field` is
    /// `Field(RawDeref(p), field)`. (`*p` and `p.*` are `UnOp(Deref)`, which can be.)
    RawDeref(P<Expr>),
    /// `struct { ... }`
    Struct(StructDef),
    /// `Name { field: value, ... }`. The name is a path (`Name`, `mm.Page`, `.Point`) or a
    /// call on one (`Vec(u8)`). `None` is `.{ field: value, ... }`, with the type inferred.
    StructLit(Option<P<Expr>>, Vec<FieldInit>),
    /// `[3]u8 { 1, 2, 3 }`, `[_]u8 { .. }`, or `.{ 1, 2, 3 }` with the type inferred (`None`).
    ArrayLit(Option<P<Expr>>, ArrayElems),

    /// `*mut T`: nullable, no guarantees, dereferenced with `->`. The read-only `*T` is
    /// parsed as `UnOp(Deref)`, which makes a pointer type when its operand is a type, as
    /// `AddrOf` makes a reference type.
    PtrTy(Mutability, P<Expr>),
    /// `[]T`
    SliceTy(P<Expr>),
    /// `[N]T`, or `[_]T` (`None`) with the length inferred from a literal.
    ArrayTy(Option<P<Expr>>, P<Expr>),
    /// `dyn Trait`: unsized; used behind a pointer, which then carries a vtable.
    DynTy(P<Expr>),
    /// `A | B`: a value of any one of the member types, tagged with which. Only in a type
    /// position; elsewhere `|` is bitwise or (which on two types also makes a union).
    UnionTy(Vec<P<Expr>>),
    /// `[extern ["abi"]] fn(T, U): R`. Parameter names are optional and only for
    /// documentation.
    FnTy(Option<Abi>, Vec<FnParam>, Option<P<Expr>>),
    /// `enum { ... }`
    Enum(EnumDef),
    /// `trait { ... }`
    Trait(TraitDef),
    /// `impl [Trait for] Ty { ... }`. Evaluates to `()`.
    Impl(ImplDef),

    Assign(P<Expr>, P<Expr>),
    AssignOp(AssignOp, P<Expr>, P<Expr>),
    BinOp(BinOp, P<Expr>, P<Expr>),
    UnOp(UnOp, P<Expr>),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RangeLimits {
    /// `..`
    HalfOpen,
    /// `..=`
    Closed,
}

/// The elements of an array literal.
#[derive(Debug)]
pub enum ArrayElems {
    /// `{ a, b, c }`
    List(Vec<P<Expr>>),
    /// `{ value; count }`
    Repeat(P<Expr>, P<Expr>),
}

impl Expr {
    /// Whether `{` after this expression starts a struct literal: true for a path, a call
    /// on one such as `Vec(u8)`, a generic struct given its parameters, as `Pair.<u8, u8>`,
    /// and a path through any of those, such as `Ring(u8, 4).Buf`.
    pub fn can_name_struct(&self) -> bool {
        match &self.kind {
            ExprKind::Ident(_) | ExprKind::InferredMember(_) => true,
            ExprKind::Field(base, _) | ExprKind::Call(base, _) | ExprKind::Instantiate(base, _) => {
                base.can_name_struct()
            }
            _ => false,
        }
    }
}

/// A block or loop label. The symbol includes the leading `'`.
pub type Label = Ident;

/// `pat [if guard] => body`
#[derive(Debug)]
pub struct Arm {
    pub pat: P<Pat>,
    pub guard: Option<P<Expr>>,
    pub body: P<Expr>,
    pub span: Span,
}

/// `let pat [: ty] [= init]`. `let mut x` is a `mut x` binding pattern. Whether the pattern
/// must be irrefutable is for the type checker to decide.
#[derive(Debug)]
pub struct Local {
    pub pat: P<Pat>,
    pub ty: Option<P<Ty>>,
    pub init: Option<P<Expr>>,
    pub span: Span,
}

/// `const NAME [: ty] = value`. Unlike a `let`, its name is visible throughout the block or
/// module it's in, its value is worked out while compiling, and it has no address of its
/// own: each use is the value. A lone name in a pattern matches it, as in Rust.
///
/// If `value` is a definition (`fn`, `struct`, `enum` or `trait`) and there's no `ty`, the
/// `const` names that definition rather than holding a value.
///
/// With `<..>` parameters, `const Result<T, E = IoError> = core.result.Result<T, E>;`, it's
/// an alias: each use, as `Result<u8>`, is the type `value` makes of its arguments.
#[derive(Debug)]
pub struct ConstDef {
    pub name: Ident,
    pub generics: Vec<FnParam>,
    pub ty: Option<P<Ty>>,
    pub value: P<Expr>,
    pub span: Span,
}

/// `static [mut] NAME [: ty] = value`: a global, one place in memory with an address,
/// `.rodata` or (`mut`) `.data`. Its value is worked out while compiling. In a block, the
/// name is visible throughout the block, but there's still just one place, however often the
/// block runs. Patterns can't match one, as it's not a constant.
#[derive(Debug)]
pub struct StaticDef {
    pub mutability: Mutability,
    pub name: Ident,
    pub ty: Option<P<Ty>>,
    pub value: P<Expr>,
    pub span: Span,
}

pub type BinOp = Spanned<BinOpKind>;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BinOpKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `&&`
    LAnd,
    /// `||`
    LOr,
}

pub type AssignOp = Spanned<AssignOpKind>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssignOpKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

pub type UnOp = Spanned<UnOpKind>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnOpKind {
    Not,
    Neg,
    /// `*expr` or `expr.*`, overloadable through a `Deref` trait.
    Deref,
}
