//! The high-level IR: the AST with every name resolved and the syntactic sugar for
//! definitions removed.
//!
//! - Each definition (function, struct, enum, trait, impl, global, and the items inside
//!   traits and impls) is a [`Def`] with a [`DefId`]. Later passes are queries keyed by it.
//! - Expressions and patterns live in flat arenas, referred to by [`ExprId`] and [`PatId`].
//! - Every name in an expression or the head of a path pattern is a [`Res`]: a local
//!   binding, a definition, `Self`, or a primitive type. A member after `.` (a field, a
//!   variant, an item of a namespace) is not resolved here: what it means depends on the type
//!   or value on its left, which is only known once that is evaluated or type-checked.
//!
//! `fn foo() {}` is still sugar for `const foo = fn() {}`, but lowering removes the `const`:
//! the name refers to the function's `DefId` directly. Other `const`s and `static`s become
//! definitions of their own; locals bound with `let` stay as they are.

mod lower;
pub mod pretty;
#[cfg(test)]
mod tests;
pub mod visit;

pub use lower::lower;

use crate::{
    ast::{Abi, AssignOp, BinOp, Ident, Label, Literal, Mutability, RangeLimits, UnOp},
    index::{IndexVec, newtype_index},
    span::Span,
    tcx::LangItem,
};

newtype_index!(pub struct DefId = "d";);
newtype_index!(pub struct ExprId = "e";);
newtype_index!(pub struct PatId = "p";);

/// A lowered package, with the packages it uses. [`Hir::ROOT`] is the root module of the
/// package being compiled; the others' roots are definitions without a parent too.
#[derive(Debug, Default)]
pub struct Hir {
    pub defs: IndexVec<DefId, Def>,
    pub exprs: IndexVec<ExprId, Expr>,
    pub pats: IndexVec<PatId, Pat>,
    /// The root module of the `core` package, if it was loaded.
    pub core: Option<DefId>,
    /// The hidden enum every union type is an instance of: `A | B` is it with the member
    /// types as its `<..>` arguments. It has no variants in the HIR: they're made from the
    /// members (see [`TyCtxt::adt_fields`](crate::tcx::TyCtxt::adt_fields)).
    pub union: Option<DefId>,
}

impl Hir {
    /// The package's root module, from its root file: always the first definition.
    pub const ROOT: DefId = DefId::ROOT;

    /// `def`'s path from the root, for messages: `net.tcp.connect`. Definitions outside
    /// a module's items, like a function inside a function, are shown by name only.
    pub fn def_path(&self, def: DefId) -> String {
        let d = &self.defs[def];
        let name = d
            .name
            .map_or_else(|| format!("<{}>", d.kind.descr()), |n| n.symbol.to_string());
        match d.parent {
            Some(parent)
                if parent != Hir::ROOT && matches!(self.defs[parent].kind, DefKind::Mod { .. }) =>
            {
                format!("{}.{name}", self.def_path(parent))
            }
            _ => name,
        }
    }

    /// The module `scope`, for messages: "module `a.b`", or "the root module".
    pub fn module_name(&self, scope: DefId) -> String {
        match scope {
            Hir::ROOT => "the root module".to_string(),
            _ => format!("module `{}`", self.def_path(scope)),
        }
    }

    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id]
    }

    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.exprs[id]
    }

    pub fn pat(&self, id: PatId) -> &Pat {
        &self.pats[id]
    }

    /// The name a local binding was declared with.
    pub fn local_name(&self, id: PatId) -> Ident {
        match self.pats[id].kind {
            PatKind::Binding { name, .. } => name,
            _ => panic!("{id} is not a binding"),
        }
    }
}

impl DefId {
    const ROOT: DefId = DefId(0);
}

// ---------------------------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------------------------

#[derive(Debug)]
pub struct Def {
    /// `None` for definitions that are only values, such as `fn() {}` passed as an argument,
    /// or an `impl`.
    pub name: Option<Ident>,
    /// The definition this one is nested in. `None` only for the root.
    pub parent: Option<DefId>,
    /// Where a module item is visible. Other definitions, which are reached through a value
    /// rather than by name, are `Public`.
    pub vis: Visibility,
    pub attrs: Vec<Attr>,
    pub span: Span,
    pub kind: DefKind,
}

/// Where a module's item, or a name a `use` brings in, can be named from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    /// `pub`: everywhere.
    Public,
    /// Only inside this module, including the modules nested in it. A private item is
    /// restricted to its own module; `pub(in path)` to an enclosing one.
    Restricted(DefId),
}

#[derive(Debug)]
pub enum DefKind {
    /// A module: the package's root (from its root file), `mod name;` (from its own file), or
    /// `mod name { .. }`. `items` are its globals, functions, types, impls, `const`
    /// blocks, and modules, in order. Its `use`s are resolved away during lowering.
    Mod {
        items: Vec<DefId>,
    },
    /// A `static`: one place in memory. Its initializer is evaluated at compile time.
    Global(Global),
    /// `const NAME [: Ty] = value` whose value isn't a definition: worked out while
    /// compiling, and used as a value, with no place of its own. (`const foo = fn() {}` is
    /// the function itself, a [`Fn`](DefKind::Fn).)
    Const {
        ty: Option<ExprId>,
        value: ExprId,
    },
    /// `const NAME<params> = value`: each use, as `NAME<args>`, is the type `value` makes
    /// with `params` bound to `args` (or their defaults). `value` is made only of what
    /// matching goes through, so `params` can be found from a type, as a generic struct's are.
    Alias {
        params: Vec<Param>,
        value: ExprId,
    },
    Fn(Fn),
    Struct(Struct),
    Enum(Enum),
    Trait(Trait),
    Impl(Impl),
    /// `const NAME: Ty [= value];` in a trait or impl.
    /// In a trait, `where_clause` is what each impl's value must satisfy, in which the
    /// item's own name is the local `name_pat`, bound to that value. `ty` is `None` in an
    /// impl of a trait that leaves it to the trait's item: `const Item = u8;`.
    AssocConst {
        ty: Option<ExprId>,
        value: Option<ExprId>,
        where_clause: Vec<WherePredicate>,
        name_pat: Option<PatId>,
    },
    /// `name: Ty;` in a trait: a field every implementing type provides.
    TraitField {
        ty: ExprId,
    },
    /// `name = place;` in an impl: where the implementing type stores a trait field.
    /// `self_pat` is the binding for the `self` that `place` starts from.
    FieldMap {
        self_pat: PatId,
        place: ExprId,
    },
    /// A `const { .. }` block at the top level of a file, run during compilation.
    Comptime {
        body: ExprId,
    },
    /// Never seen after lowering: a definition whose name was registered ahead of time
    /// (because it's visible before it appears) and whose contents haven't been lowered yet.
    Pending,
}

impl DefKind {
    /// A noun for error messages: "function", "struct", ..
    pub fn descr(&self) -> &'static str {
        match self {
            DefKind::Mod { .. } => "module",
            DefKind::Global(_) => "static",
            DefKind::Const { .. } => "constant",
            DefKind::Alias { .. } => "alias",
            DefKind::Fn(_) => "function",
            DefKind::Struct(_) => "struct",
            DefKind::Enum(_) => "enum",
            DefKind::Trait(_) => "trait",
            DefKind::Impl(_) => "impl",
            DefKind::AssocConst { .. } => "associated constant",
            DefKind::TraitField { .. } => "trait field",
            DefKind::FieldMap { .. } => "field mapping",
            DefKind::Comptime { .. } => "`const` block",
            DefKind::Pending => "definition",
        }
    }

    /// For code run while compiling that isn't a function (a static's initializer, a
    /// constant's or associated constant's value, a `const` block), the expression to run
    /// and its declared type, if it has one.
    pub fn const_body(&self) -> Option<(ExprId, Option<ExprId>)> {
        match self {
            DefKind::Global(g) => Some((g.init, g.ty)),
            DefKind::Const { ty, value } => Some((*value, *ty)),
            DefKind::AssocConst {
                ty,
                value: Some(value),
                ..
            } => Some((*value, *ty)),
            DefKind::Comptime { body } => Some((*body, None)),
            _ => None,
        }
    }
}

/// `static [mut] NAME [: Ty] = init;`, at the top level or in a block.
#[derive(Debug)]
pub struct Global {
    pub mutability: Mutability,
    pub ty: Option<ExprId>,
    pub init: ExprId,
}

/// A function, or a function declaration (no body) in an `extern` block or a trait.
#[derive(Debug)]
pub struct Fn {
    pub abi: Option<Abi>,
    /// `const fn`: the `const`. See [`constness`](crate::mir::constness).
    pub constness: Option<Span>,
    /// The `<..>` parameters: found from the arguments' types, or given with `f.<..>`.
    pub generics: Vec<Param>,
    pub params: Vec<Param>,
    pub ret: Option<ExprId>,
    pub where_clause: Vec<WherePredicate>,
    pub body: Option<ExprId>,
}

impl Fn {
    /// The parameters whose values an instance with `len` values in its
    /// [`generics`](crate::ty::Instance) gives, in order: the `<..>` ones, then the `const`
    /// ones, then as many of the rest as there are values left. An instance of a function
    /// that only runs while compiling is specialised on all its arguments, so it gives them
    /// all.
    pub fn instance_params(&self, len: usize) -> impl Iterator<Item = &Param> {
        let consts = self.params.iter().filter(|p| p.is_const);
        let bound = len.saturating_sub(self.generics.len() + consts.clone().count());
        let rest = self.params.iter().filter(|p| !p.is_const).take(bound);
        self.generics.iter().chain(consts).chain(rest)
    }

    /// The parameters passed at run time to an instance with `len` values in its
    /// `generics`: those [`instance_params`](Self::instance_params) leaves out.
    pub fn runtime_params(&self, len: usize) -> impl Iterator<Item = &Param> {
        let consts = self.params.iter().filter(|p| p.is_const).count();
        let bound = len.saturating_sub(self.generics.len() + consts);
        self.params.iter().filter(|p| !p.is_const).skip(bound)
    }
}

/// `[const] pat: Ty`. For a `const` or `<..>` parameter, `pat` is a name.
#[derive(Debug)]
pub struct Param {
    pub is_const: bool,
    pub pat: PatId,
    pub ty: ExprId,
    /// A struct's, enum's, or trait's `<Rhs = Self>`: its value when it's left out.
    pub default: Option<ExprId>,
    pub span: Span,
}

#[derive(Debug)]
pub struct WherePredicate {
    pub kind: WherePredicateKind,
    pub span: Span,
}

#[derive(Debug)]
pub enum WherePredicateKind {
    /// `Ty: Trait + Trait`
    Bound(ExprId, Vec<ExprId>),
    /// A compile-time `bool`.
    Cond(ExprId),
}

#[derive(Debug)]
pub struct Struct {
    /// The `<..>` parameters, given with `Name.<..>`. They're bound while the fields' types
    /// are worked out.
    pub generics: Vec<Param>,
    /// A tuple struct's fields are named `0`, `1`, and so on.
    pub fields: Vec<Field>,
    /// Whether it's a tuple struct, built by calling it: `P(1, 2)`.
    pub tuple: bool,
}

#[derive(Debug)]
pub struct Field {
    pub attrs: Vec<Attr>,
    /// Where it can be read, written, and named in a literal or pattern. An enum variant's
    /// fields are `Public`: as visible as the enum.
    pub vis: Visibility,
    pub name: Ident,
    pub ty: ExprId,
    pub span: Span,
}

#[derive(Debug)]
pub struct Enum {
    /// The `<..>` parameters, as a struct's.
    pub generics: Vec<Param>,
    pub repr: Option<ExprId>,
    pub variants: Vec<Variant>,
}

#[derive(Debug)]
pub struct Variant {
    pub attrs: Vec<Attr>,
    pub name: Ident,
    pub data: VariantData,
    pub discriminant: Option<ExprId>,
    pub span: Span,
}

#[derive(Debug)]
pub enum VariantData {
    Unit,
    Tuple(Vec<ExprId>),
    Struct(Vec<Field>),
}

#[derive(Debug)]
pub struct Trait {
    /// `trait From<T>`: an instance of it gives their values, as a struct's does.
    pub generics: Vec<Param>,
    pub supertraits: Vec<ExprId>,
    /// Methods, associated constants, and trait fields.
    pub items: Vec<DefId>,
}

#[derive(Debug)]
pub struct Impl {
    pub params: Vec<Param>,
    pub of_trait: Option<ExprId>,
    pub self_ty: ExprId,
    pub where_clause: Vec<WherePredicate>,
    /// Methods, associated constants, and field mappings.
    pub items: Vec<DefId>,
}

/// `#[name]`, `#[name(args, ..)]`, or `#[name = value]`.
#[derive(Debug)]
pub struct Attr {
    pub name: Ident,
    pub args: AttrArgs,
    pub span: Span,
}

#[derive(Debug)]
pub enum AttrArgs {
    None,
    List(Vec<ExprId>),
    Value(ExprId),
}

// ---------------------------------------------------------------------------------------------
// Names
// ---------------------------------------------------------------------------------------------

/// What a name refers to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Res {
    /// A local binding: a `let`, a parameter, or a binding in a pattern. The id is the
    /// binding pattern that declared it.
    Local(PatId),
    /// A definition, or a global.
    Def(DefId),
    /// A variant of an enum, imported by `use`: `use Option.Some`. Its value is the
    /// variant's, as `Option.Some` would be.
    Variant(DefId, u32),
    /// `Self` inside a struct, enum, trait, or impl.
    SelfTy(DefId),
    /// A built-in type such as `u8` or `bool`. User definitions shadow these.
    Prim(PrimTy),
    /// The name couldn't be resolved, and an error has been reported.
    Err,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum PrimTy {
    Int(IntTy),
    Float(FloatTy),
    Bool,
    Char,
    Str,
    /// `type`: the type of types.
    Type,
    /// `module`: the type of modules, as values.
    Module,
}

/// An integer type: `u1` to `u65535`, `i1` to `i65535`, `usize`, or `isize`. Odd widths like
/// `u3` or `u48` are for bit fields and hardware registers; wide ones like `u256` for
/// cryptography and bitmaps. See `tcx::layout` for how they're stored.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct IntTy {
    pub signed: bool,
    pub width: IntWidth,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IntWidth {
    Bits(u16),
    /// `usize` / `isize`: the width of a pointer on the target.
    Ptr,
}

impl IntTy {
    /// The widest integer type, as in Zig (and LLVM allows far more).
    pub const MAX_BITS: u16 = u16::MAX;

    pub const fn unsigned(bits: u16) -> IntTy {
        IntTy {
            signed: false,
            width: IntWidth::Bits(bits),
        }
    }

    pub const fn signed(bits: u16) -> IntTy {
        IntTy {
            signed: true,
            width: IntWidth::Bits(bits),
        }
    }

    pub const USIZE: IntTy = IntTy {
        signed: false,
        width: IntWidth::Ptr,
    };

    pub const ISIZE: IntTy = IntTy {
        signed: true,
        width: IntWidth::Ptr,
    };

    /// The width in bits, given the target's pointer width.
    pub fn bits(self, ptr_bits: u16) -> u16 {
        match self.width {
            IntWidth::Bits(bits) => bits,
            IntWidth::Ptr => ptr_bits,
        }
    }

    pub fn name(self) -> String {
        let prefix = if self.signed { 'i' } else { 'u' };
        match self.width {
            IntWidth::Bits(bits) => format!("{prefix}{bits}"),
            IntWidth::Ptr => format!("{prefix}size"),
        }
    }

    /// `u8`, `i48`, `usize`, ..: `u` or `i`, then a width from 1 to 65535 without leading
    /// zeros, or `size`.
    pub fn from_name(name: &str) -> Option<IntTy> {
        let signed = match name.as_bytes().first()? {
            b'u' => false,
            b'i' => true,
            _ => return None,
        };
        let rest = &name[1..];
        if rest == "size" {
            return Some(IntTy {
                signed,
                width: IntWidth::Ptr,
            });
        }
        if rest.starts_with('0') || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let bits: u16 = rest.parse().ok()?;
        (1..=Self::MAX_BITS).contains(&bits).then_some(IntTy {
            signed,
            width: IntWidth::Bits(bits),
        })
    }
}

/// An IEEE 754 binary float: `f16`, `f32`, `f64`, or `f128`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Ord, PartialOrd)]
pub enum FloatTy {
    F16,
    F32,
    F64,
    F128,
}

impl FloatTy {
    pub const ALL: [FloatTy; 4] = [FloatTy::F16, FloatTy::F32, FloatTy::F64, FloatTy::F128];

    pub fn bits(self) -> u16 {
        match self {
            FloatTy::F16 => 16,
            FloatTy::F32 => 32,
            FloatTy::F64 => 64,
            FloatTy::F128 => 128,
        }
    }

    /// Bits in the exponent field.
    pub fn exponent_bits(self) -> u32 {
        match self {
            FloatTy::F16 => 5,
            FloatTy::F32 => 8,
            FloatTy::F64 => 11,
            FloatTy::F128 => 15,
        }
    }

    /// Bits in the stored mantissa, not counting the implicit leading 1.
    pub fn mantissa_bits(self) -> u32 {
        self.bits() as u32 - 1 - self.exponent_bits()
    }

    pub fn name(self) -> &'static str {
        match self {
            FloatTy::F16 => "f16",
            FloatTy::F32 => "f32",
            FloatTy::F64 => "f64",
            FloatTy::F128 => "f128",
        }
    }

    pub fn from_name(name: &str) -> Option<FloatTy> {
        FloatTy::ALL.into_iter().find(|f| f.name() == name)
    }
}

impl PrimTy {
    /// The names suggested for typos. Every `uN` and `iN` is a primitive too, but only the
    /// usual ones are worth suggesting.
    pub const COMMON_NAMES: [&'static str; 21] = [
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
        "f16", "f32", "f64", "f128", "bool", "char", "str", "type", "module",
    ];

    pub fn name(self) -> String {
        match self {
            PrimTy::Int(int) => int.name(),
            PrimTy::Float(float) => float.name().to_string(),
            PrimTy::Bool => "bool".to_string(),
            PrimTy::Char => "char".to_string(),
            PrimTy::Str => "str".to_string(),
            PrimTy::Type => "type".to_string(),
            PrimTy::Module => "module".to_string(),
        }
    }

    pub fn from_name(name: &str) -> Option<PrimTy> {
        match name {
            "bool" => Some(PrimTy::Bool),
            "char" => Some(PrimTy::Char),
            "str" => Some(PrimTy::Str),
            "type" => Some(PrimTy::Type),
            "module" => Some(PrimTy::Module),
            _ => IntTy::from_name(name)
                .map(PrimTy::Int)
                .or_else(|| FloatTy::from_name(name).map(PrimTy::Float)),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------------------------

#[derive(Debug)]
pub struct Expr {
    pub span: Span,
    pub kind: ExprKind,
    /// `#[attr] expr`. Attributes on a definition go on its `Def` instead.
    pub attrs: Vec<Attr>,
}

#[derive(Debug)]
pub enum ExprKind {
    Block(Block, Option<Label>),
    /// A name, and what it resolved to.
    Name(Ident, Res),
    /// `.name`, with the type inferred from context.
    InferredMember(Ident),
    /// `@name`
    Builtin(Ident),
    Comptime(Block),
    Literal(Literal),
    /// A definition used as a value: `fn() {}`, `struct {}`, `impl ..`.
    Def(DefId),
    /// A named definition (`fn f() {}`, `struct S {}`, `mod m {}`) in a block. It's visible
    /// throughout the block, and like a `let` it's `()`: reaching it does nothing.
    Item(DefId),
    /// `extern { .. }`. Its functions are visible throughout the enclosing block.
    ExternBlock(Vec<DefId>),
    /// `let pat [: ty] [= init]`
    Let(PatId, Option<ExprId>, Option<ExprId>),
    /// `base.name`: a field, a method, or a member of a namespace, depending on `base`.
    Field(ExprId, Ident),
    LangItem(LangItem),

    Break(Destination, Option<ExprId>),
    Continue(Destination),
    Return(Option<ExprId>),
    /// `defer expr`, a statement of a block: `expr` runs when the block is left, after
    /// its value is worked out. Deferred expressions run newest first.
    Defer(ExprId),
    If(ExprId, Block, Option<ExprId>),
    While(ExprId, Block, Option<ExprId>, Option<Label>),
    Loop(Block, Option<Label>),
    For(PatId, ExprId, Block, Option<ExprId>, Option<Label>),
    Range(Option<ExprId>, Option<ExprId>, RangeLimits),
    Match(ExprId, Vec<Arm>, MatchSource),
    Is(ExprId, PatId),

    Call(ExprId, Vec<ExprId>),
    /// `(a.f)`, kept only as the callee of a call: `(a.f)()` calls the field `f`, where
    /// `a.f()` calls the method `f` if there is one. Elsewhere parentheses are dropped.
    Paren(ExprId),
    /// `f.<T, 4>`: a generic function with its first `<..>` parameters given.
    Instantiate(ExprId, Vec<ExprId>),
    /// `Item = u8` among a trait's `<..>`: what its associated constant `Item` is. The name
    /// is found in the trait when it's evaluated.
    AssocBinding(Ident, ExprId),
    Index(ExprId, ExprId),
    Cast(ExprId, ExprId),
    AddrOf(Mutability, ExprId),
    RawDeref(ExprId),
    StructLit(Option<ExprId>, Vec<FieldInit>),
    ArrayLit(Option<ExprId>, ArrayElems),
    /// `()`, `(a,)`, `(a, b)`: a tuple, or of types, a tuple type.
    Tuple(Vec<ExprId>),

    /// `!`
    NeverTy,
    PtrTy(Mutability, ExprId),
    SliceTy(ExprId),
    ArrayTy(Option<ExprId>, ExprId),
    DynTy(ExprId),
    /// `A | B`, a union type: see [`TyCtxt::union_ty`](crate::tcx::TyCtxt::union_ty).
    UnionTy(Vec<ExprId>),
    FnTy(Option<Abi>, Vec<ExprId>, Option<ExprId>),

    Assign(ExprId, ExprId),
    AssignOp(AssignOp, ExprId, ExprId),
    BinOp(BinOp, ExprId, ExprId),
    UnOp(UnOp, ExprId),

    /// Something that failed to lower; an error has been reported.
    Err,
}

#[derive(Clone, Copy, Debug)]
pub enum MatchSource {
    Normal,
    Try,
}

#[derive(Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug)]
pub enum StmtKind {
    /// An expression without `;`: the block's value if it's last.
    Expr(ExprId),
    Semi(ExprId),
}

/// Where a `break` or `continue` goes.
#[derive(Clone, Copy, Debug)]
pub struct Destination {
    pub label: Option<Label>,
    /// The loop or labeled block, or `Err` if there is none (an error has been reported).
    pub target: Result<ExprId, ()>,
}

#[derive(Debug)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
    pub span: Span,
}

#[derive(Debug)]
pub struct FieldInit {
    pub name: Ident,
    pub value: ExprId,
    pub is_shorthand: bool,
    pub span: Span,
}

#[derive(Debug)]
pub enum ArrayElems {
    List(Vec<ExprId>),
    Repeat(ExprId, ExprId),
}

// ---------------------------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------------------------

#[derive(Debug)]
pub struct Pat {
    pub span: Span,
    pub kind: PatKind,
}

#[derive(Debug)]
pub enum PatKind {
    Wild,
    /// `[mut] name`. In the second and later alternatives of an or-pattern, `canonical` is
    /// the same name's binding in the first alternative, which uses resolve to; otherwise
    /// it's this pattern itself.
    Binding {
        mutability: Mutability,
        name: Ident,
        canonical: PatId,
    },
    Literal(Literal, /* negated */ bool),
    Path(PatPath),
    TupleStruct(PatPath, Vec<PatId>),
    Struct(PatPath, Vec<FieldPat>, /* has_rest */ bool),
    Or(Vec<PatId>),
    Range(Option<PatId>, Option<PatId>, RangeLimits),
    Rest,
    /// `()`, `(a,)`, `(a, b, ..)`
    Tuple(Vec<PatId>),
    /// `&pat` or `&mut pat`.
    Ref(Mutability, PatId),
    /// `pat as name`: the pattern, then the [`Binding`](PatKind::Binding) of what it
    /// matched.
    As(PatId, PatId),
}

/// `a.b.C` or `.C` in a pattern: the head resolved like an expression (or inferred for
/// `.C`), then members.
#[derive(Debug)]
pub struct PatPath {
    pub head: PathHead,
    pub members: Vec<Ident>,
    pub span: Span,
}

#[derive(Debug)]
pub enum PathHead {
    /// `.C`: the type is inferred from the value being matched.
    Inferred,
    Name(Ident, Res),
}

#[derive(Debug)]
pub struct FieldPat {
    pub name: Ident,
    pub pat: PatId,
    pub is_shorthand: bool,
    pub span: Span,
}
