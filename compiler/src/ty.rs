//! Types.
//!
//! A [`Ty`] is an id into the interner in [`TyCtxt`](crate::tcx::TyCtxt): each distinct type is
//! stored once, so types compare with `==` on the id.
//!
//! A struct, enum, or function is identified by an [`Instance`]: its definition plus the
//! values of the outer variables it uses. So in
//!
//! ```text
//! fn Vec(const T: type): type { struct { data: *mut T, len: usize } }
//! ```
//!
//! the struct is one type per `T`: `Vec(u8)` evaluated twice gives the same type, and
//! `Vec(u16)` a different one.

use std::rc::Rc;

use num_bigint::BigInt;

use crate::{
    ast::Mutability,
    eval::Value,
    hir::{DefId, ExprId, FloatTy, IntTy, PatId},
    index::newtype_index,
    symbol::Symbol,
};

newtype_index!(pub struct Ty = "ty";);

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum TyKind {
    /// `(A, B)`. `()`, the empty tuple, is the unit type: the type of expressions with no
    /// useful value, like a function without a return type.
    Tuple(Rc<[Ty]>),
    /// `!`: the type of expressions that never finish, like `return` or `loop {}`. It has
    /// no values.
    Never,
    Bool,
    Char,
    /// `str`: unsized, used as `&str`.
    Str,
    Int(IntTy),
    /// The type of an integer literal that hasn't met a typed integer yet. It takes the type
    /// of whatever it's used with, like Zig's `comptime_int` (and is printed `{integer}`, like
    /// rustc's).
    UntypedInt,
    Float(FloatTy),
    /// The type of a float literal that hasn't met a float type yet, printed `{float}`. Its
    /// value is exact until then.
    UntypedFloat,
    /// `type`: the type of types.
    Type,
    /// The type of a trait (as a value, before `dyn` makes a type of it).
    Trait,
    /// `module`: the type of a module used as a value, like `core.ptr` or `Ring(u8, 16)`.
    Module,
    /// The type of an `@builtin`.
    Builtin,
    /// The type of an enum variant used as a function, like `.Some` in `.Some(1)`.
    VariantCtor(Ty, u32),
    /// The type of a range value, like `0..10`.
    Range(Ty),

    Ref(Mutability, Ty),
    Ptr(Mutability, Ty),
    Slice(Ty),
    Array(Ty, u64),
    /// `fn(A, B): R`: a function pointer.
    FnPtr(FnSig),
    /// The type of one particular function, which takes no space: like Rust's function item
    /// types. It can be turned into an `FnPtr`.
    FnDef(Instance),
    /// A struct or enum.
    Adt(Instance),
    /// `T is P`, a pattern type: the values of `T`, an integer type or `char`, that the
    /// pattern `P` matches. They're kept as the inclusive ranges they make up, sorted, with
    /// gaps between, so two pattern types allowing the same values are the same type. Never
    /// all of `T`, which is just `T`.
    Pattern(Ty, Rc<[(BigInt, BigInt)]>),
    /// `dyn Trait`
    Dyn(Instance),
    /// A type only known as the code runs, in a function that only runs while compiling:
    /// what a local holding a type is when it's used as one, as in `let x: t = ..` after a
    /// loop works out `t`. It's checked knowing nothing about it, like an unbounded generic
    /// parameter, and becomes the type the local holds as the code runs. See [`Opaque`].
    Opaque(Opaque),

    /// A type the type checker hasn't worked out yet. Only seen while checking a function:
    /// see [`typeck`](crate::typeck).
    Infer(InferTy),
    /// The type of an expression with an error, already reported. It fits anywhere, so that
    /// one mistake isn't reported again by everything that uses it.
    Error,
}

/// Which [opaque type](TyKind::Opaque) it is: what it's a snapshot of.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Opaque {
    /// A local holding a type that doesn't change, as `T` in `let T = t;`: the same type
    /// wherever it's used.
    Local(PatId),
    /// A type expression using other locals only known as the code runs, like the name of a
    /// `mut` one: its value where it's used, a type of its own. So two uses of `t` are two
    /// types, as `t` may have changed in between.
    Expr(ExprId),
}

/// An inference variable: the type of a literal stored somewhere that will need a type at
/// run time, like `i` in `let mut i = 0;`, until something decides it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum InferTy {
    /// An integer type, or (as an integer literal may become one) a float type. Printed
    /// `{integer}`.
    Int(u32),
    /// A float type. Printed `{float}`.
    Float(u32),
}

/// A definition together with the values of the variables it captures from enclosing
/// functions, in [`TyCtxt::captures`](crate::tcx::TyCtxt::captures) order.
///
/// Or code in a definition that's worked out on its own while compiling, as a `const { .. }`
/// block: see [`ConstExpr`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Instance {
    pub def: DefId,
    /// The values of the locals of enclosing functions it uses: for a [`ConstExpr`], those
    /// of [`TyCtxt::expr_captures`](crate::tcx::TyCtxt::expr_captures), which may be
    /// locals of `def` too.
    pub captures: Rc<[Value]>,
    /// For a function, its first `<..>` parameters, given with `f.<..>`. In an instance
    /// the type checker checks (and code is made for), all of them, followed by the
    /// values of the `const` parameters.
    ///
    /// For a struct or enum, its `<..>` parameters: `Option.<u8>`. Without all of them, as
    /// in plain `Option`, it's no type values can have, until the rest are given or worked
    /// out (see [`TyCtxt::is_incomplete`](crate::tcx::TyCtxt::is_incomplete)).
    pub generics: Rc<[Value]>,
    /// For code in `def` worked out on its own, which.
    pub expr: Option<ConstExpr>,
    /// For a trait's method with a body (a default), or code in one, the type `Self` stands
    /// for: the type whose impl of the trait leaves the method out.
    pub self_ty: Option<Ty>,
    /// For a trait, what `Iterator<Item = u8>` says its associated constants are: each one,
    /// in the trait's order, with its value. A type implements the trait only if its
    /// impl's constants have those values, and a `dyn` of it has them.
    pub bindings: Rc<[(DefId, Value)]>,
}

/// An expression in a definition that's worked out on its own while compiling: a `const {
/// .. }` block, or the argument of a `const` parameter. It's type-checked, built and run as
/// a body of its own, like a global's initializer, so the code around it doesn't look inside
/// it: only at its value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ConstExpr {
    pub expr: ExprId,
    /// The type wanted of it, if the code around it knows: what its untyped literals become,
    /// as `0.1` and `0.2` in `const { 0.1 + 0.2 }` where an `f32` is wanted.
    pub expected: Option<Ty>,
}

impl Instance {
    /// A definition that captures nothing.
    pub fn mono(def: DefId) -> Instance {
        Instance::new(def, Rc::new([]))
    }

    pub fn new(def: DefId, captures: Rc<[Value]>) -> Instance {
        Instance {
            def,
            captures,
            generics: Rc::new([]),
            expr: None,
            self_ty: None,
            bindings: Rc::new([]),
        }
    }

    /// The trait without what `<Item = ..>` says: the one impls are of.
    pub fn without_bindings(&self) -> Instance {
        Instance {
            bindings: Rc::new([]),
            ..self.clone()
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct FnSig {
    /// The ABI string of `extern "abi" fn`; `Some(Empty)` for plain `extern`.
    pub abi: Option<Symbol>,
    pub params: Rc<[Ty]>,
    pub ret: Ty,
}
