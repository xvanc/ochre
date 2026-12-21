//! The mid-level IR: a function's body as a control-flow graph, built from the HIR and the
//! type checker's results for one [`Instance`].
//!
//! - The body is a set of [basic blocks](BlockData): straight-line [statements](Statement),
//!   each ending in a [`Terminator`] that says where control goes next (a jump, a branch, a
//!   call, an assertion, or `return`).
//! - Values live in numbered [locals](LocalDecl): `_0` is the return value, `_1` to `_n` the
//!   arguments, and the rest the program's variables and the temporaries between them.
//! - Memory is reached through [places](Place): a local, followed by projections such as a
//!   field, an index, or a dereference.
//! - Everything implicit in the source is explicit here: overflow and bounds checks are
//!   [`Assert`](TerminatorKind::Assert)s, `&&` and `||` are branches, a pattern is a series
//!   of tests, and the code a `defer` runs is written out on every path that leaves its
//!   block.
//! - What was worked out while compiling is a [constant](Operand::Const): type expressions,
//!   `const` arguments, and literals given their types. Statements with nothing to do at
//!   run time, like `let T = u8;`, are gone.
//!
//! [`StorageLive`](StatementKind::StorageLive) and [`StorageDead`](StatementKind::StorageDead)
//! mark where each variable's scope starts and ends. Operands either copy a place or
//! [move](Operand::Move) out of it; for now only temporaries, which are used once, are moved.
//! Once types can have destructors, moving out of a variable will leave it uninitialized.

mod build;
pub mod constness;
pub mod drops;
pub mod init;
pub mod pretty;
pub mod simplify;
#[cfg(test)]
mod tests;

pub use build::build;

use num_bigint::BigInt;

use crate::{
    ast::Mutability,
    eval::Value,
    hir::DefId,
    index::{IndexVec, newtype_index},
    span::Span,
    symbol::Symbol,
    tcx::{TyCtxt, VirtualSlot},
    ty::{Instance, Opaque, Ty, TyKind},
};

newtype_index!(pub struct Local = "_";);
newtype_index!(pub struct BlockId = "bb";);
newtype_index!(pub struct ScopeId = "scope";);

/// Where a function's return value goes.
pub const RETURN_PLACE: Local = Local(0);

/// The block a body starts in.
pub const START_BLOCK: BlockId = BlockId(0);

/// The body of one function instance.
#[derive(Debug)]
pub struct Body {
    pub inst: Instance,
    pub span: Span,
    /// `_0` is the return value, `_1` to `_n` the arguments (`n` is `arg_count`), and the
    /// rest the variables and temporaries.
    pub locals: IndexVec<Local, LocalDecl>,
    pub arg_count: usize,
    /// The lexical scopes variables are declared in: the function's (for its parameters),
    /// then blocks, loop iterations, and `match` arms.
    pub scopes: IndexVec<ScopeId, ScopeData>,
    pub blocks: IndexVec<BlockId, BlockData>,
}

#[derive(Debug)]
pub struct LocalDecl {
    pub ty: Ty,
    /// For a variable the program names, what it's called. `None` for temporaries and for
    /// arguments matched by a pattern other than a name.
    pub var: Option<VarInfo>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug)]
pub struct VarInfo {
    pub name: Symbol,
    pub mutable: bool,
    pub scope: ScopeId,
}

#[derive(Debug)]
pub struct ScopeData {
    pub parent: Option<ScopeId>,
    pub span: Span,
}

#[derive(Debug)]
pub struct BlockData {
    pub stmts: Vec<Statement>,
    pub terminator: Terminator,
}

// ---------------------------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Statement {
    pub kind: StatementKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StatementKind {
    /// Boxed, as it's much bigger than the others.
    Assign(Place, Box<Rvalue>),
    /// The variable comes into scope. Its value is uninitialized until it's assigned.
    StorageLive(Local),
    /// The variable goes out of scope.
    StorageDead(Local),
    /// From here on, the [opaque type](crate::ty::TyKind::Opaque) is the type the operand
    /// holds. Only in a function that only runs while compiling.
    Snapshot(Opaque, Operand),
}

/// A location in memory: a local, then projections into it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Place {
    pub local: Local,
    pub projection: Vec<Proj>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Proj {
    /// What the reference or pointer the place holds points to.
    Deref,
    /// Field `n` of a struct, tuple, or (after `Downcast`) variant, with its type.
    Field(u32, Ty),
    /// The fields of variant `n` of an enum, which the place must hold.
    Downcast(u32),
    /// The element of an array or slice at the index held in the local.
    Index(Local),
    /// A field a trait gives the `dyn` the place is (see
    /// [`TraitMember`](crate::tcx::TraitMember)), with its type: at the offset the
    /// vtable's slot holds.
    DynField(VirtualSlot, Ty),
    /// An associated constant of a run-time type that a trait gives the `dyn` the place
    /// is, with its type: the read-only value the vtable's slot points to. Not part of the
    /// value at all, but a place all the same, so `&d.ID` points to it.
    DynConst(VirtualSlot, Ty),
}

impl Place {
    pub fn local(local: Local) -> Place {
        Place {
            local,
            projection: vec![],
        }
    }

    pub fn project(mut self, proj: Proj) -> Place {
        self.projection.push(proj);
        self
    }

    pub fn deref(self) -> Place {
        self.project(Proj::Deref)
    }

    pub fn field(self, index: u32, ty: Ty) -> Place {
        self.project(Proj::Field(index, ty))
    }

    /// The type of what the place holds, given the types of the locals.
    pub fn ty(&self, tcx: &TyCtxt<'_>, locals: &IndexVec<Local, LocalDecl>) -> PlaceTy {
        let mut place_ty = PlaceTy {
            ty: locals[self.local].ty,
            variant: None,
        };
        for proj in &self.projection {
            place_ty = match *proj {
                Proj::Deref => match tcx.kind(place_ty.ty) {
                    TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) => PlaceTy {
                        ty: pointee,
                        variant: None,
                    },
                    _ => panic!("dereferencing a `{}`", tcx.ty_to_string(place_ty.ty)),
                },
                Proj::Field(_, ty) | Proj::DynField(_, ty) | Proj::DynConst(_, ty) => {
                    PlaceTy { ty, variant: None }
                }
                Proj::Downcast(variant) => PlaceTy {
                    ty: place_ty.ty,
                    variant: Some(variant),
                },
                Proj::Index(_) => match tcx.kind(place_ty.ty) {
                    TyKind::Array(elem, _) | TyKind::Slice(elem) => PlaceTy {
                        ty: elem,
                        variant: None,
                    },
                    _ => panic!("indexing a `{}`", tcx.ty_to_string(place_ty.ty)),
                },
            };
        }
        place_ty
    }
}

/// The type of a place, and after a `Downcast`, which variant of the enum it is.
#[derive(Clone, Copy, Debug)]
pub struct PlaceTy {
    pub ty: Ty,
    pub variant: Option<u32>,
}

#[derive(Clone, Debug)]
pub enum Operand {
    /// The value in the place, which is left as it was.
    Copy(Place),
    /// The value in the place, which is left uninitialized.
    Move(Place),
    Const(Value),
}

impl Operand {
    /// The same value, copied rather than moved: for using it again.
    pub fn to_copy(&self) -> Operand {
        match self {
            Operand::Move(place) => Operand::Copy(place.clone()),
            other => other.clone(),
        }
    }
}

/// A value computed from operands, which an assignment stores.
#[derive(Clone, Debug)]
pub enum Rvalue {
    Use(Operand),
    /// `&place` or `&mut place`.
    Ref(Mutability, Place),
    /// A `*mut` pointer to a global, through which it's read and written.
    Global(DefId),
    /// Integer arithmetic wraps; the checks that it doesn't overflow come before.
    BinaryOp(BinOp, Operand, Operand),
    /// `(result, overflowed)`: the result wrapped, and whether that changed it.
    CheckedBinaryOp(BinOp, Operand, Operand),
    UnaryOp(UnOp, Operand),
    Cast(CastKind, Operand, Ty),
    Aggregate(AggregateKind, Vec<Operand>),
    /// `[value; n]`
    Repeat(Operand, u64),
    /// The discriminant of the enum in the place, of its representation type.
    Discriminant(Place),
    /// The length of the array or slice in the place, a `usize`.
    Len(Place),
    /// A value that only exists while compiling, like a type, built from operands only
    /// known as the code runs. Only in a function that only runs while compiling (see
    /// [`TypeckResults::built`](crate::typeck::TypeckResults::built)).
    Build(Build, Vec<Operand>),
}

/// What [`Rvalue::Build`] builds, and from what operands.
#[derive(Clone, Debug)]
pub enum Build {
    /// `*T` or `*mut T`, from the pointee type.
    PtrTy(Mutability),
    /// `&T` or `&mut T`, from the pointee type.
    RefTy(Mutability),
    /// `[]T`, from the element type.
    SliceTy,
    /// `A | B`, from the member types.
    UnionTy,
    /// `[n]T`, from the length and the element type.
    ArrayTy,
    /// `base.<args>`: a generic struct or enum, then its `<..>` arguments.
    Instantiate,
    /// A struct, enum, trait, or module defined in the function, from the values it
    /// captures, in [`captures`](TyCtxt::captures) order.
    Item(DefId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CastKind {
    /// Between integers, `bool`, and `char`: truncating or extending.
    IntToInt,
    IntToFloat,
    FloatToInt,
    FloatToFloat,
    /// Between references and pointers to the same kind of thing (sized, or a slice).
    PtrToPtr,
    /// A pointer to an array to one to a slice of it, adding the length; a pointer to a
    /// value to one to a `dyn Trait`, adding the vtable for the value's type; or a pointer
    /// to a `dyn Sub` to one to a `dyn Super`, going to the supertrait's vtable.
    Unsize,
    PtrToInt,
    IntToPtr,
    /// A function (a zero-sized value, its type naming it) to a pointer to its code.
    ReifyFnPointer,
    /// Between a pattern type and its base type, or a pattern type with more values: the
    /// same bits. Into a pattern type, an [`Assert`](TerminatorKind::Assert) has checked
    /// the value first.
    Retype,
}

#[derive(Clone, Debug)]
pub enum AggregateKind {
    Tuple,
    /// With the element type.
    Array(Ty),
    /// A struct, or with `Some` of the variant, an enum.
    Adt(Ty, Option<u32>),
}

// ---------------------------------------------------------------------------------------------
// Terminators
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Terminator {
    pub kind: TerminatorKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TerminatorKind {
    Goto(BlockId),
    /// Goes to the target for the value of `discr` (an integer, `bool`, or `char`), or
    /// `otherwise`. A `bool` is `0` for `false` and `1` for `true`.
    SwitchInt {
        discr: Operand,
        targets: Vec<(BigInt, BlockId)>,
        otherwise: BlockId,
    },
    Return,
    /// Can't be reached, as after a `match` whose arms cover everything.
    Unreachable,
    /// `dest = func(args)`, then on to `target`: `None` if the call never returns.
    Call {
        func: Operand,
        args: Vec<Operand>,
        dest: Place,
        target: Option<BlockId>,
    },
    /// Goes on to `target` if `cond` is `expected`; otherwise the program panics with `msg`.
    Assert {
        cond: Operand,
        expected: bool,
        msg: AssertMsg,
        target: BlockId,
    },
    /// Drops the value in `place`, then goes on to `target`: runs its type's `drop`, if it
    /// has one, and then drops each of its fields (an enum's, of the variant it holds; an
    /// array's, each element).
    ///
    /// As built, one is wherever a value might need dropping: where a variable's scope
    /// ends, and before a place is assigned over. Then [drop elaboration](drops) works out
    /// whether the value is there: the drop is removed where it can't be, checks a flag where
    /// it may or may not be, and is split into drops of the fields still there where some
    /// were moved out. After that, the place always holds all of its value.
    Drop {
        place: Place,
        target: BlockId,
    },
}

impl TerminatorKind {
    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            TerminatorKind::Goto(target) => vec![*target],
            TerminatorKind::SwitchInt {
                targets, otherwise, ..
            } => {
                let mut succ: Vec<BlockId> = targets.iter().map(|&(_, b)| b).collect();
                succ.push(*otherwise);
                succ
            }
            TerminatorKind::Return | TerminatorKind::Unreachable => vec![],
            TerminatorKind::Call { target, .. } => target.iter().copied().collect(),
            TerminatorKind::Assert { target, .. } | TerminatorKind::Drop { target, .. } => {
                vec![*target]
            }
        }
    }

    pub fn successors_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            TerminatorKind::Goto(target) => vec![target],
            TerminatorKind::SwitchInt {
                targets, otherwise, ..
            } => {
                let mut succ: Vec<&mut BlockId> = targets.iter_mut().map(|(_, b)| b).collect();
                succ.push(otherwise);
                succ
            }
            TerminatorKind::Return | TerminatorKind::Unreachable => vec![],
            TerminatorKind::Call { target, .. } => target.iter_mut().collect(),
            TerminatorKind::Assert { target, .. } | TerminatorKind::Drop { target, .. } => {
                vec![target]
            }
        }
    }
}

/// Why an [`Assert`](TerminatorKind::Assert) failed, with the values to show.
#[derive(Clone, Debug)]
pub enum AssertMsg {
    /// `a op b` overflowed; for a shift, `b` was too big.
    Overflow(BinOp, Operand, Operand),
    NegOverflow(Operand),
    DivByZero(Operand),
    RemByZero(Operand),
    BoundsCheck {
        len: Operand,
        index: Operand,
    },
    /// The value cast to a pattern type, written as the type is, isn't one of its values.
    Pattern(Operand, std::rc::Rc<str>),
}

impl AssertMsg {
    /// The message, with `{}` for each value.
    pub fn template(&self) -> String {
        match self {
            AssertMsg::Overflow(BinOp::Shl, ..) => {
                "attempt to shift left by `{}`, which would overflow".to_string()
            }
            AssertMsg::Overflow(BinOp::Shr, ..) => {
                "attempt to shift right by `{}`, which would overflow".to_string()
            }
            AssertMsg::Overflow(op, ..) => format!(
                "attempt to compute `{{}} {} {{}}`, which would overflow",
                op.symbol()
            ),
            AssertMsg::NegOverflow(_) => "attempt to negate `{}`, which would overflow".to_string(),
            AssertMsg::DivByZero(_) => "attempt to divide `{}` by zero".to_string(),
            AssertMsg::RemByZero(_) => {
                "attempt to calculate the remainder of `{}` with a divisor of zero".to_string()
            }
            AssertMsg::BoundsCheck { .. } => {
                "index out of bounds: the length is {} but the index is {}".to_string()
            }
            AssertMsg::Pattern(_, ty) => format!("`{{}}` isn't a value of `{ty}`"),
        }
    }

    /// The values the message shows, in order.
    pub fn operands(&self) -> Vec<&Operand> {
        match self {
            AssertMsg::Overflow(BinOp::Shl | BinOp::Shr, _, b) => vec![b],
            AssertMsg::Overflow(_, a, b) => vec![a, b],
            AssertMsg::NegOverflow(a)
            | AssertMsg::DivByZero(a)
            | AssertMsg::RemByZero(a)
            | AssertMsg::Pattern(a, _) => {
                vec![a]
            }
            AssertMsg::BoundsCheck { len, index } => vec![len, index],
        }
    }
}

impl BinOp {
    /// The operator as written in source.
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
        }
    }

    /// Whether it compares its operands, giving a `bool`.
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        )
    }

    /// Its name in printed MIR.
    pub fn name(self) -> &'static str {
        match self {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            BinOp::Rem => "rem",
            BinOp::BitAnd => "bit_and",
            BinOp::BitOr => "bit_or",
            BinOp::BitXor => "bit_xor",
            BinOp::Shl => "shl",
            BinOp::Shr => "shr",
            BinOp::Eq => "eq",
            BinOp::Ne => "ne",
            BinOp::Lt => "lt",
            BinOp::Le => "le",
            BinOp::Gt => "gt",
            BinOp::Ge => "ge",
        }
    }
}
