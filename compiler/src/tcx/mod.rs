//! The type context: types, and the queries that compute facts about definitions.
//!
//! # Queries
//!
//! Each fact (the value of a global, the fields of a struct, the layout of a type) is a
//! query: a function of a key whose result is cached, so it's computed at most once, and
//! only if something needs it. Queries call each other; [`TyCtxt::query`] keeps a stack of
//! the ones running, so a query that ends up needing its own result, like
//! `let A = B; let B = A;` or `struct S { s: S }`, is reported as a cycle instead of
//! recursing forever.

mod attrs;
mod check;
mod display;
mod fold;
mod layout;
mod rtti;
mod trait_fields;
mod trait_impls;
mod traits;
mod vtable;

use std::{
    cell::{Cell, OnceCell, RefCell},
    collections::{BTreeSet, HashMap, HashSet},
    hash::Hash,
    rc::Rc,
};

pub use layout::{Layout, TagEncoding};
use num_bigint::BigInt;
use num_traits::{One, Zero};
pub use rtti::DESCRIPTOR_HEADER;
pub use trait_fields::TraitMember;
pub use traits::{LangItem, is_overloadable};
pub use vtable::{VTABLE_HEADER, VirtualSlot};

use crate::{
    ast::{Ident, Mutability},
    diagnostics::{Diag, DiagCtxt, ErrorReported},
    eval::{self, Memory, Value},
    hir::{
        DefId, DefKind, ExprId, ExprKind, Field, Hir, IntTy, Param, PatId, PatKind, PathHead,
        PrimTy, Res, VariantData, Visibility, visit,
    },
    index::Idx,
    mir,
    span::Span,
    symbol::Symbol,
    ty::{Instance, Ty, TyKind},
    typeck::{self, TypeckResults},
};

/// What the code is being compiled for.
#[derive(Clone, Copy, Debug)]
pub struct Target {
    pub ptr_bits: u16,
    /// The C ABI's chunk size for a `_BitInt` too wide for a single scalar: x86-64 and
    /// RISC-V use 8-byte chunks, AArch64 16-byte ones.
    pub bitint_chunk: u64,
    /// Whether the C ABI has integers narrower than an `int` extended to 32 bits when
    /// they're passed or returned (`signext` or `zeroext`, by their sign): on x86-64 and
    /// RISC-V, and on Apple's AArch64, but not the standard AArch64 one.
    pub extends_small_ints: bool,
    /// Whether the C ABI has 32-bit integers sign-extended to 64 bits, even unsigned ones:
    /// RV64's.
    pub sign_extends_int32: bool,
    /// Whether there's no operating system: no C runtime or libc to link with, and no C
    /// `main` to start at. The program's `extern "C"` functions are its entry points.
    pub freestanding: bool,
    /// The LLVM target triple, given with `--target`; `None` for the host's, which `clang`
    /// knows.
    pub triple: Option<&'static str>,
}

impl Target {
    pub const X86_64: Target = Target {
        ptr_bits: 64,
        bitint_chunk: 8,
        extends_small_ints: true,
        sign_extends_int32: false,
        freestanding: false,
        triple: None,
    };

    pub const AARCH64: Target = Target {
        ptr_bits: 64,
        bitint_chunk: 16,
        extends_small_ints: true,
        sign_extends_int32: false,
        freestanding: false,
        triple: None,
    };

    pub const RISCV64: Target = Target {
        ptr_bits: 64,
        bitint_chunk: 8,
        extends_small_ints: true,
        sign_extends_int32: true,
        freestanding: false,
        triple: None,
    };

    /// The machine the compiler is running on, for programs to run here.
    pub fn host() -> Target {
        if cfg!(target_arch = "aarch64") {
            Target::AARCH64
        } else {
            Target::X86_64
        }
    }

    /// The target an LLVM triple names, as `riscv64-unknown-none-elf`: its architecture
    /// says which, and an OS of `none` (or none at all, as in `riscv64-unknown-elf`) makes
    /// it freestanding.
    pub fn from_triple(triple: &str) -> Result<Target, String> {
        let parts: Vec<&str> = triple.split('-').collect();
        let apple = parts
            .iter()
            .any(|p| matches!(*p, "apple" | "darwin" | "macos" | "macosx" | "ios"));
        let mut target = match parts[0] {
            "x86_64" => Target::X86_64,
            "aarch64" | "arm64" => Target {
                extends_small_ints: apple,
                ..Target::AARCH64
            },
            "riscv64" => Target::RISCV64,
            arch => {
                return Err(format!(
                    "can't compile for `{arch}` (in `{triple}`): the targets are `x86_64`, `aarch64` and `riscv64`"
                ));
            }
        };
        target.freestanding = parts.contains(&"none") || (parts.len() == 3 && parts[2] == "elf");
        target.triple = Some(Box::leak(triple.into()));
        Ok(target)
    }
}

pub struct TyCtxt<'a> {
    pub hir: &'a Hir,
    pub dcx: &'a DiagCtxt,
    pub target: Target,
    pub types: CommonTypes,
    /// How many steps of evaluation a single query may take before it's assumed to be stuck
    /// in an infinite loop.
    pub step_limit: u64,
    /// Memory while compiling, shared by every evaluation so that pointers in one global's
    /// value can point into another's.
    pub memory: RefCell<Memory>,
    interner: RefCell<TyInterner>,
    query_stack: RefCell<Vec<ActiveQuery>>,
    eval_def_cache: QueryCache<DefId, Value>,
    eval_const_expr_cache: QueryCache<Instance, Value>,
    adt_fields_cache: QueryCache<Ty, Rc<AdtFields>>,
    layout_cache: QueryCache<Ty, Rc<Layout>>,
    impls_cache: QueryCache<(), Rc<Impls>>,
    typeck_cache: QueryCache<Instance, Rc<TypeckResults>>,
    mir_cache: QueryCache<Instance, Rc<mir::Body>>,
    /// The function instances type-checked so far, in order.
    pub checked: RefCell<Vec<Instance>>,
    /// Whether a generic impl applies to a type, and how.
    #[allow(clippy::type_complexity)]
    impl_match_cache: RefCell<HashMap<(DefId, Ty), Option<Rc<ImplMatch>>>>,
    /// [`match_impl_for`](TyCtxt::match_impl_for)'s, by the trait asked about too.
    impl_match_for_cache: RefCell<HashMap<ImplForKey, Option<Rc<ImplMatch>>>>,
    captures_cache: RefCell<HashMap<DefId, Rc<[PatId]>>>,
    captures_in_progress: RefCell<HashSet<DefId>>,
    expr_captures_cache: RefCell<HashMap<ExprId, Rc<[PatId]>>>,
    /// [`generic_default`](TyCtxt::generic_default)'s, by the instance with the parameters
    /// before it.
    defaults_cache: RefCell<HashMap<Instance, Option<Value>>>,
    /// Set while a default is worked out to leave it out of a type's name, so the names
    /// shown meanwhile show every parameter.
    showing_defaults: Cell<bool>,
    /// The traits `core` marks with `#[lang(..)]`.
    lang_items: OnceCell<HashMap<LangItem, DefId>>,
    copy_cache: RefCell<HashMap<Ty, bool>>,
    needs_drop_cache: RefCell<HashMap<Ty, bool>>,
}

/// Types used often enough to keep at hand.
pub struct CommonTypes {
    /// `()`
    pub unit: Ty,
    /// `!`
    pub never: Ty,
    pub bool: Ty,
    pub char: Ty,
    pub str: Ty,
    pub type_: Ty,
    pub trait_: Ty,
    pub module: Ty,
    pub builtin: Ty,
    pub untyped_int: Ty,
    pub untyped_float: Ty,
    pub usize: Ty,
    /// `&str`, the type of string literals.
    pub str_ref: Ty,
}

#[derive(Default)]
struct TyInterner {
    kinds: Vec<TyKind>,
    ids: HashMap<TyKind, Ty>,
}

// ---------------------------------------------------------------------------------------------
// Query results
// ---------------------------------------------------------------------------------------------

/// The fields of a struct or the variants of an enum, with their types evaluated.
#[derive(Debug)]
pub enum AdtFields {
    Struct(Vec<FieldInfo>),
    Enum(EnumInfo),
}

#[derive(Clone, Debug)]
pub struct FieldInfo {
    /// For a tuple variant's fields, `0`, `1`, ...
    pub name: Ident,
    pub ty: Ty,
    /// A struct field's visibility; an enum variant's or a tuple's fields are `Public`.
    pub vis: Visibility,
    /// The field's type expression.
    pub span: Span,
}

#[derive(Debug)]
pub struct EnumInfo {
    /// The discriminant's type: the one given with `enum: u8 { .. }`, or else the smallest
    /// that fits every discriminant.
    pub repr: IntTy,
    pub variants: Vec<VariantInfo>,
}

#[derive(Debug)]
pub struct VariantInfo {
    pub name: Ident,
    pub kind: VariantKind,
    pub fields: Vec<FieldInfo>,
    pub discr: BigInt,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VariantKind {
    Unit,
    Tuple,
    Struct,
}

impl AdtFields {
    pub fn struct_fields(&self) -> Option<&[FieldInfo]> {
        match self {
            AdtFields::Struct(fields) => Some(fields),
            AdtFields::Enum(_) => None,
        }
    }

    pub fn enum_info(&self) -> Option<&EnumInfo> {
        match self {
            AdtFields::Enum(info) => Some(info),
            AdtFields::Struct(_) => None,
        }
    }
}

/// The evaluated head of an `impl`: what it's for.
#[derive(Debug)]
pub struct ImplHeader {
    pub def: DefId,
    pub self_ty: Ty,
    pub of_trait: Option<Instance>,
}

/// Every `impl` in the program.
#[derive(Debug)]
pub struct Impls {
    /// Those without parameters, evaluated up front.
    pub concrete: Vec<ImplHeader>,
    /// Those with parameters, like `impl<T> []T`: they're matched against a
    /// type when it's looked up, which gives the parameters their values.
    pub generic: Vec<DefId>,
}

/// A generic `impl` matched against a type.
/// What [`TyCtxt::match_impl_for`] is asked: whether the impl is of the trait for the type.
type ImplForKey = (DefId, Ty, Instance);

#[derive(Debug)]
pub struct ImplMatch {
    /// The value of each parameter, by its binding.
    pub bindings: Vec<(PatId, Value)>,
    pub of_trait: Option<Instance>,
}

// ---------------------------------------------------------------------------------------------
// The query engine
// ---------------------------------------------------------------------------------------------

pub struct QueryCache<K, V> {
    map: RefCell<HashMap<K, QueryState<V>>>,
}

impl<K, V> Default for QueryCache<K, V> {
    fn default() -> Self {
        Self {
            map: RefCell::new(HashMap::new()),
        }
    }
}

enum QueryState<V> {
    Running,
    Done(Result<V, ErrorReported>),
}

#[derive(Clone, Debug, PartialEq)]
enum QueryKind {
    EvalDef(DefId),
    AdtFields(Ty),
    Layout(Ty),
    Impls,
    Typeck(Instance),
    Mir(Instance),
    EvalConstExpr(Instance),
}

struct ActiveQuery {
    kind: QueryKind,
    /// Where the query was asked for: what a cycle error points at.
    span: Span,
}

impl<'a> TyCtxt<'a> {
    pub fn new(hir: &'a Hir, dcx: &'a DiagCtxt) -> TyCtxt<'a> {
        let mut interner = TyInterner::default();
        let mut mk = |kind| intern(&mut interner, kind);
        let str = mk(TyKind::Str);
        let types = CommonTypes {
            unit: mk(TyKind::Tuple(Rc::new([]))),
            never: mk(TyKind::Never),
            bool: mk(TyKind::Bool),
            char: mk(TyKind::Char),
            str,
            type_: mk(TyKind::Type),
            trait_: mk(TyKind::Trait),
            module: mk(TyKind::Module),
            builtin: mk(TyKind::Builtin),
            untyped_int: mk(TyKind::UntypedInt),
            untyped_float: mk(TyKind::UntypedFloat),
            usize: mk(TyKind::Int(IntTy::USIZE)),
            str_ref: mk(TyKind::Ref(Mutability::Const, str)),
        };
        let target = Target::X86_64;
        TyCtxt {
            hir,
            dcx,
            target,
            types,
            step_limit: 10_000_000,
            memory: RefCell::new(Memory::new(u64::from(target.ptr_bits / 8))),
            interner: RefCell::new(interner),
            query_stack: RefCell::new(vec![]),
            eval_def_cache: QueryCache::default(),
            eval_const_expr_cache: QueryCache::default(),
            adt_fields_cache: QueryCache::default(),
            layout_cache: QueryCache::default(),
            impls_cache: QueryCache::default(),
            typeck_cache: QueryCache::default(),
            mir_cache: QueryCache::default(),
            checked: RefCell::new(vec![]),
            impl_match_cache: RefCell::new(HashMap::new()),
            impl_match_for_cache: RefCell::new(HashMap::new()),
            captures_cache: RefCell::new(HashMap::new()),
            captures_in_progress: RefCell::new(HashSet::new()),
            expr_captures_cache: RefCell::new(HashMap::new()),
            defaults_cache: RefCell::new(HashMap::new()),
            showing_defaults: Cell::new(false),
            lang_items: OnceCell::new(),
            copy_cache: RefCell::new(HashMap::new()),
            needs_drop_cache: RefCell::new(HashMap::new()),
        }
    }

    /// Runs `compute` for `key` unless its result is cached. If the query for `key` is
    /// already running, that's a cycle: it's reported, and the query fails.
    fn query<K: Clone + Eq + Hash, V: Clone>(
        &self,
        cache: &QueryCache<K, V>,
        key: K,
        kind: QueryKind,
        span: Span,
        compute: impl FnOnce() -> Result<V, ErrorReported>,
    ) -> Result<V, ErrorReported> {
        match cache.map.borrow().get(&key) {
            Some(QueryState::Done(result)) => return result.clone(),
            Some(QueryState::Running) => return Err(self.report_cycle(&kind, span)),
            None => {}
        }
        cache
            .map
            .borrow_mut()
            .insert(key.clone(), QueryState::Running);
        self.query_stack
            .borrow_mut()
            .push(ActiveQuery { kind, span });
        let result = compute();
        self.query_stack.borrow_mut().pop();
        cache
            .map
            .borrow_mut()
            .insert(key, QueryState::Done(result.clone()));
        result
    }

    fn report_cycle(&self, kind: &QueryKind, span: Span) -> ErrorReported {
        let stack = self.query_stack.borrow();
        let start = stack
            .iter()
            .rposition(|q| q.kind == *kind)
            .expect("a running query is on the stack");
        let cycle = &stack[start..];

        // A type that contains itself is the common case, so it gets rustc's message.
        if let QueryKind::Layout(ty) = kind
            && cycle.iter().all(|q| matches!(q.kind, QueryKind::Layout(_)))
        {
            let ty_name = self.ty_to_string(*ty);
            let mut diag = Diag::error(format!("recursive type `{ty_name}` has infinite size"))
                .code("E0072")
                .primary(self.adt_name_span(*ty).unwrap_or(cycle[0].span), "");
            for q in &cycle[1..] {
                diag = diag.secondary(q.span, "recursive without indirection");
            }
            diag = diag
                .secondary(span, "recursive without indirection")
                .help("insert some indirection (e.g., a `*T`) to break the cycle");
            self.dcx.emit(diag);
            return ErrorReported;
        }

        let mut diag = Diag::error(format!(
            "cycle detected when {}",
            self.describe(&cycle[0].kind)
        ))
        .code("E0391")
        .primary(cycle[0].span, "");
        for q in &cycle[1..] {
            diag = diag.span_note(
                q.span,
                format!("...which requires {}...", self.describe(&q.kind)),
            );
        }
        diag = diag.span_note(
            span,
            format!(
                "...which again requires {}, completing the cycle",
                self.describe(kind)
            ),
        );
        self.dcx.emit(diag);
        ErrorReported
    }

    fn describe(&self, kind: &QueryKind) -> String {
        match kind {
            QueryKind::EvalDef(def) => format!("evaluating `{}`", self.def_name(*def)),
            QueryKind::AdtFields(ty) => {
                format!("computing the fields of `{}`", self.ty_to_string(*ty))
            }
            QueryKind::Layout(ty) => {
                format!("computing the layout of `{}`", self.ty_to_string(*ty))
            }
            QueryKind::Impls => "collecting the `impl`s".to_string(),
            QueryKind::Typeck(inst) => format!("type-checking {}", self.describe_instance(inst)),
            QueryKind::Mir(inst) => format!("building the MIR of {}", self.describe_instance(inst)),
            QueryKind::EvalConstExpr(inst) => {
                format!("evaluating {}", self.describe_instance(inst))
            }
        }
    }

    /// `` `f` ``, or for a [`ConstExpr`](crate::ty::ConstExpr), `` a `const` block in `f` ``.
    pub(crate) fn describe_instance(&self, inst: &Instance) -> String {
        let def = self.def_name(inst.def);
        match inst.expr {
            Some(c) if matches!(self.hir.expr(c.expr).kind, ExprKind::Comptime(_)) => {
                format!("a `const` block in `{def}`")
            }
            Some(_) => format!("a `const` argument in `{def}`"),
            None => format!("`{def}`"),
        }
    }

    /// Type-checks `inst`: a function instance, or code run while compiling that isn't a
    /// function. See [`typeck`](crate::typeck).
    pub fn typeck(&self, inst: &Instance, span: Span) -> Result<Rc<TypeckResults>, ErrorReported> {
        self.query(
            &self.typeck_cache,
            inst.clone(),
            QueryKind::Typeck(inst.clone()),
            span,
            || {
                if inst.expr.is_none()
                    && let DefKind::Fn(_) = self.hir.def(inst.def).kind
                {
                    self.checked.borrow_mut().push(inst.clone());
                }
                typeck::typeck(self, inst, span).map(Rc::new)
            },
        )
    }

    /// The MIR of `inst`: a function instance, specialised on all its arguments if it only
    /// runs while compiling, or code run while compiling that isn't a function, like a
    /// global's initializer or a `const` block. See [`mir`](crate::mir).
    pub fn mir(&self, inst: &Instance, span: Span) -> Result<Rc<mir::Body>, ErrorReported> {
        self.query(&self.mir_cache, inst.clone(), QueryKind::Mir(inst.clone()), span, || {
            let results = self.typeck(inst, span)?;
            if inst.expr.is_none()
                && let DefKind::Fn(f) = &self.hir.def(inst.def).kind
            {
                assert!(
                    !results.comptime_only || f.runtime_params(inst.generics.len()).next().is_none(),
                    "a function only run while compiling has MIR only when specialised on all its arguments"
                );
            }
            let mut body = mir::build(self, inst, &results)?;
            mir::init::check(self, &body)?;
            mir::drops::elaborate(self, &mut body);
            Ok(Rc::new(body))
        })
    }

    // -----------------------------------------------------------------------------------------
    // Types
    // -----------------------------------------------------------------------------------------

    pub fn intern(&self, kind: TyKind) -> Ty {
        intern(&mut self.interner.borrow_mut(), kind)
    }

    pub fn kind(&self, ty: Ty) -> TyKind {
        self.interner.borrow().kinds[ty.index()].clone()
    }

    pub fn int(&self, int: IntTy) -> Ty {
        self.intern(TyKind::Int(int))
    }

    pub fn prim(&self, prim: PrimTy) -> Ty {
        match prim {
            PrimTy::Int(int) => self.int(int),
            PrimTy::Float(float) => self.intern(TyKind::Float(float)),
            PrimTy::Bool => self.types.bool,
            PrimTy::Char => self.types.char,
            PrimTy::Str => self.types.str,
            PrimTy::Type => self.types.type_,
            PrimTy::Module => self.types.module,
        }
    }

    pub fn int_bits(&self, int: IntTy) -> u16 {
        int.bits(self.target.ptr_bits)
    }

    /// `ty` with any pattern taken off: the type its values are of while compiling, and
    /// that arithmetic on them is done in.
    pub fn pattern_base(&self, ty: Ty) -> Ty {
        match self.kind(ty) {
            TyKind::Pattern(base, _) => base,
            _ => ty,
        }
    }

    /// Whether `value`, of the base type of the pattern type `ty`, is one of its values.
    pub fn pattern_type_has(&self, ty: Ty, value: &Value) -> bool {
        let TyKind::Pattern(_, ranges) = self.kind(ty) else {
            return true;
        };
        let n = match value {
            Value::Int(_, n) => n.clone(),
            Value::Char(c) => BigInt::from(u32::from(*c)),
            _ => return false,
        };
        ranges.iter().any(|(lo, hi)| *lo <= n && n <= *hi)
    }

    /// Whether each value of the pattern type `from` is one of `to`'s, both narrowing
    /// the same type.
    pub fn pattern_within(&self, from: Ty, to: Ty) -> bool {
        match (self.kind(from), self.kind(to)) {
            (TyKind::Pattern(a, inner), TyKind::Pattern(b, outer)) => {
                a == b
                    && inner
                        .iter()
                        .all(|(lo, hi)| outer.iter().any(|(l, h)| l <= lo && hi <= h))
            }
            _ => false,
        }
    }

    /// The smallest and largest values of `int`.
    pub fn int_range(&self, int: IntTy) -> (BigInt, BigInt) {
        let bits = usize::from(self.int_bits(int));
        if int.signed {
            let half = BigInt::one() << (bits - 1);
            (-half.clone(), half - 1)
        } else {
            (BigInt::zero(), (BigInt::one() << bits) - 1)
        }
    }

    /// The type of a byte string literal, `&[N]u8`, or with `c_str`, of a C string, `*u8`.
    /// `bytes` is as [`LiteralKind::ByteStr`](crate::ast::LiteralKind) holds it.
    pub fn bytes_literal_ty(&self, bytes: Symbol, c_str: bool) -> Ty {
        let u8 = self.int(IntTy::unsigned(8));
        if c_str {
            self.intern(TyKind::Ptr(Mutability::Const, u8))
        } else {
            let len = bytes.as_str().chars().count() as u64;
            let array = self.intern(TyKind::Array(u8, len));
            self.intern(TyKind::Ref(Mutability::Const, array))
        }
    }

    /// The value of a byte literal, `b'a'`: a `u8`. `b` is as
    /// [`LiteralKind::ByteChar`](crate::ast::LiteralKind) holds it.
    pub fn byte_value(&self, b: char) -> Value {
        Value::Int(self.int(IntTy::unsigned(8)), BigInt::from(u32::from(b)))
    }

    /// The value of a byte or C string literal: a pointer to its bytes, in read-only memory.
    pub fn bytes_literal(&self, bytes: Symbol, c_str: bool) -> Value {
        let alloc = self.memory.borrow_mut().bytes_alloc(bytes, c_str);
        Value::Ptr(
            self.bytes_literal_ty(bytes, c_str),
            eval::Pointer::new(alloc, 0),
            None,
        )
    }

    /// The type of a compile-time value.
    pub fn type_of_value(&self, value: &Value) -> Ty {
        match value {
            Value::Tuple(values) => {
                let tys: Rc<[Ty]> = values.iter().map(|v| self.type_of_value(v)).collect();
                self.intern(TyKind::Tuple(tys))
            }
            Value::Bool(_) => self.types.bool,
            Value::Char(_) => self.types.char,
            Value::Int(ty, _) => *ty,
            Value::Float(float, _) => self.intern(TyKind::Float(*float)),
            Value::UntypedFloat(_) => self.types.untyped_float,
            Value::Str(_) => self.types.str_ref,
            Value::Type(_) | Value::Alias(_) => self.types.type_,
            Value::Fn(inst) | Value::BoundMethod(inst, _) => {
                self.intern(TyKind::FnDef(inst.clone()))
            }
            Value::Trait(_) => self.types.trait_,
            Value::Module(_) => self.types.module,
            Value::Builtin(_) => self.types.builtin,
            Value::Struct(ty, _) | Value::Variant(ty, ..) => *ty,
            Value::VariantCtor(ty, index) => self.intern(TyKind::VariantCtor(*ty, *index)),
            Value::Array(elem, values) => self.intern(TyKind::Array(*elem, values.len() as u64)),
            Value::Range(ty, ..) => self.intern(TyKind::Range(*ty)),
            Value::Ptr(ty, ..) => *ty,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Definitions
    // -----------------------------------------------------------------------------------------

    /// A definition's name for messages: its own, or for an anonymous one, a description.
    pub fn def_name(&self, def: DefId) -> String {
        let d = self.hir.def(def);
        match d.name {
            Some(name) => name.symbol.to_string(),
            None => format!("<anonymous {}>", d.kind.descr()),
        }
    }

    /// The value of a definition that captures nothing: a global's or associated constant's
    /// value, a `const` block's result, or a function, type, or trait itself.
    pub fn eval_def(&self, def: DefId, span: Span) -> Result<Value, ErrorReported> {
        self.query(
            &self.eval_def_cache,
            def,
            QueryKind::EvalDef(def),
            span,
            || eval::eval_def(self, def),
        )
    }

    /// The type of the static or constant `def`: the one written, or else its
    /// initializer's. Not always its value's: a function pointer's value is the function.
    pub fn global_ty(&self, def: DefId, span: Span) -> Result<Ty, ErrorReported> {
        let results = self.typeck(&Instance::mono(def), span)?;
        Ok(results
            .ret_ty
            .expect("a global's type is worked out with it"))
    }

    /// The value of `inst`, a [`ConstExpr`](crate::ty::ConstExpr): type-checked, built, and
    /// run on its own. Its errors note the values of the locals it uses, as `` in `f`, with
    /// `N = 0` ``: it's worked out once for those, whichever instance of `f` needs it first,
    /// so that's what tells which one fails.
    pub fn eval_const_expr(&self, inst: &Instance, span: Span) -> Result<Value, ErrorReported> {
        self.query(
            &self.eval_const_expr_cache,
            inst.clone(),
            QueryKind::EvalConstExpr(inst.clone()),
            span,
            || {
                let start = self.dcx.emitted();
                let result = eval::eval_const_expr(self, inst, span);
                if result.is_err() && !inst.captures.is_empty() {
                    let values: Vec<_> = self
                        .instance_captures(inst)
                        .iter()
                        .zip(inst.captures.iter())
                        .map(|(&pat, value)| {
                            format!(
                                "`{} = {}`",
                                self.hir.local_name(pat).symbol,
                                self.value_to_string(value)
                            )
                        })
                        .collect();
                    let note = format!(
                        "in `{}`, with {}",
                        self.def_name(inst.def),
                        values.join(", ")
                    );
                    self.dcx.note_errors_since(start, &note);
                }
                result
            },
        )
    }

    /// The local variables of enclosing functions that `def` uses, directly or through
    /// definitions it refers to: what an [`Instance`] of it carries the values of.
    pub fn captures(&self, def: DefId) -> Rc<[PatId]> {
        if let Some(captures) = self.captures_cache.borrow().get(&def) {
            return captures.clone();
        }
        // The items of a module made in a function all capture what the module does, so
        // they're told apart by its arguments, as the module is: `Pool(8).P` isn't
        // `Pool(16).P` even if `P` doesn't use `N`, and an impl in it can use `N`.
        if let Some(module) = self.enclosing_module_in_fn(def) {
            let captures = self.captures(module);
            self.captures_cache
                .borrow_mut()
                .insert(def, captures.clone());
            return captures;
        }
        // Definitions that refer to each other contribute nothing more the second time round.
        if !self.captures_in_progress.borrow_mut().insert(def) {
            return Rc::new([]);
        }
        let mut captures = self.locals_used(
            |f| visit::walk_def(self.hir, def, f),
            |other| self.is_inside(other, def),
        );
        // An item of a generic trait captures all its `<..>` parameters, used or not: it's
        // told apart by them, as the trait is, so `From<u8>`'s isn't `From<u16>`'s.
        if let Some(parent) = self.hir.def(def).parent
            && let DefKind::Trait(t) = &self.hir.def(parent).kind
            && !t.generics.is_empty()
        {
            let params: Vec<PatId> = t.generics.iter().map(|p| p.pat).collect();
            let rest = captures.iter().copied().filter(|pat| !params.contains(pat));
            captures = params.iter().copied().chain(rest).collect();
        }
        self.captures_in_progress.borrow_mut().remove(&def);
        self.captures_cache
            .borrow_mut()
            .insert(def, captures.clone());
        captures
    }

    /// The local variables of enclosing code that `expr` uses, directly or through
    /// definitions it refers to: what an [`Instance`] of it as a
    /// [`ConstExpr`](crate::ty::ConstExpr) carries the values of. These include the
    /// parameters and locals of the definition it's in.
    pub fn expr_captures(&self, expr: ExprId) -> Rc<[PatId]> {
        if let Some(captures) = self.expr_captures_cache.borrow().get(&expr) {
            return captures.clone();
        }
        let captures = self.locals_used(|f| visit::walk_expr(self.hir, expr, f), |_| false);
        self.expr_captures_cache
            .borrow_mut()
            .insert(expr, captures.clone());
        captures
    }

    /// What `inst`'s captured values are the values of, in order.
    pub fn instance_captures(&self, inst: &Instance) -> Rc<[PatId]> {
        match inst.expr {
            Some(c) => self.expr_captures(c.expr),
            None => self.captures(inst.def),
        }
    }

    /// The locals that the code `walk` walks uses without declaring them, directly or
    /// through the definitions it refers to: those it walks too, the definitions nested in
    /// it, and those `inside` says are part of it, it doesn't look at again.
    fn locals_used(
        &self,
        walk: impl FnOnce(&mut dyn FnMut(visit::Node)),
        inside: impl Fn(DefId) -> bool,
    ) -> Rc<[PatId]> {
        let hir = self.hir;
        let mut declared = HashSet::new();
        let mut used = BTreeSet::new();
        let mut referenced_defs = vec![];
        let mut nested = vec![];
        let mut res = |res: Res| match res {
            Res::Local(pat) => {
                used.insert(pat);
            }
            Res::Def(other) | Res::Variant(other, _) => referenced_defs.push(other),
            // `Self` in a generic impl, struct, or enum is its type, which depends on its
            // parameters.
            Res::SelfTy(other) => {
                match &hir.def(other).kind {
                    DefKind::Impl(imp) => used.extend(imp.params.iter().map(|p| p.pat)),
                    DefKind::Struct(_) | DefKind::Enum(_) => {
                        used.extend(self.adt_generics(other).iter().map(|p| p.pat));
                    }
                    _ => {}
                }
                referenced_defs.push(other);
            }
            Res::Prim(_) | Res::Err => {}
        };
        walk(&mut |node| match node {
            visit::Node::Expr(e) => {
                if let ExprKind::Name(_, r) = hir.expr(e).kind {
                    res(r);
                }
            }
            visit::Node::Pat(p) => match &hir.pat(p).kind {
                PatKind::Binding { .. } => {
                    declared.insert(p);
                }
                PatKind::Path(path) | PatKind::TupleStruct(path, _) | PatKind::Struct(path, ..) => {
                    if let PathHead::Name(_, r) = path.head {
                        res(r);
                    }
                }
                _ => {}
            },
            visit::Node::Def(d) => nested.push(d),
        });

        for other in referenced_defs {
            // Ones walked already, and ones in no function or impl, which have no locals
            // around them to capture, add nothing.
            if inside(other)
                || nested.iter().any(|&d| self.is_inside(other, d))
                || !self.in_fn_or_impl(other)
            {
                continue;
            }
            used.extend(self.captures(other).iter().copied());
        }
        used.into_iter().filter(|p| !declared.contains(p)).collect()
    }

    /// The outermost of the modules `def` is directly in (as an item, or an item's item), if
    /// that's in a function or impl.
    fn enclosing_module_in_fn(&self, def: DefId) -> Option<DefId> {
        let is_mod = |d: DefId| matches!(self.hir.def(d).kind, DefKind::Mod { .. });
        let mut top = None;
        let mut parent = self.hir.def(def).parent;
        while let Some(p) = parent
            && is_mod(p)
        {
            top = Some(p);
            parent = self.hir.def(p).parent;
        }
        top.filter(|&m| self.in_fn_or_impl(m))
    }

    /// Whether `def` is nested in a function or impl, whose locals it may then use.
    fn in_fn_or_impl(&self, def: DefId) -> bool {
        let mut parent = self.hir.def(def).parent;
        while let Some(p) = parent {
            if matches!(self.hir.def(p).kind, DefKind::Fn(_) | DefKind::Impl(_)) {
                return true;
            }
            parent = self.hir.def(p).parent;
        }
        false
    }

    /// Whether `inner` is `outer` or nested in it.
    pub fn is_inside(&self, inner: DefId, outer: DefId) -> bool {
        let mut def = Some(inner);
        while let Some(d) = def {
            if d == outer {
                return true;
            }
            def = self.hir.def(d).parent;
        }
        false
    }

    /// The type of a pointer to the function `inst`: `fn(..): R` with its run-time
    /// parameters, and its ABI if it has one. `None` if there can't be one, as `inst` doesn't
    /// give all its `<..>` and `const` parameters. Worked out from the signature alone, so a
    /// function can take its own address.
    pub fn fn_ptr_ty(&self, inst: &Instance) -> Result<Option<Ty>, ErrorReported> {
        let DefKind::Fn(f) = &self.hir.def(inst.def).kind else {
            return Ok(None);
        };
        let given = f.generics.len() + f.params.iter().filter(|p| p.is_const).count();
        if inst.generics.len() != given {
            return Ok(None);
        }
        let mut ev = crate::eval::Evaluator::new(self, inst);
        let params = f
            .runtime_params(given)
            .map(|p| ev.eval_type(p.ty))
            .collect::<Result<Rc<[Ty]>, _>>()?;
        let ret = match f.ret {
            Some(ret) => ev.eval_type(ret)?,
            None => self.types.unit,
        };
        let abi = f
            .abi
            .map(|abi| abi.name.unwrap_or(crate::symbol::kw::Empty));
        Ok(Some(self.intern(TyKind::FnPtr(crate::ty::FnSig {
            abi,
            params,
            ret,
        }))))
    }

    /// Whether something with the visibility `vis` can be used from the definition `from`.
    pub fn is_visible(&self, vis: Visibility, from: DefId) -> bool {
        match vis {
            Visibility::Public => true,
            Visibility::Restricted(scope) => self.is_inside(from, scope),
        }
    }

    /// The error for using a field or an impl's item, declared at `decl`, at `span` outside
    /// `scope`, the module it's visible in. `what` is like "field `x` of `Point`".
    pub fn private_diag(
        &self,
        code: &'static str,
        what: String,
        span: Span,
        decl: Span,
        scope: DefId,
    ) -> Diag {
        Diag::error(format!("{what} is private"))
            .code(code)
            .primary(span, "private")
            .secondary(decl, "declared here")
            .note(format!("it's only visible in {}", self.hir.module_name(scope)))
            .help("to use it here, declare it `pub`, or `pub(in path)` with a path to a module this is in")
    }

    // -----------------------------------------------------------------------------------------
    // Structs and enums
    // -----------------------------------------------------------------------------------------

    /// The fields or variants of the struct or enum `ty`.
    pub fn adt_fields(&self, ty: Ty, span: Span) -> Result<Rc<AdtFields>, ErrorReported> {
        let TyKind::Adt(inst) = self.kind(ty) else {
            panic!("`adt_fields` of a type that isn't a struct or enum");
        };
        self.query(
            &self.adt_fields_cache,
            ty,
            QueryKind::AdtFields(ty),
            span,
            || eval::adt_fields(self, &inst, span).map(Rc::new),
        )
    }

    pub fn is_enum(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Adt(inst) if matches!(self.hir.def(inst.def).kind, DefKind::Enum(_)))
    }

    pub fn is_struct(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Adt(inst) if matches!(self.hir.def(inst.def).kind, DefKind::Struct(_)))
    }

    /// Whether `ty` is a struct with no fields, as `struct S;` is: where an `S` is wanted,
    /// the type `S` stands for its one value.
    pub fn is_unit_struct(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Adt(inst) if matches!(self.hir.def(inst.def).kind, DefKind::Struct(ref s) if s.fields.is_empty()))
    }

    /// If the type `ty`, used as a value where a `to` is wanted, stands for its one value:
    /// `ty` is a struct with no fields, and `to` is `ty` or a union with `ty` among its
    /// members, as in `return .Err(OutOfMemory);`. `Some` of the struct, which for a
    /// generic one without its `<..>` parameters, like `Marker`, is the one `to` wants.
    pub fn unit_value_for(&self, ty: Ty, to: Ty) -> Option<Ty> {
        if !self.is_unit_struct(ty) {
            return None;
        }
        let fits = |m: Ty| {
            if m == ty {
                Some(m)
            } else {
                self.complete_from(ty, Some(m))
            }
        };
        if let Some(m) = fits(to) {
            return Some(m);
        }
        match self
            .union_members(to)?
            .into_iter()
            .filter_map(fits)
            .collect::<Vec<_>>()
            .as_slice()
        {
            [m] => Some(*m),
            _ => None,
        }
    }

    /// Whether `ty` is a tuple struct, which is built by calling it: `P(1, 2)`.
    pub fn is_tuple_struct(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Adt(inst) if matches!(self.hir.def(inst.def).kind, DefKind::Struct(ref s) if s.tuple))
    }

    /// What `ty` points to, if it's a reference or raw pointer.
    pub fn pointee(&self, ty: Ty) -> Option<Ty> {
        match self.kind(ty) {
            TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) => Some(pointee),
            _ => None,
        }
    }

    /// Whether `def` is the hidden enum that union types are instances of.
    pub fn is_union_def(&self, def: DefId) -> bool {
        self.hir.union == Some(def)
    }

    /// The member types of `ty`, if it's a union, in their fixed order: the order of its
    /// variants.
    pub fn union_members(&self, ty: Ty) -> Option<Vec<Ty>> {
        let TyKind::Adt(inst) = self.kind(ty) else {
            return None;
        };
        self.is_union_def(inst.def).then(|| {
            inst.generics
                .iter()
                .map(|v| match v {
                    Value::Type(t) => *t,
                    _ => unreachable!("a union's members are types"),
                })
                .collect()
        })
    }

    /// Which variant of the union `union` holds a value of `member`, if it's a member.
    pub fn union_index(&self, union: Ty, member: Ty) -> Option<u32> {
        let members = self.union_members(union)?;
        members.iter().position(|&m| m == member).map(|i| i as u32)
    }

    /// Whether every value of `from` is a value of the union `to`: `from` is one of its
    /// members (or a pattern type of one), or a union of some of them.
    pub fn converts_into_union(&self, from: Ty, to: Ty) -> bool {
        let Some(members) = self.union_members(to) else {
            return false;
        };
        match self.union_members(from) {
            Some(inner) => inner.iter().all(|m| members.contains(m)),
            None => members.contains(&from) || members.contains(&self.pattern_base(from)),
        }
    }

    /// Whether every value of `ty` is a value of `union`, as `@includes(union, ty)` asks:
    /// they're the same type, or `ty` converts into the union `union`.
    pub fn includes(&self, union: Ty, ty: Ty) -> bool {
        union == ty || self.converts_into_union(ty, union)
    }

    /// The members of the union `union` that an untyped literal of type `from` (`{integer}`
    /// or `{float}`) could become, as it would become any number type.
    pub fn union_literal_members(&self, union: Ty, from: Ty) -> Vec<Ty> {
        let Some(members) = self.union_members(union) else {
            return vec![];
        };
        let int = matches!(self.kind(from), TyKind::UntypedInt);
        members
            .into_iter()
            .filter(|&m| match self.kind(m) {
                TyKind::Int(_) => int,
                TyKind::Pattern(base, _) => int && matches!(self.kind(base), TyKind::Int(_)),
                TyKind::Float(_) => true,
                _ => false,
            })
            .collect()
    }

    /// The union of `members`, `A | B`: one hidden enum with a variant holding each
    /// member's value. The same set of types always gives the same type, so it's put in
    /// one form first: unions among the members are replaced by their members, so
    /// `(A | B) | C` is `A | B | C`; repeats and `!` (no value to hold) are dropped; and
    /// the rest are sorted by name (then by when the type was first made, for two types
    /// with one name). One member left is just that type, and none, `!`.
    ///
    /// The members must be sized, which the caller checks.
    pub fn union_ty(&self, members: impl IntoIterator<Item = Ty>) -> Ty {
        let mut all: Vec<Ty> = vec![];
        for ty in members {
            match self.union_members(ty) {
                Some(inner) => all.extend(inner),
                None => all.push(ty),
            }
        }
        if let Some(&error) = all.iter().find(|&&t| matches!(self.kind(t), TyKind::Error)) {
            return error;
        }
        all.retain(|&t| t != self.types.never);
        let mut keyed: Vec<(String, Ty)> =
            all.into_iter().map(|t| (self.ty_to_string(t), t)).collect();
        keyed.sort_by(|(a, x), (b, y)| a.cmp(b).then(x.index().cmp(&y.index())));
        keyed.dedup_by_key(|(_, t)| *t);
        match keyed.as_slice() {
            [] => self.types.never,
            [(_, only)] => *only,
            _ => {
                let def = self.hir.union.expect("lowering makes the union enum");
                let generics: Vec<Value> = keyed.into_iter().map(|(_, t)| Value::Type(t)).collect();
                self.intern(TyKind::Adt(Instance {
                    generics: generics.into(),
                    ..Instance::mono(def)
                }))
            }
        }
    }

    /// The `<..>` parameters of `def`, if it's a struct, enum, or trait.
    pub fn adt_generics(&self, def: DefId) -> &'a [Param] {
        match &self.hir.def(def).kind {
            DefKind::Struct(s) => &s.generics,
            DefKind::Enum(e) => &e.generics,
            DefKind::Trait(t) => &t.generics,
            DefKind::Alias { params, .. } => params,
            _ => &[],
        }
    }

    /// Whether `ty` is a generic struct or enum without all its `<..>` parameters, as plain
    /// `Option` is.
    pub fn is_incomplete(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), TyKind::Adt(inst) if inst.generics.len() < self.adt_generics(inst.def).len())
    }

    /// `ty`, a generic struct or enum without all its `<..>` parameters, completed from
    /// `expected` if that's an instance of it: `Option.None` where an `Option.<u8>` is
    /// wanted is the `Option.<u8>` one.
    pub fn complete_from(&self, ty: Ty, expected: Option<Ty>) -> Option<Ty> {
        let expected = expected?;
        let (TyKind::Adt(inst), TyKind::Adt(want)) = (self.kind(ty), self.kind(expected)) else {
            return None;
        };
        let fits = want.def == inst.def
            && want.captures == inst.captures
            && want.generics.starts_with(&inst.generics);
        (fits && self.is_incomplete(ty) && !self.is_incomplete(expected)).then_some(expected)
    }

    /// The default of the `<..>` parameter of `so_far.def` (a struct or enum) after those
    /// `so_far` gives, worked out with them: for `Pair<T, U = T>` and `Pair.<u8>`, `u8`.
    /// `None` if it has none, or while another is being worked out.
    pub fn generic_default(&self, so_far: &Instance) -> Option<Value> {
        if self.showing_defaults.get() {
            return None;
        }
        if let Some(value) = self.defaults_cache.borrow().get(so_far) {
            return value.clone();
        }
        self.showing_defaults.set(true);
        let value = eval::generic_default(self, so_far);
        self.showing_defaults.set(false);
        self.defaults_cache
            .borrow_mut()
            .insert(so_far.clone(), value.clone());
        value
    }

    /// The type expressions, in its definition, of the fields of `def` (a struct), or of
    /// its variant `variant` (an enum).
    pub fn field_ty_exprs(&self, def: DefId, variant: Option<u32>) -> Vec<ExprId> {
        let fields = match (&self.hir.def(def).kind, variant) {
            (DefKind::Struct(s), None) => &s.fields,
            (DefKind::Enum(e), Some(index)) => match &e.variants[index as usize].data {
                VariantData::Unit => return vec![],
                VariantData::Tuple(tys) => return tys.clone(),
                VariantData::Struct(fields) => fields,
            },
            _ => unreachable!("a struct without a variant, or an enum with one"),
        };
        fields.iter().map(|f| f.ty).collect()
    }

    /// The fields, in its definition, that a struct literal of `def` (a struct), or of its
    /// variant `variant` (an enum), gives by name. A tuple or unit variant has none.
    pub fn field_defs(&self, def: DefId, variant: Option<u32>) -> &'a [Field] {
        match (&self.hir.def(def).kind, variant) {
            (DefKind::Struct(s), None) => &s.fields,
            (DefKind::Enum(e), Some(index)) => match &e.variants[index as usize].data {
                VariantData::Struct(fields) => fields,
                _ => &[],
            },
            _ => &[],
        }
    }

    /// The span of a struct's or enum's name.
    pub(crate) fn adt_name_span(&self, ty: Ty) -> Option<Span> {
        match self.kind(ty) {
            TyKind::Adt(inst) => self.hir.def(inst.def).name.map(|n| n.span),
            _ => None,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Impls
    // -----------------------------------------------------------------------------------------

    /// Every `impl` outside generic functions, the ones without parameters evaluated.
    /// Inherent impls of builtin types (`impl []T { .. }`) are reported unless they're in
    /// `core`, which defines the builtin types' methods.
    pub fn impls(&self, span: Span) -> Result<Rc<Impls>, ErrorReported> {
        self.query(&self.impls_cache, (), QueryKind::Impls, span, || {
            let mut impls = Impls {
                concrete: vec![],
                generic: vec![],
            };
            for (def, d) in self.hir.defs.iter_enumerated() {
                let DefKind::Impl(imp) = &d.kind else {
                    continue;
                };
                // An impl in a function, as in a generic module, is matched like a generic
                // one: what it captures is found from the type, as `Ring(u8, 4).Buf` gives
                // the `T` and `N` of `impl Buf`.
                let builtin = if imp.params.is_empty() && self.captures(def).is_empty() {
                    // An error here is reported, and the impl left out.
                    let Ok(header) = eval::impl_header(self, def) else {
                        continue;
                    };
                    let builtin =
                        !matches!(self.kind(header.self_ty), TyKind::Adt(_) | TyKind::Dyn(_));
                    impls.concrete.push(header);
                    builtin
                } else {
                    impls.generic.push(def);
                    is_builtin_type_expr(self.hir, imp.self_ty)
                };
                if builtin && imp.of_trait.is_none() && !self.in_core(def) {
                    let self_span = self.hir.expr(imp.self_ty).span;
                    self.dcx.emit(
                        Diag::error("only `core` can add methods to builtin types")
                            .code("E0390")
                            .primary(self_span, "a builtin type")
                            .help(
                                "define a trait with the methods, and implement it for this type",
                            ),
                    );
                }
            }
            Ok(Rc::new(impls))
        })
    }

    /// Whether `def` is in the `core` package.
    pub fn in_core(&self, def: DefId) -> bool {
        let mut def = def;
        while let Some(parent) = self.hir.def(def).parent {
            def = parent;
        }
        Some(def) == self.hir.core
    }

    /// Whether the generic impl `def` applies to `ty`, and if so, with what parameters. An
    /// impl with parameters only its trait gives, as `E` in `impl<T, E>
    /// FromResidual<Result<!, E>> for Result<T, E>`, doesn't: it's found by
    /// [`match_impl_for`](Self::match_impl_for), for a trait.
    pub fn match_impl(&self, def: DefId, ty: Ty) -> Result<Option<Rc<ImplMatch>>, ErrorReported> {
        if let Some(found) = self.impl_match_cache.borrow().get(&(def, ty)) {
            return Ok(found.clone());
        }
        let found = eval::match_impl(self, def, ty, None)?.map(Rc::new);
        self.impl_match_cache
            .borrow_mut()
            .insert((def, ty), found.clone());
        Ok(found)
    }

    /// Whether the generic impl `def` is an impl of `tr` for `ty`, and if so, with what
    /// parameters: its trait is matched against `tr` as well as its type against `ty`.
    pub fn match_impl_for(
        &self,
        def: DefId,
        ty: Ty,
        tr: &Instance,
    ) -> Result<Option<Rc<ImplMatch>>, ErrorReported> {
        let key = (def, ty, tr.clone());
        if let Some(found) = self.impl_match_for_cache.borrow().get(&key) {
            return Ok(found.clone());
        }
        let found = eval::match_impl(self, def, ty, Some(tr))?
            .filter(|m| m.of_trait.as_ref() == Some(tr))
            .map(Rc::new);
        self.impl_match_for_cache
            .borrow_mut()
            .insert(key, found.clone());
        Ok(found)
    }

    /// The method or associated constant `name` of `ty`, from any of its impls: an
    /// inherent impl's before a trait's, as in Rust. Two traits giving `ty` an item `name`
    /// is an error, reported at `span`.
    pub fn find_assoc(
        &self,
        ty: Ty,
        name: Symbol,
        span: Span,
    ) -> Result<Option<Instance>, ErrorReported> {
        let found: Vec<Instance> = self
            .assoc_items(ty, span)?
            .into_iter()
            .filter(|item| {
                self.hir
                    .def(item.def)
                    .name
                    .is_some_and(|n| n.symbol == name)
            })
            .collect();
        if let Some(inherent) = found.iter().find(|item| !self.in_trait_impl(item.def)) {
            return Ok(Some(inherent.clone()));
        }
        self.one_trait_item(ty, name, found, span)
    }

    /// Like [`find_assoc`](Self::find_assoc), but each of the items impls of a generic trait
    /// for different parameters give, `From<u8>` and `From<u16>`, with its trait, for a
    /// call to choose from by its arguments. One with no trait (`None`) is an inherent
    /// impl's.
    pub fn assoc_candidates(
        &self,
        ty: Ty,
        name: Symbol,
        span: Span,
    ) -> Result<Vec<(Instance, Option<Instance>)>, ErrorReported> {
        let found: Vec<Instance> = self
            .assoc_items(ty, span)?
            .into_iter()
            .filter(|item| {
                self.hir
                    .def(item.def)
                    .name
                    .is_some_and(|n| n.symbol == name)
            })
            .collect();
        if let Some(inherent) = found.iter().find(|item| !self.in_trait_impl(item.def)) {
            return Ok(vec![(inherent.clone(), None)]);
        }
        Ok(self
            .trait_candidates(ty, name, found, span)?
            .into_iter()
            .map(|(item, tr)| (item, Some(tr)))
            .collect())
    }

    /// Every item of every impl for `ty`. An item of a generic impl comes with the values of
    /// the impl's parameters it uses.
    pub fn assoc_items(&self, ty: Ty, span: Span) -> Result<Vec<Instance>, ErrorReported> {
        self.impl_items(ty, None, span)
    }

    /// Like [`assoc_items`](Self::assoc_items), but with `of_trait`, only the items of the
    /// impls of that trait.
    pub fn impl_items(
        &self,
        ty: Ty,
        of_trait: Option<&Instance>,
        span: Span,
    ) -> Result<Vec<Instance>, ErrorReported> {
        let impls = self.impls(span)?;
        // Impls are of a trait without `<Item = ..>`.
        let of_trait = of_trait.map(Instance::without_bindings);
        let of_trait = of_trait.as_ref();
        let wanted = |tr: Option<&Instance>| of_trait.is_none() || tr == of_trait;
        let items = |def: DefId| match &self.hir.def(def).kind {
            DefKind::Impl(imp) => imp.items.clone(),
            _ => unreachable!("not an impl"),
        };
        let mut found: Vec<Instance> = vec![];
        // A `dyn Trait` has the trait's items and its supertraits': its methods are called
        // through its vtable.
        if let TyKind::Dyn(tr) = self.kind(ty) {
            let items = self.dyn_items(&tr, ty)?;
            found.extend(items.into_iter().filter(|item| {
                of_trait.is_none() || self.trait_of_trait_item(item).as_ref() == of_trait
            }));
        }
        for header in &impls.concrete {
            if header.self_ty == ty && wanted(header.of_trait.as_ref()) {
                let given = items(header.def);
                found.extend(given.iter().copied().map(Instance::mono));
                if let Some(tr) = &header.of_trait {
                    found.extend(self.default_items(tr, &given, ty));
                }
            }
        }
        for &def in &impls.generic {
            // Given the trait, an impl with parameters only its trait gives is found too.
            let m = match of_trait {
                Some(tr) => self.match_impl_for(def, ty, tr)?,
                None => self.match_impl(def, ty)?,
            };
            let Some(m) = m else { continue };
            if !wanted(m.of_trait.as_ref()) {
                continue;
            }
            let given = items(def);
            for &item in &given {
                let captures = self.captures(item);
                let values = captures.iter().map(|pat| {
                    let (_, value) = m
                        .bindings
                        .iter()
                        .find(|(p, _)| p == pat)
                        .expect("an impl's items capture only its parameters");
                    value.clone()
                });
                found.push(Instance::new(item, values.collect()));
            }
            if let Some(tr) = &m.of_trait {
                let first = found.len();
                found.extend(self.default_items(tr, &given, ty));
                // Its associated constants, for this type, against the trait's `where`
                // clauses (which an impl without parameters has had checked already).
                let given = found[..first].iter().rev().take(given.len());
                let consts: Vec<Instance> = given
                    .chain(&found[first..])
                    .filter(|i| matches!(self.hir.def(i.def).kind, DefKind::AssocConst { .. }))
                    .cloned()
                    .collect();
                for inst in consts {
                    let _ = self.assoc_const_value(&inst, ty, span);
                }
            }
        }
        Ok(found)
    }

    /// The methods with a body and constants with a value (defaults) of the trait `tr`
    /// that an impl of it for `ty`, whose items are `given`, leaves out, with `Self`
    /// standing for `ty`.
    pub fn default_items(&self, tr: &Instance, given: &[DefId], ty: Ty) -> Vec<Instance> {
        let DefKind::Trait(t) = &self.hir.def(tr.def).kind else {
            return vec![];
        };
        let name = |def: DefId| self.hir.def(def).name.map(|n| n.symbol);
        let given: Vec<_> = given.iter().filter_map(|&def| name(def)).collect();
        t.items
            .iter()
            .copied()
            .filter(|&item| {
                let default = match &self.hir.def(item).kind {
                    DefKind::Fn(f) => f.body.is_some(),
                    DefKind::AssocConst { value, .. } => value.is_some(),
                    _ => false,
                };
                default && name(item).is_some_and(|n| !given.contains(&n))
            })
            .map(|item| self.trait_item_instance(tr, item, Some(ty)))
            .collect()
    }

    /// The value `ty`'s impl of `tr` (or of the supertrait it's from) gives the associated
    /// constant `item`, if it gives one; for a `dyn`, what its `<Item = ..>` says, if it
    /// says.
    fn bound_value(
        &self,
        ty: Ty,
        tr: &Instance,
        item: DefId,
        span: Span,
    ) -> Result<Option<Value>, ErrorReported> {
        if let TyKind::Dyn(of) = self.kind(ty) {
            return Ok(of
                .bindings
                .iter()
                .find(|(d, _)| *d == item)
                .map(|(_, v)| v.clone()));
        }
        let owner = self.hir.def(item).parent;
        let Some((tr, _)) = self
            .supertrait_paths(tr, ty)?
            .into_iter()
            .find(|(t, _)| Some(t.def) == owner)
        else {
            return Ok(None);
        };
        let name = self.hir.def(item).name.map(|n| n.symbol);
        let found = self.impl_items(ty, Some(&tr), span)?.into_iter().find(|i| {
            self.hir.def(i.def).name.map(|n| n.symbol) == name
                && matches!(self.hir.def(i.def).kind, DefKind::AssocConst { .. })
        });
        match found {
            Some(inst) => Ok(Some(self.assoc_const_value(&inst, ty, span)?)),
            None => Ok(None),
        }
    }

    /// Whether `ty` implements the trait `tr`: the compile-time half of "does this object
    /// implement this interface?".
    pub fn implements(&self, ty: Ty, tr: &Instance, span: Span) -> Result<bool, ErrorReported> {
        // `Iterator<Item = u8>`: an impl of `Iterator` whose `Item` is `u8`.
        if !tr.bindings.is_empty() {
            let base = tr.without_bindings();
            if !self.implements(ty, &base, span)? {
                return Ok(false);
            }
            for (item, want) in tr.bindings.iter() {
                if self.bound_value(ty, &base, *item, span)?.as_ref() != Some(want) {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if self.builtin_implements(ty, tr) {
            return Ok(true);
        }
        if let TyKind::Dyn(of) = self.kind(ty) {
            return Ok(self.dyn_implements(&of, tr, ty));
        }
        let impls = self.impls(span)?;
        if impls
            .concrete
            .iter()
            .any(|header| header.self_ty == ty && header.of_trait.as_ref() == Some(tr))
        {
            return Ok(true);
        }
        for &def in &impls.generic {
            if self.match_impl_for(def, ty, tr)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Whether a generic impl's type expression is of a builtin type: `[]T`, `*T`, `(A, B)`,
/// and the like, rather than a struct or enum made by a call like `Vec(T)`.
fn is_builtin_type_expr(hir: &Hir, expr: crate::hir::ExprId) -> bool {
    match &hir.expr(expr).kind {
        ExprKind::UnOp(op, _) => op.value == crate::ast::UnOpKind::Deref,
        kind => matches!(
            kind,
            ExprKind::SliceTy(_)
                | ExprKind::UnionTy(_)
                | ExprKind::ArrayTy(..)
                | ExprKind::PtrTy(..)
                | ExprKind::AddrOf(..)
                | ExprKind::Tuple(_)
                | ExprKind::FnTy(..)
                | ExprKind::NeverTy
                | ExprKind::Name(_, Res::Prim(_))
        ),
    }
}

fn intern(interner: &mut TyInterner, kind: TyKind) -> Ty {
    if let Some(&ty) = interner.ids.get(&kind) {
        return ty;
    }
    let ty = Ty::new(interner.kinds.len());
    interner.kinds.push(kind.clone());
    interner.ids.insert(kind, ty);
    ty
}
