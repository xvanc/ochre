//! The compile-time evaluator.
//!
//! It runs what has to be known while compiling: the values of globals, type expressions
//! like `[N]T` or `Vec(u8)`, `where` conditions, enum discriminants, and `const` blocks.
//! Values carry their types. A function is type-checked (see [`typeck`](crate::typeck))
//! before it's called, and then its MIR runs (see [`mir`]), so code behaves the same while
//! compiling as in the program. One whose signature only exists while compiling, like
//! `fn Vec(const T: type): type`, is specialised on all its arguments first, so they're all
//! known as it's checked.
//!
//! Every other expression worked out while compiling (a global's value, a `const` block or
//! argument, a type like `[N - 1]u8`) is type-checked and run as MIR on its own too (see
//! [`TyCtxt::eval_const_expr`]), unless it's [only put together from its
//! parts](is_structural), as `[4]u8` or `Vec(u8)` is: then [`Evaluator::eval_const`] puts
//! it together here, with no code to run.
//!
//! Pointers work as at run time, over a model of memory (see [`memory`]): reads and writes
//! through pointers see the bytes the target will.
//!
//! Values are dropped as at run time too (see [`drops`]).

mod call;
mod drops;
mod encode;
pub mod float;
mod generics;
mod memory;
mod mir;
mod ops;
mod pat;
mod place;
#[cfg(test)]
pub(crate) mod tests;

use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

pub(crate) use call::{builtin_arity, plural};
pub use memory::{AllocId, AllocKind, MemError, Memory, Pointer};
pub(crate) use place::tuple_index;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::{
    ast::{LiteralKind, RangeLimits},
    diagnostics::{Diag, ErrorReported},
    hir::{
        DefId, DefKind, ExprId, ExprKind, Field, FloatTy, Hir, IntTy, PatId, PatKind, Res,
        VariantData, WherePredicateKind, visit,
    },
    span::Span,
    symbol::Symbol,
    tcx::{
        AdtFields, EnumInfo, FieldInfo, ImplHeader, ImplMatch, TyCtxt, VariantInfo, VariantKind,
    },
    ty::{ConstExpr, FnSig, Instance, Ty, TyKind},
};

/// A value known while compiling.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Value {
    /// A tuple. `()` is the unit value.
    Tuple(Vec<Value>),
    Bool(bool),
    Char(char),
    /// An integer of type `Int(_)` or `UntypedInt`. Any width: `u65535` is a type.
    Int(Ty, BigInt),
    /// A float of a float type: its IEEE 754 bits. Two are the same value (as captures, say)
    /// if their bits are, though `==` compares as IEEE says, so `NaN != NaN`.
    Float(FloatTy, u128),
    /// A float literal that hasn't met a float type: its exact value. See [`float`].
    UntypedFloat(BigRational),
    Str(Symbol),
    Type(Ty),
    Fn(Instance),
    Trait(Instance),
    /// A module, as `core.ptr` or `Ring(u8, 16)` is: its items are found with `.`. A module
    /// made in a function captures what its items use of the function's locals.
    Module(Instance),
    /// An alias, `const Result<T, E = IoError> = ..`, before it's given its `<..>`
    /// parameters: `Result<u8>` is the type it makes of them.
    Alias(Instance),
    /// `@name`, before it's called.
    Builtin(Symbol),
    Struct(Ty, Vec<Value>),
    /// An enum value: the enum, the variant's index, and its fields.
    Variant(Ty, u32, Vec<Value>),
    /// A tuple or struct variant before it's given its fields, like `.Some` in `.Some(1)`.
    VariantCtor(Ty, u32),
    /// The element type, and the elements.
    Array(Ty, Vec<Value>),
    /// `lo..hi` or `lo..=hi` over integers of the given type.
    Range(Ty, Option<BigInt>, Option<BigInt>, RangeLimits),
    /// A reference or raw pointer: its type, where it points, and for a slice or `str`, the
    /// length, or for a `dyn Trait`, the vtable: the [`AllocId`]'s index of the
    /// [`Vtable`](AllocKind::Vtable) allocation (see [`vtable_meta`]).
    Ptr(Ty, Pointer, Option<u64>),
    /// `value.method`, before it's called.
    BoundMethod(Instance, Box<Value>),
}

impl Value {
    /// `()`
    pub const UNIT: Value = Value::Tuple(Vec::new());
}

/// The metadata of a pointer to a `dyn Trait` whose vtable is the allocation `vtable`.
pub fn vtable_meta(vtable: AllocId) -> u64 {
    crate::index::Idx::index(vtable) as u64
}

/// The vtable allocation that `meta`, a pointer to a `dyn Trait`'s metadata, names.
pub fn meta_vtable(meta: u64) -> AllocId {
    crate::index::Idx::new(usize::try_from(meta).expect("an allocation's index"))
}

pub(crate) type EvalResult<T = Value> = Result<T, ErrorReported>;

/// The deepest calls can nest.
const MAX_CALL_DEPTH: usize = 256;

pub struct Evaluator<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    frames: Vec<Frame>,
    steps: u64,
    /// Whether `where` bounds are being evaluated to find what `T.name` is, so that
    /// a bound mentioning `T.name` itself doesn't look again.
    in_bounds: bool,
}

struct Frame {
    /// The definition whose code is running.
    def: DefId,
    /// Where it was called from, if it's a call.
    call_span: Option<Span>,
    /// The values of the locals known while compiling: what it captures, its `const` and
    /// `<..>` parameters, and what its parameters' patterns bind.
    locals: HashMap<PatId, Value>,
    /// Memory to free when the frame ends.
    allocs: Vec<AllocId>,
    /// What `Self` in a trait stands for: see [`Instance::self_ty`].
    self_ty: Option<Ty>,
}

impl Frame {
    fn new(tcx: &TyCtxt<'_>, inst: &Instance, call_span: Option<Span>) -> Frame {
        let mut locals: HashMap<PatId, Value> = tcx
            .instance_captures(inst)
            .iter()
            .copied()
            .zip(inst.captures.iter().cloned())
            .collect();
        if !inst.generics.is_empty() {
            match &tcx.hir.def(inst.def).kind {
                DefKind::Fn(f) => {
                    // The `<..>` parameters, then (for a whole instance, as the type checker
                    // makes) the `const` ones, then (for one specialised on all its
                    // arguments) the rest. Those that are patterns other than a name are
                    // bound by matching, when they're bound as arguments.
                    let params = f
                        .instance_params(inst.generics.len())
                        .zip(inst.generics.iter());
                    let named = params.filter(|(p, _)| {
                        matches!(tcx.hir.pat(p.pat).kind, PatKind::Binding { .. })
                    });
                    locals.extend(named.map(|(p, value)| (p.pat, value.clone())));
                }
                DefKind::Struct(_)
                | DefKind::Enum(_)
                | DefKind::Trait(_)
                | DefKind::Alias { .. } => {
                    let pats = tcx.adt_generics(inst.def).iter().map(|p| p.pat);
                    locals.extend(pats.zip(inst.generics.iter().cloned()));
                }
                _ => {}
            }
        }
        Frame {
            def: inst.def,
            call_span,
            locals,
            allocs: vec![],
            self_ty: inst.self_ty,
        }
    }
}

/// Frees what the frames still running own, as the evaluation is over.
impl Drop for Evaluator<'_, '_> {
    fn drop(&mut self) {
        let mut mem = self.tcx.memory.borrow_mut();
        for frame in &self.frames {
            for &alloc in &frame.allocs {
                mem.free(alloc);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Entry points, for the queries in `tcx`
// ---------------------------------------------------------------------------------------------

/// Whether `id` is made of its parts with no code to run, so working it out while
/// compiling is only putting them together: a literal, a name, a member, a type made of
/// types (`*T`, `[N]T`, `fn(T): U`, `(A, B)`, `&T`), `.<..>`, a struct, array, or function
/// literal, a dereference, or a question about a type (`@sizeof(T)`). Its parts may not
/// be: see
/// [`Evaluator::eval_const`]. So `.{4, 5, 6}` stays untyped until it's given a type, as a
/// literal does.
pub(crate) fn is_structural(hir: &Hir, id: ExprId) -> bool {
    match &hir.expr(id).kind {
        ExprKind::Literal(_)
        | ExprKind::Name(..)
        | ExprKind::InferredMember(_)
        | ExprKind::Builtin(_)
        | ExprKind::LangItem(_)
        | ExprKind::Paren(_)
        | ExprKind::Field(..)
        | ExprKind::Def(_)
        | ExprKind::Instantiate(..)
        | ExprKind::Tuple(_)
        | ExprKind::StructLit(..)
        | ExprKind::ArrayLit(..)
        | ExprKind::AddrOf(..)
        | ExprKind::NeverTy
        | ExprKind::PtrTy(..)
        | ExprKind::SliceTy(_)
        | ExprKind::ArrayTy(..)
        | ExprKind::DynTy(_)
        | ExprKind::UnionTy(_)
        | ExprKind::AssocBinding(..)
        | ExprKind::FnTy(..) => true,
        // `*T`, a pointer type, or reading what a pointer points to.
        ExprKind::UnOp(op, _) => op.value == crate::ast::UnOpKind::Deref,
        // `u32 is 1..`, a pattern type, when what's tested is named, not a local.
        ExprKind::Is(lhs, _) => matches!(
            hir.expr(*lhs).kind,
            ExprKind::Name(_, Res::Prim(_) | Res::Def(_) | Res::SelfTy(_))
        ),
        ExprKind::Call(callee, _) => matches!(
            &hir.expr(*callee).kind,
            ExprKind::Builtin(name) if matches!(name.symbol.as_str(), "sizeof" | "alignof" | "typename" | "implements" | "includes" | "return_type" | "unsigned_int" | "signed_int")
        ),
        _ => false,
    }
}

/// See [`TyCtxt::eval_def`].
pub fn eval_def(tcx: &TyCtxt<'_>, def: DefId) -> Result<Value, ErrorReported> {
    let mut ev = Evaluator::new(tcx, &Instance::mono(def));
    let inst = Instance::mono(def);
    // Code that runs: type-checked, built, and run as MIR. What a global's value points to
    // is kept.
    if let Some((body, _)) = tcx.hir.def(def).kind.const_body() {
        let span = tcx.hir.expr(body).span;
        let mir = tcx.mir(&inst, span)?;
        let value = ev.run_mir(&mir, vec![], span)?;
        if !matches!(tcx.hir.def(def).kind, DefKind::Comptime { .. }) {
            ev.intern(&value, &inst, span)?;
        }
        return Ok(value);
    }
    match &tcx.hir.def(def).kind {
        DefKind::Global(_) | DefKind::Const { .. } | DefKind::Comptime { .. } => {
            unreachable!("code that runs is run as MIR")
        }
        DefKind::AssocConst { .. } => {
            let span = tcx.hir.def(def).span;
            Err(ev.error(span, format!("`{}` has no value", tcx.def_name(def)), ""))
        }
        DefKind::Fn(_) => Ok(Value::Fn(inst)),
        DefKind::Struct(_) | DefKind::Enum(_) => Ok(Value::Type(tcx.intern(TyKind::Adt(inst)))),
        DefKind::Trait(_) => Ok(Value::Trait(inst)),
        DefKind::Mod { .. } => Ok(Value::Module(inst)),
        DefKind::Alias { .. } => Ok(Value::Alias(inst)),
        DefKind::Impl(_)
        | DefKind::TraitField { .. }
        | DefKind::FieldMap { .. }
        | DefKind::Pending => Ok(Value::UNIT),
    }
}

/// See [`TyCtxt::eval_const_expr`]. What the value points to is kept, as a global's is.
pub fn eval_const_expr(
    tcx: &TyCtxt<'_>,
    inst: &Instance,
    span: Span,
) -> Result<Value, ErrorReported> {
    let mir = tcx.mir(inst, span)?;
    let mut ev = Evaluator::new(tcx, inst);
    let value = ev.run_mir(&mir, vec![], span)?;
    ev.intern(&value, inst, span)?;
    Ok(value)
}

/// See [`TyCtxt::generic_default`].
pub fn generic_default(tcx: &TyCtxt<'_>, so_far: &Instance) -> Option<Value> {
    let param = tcx.adt_generics(so_far.def).get(so_far.generics.len())?;
    param.default?;
    Evaluator::new(tcx, so_far)
        .default_value(so_far, param, None, param.span)
        .ok()
}

/// See [`TyCtxt::adt_fields`].
pub fn adt_fields(
    tcx: &TyCtxt<'_>,
    inst: &Instance,
    span: Span,
) -> Result<AdtFields, ErrorReported> {
    let mut ev = Evaluator::new(tcx, inst);
    // Plain `Option` has no fields: they depend on its `T`.
    if inst.generics.len() < tcx.adt_generics(inst.def).len() {
        let ty = tcx.intern(TyKind::Adt(inst.clone()));
        return Err(ev.missing_generics(ty, span));
    }
    // A union: a one-field variant for each member, named after it, numbered in order.
    if tcx.is_union_def(inst.def) {
        let ty = tcx.intern(TyKind::Adt(inst.clone()));
        let members = tcx
            .union_members(ty)
            .expect("an instance of the union enum");
        let variants: Vec<VariantInfo> = members
            .into_iter()
            .enumerate()
            .map(|(i, member)| VariantInfo {
                name: crate::ast::Ident {
                    symbol: Symbol::new(&tcx.ty_to_string(member)),
                    span,
                },
                kind: VariantKind::Tuple,
                fields: vec![FieldInfo {
                    name: crate::ast::Ident {
                        symbol: Symbol::new("0"),
                        span,
                    },
                    ty: member,
                    vis: crate::hir::Visibility::Public,
                    span,
                }],
                discr: BigInt::from(i),
            })
            .collect();
        let repr = ev.smallest_repr(&variants);
        return Ok(AdtFields::Enum(EnumInfo { repr, variants }));
    }
    match &tcx.hir.def(inst.def).kind {
        DefKind::Struct(s) => ev.field_infos(&s.fields).map(AdtFields::Struct),
        DefKind::Enum(e) => ev.enum_info(e).map(AdtFields::Enum),
        _ => unreachable!("not a struct or enum"),
    }
}

/// See [`TyCtxt::impls`].
pub fn impl_header(tcx: &TyCtxt<'_>, def: DefId) -> Result<ImplHeader, ErrorReported> {
    let DefKind::Impl(imp) = &tcx.hir.def(def).kind else {
        unreachable!("not an impl");
    };
    let mut ev = Evaluator::new(tcx, &Instance::mono(def));
    let self_ty = ev.eval_type(imp.self_ty)?;
    let of_trait = match imp.of_trait {
        Some(tr) => Some(ev.eval_trait(tr, Some(self_ty))?),
        None => None,
    };
    Ok(ImplHeader {
        def,
        self_ty,
        of_trait,
    })
}

/// The types of the parameters (every one, `const` ones included) and the return type of
/// the function `inst`, which takes no `<..>` parameters. For a trait's method, the
/// instance gives the trait's parameters, and `Self`: the type the impl being checked
/// against it is for.
pub fn fn_sig_types(tcx: &TyCtxt<'_>, inst: &Instance) -> Result<(Vec<Ty>, Ty), ErrorReported> {
    let DefKind::Fn(f) = &tcx.hir.def(inst.def).kind else {
        unreachable!("not a function");
    };
    let mut ev = Evaluator::new(tcx, inst);
    let params = f
        .params
        .iter()
        .map(|p| ev.eval_type(p.ty))
        .collect::<Result<Vec<_>, _>>()?;
    let ret = match f.ret {
        Some(ret) => ev.eval_type(ret)?,
        None => tcx.types.unit,
    };
    Ok((params, ret))
}

/// The type of the associated constant `inst`, as in [`fn_sig_types`]: the trait's item's,
/// if an impl's leaves it out.
pub fn assoc_const_ty(tcx: &TyCtxt<'_>, inst: &Instance) -> Result<Ty, ErrorReported> {
    let def = inst.def;
    let DefKind::AssocConst { ty, .. } = tcx.hir.def(def).kind else {
        unreachable!("not an associated constant");
    };
    match ty {
        Some(ty) => Evaluator::new(tcx, inst).eval_type(ty),
        None => {
            let span = tcx.hir.def(def).span;
            let Some(trait_item) = tcx.trait_item_of(def, inst.self_ty) else {
                tcx.dcx.emit(
                    Diag::error(format!("can't tell the type of `{}`", tcx.def_name(def)))
                        .primary(span, "")
                        .help("write its type: `const NAME: Ty = ..;`"),
                );
                return Err(ErrorReported);
            };
            assoc_const_ty(tcx, &trait_item)
        }
    }
}

/// What fails of the `where` clause of `item`, a trait's associated constant, for an impl
/// whose value for it is `value`: each predicate that's `false`, or each bound the type
/// doesn't meet, with a message. `item` gives the trait's captures and `Self`.
pub fn assoc_where_failures(
    tcx: &TyCtxt<'_>,
    item: &Instance,
    value: &Value,
) -> Result<Vec<(Span, String)>, ErrorReported> {
    let DefKind::AssocConst {
        where_clause,
        name_pat: Some(name_pat),
        ..
    } = &tcx.hir.def(item.def).kind
    else {
        return Ok(vec![]);
    };
    let mut ev = Evaluator::new(tcx, item);
    ev.bind_local(*name_pat, value.clone());
    let mut failures = vec![];
    for pred in where_clause {
        match &pred.kind {
            WherePredicateKind::Cond(cond) => {
                if !ev.eval_bool(*cond)? {
                    failures.push((pred.span, "this is `false`".to_string()));
                }
            }
            WherePredicateKind::Bound(ty, bounds) => {
                let ty = ev.eval_type(*ty)?;
                for &bound in bounds {
                    let tr = ev.eval_trait(bound, Some(ty))?;
                    if !tcx.implements(ty, &tr, pred.span)? {
                        failures.push((
                            tcx.hir.expr(bound).span,
                            format!(
                                "`{}` doesn't implement `{}`",
                                tcx.ty_to_string(ty),
                                tcx.instance_name(&tr)
                            ),
                        ));
                    }
                }
            }
        }
    }
    Ok(failures)
}

/// The traits `trait: A + B` names, each with where it's named.
pub fn supertraits(
    tcx: &TyCtxt<'_>,
    tr: &Instance,
    self_ty: Ty,
) -> Result<Vec<(Instance, Span)>, ErrorReported> {
    let DefKind::Trait(def) = &tcx.hir.def(tr.def).kind else {
        unreachable!("not a trait");
    };
    let inst = Instance {
        self_ty: Some(self_ty),
        ..tr.clone()
    };
    let mut ev = Evaluator::new(tcx, &inst);
    def.supertraits
        .iter()
        .map(|&s| Ok((ev.eval_trait(s, Some(self_ty))?, tcx.hir.expr(s).span)))
        .collect()
}

/// See [`TyCtxt::match_impl`]. The impl's type is matched against `ty` piece by piece:
/// `[]T` against `[]u8` makes `T` `u8`, and `[N]T` against `[4]u16` makes `N` 4. Pieces
/// without parameters are evaluated and compared. Given `tr`, the trait asked about, the
/// impl's trait is matched against it the same way, for parameters only it has, as `E` in
/// `impl<T, E> FromResidual<Result<!, E>> for Result<T, E>`. Without `tr`, such an impl
/// doesn't match: which trait it gives the type isn't known. Then the `where` clause must
/// hold.
pub fn match_impl(
    tcx: &TyCtxt<'_>,
    def: DefId,
    ty: Ty,
    tr: Option<&Instance>,
) -> Result<Option<ImplMatch>, ErrorReported> {
    let DefKind::Impl(imp) = &tcx.hir.def(def).kind else {
        unreachable!("not an impl");
    };
    let mut ev = Evaluator::new(tcx, &Instance::mono(def));
    let mut param_tys = HashMap::new();
    for param in &imp.params {
        param_tys.insert(param.pat, ev.eval_type(param.ty)?);
    }
    // What the impl captures of the functions it's in is found by matching too. Only
    // what's bound matters, not its type.
    let captures = tcx.captures(def);
    let mut match_tys = param_tys.clone();
    match_tys.extend(captures.iter().map(|&pat| (pat, tcx.types.type_)));
    let mut bound = HashMap::new();
    if !ev.match_type(imp.self_ty, ty, &match_tys, &mut bound)? {
        return Ok(None);
    }
    // Parameters the type doesn't give, from the trait's `<..>` arguments.
    if let Some(of_trait) = imp.of_trait
        && imp.params.iter().any(|p| !bound.contains_key(&p.pat))
    {
        match tr {
            Some(tr) => {
                if !ev.match_trait(of_trait, tr, &match_tys, &mut bound)? {
                    return Ok(None);
                }
            }
            None => {
                let open: HashMap<PatId, Ty> = param_tys
                    .iter()
                    .filter(|(p, _)| !bound.contains_key(p))
                    .map(|(&p, &t)| (p, t))
                    .collect();
                if ev.mentions_params(of_trait, &open) {
                    return Ok(None);
                }
            }
        }
    }
    let mut bindings = vec![];
    for &pat in captures.iter() {
        // Not given by the type, so it can't be told whether the impl applies.
        let Some(value) = bound.remove(&pat) else {
            return Ok(None);
        };
        ev.bind_local(pat, value.clone());
        bindings.push((pat, value));
    }
    for param in &imp.params {
        let Some(value) = bound.remove(&param.pat) else {
            // Reported with the impl (see `unmatched_impl_param`).
            tcx.dcx.emit_once(unmatched_impl_param(tcx, param));
            return Err(ErrorReported);
        };
        ev.bind_local(param.pat, value.clone());
        bindings.push((param.pat, value));
    }
    // An impl whose `where` clause doesn't hold doesn't apply.
    for pred in &imp.where_clause {
        match &pred.kind {
            WherePredicateKind::Cond(cond) => {
                if !ev.eval_bool(*cond)? {
                    return Ok(None);
                }
            }
            WherePredicateKind::Bound(ty, bounds) => {
                let ty = ev.eval_type(*ty)?;
                for &b in bounds {
                    let tr = ev.eval_trait(b, Some(ty))?;
                    if !tcx.implements(ty, &tr, pred.span)? {
                        return Ok(None);
                    }
                }
            }
        }
    }
    let of_trait = imp
        .of_trait
        .map(|tr| ev.eval_trait(tr, Some(ty)))
        .transpose()?;
    Ok(Some(ImplMatch { bindings, of_trait }))
}

/// Whether the generic impl `def`'s type matches `ty`, whatever its parameters that only
/// its trait has turn out to be.
pub fn matches_impl_type(tcx: &TyCtxt<'_>, def: DefId, ty: Ty) -> Result<bool, ErrorReported> {
    let DefKind::Impl(imp) = &tcx.hir.def(def).kind else {
        unreachable!("not an impl");
    };
    let mut ev = Evaluator::new(tcx, &Instance::mono(def));
    let mut match_tys = HashMap::new();
    for param in &imp.params {
        match_tys.insert(param.pat, ev.eval_type(param.ty)?);
    }
    match_tys.extend(tcx.captures(def).iter().map(|&pat| (pat, tcx.types.type_)));
    ev.match_type(imp.self_ty, ty, &match_tys, &mut HashMap::new())
}

/// The error for `param`, a parameter of an impl that neither its type nor its trait uses,
/// so that matching can't work out its value.
pub fn unmatched_impl_param(tcx: &TyCtxt<'_>, param: &crate::hir::Param) -> Diag {
    let name = tcx.hir.local_name(param.pat).symbol;
    Diag::error(format!(
        "the impl's parameter `{name}` isn't in its type or trait"
    ))
    .code("E0207")
    .primary(param.span, "")
    .note("an impl's parameters are found by matching its type and trait, as `T` is in `[]T`")
}

/// Whether each of the generic impl `def`'s parameters is in its type or its trait,
/// reporting those that aren't.
pub fn check_impl_params(tcx: &TyCtxt<'_>, def: DefId) {
    let DefKind::Impl(imp) = &tcx.hir.def(def).kind else {
        return;
    };
    let ev = Evaluator::new(tcx, &Instance::mono(def));
    for param in &imp.params {
        let one = HashMap::from([(param.pat, tcx.types.type_)]);
        let found = ev.mentions_params(imp.self_ty, &one)
            || imp.of_trait.is_some_and(|tr| ev.mentions_params(tr, &one));
        if !found {
            tcx.dcx.emit_once(unmatched_impl_param(tcx, param));
        }
    }
    // A type or trait that uses them where they can't be found, which no type would match.
    let params: HashMap<PatId, Ty> = imp
        .params
        .iter()
        .map(|p| (p.pat, tcx.types.type_))
        .collect();
    let part = ev
        .unmatchable(imp.self_ty, &params)
        .or_else(|| imp.of_trait.and_then(|tr| ev.unmatchable(tr, &params)));
    if let Some(part) = part {
        let hir = tcx.hir;
        let mut diag = Diag::error("this impl would never apply")
            .primary(hir.expr(part).span, "its parameters can't be found from this")
            .note("an impl's parameters are found by matching a type against its own, which goes through `<..>`, pointers, references, arrays, slices, tuples and `@unsigned_int(N)`, but not other calls or arithmetic");
        if let ExprKind::Call(callee, _) = &hir.expr(part).kind
            && let ExprKind::Name(_, Res::Def(f)) = hir.expr(*callee).kind
        {
            let name = tcx.def_name(f);
            diag = diag
                .help(format!(
                    "a type `{name}` makes can't be undone to find what it was given; have `{name}` return a generic struct's instance, like `S.<T>`, and implement for `S<T>`"
                ))
                .help(format!("or make `{name}` an alias, which can be matched: `const {name}<T> = ..;`"));
        }
        tcx.dcx.emit(diag);
    }
}

/// Checks that what the alias `def` stands for is made only of what matching goes through,
/// so its parameters can be found from a type, as a generic struct's are.
pub fn check_alias(tcx: &TyCtxt<'_>, def: DefId) {
    let DefKind::Alias { params, value } = &tcx.hir.def(def).kind else {
        return;
    };
    let ev = Evaluator::new(tcx, &Instance::mono(def));
    let params: HashMap<PatId, Ty> = params.iter().map(|p| (p.pat, tcx.types.type_)).collect();
    let Some(part) = ev.unmatchable(*value, &params) else {
        return;
    };
    let hir = tcx.hir;
    let name = tcx.def_name(def);
    let mut diag = Diag::error(format!("`{name}` can't be an alias for this"))
        .primary(hir.expr(part).span, "its parameters can't be found from this")
        .note("an alias stands for a type made only of `<..>`, pointers, references, arrays, slices, tuples and `@unsigned_int(N)`, so that its parameters can be found from a type, as a generic struct's are");
    let kw = match hir.expr(part).kind {
        ExprKind::Def(d) => match hir.def(d).kind {
            DefKind::Struct(_) => Some("struct"),
            DefKind::Enum(_) => Some("enum"),
            _ => None,
        },
        _ => None,
    };
    diag = match kw {
        Some(kw) => diag.help(format!(
            "for a generic {kw}, put the parameters on it: `const {name} = {kw}<..> {{ .. }};`"
        )),
        None => diag.help(format!(
            "to compute a type, use a function: `fn {name}(..): type {{ .. }}`"
        )),
    };
    tcx.dcx.emit(diag);
}

/// Checks that `def`, an impl of `Drop`, applies to every instance of its type: as
/// `impl<T, A> Drop for Box<T, A>`, each `<..>` argument a parameter of its own, none
/// bounded. One for only some would leave the rest never dropped, leaking what they own.
/// It needs no bounds: its `drop` is checked for each type it's used with.
pub fn check_drop_impl(tcx: &TyCtxt<'_>, def: DefId, header: Option<&ImplHeader>) {
    let DefKind::Impl(imp) = &tcx.hir.def(def).kind else {
        return;
    };
    // One in a function, as in a generic module, is for the type the function makes.
    if !tcx.captures(def).is_empty() {
        return;
    }
    let span = tcx.hir.expr(imp.self_ty).span;
    let mut ev = Evaluator::new(tcx, &Instance::mono(def));
    // The struct or enum it's for, and whether it's for all of it.
    let (adt, covers) = match header {
        Some(header) => match tcx.kind(header.self_ty) {
            TyKind::Adt(inst) => (inst.def, tcx.adt_generics(inst.def).is_empty()),
            _ => return,
        },
        None => {
            let ExprKind::Instantiate(callee, args) = &tcx.hir.expr(imp.self_ty).kind else {
                return;
            };
            let Some(TyKind::Adt(generic)) = ev
                .eval_expr(*callee, None)
                .ok()
                .and_then(|v| ev.as_type(&v))
                .map(|t| tcx.kind(t))
            else {
                return;
            };
            let mut seen = HashSet::new();
            let distinct = args.iter().all(|&arg| match tcx.hir.expr(arg).kind {
                ExprKind::Name(_, Res::Local(pat)) => {
                    imp.params.iter().any(|p| p.pat == pat) && seen.insert(pat)
                }
                _ => false,
            });
            let all =
                generic.generics.is_empty() && args.len() == tcx.adt_generics(generic.def).len();
            (generic.def, distinct && all)
        }
    };
    let name = tcx.def_name(adt);
    let all_params: Vec<String> = tcx
        .adt_generics(adt)
        .iter()
        .map(|p| tcx.hir.local_name(p.pat).symbol.to_string())
        .collect();
    let general = format!("impl<{0}> Drop for {name}<{0}>", all_params.join(", "));
    let mut diag = Diag::error(format!("`Drop` must apply to every `{name}`"))
        .code("E0366")
        .note(format!(
            "a `{name}` it didn't apply to would never be dropped, leaking what it owns"
        ));
    if !covers {
        diag = diag
            .primary(span, "this is only some of them")
            .help(format!("write `{general}`"));
    } else if let Some(pred) = imp.where_clause.first() {
        diag = diag
            .primary(pred.span, "this leaves some out")
            .help(format!("remove the bound: `drop` is checked for each `{name}` it's used with, so it can use their methods without one"));
    } else {
        return;
    }
    tcx.dcx.emit(diag);
}

impl Evaluator<'_, '_> {
    /// Whether `expr` uses any of `params`, directly or through a definition that captures
    /// one, as `Buf` in a generic module captures its `T`.
    pub(crate) fn mentions_params(&self, expr: ExprId, params: &HashMap<PatId, Ty>) -> bool {
        let tcx = self.tcx;
        let mut found = false;
        visit::walk_expr(tcx.hir, expr, &mut |node| {
            if let visit::Node::Expr(e) = node {
                match tcx.hir.expr(e).kind {
                    ExprKind::Name(_, Res::Local(pat)) => found |= params.contains_key(&pat),
                    ExprKind::Name(_, Res::Def(def) | Res::Variant(def, _)) => {
                        found |= tcx.captures(def).iter().any(|pat| params.contains_key(pat));
                    }
                    // `Self` in `impl<T> List<T>` is `List.<T>`.
                    ExprKind::Name(_, Res::SelfTy(def)) => {
                        if let DefKind::Impl(imp) = &tcx.hir.def(def).kind {
                            found |= self.mentions_params(imp.self_ty, params);
                        }
                    }
                    _ => {}
                }
            }
        });
        found
    }

    /// Matches the type expression `expr`, which uses the parameters `params` (with their
    /// types), against `ty`, adding to `bound` what that makes them.
    pub(crate) fn match_type(
        &mut self,
        expr: ExprId,
        ty: Ty,
        params: &HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> EvalResult<bool> {
        let tcx = self.tcx;
        if !self.mentions_params(expr, params) {
            return Ok(self.eval_type(expr)? == ty);
        }
        // `Self` in a generic impl: its type, as written.
        if let ExprKind::Name(_, Res::SelfTy(def)) = tcx.hir.expr(expr).kind
            && let DefKind::Impl(imp) = &tcx.hir.def(def).kind
        {
            return self.match_type(imp.self_ty, ty, params, bound);
        }
        Ok(match (&tcx.hir.expr(expr).kind, tcx.kind(ty)) {
            (ExprKind::Name(_, Res::Local(pat)), _) => {
                params[pat] == tcx.types.type_ && bind_param(bound, *pat, Value::Type(ty))
            }
            // A struct or enum that captures parameters, as `Buf` in a generic module does:
            // `Ring(u8, 4).Buf` holds their values.
            (ExprKind::Name(_, Res::Def(def)), TyKind::Adt(inst)) => {
                if inst.def != *def || !inst.generics.is_empty() {
                    return Ok(false);
                }
                let captures = tcx.captures(*def);
                for (&pat, value) in captures.iter().zip(inst.captures.iter()) {
                    if !bind_param(bound, pat, value.clone()) {
                        return Ok(false);
                    }
                }
                true
            }
            // An alias: `Result<T>` is matched as what it stands for.
            (ExprKind::Instantiate(callee, args), _) if self.names_alias(*callee) => {
                self.match_alias(*callee, args, ty, params, bound)?
            }
            // A generic struct or enum: `Option.<T>` against `Option.<u8>` makes `T` `u8`.
            (ExprKind::Instantiate(callee, args), TyKind::Adt(inst)) => {
                self.match_instantiate(*callee, args, &inst, params, bound)?
            }
            // `@unsigned_int(N)` against `u8` makes `N` 8. Not against `usize`, whose width
            // isn't a number while compiling.
            (ExprKind::Call(callee, args), TyKind::Int(int))
                if self.int_builtin(*callee).is_some() =>
            {
                match (int.width, &args[..]) {
                    (crate::hir::IntWidth::Bits(bits), [width]) => {
                        self.int_builtin(*callee) == Some(int.signed)
                            && self.match_len(*width, u64::from(bits), params, bound)?
                    }
                    _ => false,
                }
            }
            (ExprKind::SliceTy(inner), TyKind::Slice(t)) => {
                self.match_type(*inner, t, params, bound)?
            }
            (ExprKind::ArrayTy(Some(len), inner), TyKind::Array(t, n)) => {
                self.match_len(*len, n, params, bound)?
                    && self.match_type(*inner, t, params, bound)?
            }
            (ExprKind::PtrTy(m, inner), TyKind::Ptr(tm, t))
            | (ExprKind::AddrOf(m, inner), TyKind::Ref(tm, t)) => {
                *m == tm && self.match_type(*inner, t, params, bound)?
            }
            // `*T`
            (ExprKind::UnOp(op, inner), TyKind::Ptr(tm, t))
                if op.value == crate::ast::UnOpKind::Deref =>
            {
                tm == crate::ast::Mutability::Const && self.match_type(*inner, t, params, bound)?
            }
            (ExprKind::Tuple(elems), TyKind::Tuple(tys)) if elems.len() == tys.len() => {
                for (&e, &t) in elems.iter().zip(tys.iter()) {
                    if !self.match_type(e, t, params, bound)? {
                        return Ok(false);
                    }
                }
                true
            }
            // Anything else made of parameters, like `Vec(T)`, isn't matched yet.
            _ => false,
        })
    }

    /// The first part of `expr`, an impl's type or trait, that uses `params` in a way
    /// [`match_type`](Self::match_type) can't match, so the impl would never apply: a call
    /// like `Vec(T)`, or arithmetic like `[N + 1]u8`. Matching only goes through `<..>`,
    /// pointers, references, arrays, slices, tuples, and `@unsigned_int(N)`.
    pub(crate) fn unmatchable(&self, expr: ExprId, params: &HashMap<PatId, Ty>) -> Option<ExprId> {
        if !self.mentions_params(expr, params) {
            return None;
        }
        // A parameter itself, or as an array's length or a `<..>` argument.
        let lone = |e: ExprId| matches!(self.tcx.hir.expr(e).kind, ExprKind::Name(_, Res::Local(pat)) if params.contains_key(&pat));
        match &self.tcx.hir.expr(expr).kind {
            ExprKind::Name(_, Res::Local(_) | Res::Def(_)) => None,
            ExprKind::Instantiate(callee, args) => {
                if self.mentions_params(*callee, params) {
                    return Some(*callee);
                }
                args.iter().find_map(|&arg| {
                    if lone(arg) {
                        None
                    } else {
                        self.unmatchable(arg, params)
                    }
                })
            }
            ExprKind::ArrayTy(Some(len), inner) => {
                if !lone(*len) && self.mentions_params(*len, params) {
                    return Some(*len);
                }
                self.unmatchable(*inner, params)
            }
            ExprKind::SliceTy(inner) | ExprKind::PtrTy(_, inner) | ExprKind::AddrOf(_, inner) => {
                self.unmatchable(*inner, params)
            }
            ExprKind::UnOp(op, inner) if op.value == crate::ast::UnOpKind::Deref => {
                self.unmatchable(*inner, params)
            }
            ExprKind::Call(callee, args) if self.int_builtin(*callee).is_some() => {
                match &args[..] {
                    [width] if lone(*width) => None,
                    _ => Some(expr),
                }
            }
            ExprKind::Tuple(elems) => elems.iter().find_map(|&e| self.unmatchable(e, params)),
            _ => Some(expr),
        }
    }

    /// Whether `callee` is `@signed_int` (`Some(true)`) or `@unsigned_int` (`Some(false)`).
    fn int_builtin(&self, callee: ExprId) -> Option<bool> {
        match &self.tcx.hir.expr(callee).kind {
            ExprKind::Builtin(name) => match name.symbol.as_str() {
                "signed_int" => Some(true),
                "unsigned_int" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    /// Matches an array type's length expression against the length `n`.
    fn match_len(
        &mut self,
        expr: ExprId,
        n: u64,
        params: &HashMap<PatId, Ty>,
        bound: &mut HashMap<PatId, Value>,
    ) -> EvalResult<bool> {
        let tcx = self.tcx;
        if let ExprKind::Name(_, Res::Local(pat)) = tcx.hir.expr(expr).kind
            && let Some(&param_ty) = params.get(&pat)
        {
            let TyKind::Int(int) = tcx.kind(param_ty) else {
                return Ok(false);
            };
            let n = BigInt::from(n);
            let (min, max) = tcx.int_range(int);
            return Ok(min <= n && n <= max && bind_param(bound, pat, Value::Int(param_ty, n)));
        }
        if self.mentions_params(expr, params) {
            return Ok(false);
        }
        let usize = tcx.types.usize;
        let span = tcx.hir.expr(expr).span;
        let value = self.eval_expr(expr, Some(usize))?;
        Ok(matches!(self.coerce(value, usize, span)?, Value::Int(_, len) if len == BigInt::from(n)))
    }
}

/// Binds a parameter to `value`, or checks that it's bound to it already: `(T, T)` matches
/// `(u8, u8)` but not `(u8, u16)`.
fn bind_param(bound: &mut HashMap<PatId, Value>, pat: PatId, value: Value) -> bool {
    match bound.get(&pat) {
        Some(prev) => *prev == value,
        None => {
            bound.insert(pat, value);
            true
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The evaluator
// ---------------------------------------------------------------------------------------------

impl<'a, 'tcx> Evaluator<'a, 'tcx> {
    /// An evaluator for code inside `inst.def`, with the variables it captures bound.
    pub fn new(tcx: &'a TyCtxt<'tcx>, inst: &Instance) -> Self {
        Self {
            tcx,
            frames: vec![Frame::new(tcx, inst, None)],
            steps: 0,
            in_bounds: false,
        }
    }

    fn frame(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("there's always a frame")
    }

    /// Ends the innermost frame, freeing its memory.
    fn pop_frame(&mut self) {
        let frame = self.frames.pop().expect("there's always a frame");
        let mut mem = self.tcx.memory.borrow_mut();
        for alloc in frame.allocs {
            mem.free(alloc);
        }
    }

    /// The value of local `local`.
    fn read_local(&mut self, local: PatId, span: Span) -> EvalResult {
        match self.frame().locals.get(&local) {
            Some(value) => Ok(value.clone()),
            None => Err(self.uninitialized(span, local)),
        }
    }

    /// Binds `local` to `value`.
    pub(crate) fn bind_local(&mut self, local: PatId, value: Value) {
        self.frame().locals.insert(local, value);
    }

    /// Reports `diag`, noting the calls that led to it.
    fn report(&self, mut diag: Diag) -> ErrorReported {
        let calls: Vec<_> = self
            .frames
            .iter()
            .rev()
            .filter_map(|f| f.call_span.map(|span| (f.def, span)))
            .collect();
        for (i, &(def, span)) in calls.iter().enumerate() {
            if i == 4 && calls.len() > 5 {
                diag = diag.note(format!("...and {} more calls", calls.len() - 4));
                break;
            }
            diag = diag.span_note(
                span,
                format!("inside `{}`, called here", self.tcx.def_name(def)),
            );
        }
        self.tcx.dcx.emit(diag);
        ErrorReported
    }

    fn error(&self, span: Span, msg: impl Into<String>, label: impl Into<String>) -> ErrorReported {
        self.report(Diag::error(msg).primary(span, label))
    }

    fn ty_str(&self, ty: Ty) -> String {
        self.tcx.ty_to_string(ty)
    }

    fn value_str(&self, value: &Value) -> String {
        self.tcx.value_to_string(value)
    }

    fn step(&mut self, span: Span) -> EvalResult<()> {
        self.steps += 1;
        if self.steps > self.tcx.step_limit {
            return Err(self.report(
                Diag::error("evaluation took too long")
                    .primary(span, "still running here")
                    .note(format!(
                        "evaluation stops after {} steps; this may be an infinite loop",
                        self.tcx.step_limit
                    )),
            ));
        }
        Ok(())
    }

    /// `value` as a type, if it is one. A tuple of types is a tuple type, so `(u8, u16)` and
    /// `()` are types as well as values.
    pub(crate) fn as_type(&self, value: &Value) -> Option<Ty> {
        match value {
            Value::Type(ty) => Some(*ty),
            Value::Tuple(values) => {
                let tys = values
                    .iter()
                    .map(|v| self.as_type(v))
                    .collect::<Option<_>>()?;
                Some(self.tcx.intern(TyKind::Tuple(tys)))
            }
            _ => None,
        }
    }

    /// Works out `id`, whose value is needed while compiling: a type, an array length, a
    /// `where` condition. What [is made of its parts](is_structural), as `*T` or `[N]T`, is
    /// put together here; each part that runs code, as `N - 1` or `Ring(u8, 16)`, is
    /// type-checked, built and run on its own, as a [`ConstExpr`] of the definition whose
    /// frame this is, with the values of the locals it uses.
    pub(crate) fn eval_const(&mut self, id: ExprId, expected: Option<Ty>) -> EvalResult {
        if is_structural(self.tcx.hir, id) {
            return self.eval_expr(id, expected);
        }
        self.const_expr(id, expected)
    }

    /// Works out `id` on its own, as a [`ConstExpr`]: see
    /// [`eval_const`](Self::eval_const).
    fn const_expr(&mut self, id: ExprId, expected: Option<Ty>) -> EvalResult {
        let tcx = self.tcx;
        let span = tcx.hir.expr(id).span;
        let mut captures = Vec::new();
        for &pat in tcx.expr_captures(id).iter() {
            let Some(value) = self.frame().locals.get(&pat).cloned() else {
                let name = tcx.hir.local_name(pat).symbol;
                return Err(self.error(
                    span,
                    format!("`{name}` isn't known while compiling"),
                    format!("this uses `{name}`"),
                ));
            };
            captures.push(value);
        }
        let inst = Instance {
            def: self.frame().def,
            captures: captures.into(),
            generics: Rc::new([]),
            expr: Some(ConstExpr { expr: id, expected }),
            self_ty: self.frame().self_ty,
            bindings: Rc::new([]),
        };
        tcx.eval_const_expr(&inst, span)
    }

    /// Evaluates a type expression.
    pub(crate) fn eval_type(&mut self, id: ExprId) -> EvalResult<Ty> {
        let span = self.tcx.hir.expr(id).span;
        let value = self.eval_const(id, Some(self.tcx.types.type_))?;
        // An alias with every parameter left to its default.
        if let Value::Alias(inst) = value {
            return match self.expand_alias(inst, &[], span)? {
                Value::Type(ty) => Ok(ty),
                _ => unreachable!("an alias makes a type"),
            };
        }
        match self.as_type(&value) {
            Some(ty) => self.complete_type(ty, span),
            None => Err(self.error(
                span,
                format!("expected a type, found `{}`", self.value_str(&value)),
                "not a type",
            )),
        }
    }

    /// `ty` with the `<..>` parameters it leaves out given their defaults: `Box` for
    /// `Box<T = u8>` is `Box.<u8>`. An error if one it leaves out has no default. So is
    /// any struct or enum inside it, as in `&Box<Expr>` or `(Box<Expr>, u8)`, so it's the
    /// same type as where it's written alone.
    pub(crate) fn complete_type(&mut self, ty: Ty, span: Span) -> EvalResult<Ty> {
        if self.tcx.is_incomplete(ty) {
            return match self.tcx.kind(ty) {
                TyKind::Adt(inst) if self.has_defaults(&inst) => {
                    let inst = self.fill_defaults(inst, None, span)?;
                    Ok(self.tcx.intern(TyKind::Adt(inst)))
                }
                _ => Err(self.missing_generics(ty, span)),
            };
        }
        let tcx = self.tcx;
        let mut failed = None;
        let ty = tcx.map_ty(ty, &mut |t| {
            if t == ty || failed.is_some() || !tcx.is_incomplete(t) {
                return None;
            }
            match self.complete_type(t, span) {
                Ok(t) => Some(t),
                Err(e) => {
                    failed = Some(e);
                    None
                }
            }
        });
        match failed {
            Some(e) => Err(e),
            None => Ok(ty),
        }
    }

    /// `ty`, checked as a member of a union: a union holds its member's value, so it must
    /// have a size.
    pub(crate) fn union_member(&self, ty: Ty, span: Span) -> EvalResult<Ty> {
        if self.tcx.is_unsized(ty) {
            let ty = self.ty_str(ty);
            return Err(self.report(
                Diag::error(format!("`{ty}` can't be a member of a union"))
                    .primary(span, "this has no fixed size")
                    .note("a union holds the value of whichever member it is, so each member needs a size")
                    .help(format!("use a pointer to it, like `&{ty}`")),
            ));
        }
        Ok(ty)
    }

    /// A trait, as a bound or what an impl is of. Its `<..>` parameters left out get their
    /// defaults, in which `Self` is `self_ty`: the bounded type, or the impl's.
    pub(crate) fn eval_trait(&mut self, id: ExprId, self_ty: Option<Ty>) -> EvalResult<Instance> {
        let span = self.tcx.hir.expr(id).span;
        match self.eval_const(id, None)? {
            // `Add` for `Add<Rhs = Self>`.
            Value::Trait(inst) if self.has_defaults(&inst) => {
                self.fill_defaults(inst, self_ty, span)
            }
            // `From` without its `<..>` parameters isn't a trait anything implements.
            Value::Trait(inst) if inst.generics.len() < self.tcx.adt_generics(inst.def).len() => {
                let generics = self.tcx.adt_generics(inst.def);
                let names: Vec<String> = generics
                    .iter()
                    .map(|p| self.tcx.hir.local_name(p.pat).symbol.to_string())
                    .collect();
                let name = self.tcx.def_name(inst.def);
                Err(self.report(
                    Diag::error(format!(
                        "missing {} for `{name}`",
                        plural(generics.len() - inst.generics.len(), "`<..>` parameter")
                    ))
                    .code("E0107")
                    .primary(
                        span,
                        format!("expected `{}`", names[inst.generics.len()..].join("`, `")),
                    )
                    .help(format!("give them, as in `{name}<{}>`", names.join(", "))),
                ))
            }
            Value::Trait(inst) => Ok(inst),
            other => Err(self.error(
                span,
                format!("expected a trait, found `{}`", self.value_str(&other)),
                "not a trait",
            )),
        }
    }

    /// Whether `inst` leaves out some of its `<..>` parameters, all of which have defaults.
    pub(crate) fn has_defaults(&self, inst: &Instance) -> bool {
        let params = self.tcx.adt_generics(inst.def);
        inst.generics.len() < params.len()
            && params[inst.generics.len()..]
                .iter()
                .all(|p| p.default.is_some())
    }

    /// `inst` with the `<..>` parameters it leaves out given their defaults, each worked out
    /// with the ones before it.
    pub(crate) fn fill_defaults(
        &mut self,
        inst: Instance,
        self_ty: Option<Ty>,
        span: Span,
    ) -> EvalResult<Instance> {
        let mut values = inst.generics.to_vec();
        for param in &self.tcx.adt_generics(inst.def)[inst.generics.len()..] {
            let so_far = Instance {
                generics: values.clone().into(),
                ..inst.clone()
            };
            values.push(self.default_value(&so_far, param, self_ty, span)?);
        }
        Ok(Instance {
            generics: values.into(),
            ..inst
        })
    }

    /// The default of `param`, the `<..>` parameter after those `so_far` gives, with `Self`
    /// as `self_ty`.
    pub(crate) fn default_value(
        &mut self,
        so_far: &Instance,
        param: &crate::hir::Param,
        self_ty: Option<Ty>,
        span: Span,
    ) -> EvalResult {
        let so_far = Instance {
            self_ty,
            ..so_far.clone()
        };
        self.frames.push(Frame::new(self.tcx, &so_far, Some(span)));
        let ty = self.eval_type(param.ty);
        let value =
            ty.and_then(|ty| self.eval_const(param.default.expect("has a default"), Some(ty)));
        self.pop_frame();
        value
    }

    pub(crate) fn eval_bool(&mut self, id: ExprId) -> EvalResult<bool> {
        let span = self.tcx.hir.expr(id).span;
        match self.eval_const(id, Some(self.tcx.types.bool))? {
            Value::Bool(b) => Ok(b),
            other => Err(self.mismatch(span, self.tcx.types.bool, &other)),
        }
    }

    /// Evaluates a non-negative integer, such as an array length.
    pub(crate) fn eval_usize(&mut self, id: ExprId) -> EvalResult<u64> {
        let span = self.tcx.hir.expr(id).span;
        let usize = self.tcx.types.usize;
        let value = self.eval_const(id, Some(usize))?;
        match self.coerce(value, usize, span)? {
            Value::Int(_, n) => Ok(n.to_u64().expect("coerced to `usize`")),
            _ => unreachable!("coerced to `usize`"),
        }
    }

    /// Puts `id` together from its parts, which are worked out with
    /// [`eval_const`](Self::eval_const), where it [is made of them](is_structural) and they
    /// are values: a reference to or through a value needs memory, so it's worked out on its
    /// own, as anything else is. `expected` is the type the context wants, if it's known:
    /// it gives integer literals their type and `.Name` its enum.
    fn eval_expr(&mut self, id: ExprId, expected: Option<Ty>) -> EvalResult {
        let hir = self.tcx.hir;
        let tcx = self.tcx;
        let expr = hir.expr(id);
        let span = expr.span;
        self.step(span)?;
        match &expr.kind {
            ExprKind::Name(name, res) => self.eval_res(*res, expected, name.span),
            ExprKind::InferredMember(name) => {
                let Some(ty) = expected.filter(|&ty| tcx.is_enum(ty)) else {
                    return Err(self.report(
                        Diag::error(format!("can't tell what `.{}` is a member of", name.symbol))
                            .primary(span, "type needed here")
                            .help(format!("write the type, as in `Type.{}`", name.symbol)),
                    ));
                };
                self.type_member(ty, *name, span)
            }
            ExprKind::Builtin(name) => self.builtin(*name),
            ExprKind::LangItem(item) => match tcx.lang_item(*item) {
                Some(def) => self.eval_res(Res::Def(def), expected, span),
                None => Err(self.report(
                    Diag::error(format!("`core` has no `#[lang({})]` trait", item.name()))
                        .primary(span, "needed for this"),
                )),
            },
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Bool(b) => Ok(Value::Bool(*b)),
                LiteralKind::Char(c) => Ok(Value::Char(*c)),
                LiteralKind::Str(s) => Ok(Value::Str(*s)),
                LiteralKind::ByteChar(b) => Ok(tcx.byte_value(*b)),
                LiteralKind::ByteStr(s) => Ok(tcx.bytes_literal(*s, false)),
                LiteralKind::CStr(s) => Ok(tcx.bytes_literal(*s, true)),
                LiteralKind::Int(digits) => {
                    let n = self.parse_int(digits.as_str(), span)?;
                    let value = Value::Int(tcx.types.untyped_int, n);
                    match expected {
                        Some(ty) if matches!(tcx.kind(ty), TyKind::Int(_) | TyKind::Float(_)) => {
                            self.coerce(value, ty, span)
                        }
                        _ => Ok(value),
                    }
                }
                LiteralKind::Float(text) => {
                    let r = float::parse_literal(text.as_str())
                        .map_err(|msg| self.error(span, msg, ""))?;
                    let value = Value::UntypedFloat(r);
                    match expected {
                        Some(ty) if matches!(tcx.kind(ty), TyKind::Float(_)) => {
                            self.coerce(value, ty, span)
                        }
                        _ => Ok(value),
                    }
                }
            },
            ExprKind::Def(def) => self.def_value(*def, span),
            ExprKind::Paren(inner) => self.eval_const(*inner, expected),
            ExprKind::Field(base, name) => {
                let base = self.eval_const(*base, None)?;
                // Through a reference, or out of a value with the rest of it to drop.
                if matches!(base, Value::Ptr(..)) || tcx.needs_drop(tcx.type_of_value(&base), span)
                {
                    return self.const_expr(id, expected);
                }
                // `Option.None`, where an `Option.<u8>` is wanted, is the `Option.<u8>` one.
                let base = self.complete_value(base, expected);
                self.temp_member(base, *name, span)
            }
            // `@sizeof(T)` and the like.
            ExprKind::Call(callee, args)
                if is_structural(hir, id)
                    && let ExprKind::Builtin(name) = hir.expr(*callee).kind =>
            {
                self.builtin(name)?;
                self.call_builtin(name.symbol, args, span)
            }
            ExprKind::Instantiate(callee, args) => {
                let value = self.eval_const(*callee, None)?;
                self.instantiate_value(value, args, span)
            }
            // `&T`, a reference type; a reference to a value is worked out on its own.
            ExprKind::AddrOf(m, inner) => {
                let is_ref = expected.is_some_and(|ty| matches!(tcx.kind(ty), TyKind::Ref(..)));
                if !is_ref {
                    let inner = self.eval_const(*inner, None)?;
                    if let Some(ty) = self.as_type(&inner) {
                        return Ok(Value::Type(tcx.intern(TyKind::Ref(*m, ty))));
                    }
                }
                self.const_expr(id, expected)
            }
            // `*T`, a pointer type; what a reference points to is worked out on its own.
            ExprKind::UnOp(op, inner) if op.value == crate::ast::UnOpKind::Deref => {
                let inner = self.eval_const(*inner, None)?;
                match self.as_type(&inner) {
                    Some(ty) => Ok(Value::Type(
                        tcx.intern(TyKind::Ptr(crate::ast::Mutability::Const, ty)),
                    )),
                    None => self.const_expr(id, expected),
                }
            }
            ExprKind::StructLit(ty, fields) => self.eval_struct_lit(*ty, fields, expected, span),
            ExprKind::ArrayLit(ty, elems) => self.eval_array_lit(*ty, elems, expected, span),
            ExprKind::Tuple(elems) => {
                // An expected tuple type gives each element its type; an expected `type`
                // makes each element a type.
                let elem_expected: Vec<Option<Ty>> = match expected.map(|ty| tcx.kind(ty)) {
                    Some(TyKind::Tuple(tys)) if tys.len() == elems.len() => {
                        tys.iter().map(|&t| Some(t)).collect()
                    }
                    Some(TyKind::Type) => vec![Some(tcx.types.type_); elems.len()],
                    _ => vec![None; elems.len()],
                };
                let mut values = Vec::with_capacity(elems.len());
                for (&elem, ty) in elems.iter().zip(elem_expected) {
                    let value = self.eval_const(elem, ty)?;
                    values.push(match ty {
                        Some(ty) if ty != tcx.types.type_ => {
                            self.coerce(value, ty, hir.expr(elem).span)?
                        }
                        _ => value,
                    });
                }
                Ok(Value::Tuple(values))
            }
            ExprKind::NeverTy => Ok(Value::Type(tcx.types.never)),

            ExprKind::PtrTy(m, pointee) => {
                let pointee = self.eval_type(*pointee)?;
                Ok(Value::Type(tcx.intern(TyKind::Ptr(*m, pointee))))
            }
            ExprKind::SliceTy(elem) => {
                let elem = self.eval_type(*elem)?;
                Ok(Value::Type(tcx.intern(TyKind::Slice(elem))))
            }
            ExprKind::UnionTy(members) => {
                let mut tys = Vec::with_capacity(members.len());
                for &member in members {
                    let ty = self.eval_type(member)?;
                    tys.push(self.union_member(ty, tcx.hir.expr(member).span)?);
                }
                Ok(Value::Type(tcx.union_ty(tys)))
            }
            ExprKind::ArrayTy(len, elem) => {
                let Some(len) = len else {
                    return Err(self.report(
                        Diag::error("`[_]` can only be used in an array literal")
                            .primary(span, "")
                            .help("write the length, as in `[4]u8`"),
                    ));
                };
                let len = self.eval_usize(*len)?;
                let elem = self.eval_type(*elem)?;
                Ok(Value::Type(tcx.intern(TyKind::Array(elem, len))))
            }
            ExprKind::DynTy(tr) => {
                let tr = self.eval_trait(*tr, None)?;
                let ty = tcx.intern(TyKind::Dyn(tr.clone()));
                tcx.check_dyn_bindings(&tr, ty, span)?;
                Ok(Value::Type(ty))
            }
            ExprKind::FnTy(abi, params, ret) => {
                let params = params
                    .iter()
                    .map(|&p| self.eval_type(p))
                    .collect::<EvalResult<_>>()?;
                let ret = match ret {
                    Some(ret) => self.eval_type(*ret)?,
                    None => tcx.types.unit,
                };
                let abi = abi.map(|abi| abi.name.unwrap_or(crate::symbol::kw::Empty));
                Ok(Value::Type(tcx.intern(TyKind::FnPtr(FnSig {
                    abi,
                    params,
                    ret,
                }))))
            }
            // `T is P` with a type on the left is a pattern type; anything else tests a value.
            ExprKind::Is(lhs, pat) => match self.eval_expr(*lhs, None)? {
                Value::Type(base) => Ok(Value::Type(self.pattern_type(base, *pat, span)?)),
                _ => self.const_expr(id, expected),
            },
            ExprKind::Err => Err(ErrorReported),
            // Code that runs.
            _ => self.const_expr(id, expected),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Names and definitions
    // -----------------------------------------------------------------------------------------

    fn uninitialized(&self, span: Span, local: PatId) -> ErrorReported {
        let name = self.tcx.hir.local_name(local);
        self.report(
            Diag::error(format!("used binding `{}` isn't initialized", name.symbol))
                .code("E0381")
                .primary(
                    span,
                    format!("`{}` used here but it isn't initialized", name.symbol),
                )
                .secondary(name.span, "binding declared here but left uninitialized"),
        )
    }

    /// The value of what a name resolved to. `expected`, the type the context wants, gives
    /// an imported variant of a generic enum its `<..>` parameters, as in `None`.
    pub(crate) fn eval_res(&mut self, res: Res, expected: Option<Ty>, span: Span) -> EvalResult {
        match res {
            Res::Local(pat) => self.read_local(pat, span),
            Res::Def(def) => self.def_value(def, span),
            Res::Variant(def, index) => {
                let value = self.def_value(def, span)?;
                let Value::Type(ty) = self.complete_value(value, expected) else {
                    unreachable!("an enum's value is its type");
                };
                let DefKind::Enum(e) = &self.tcx.hir.def(def).kind else {
                    unreachable!("variants are imported from enums");
                };
                self.type_member(ty, e.variants[index as usize].name, span)
            }
            Res::SelfTy(def) => self.self_ty(def, span).map(Value::Type),
            Res::Prim(prim) => Ok(Value::Type(self.tcx.prim(prim))),
            Res::Err => Err(ErrorReported),
        }
    }

    /// `def` with the values it captures taken from the running code.
    fn instance(&mut self, def: DefId, span: Span) -> EvalResult<Instance> {
        let captures = self.tcx.captures(def);
        let mut values = Vec::with_capacity(captures.len());
        for &pat in captures.iter() {
            values.push(self.read_local(pat, span)?);
        }
        Ok(Instance::new(def, values.into()))
    }

    fn def_value(&mut self, def: DefId, span: Span) -> EvalResult {
        let tcx = self.tcx;
        match &tcx.hir.def(def).kind {
            DefKind::Fn(_)
            | DefKind::Struct(_)
            | DefKind::Enum(_)
            | DefKind::Trait(_)
            | DefKind::Mod { .. }
            | DefKind::Alias { .. }
                if !tcx.captures(def).is_empty() =>
            {
                let inst = self.instance(def, span)?;
                Ok(self.item_value(inst))
            }
            DefKind::Global(_) if !tcx.captures(def).is_empty() => {
                Err(self.capturing_global(def, span))
            }
            // A constant using the `const` parameters around it has a value for each of their
            // values.
            DefKind::Const { .. } if !tcx.captures(def).is_empty() => {
                let inst = self.instance(def, span)?;
                Ok(tcx.eval_const_expr(&inst, span)?)
            }
            DefKind::Impl(_) => Ok(Value::UNIT),
            DefKind::TraitField { .. } | DefKind::FieldMap { .. } => Err(self.error(
                span,
                format!("`{}` can't be used as a value", tcx.def_name(def)),
                "",
            )),
            _ => Ok(tcx.eval_def(def, span)?),
        }
    }

    /// The type `Self` stands for in `def`.
    fn self_ty(&mut self, def: DefId, span: Span) -> EvalResult<Ty> {
        let tcx = self.tcx;
        match &tcx.hir.def(def).kind {
            // In a generic one, its parameters are bound: `Self` in `List<T>` is `List.<T>`.
            DefKind::Struct(_) | DefKind::Enum(_) => {
                let mut inst = self.instance(def, span)?;
                let mut generics = Vec::new();
                for param in tcx.adt_generics(def) {
                    generics.push(self.read_local(param.pat, span)?);
                }
                inst.generics = generics.into();
                Ok(tcx.intern(TyKind::Adt(inst)))
            }
            DefKind::Impl(imp) => {
                // The impl's type, in a frame with the impl's captures, and the values of its
                // parameters (which a method of a generic impl captures).
                let inst = self.instance(def, span)?;
                let mut frame = Frame::new(tcx, &inst, None);
                for param in &imp.params {
                    let value = self.read_local(param.pat, span)?;
                    frame.locals.insert(param.pat, value);
                }
                self.frames.push(frame);
                let ty = self.eval_type(imp.self_ty);
                self.pop_frame();
                ty
            }
            DefKind::Trait(_) if let Some(ty) = self.frames.last().and_then(|f| f.self_ty) => {
                Ok(ty)
            }
            _ => Err(self.error(span, "`Self` in a trait has no value while compiling", "")),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Structs and enums
    // -----------------------------------------------------------------------------------------

    fn field_infos(&mut self, fields: &[Field]) -> EvalResult<Vec<FieldInfo>> {
        fields
            .iter()
            .map(|field| {
                Ok(FieldInfo {
                    name: field.name,
                    ty: self.eval_type(field.ty)?,
                    vis: field.vis,
                    span: self.tcx.hir.expr(field.ty).span,
                })
            })
            .collect()
    }

    fn enum_info(&mut self, e: &crate::hir::Enum) -> EvalResult<EnumInfo> {
        let tcx = self.tcx;
        let repr = match e.repr {
            Some(repr) => {
                let span = tcx.hir.expr(repr).span;
                let ty = self.eval_type(repr)?;
                match tcx.kind(ty) {
                    TyKind::Int(int) => Some((int, ty, span)),
                    _ => {
                        return Err(self.error(
                            span,
                            format!(
                                "an enum's representation must be an integer type, not `{}`",
                                self.ty_str(ty)
                            ),
                            "",
                        ));
                    }
                }
            }
            None => None,
        };

        let mut variants: Vec<VariantInfo> = Vec::with_capacity(e.variants.len());
        let mut discr_spans: HashMap<BigInt, Span> = HashMap::new();
        let mut next = BigInt::zero();
        for variant in &e.variants {
            let (kind, fields) = match &variant.data {
                VariantData::Unit => (VariantKind::Unit, vec![]),
                VariantData::Tuple(tys) => {
                    let mut fields = Vec::with_capacity(tys.len());
                    for (i, &ty) in tys.iter().enumerate() {
                        let span = tcx.hir.expr(ty).span;
                        fields.push(FieldInfo {
                            name: crate::ast::Ident {
                                symbol: Symbol::new(&i.to_string()),
                                span,
                            },
                            ty: self.eval_type(ty)?,
                            vis: crate::hir::Visibility::Public,
                            span,
                        });
                    }
                    (VariantKind::Tuple, fields)
                }
                VariantData::Struct(fields) => (VariantKind::Struct, self.field_infos(fields)?),
            };
            let (discr, discr_span) = match variant.discriminant {
                Some(d) => {
                    let span = tcx.hir.expr(d).span;
                    match self.eval_expr(d, repr.map(|(_, ty, _)| ty))? {
                        Value::Int(_, n) => (n, span),
                        other => {
                            return Err(self.error(
                                span,
                                format!(
                                    "a discriminant must be an integer, not `{}`",
                                    self.value_str(&other)
                                ),
                                "",
                            ));
                        }
                    }
                }
                None => (next, variant.name.span),
            };
            if let Some(&prev) = discr_spans.get(&discr) {
                return Err(self.report(
                    Diag::error(format!(
                        "discriminant value `{discr}` assigned more than once"
                    ))
                    .code("E0081")
                    .primary(discr_span, format!("`{discr}` assigned here"))
                    .secondary(prev, format!("first assignment of `{discr}`")),
                ));
            }
            discr_spans.insert(discr.clone(), discr_span);
            next = &discr + 1;
            variants.push(VariantInfo {
                name: variant.name,
                kind,
                fields,
                discr,
            });
        }

        let repr = match repr {
            Some((int, ty, span)) => {
                let (min, max) = tcx.int_range(int);
                if let Some(v) = variants.iter().find(|v| v.discr < min || v.discr > max) {
                    return Err(self.report(
                        Diag::error(format!(
                            "discriminant `{}` of `{}` doesn't fit in `{}`",
                            v.discr,
                            v.name.symbol,
                            self.ty_str(ty)
                        ))
                        .primary(v.name.span, "")
                        .secondary(span, "the representation is chosen here"),
                    ));
                }
                int
            }
            None => self.smallest_repr(&variants),
        };
        Ok(EnumInfo { repr, variants })
    }

    /// The smallest of `u8`/`i8` up to `u128`/`i128` that holds every discriminant, or for
    /// huge ones, the exact width they need.
    fn smallest_repr(&self, variants: &[VariantInfo]) -> IntTy {
        let zero = BigInt::zero();
        let min = variants.iter().map(|v| &v.discr).min().unwrap_or(&zero);
        let max = variants.iter().map(|v| &v.discr).max().unwrap_or(&zero);
        let signed = min.is_negative();
        let make = |bits| {
            if signed {
                IntTy::signed(bits)
            } else {
                IntTy::unsigned(bits)
            }
        };
        for bits in [8, 16, 32, 64, 128] {
            let (lo, hi) = self.tcx.int_range(make(bits));
            if &lo <= min && max <= &hi {
                return make(bits);
            }
        }
        // `bits()` is the magnitude's width; a sign takes one more.
        let magnitude = min.bits().max(max.bits());
        let bits = magnitude + u64::from(signed);
        make(u16::try_from(bits).unwrap_or(IntTy::MAX_BITS))
    }
}
