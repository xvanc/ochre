//! The type checker: works out the type of everything in a function's body, and checks that
//! the types fit together.
//!
//! A function is checked once per [`Instance`]: a generic function's body for each set of
//! `<..>` and `const` arguments it's called with, after substituting them (Zig-style). A
//! function that isn't generic and captures nothing is checked whether it's called or not.
//!
//! Whatever has to be known while compiling is handed to the evaluator: type annotations,
//! array lengths, `const` arguments, `const { .. }` blocks, and expressions of types that only
//! exist while compiling, like `type`, `module`, and untyped literals. Their values go in
//! [`TypeckResults::consts`].
//!
//! # Literals and inference
//!
//! An integer literal is untyped (`{integer}`) until it meets a typed integer, as in the
//! evaluator. Where an untyped value has to live at run time without a type given, as in
//! `let mut i = 0;` or `if c { 1 } else { 2 }`, it gets an *inference variable*, which the
//! first typed integer it meets decides: `i < len` makes `i` a `usize`. A variable nothing
//! decides gets the default type, `i32` (or for a float, `f64`), as in Rust; so does a
//! `<..>` parameter only untyped literals could decide, as in `max(1, 2)`. These are the
//! only inference variables: everything else has its type worked out forward, helped by the
//! type the context expects.
//!
//! `let n = 4;` (no `mut`) doesn't need one: an untyped `let` is a compile-time constant, so
//! `[n]u8` works.

mod call;
mod deref;
mod exhaustive;
mod expr;
mod generics;
mod pat;
mod place;
#[cfg(test)]
mod tests;

use std::{
    cell::Cell,
    collections::{HashMap, HashSet},
    rc::Rc,
};

use crate::{
    diagnostics::{Diag, ErrorReported, Level},
    eval::{self, EvalResult, Evaluator, Value},
    hir::{DefKind, ExprId, ExprKind, PatId, PatKind, Res, StmtKind, Visibility, visit},
    span::Span,
    tcx::{FieldInfo, TyCtxt},
    ty::{ConstExpr, InferTy, Instance, Opaque, Ty, TyKind},
};

/// A pattern matching a union, written for one of its members: `.Timeout` for its
/// `IoError`, `5` for its `u8`.
#[derive(Clone, Copy, Debug)]
pub struct UnionPat {
    /// The member's variant of the union.
    pub index: u32,
    pub member: Ty,
    /// Whether the pattern is the member's type, as `IoError`, which matches any value of
    /// it. Otherwise the pattern is matched against the member's value.
    pub whole: bool,
}

/// What `pat as name` binds, where `pat` allows only some of a union's members.
#[derive(Clone, Copy, Debug)]
pub enum Narrow {
    /// One member (variant `index` of the union), as in `IoError as e`: its value, or a
    /// reference to it where the pattern looks through a reference.
    Member(u32, Ty),
    /// Some of the members, as in `IoError | ParseError as e`: the value, converted to the
    /// smaller union. (Only by value: a reference to the union is left as it is.)
    Union(Ty),
}

/// What checking a function instance found out.
#[derive(Debug, Default)]
pub struct TypeckResults {
    /// The type of each expression checked as run-time code.
    pub expr_tys: HashMap<ExprId, Ty>,
    /// The type of each local binding.
    pub local_tys: HashMap<PatId, Ty>,
    /// The values of expressions worked out while compiling: type expressions, `const`
    /// blocks, names of items, and untyped literals given their types.
    pub consts: HashMap<ExprId, Value>,
    /// The values of literal and path patterns, like `3` or `.Red`.
    pub pat_consts: HashMap<PatId, Value>,
    /// The patterns matching a union, each written for one of its members: which.
    pub union_pats: HashMap<PatId, UnionPat>,
    /// The `pat as name` patterns whose name binds less than the whole union matched, as
    /// `pat` allows only some of its members: what it binds.
    pub as_pats: HashMap<PatId, Narrow>,
    /// The values of locals known while compiling: the instance's captures, `<..>` and
    /// `const` parameters, and `let`s of untyped or compile-time-only values.
    pub comptime_locals: HashMap<PatId, Value>,
    /// Pointers converted implicitly to another pointer type (see [`FnCtxt::coerce`]): the
    /// type each becomes. Its `expr_tys` entry is the type before.
    pub coercions: HashMap<ExprId, Ty>,
    /// The function each call to a function or method calls.
    pub callees: HashMap<ExprId, Instance>,
    /// How each method call's receiver is passed. See [`Receiver`].
    pub receivers: HashMap<ExprId, Receiver>,
    /// Expressions read through `Deref` impls: the base of a field access or method call
    /// that found its field or method that way (`s.len()` for `s: Spanned<[]u8>`), or what
    /// `*` dereferences. The steps go from the expression's value to the place it's used
    /// as; references along the way are among them.
    pub autoderefs: HashMap<ExprId, Vec<Autoderef>>,
    /// Each `x.name` that's a field a trait gives `x`'s type (through references), and how
    /// it's reached; or an associated constant only a `dyn`'s vtable knows. (One known
    /// while compiling is in [`consts`](Self::consts).)
    pub trait_members: HashMap<ExprId, crate::tcx::TraitMember>,
    /// Instances this one calls that are checked separately because they're generic or
    /// capture something (they don't get checked unless something calls them), with where
    /// they're called.
    pub instances: Vec<(Instance, Span)>,
    /// In a function that only runs while compiling, the expressions that build a type (or
    /// a module, or the like) from locals only known as it runs, like `[n]t` after a loop
    /// works out `n`. They're built as the code runs (see [`Rvalue::Build`](crate::mir::Rvalue))
    /// rather than worked out while checking.
    pub built: HashSet<ExprId>,
    /// Each `if` whose condition is known while checking (see
    /// [`FnCtxt::known_while_checking`]), and whether it's `true`: only that branch is
    /// checked, and only it is in the MIR, as in Zig. So
    /// `if n == 0 { u8 } else { [2]Nested(n - 1) }` ends, and `if ARCH == .x86_64 { .. }` can
    /// hold code only that target has.
    pub pruned: HashMap<ExprId, bool>,
    /// In a function that only runs while compiling, the [opaque types](TyKind::Opaque)
    /// whose value is taken as each expression starts to run: where a type position in it
    /// uses a local only known as the code runs, as `let x: t = ..` does.
    pub snapshots: HashMap<ExprId, Vec<Opaque>>,
    /// The function only runs while compiling: its signature has a type like `type` or
    /// `module`. It's specialised on all its arguments (see
    /// [`Fn::instance_params`](crate::hir::Fn::instance_params)), and only the instance
    /// that is has its body checked.
    pub comptime_only: bool,
    /// The types of the parameters passed at run time (those that aren't `const`), in
    /// order.
    pub param_tys: Vec<Ty>,
    /// The return type. `None` only if the signature had an error.
    pub ret_ty: Option<Ty>,
}

/// A step from a place to the one it leads to: see [`TypeckResults::autoderefs`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Autoderef {
    /// Through a reference.
    Ref,
    /// Through `method`, `deref` of a `Deref` impl (or `deref_mut` of a `DerefMut` impl,
    /// where the place is changed), called with a reference to the place: it returns
    /// `ret`, a reference to the place it leads to.
    Overloaded { method: Instance, ret: Ty },
}

/// How a method call's receiver becomes the method's `self`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Receiver {
    /// As it is.
    Value,
    /// Its address taken, for `&self` or `&mut self`.
    Ref(crate::ast::Mutability),
    /// Read through the reference it is, for `self`.
    Deref,
}

/// An inference variable's state.
#[derive(Clone, Debug)]
enum Var {
    /// Not decided yet. `float` is whether it must be a float type.
    Unknown { float: bool },
    /// Decided: the same as this type (which may be another variable).
    Known(Ty),
}

/// What `break`s to a loop or labeled block give it.
struct BreakCtx {
    /// The type the loop's context wants, if it's known.
    expected: Option<Ty>,
    /// The type of the values broken with so far, if any break has one.
    ty: Option<Ty>,
    /// Whether anything breaks to it at all.
    broken: bool,
}

pub(crate) struct FnCtxt<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    inst: Instance,
    r: TypeckResults,
    ret: Ty,
    vars: Vec<Var>,
    breaks: HashMap<ExprId, BreakCtx>,
    /// Untyped expressions given types that are, or contain, inference variables: their
    /// values are checked against the types once the variables are decided.
    pending: Vec<(ExprId, Ty)>,
    /// Locals declared without a value, which may be given one later even without `mut`.
    deferred_init: HashSet<PatId>,
    /// Every `match`, with its scrutinee's type, to check for exhaustiveness at the end.
    matches: Vec<(ExprId, Ty)>,
    /// Patterns that must match every value: of `let`s, parameters, and `for` loops, with
    /// the types they match and what they're in.
    irrefutable: Vec<(PatId, Ty, &'static str)>,
    /// For a generic instance, or one that captures values, where it's used: each error
    /// notes it, as the mistake may only be in this instance.
    used_at: Option<Span>,
    /// The expressions being checked, innermost last: a snapshot of an opaque type is taken
    /// as the innermost starts to run (see [`TypeckResults::snapshots`]).
    checking: Vec<ExprId>,
    /// Heads naming what's built, as `A` in `A { .. }` or `A()`: checked with what the
    /// whole is wanted as, which finds `.Name`'s enum, but a struct with no fields there is
    /// the type, not its value.
    heads: HashSet<ExprId>,
    /// Arguments of calls being checked that have been checked already, with their types,
    /// as their types say what's called: in `Trait.method(x)`, which type's impl, and
    /// with impls of `From<u8>` and `From<u16>`, which of those. The call's check takes
    /// them out.
    prechecked: HashMap<ExprId, Ty>,
    /// The calls a `?` was lowered to, `Try.branch(x)` and `FromResidual.from_residual(r)`,
    /// each with the `?` expression, so their errors can be about the `?`.
    try_calls: HashMap<ExprId, ExprId>,
    /// Whether something checked has an error, already reported: then there are no
    /// results. Counting errors isn't enough, as one a query reported before, like the
    /// failure of a type in the signature worked out for a call of it, isn't reported again.
    failed: Cell<bool>,
}

/// Type-checks `inst`, a function instance, used at `span`. Called by [`TyCtxt::typeck`].
pub fn typeck(
    tcx: &TyCtxt<'_>,
    inst: &Instance,
    span: Span,
) -> Result<TypeckResults, ErrorReported> {
    let errors_before = tcx.dcx.count(Level::Error);
    let mut fcx = FnCtxt {
        tcx,
        inst: inst.clone(),
        r: TypeckResults::default(),
        ret: tcx.types.unit,
        vars: vec![],
        breaks: HashMap::new(),
        pending: vec![],
        deferred_init: HashSet::new(),
        matches: vec![],
        irrefutable: vec![],
        // Code worked out on its own is part of the definition it's in, which is checked
        // once for all.
        used_at: (inst.expr.is_none()
            && (!inst.captures.is_empty() || !inst.generics.is_empty() || inst.self_ty.is_some()))
        .then_some(span),
        checking: vec![],
        heads: HashSet::new(),
        prechecked: HashMap::new(),
        try_calls: HashMap::new(),
        failed: Cell::new(false),
    };

    // What the instance knows while compiling.
    let captures = tcx.instance_captures(inst);
    fcx.r
        .comptime_locals
        .extend(captures.iter().copied().zip(inst.captures.iter().cloned()));
    for (&pat, value) in &fcx.r.comptime_locals {
        fcx.r.local_tys.insert(pat, tcx.type_of_value(value));
    }
    if let Some(c) = inst.expr {
        fcx.check_const_body_expecting(c.expr, c.expected);
        return fcx.finish(errors_before);
    }
    let f = match &tcx.hir.def(inst.def).kind {
        DefKind::Fn(f) => f,
        kind => {
            let (body, ty) = kind
                .const_body()
                .expect("only functions and code run while compiling are type-checked");
            if ty.is_none() && matches!(kind, DefKind::AssocConst { .. }) {
                // `const N = 1;` in an impl: the trait's item's type.
                let Ok(declared) = crate::eval::assoc_const_ty(tcx, inst) else {
                    return Err(ErrorReported);
                };
                fcx.check_const_body_expecting(body, Some(declared));
            } else {
                fcx.check_const_body(body, ty);
            }
            return fcx.finish(errors_before);
        }
    };
    // The parameters the instance gives values to: its `<..>` and `const` ones, and for one
    // specialised on all its arguments, the rest. A pattern other than a name is matched.
    let mut patterns = vec![];
    for (param, value) in f
        .instance_params(inst.generics.len())
        .zip(inst.generics.iter())
    {
        match tcx.hir.pat(param.pat).kind {
            PatKind::Binding { .. } => {
                fcx.r.comptime_locals.insert(param.pat, value.clone());
            }
            _ => patterns.push((param.pat, value.clone())),
        }
    }
    for (pat, value) in patterns {
        let bindings = fcx.eval(|ev| ev.param_bindings(pat, value))?;
        fcx.r.comptime_locals.extend(bindings);
    }
    for (&pat, value) in &fcx.r.comptime_locals {
        fcx.r.local_tys.insert(pat, tcx.type_of_value(value));
    }

    // The signature, in the instance's frame.
    let mut param_tys = Vec::with_capacity(f.params.len());
    for param in &f.params {
        let ty = fcx.eval_type(param.ty);
        param_tys.push(ty);
    }
    fcx.ret = match f.ret {
        Some(ret) => fcx.eval_type(ret),
        None => tcx.types.unit,
    };
    if fcx.has_failed(errors_before) {
        return Err(ErrorReported);
    }
    let runtime: HashSet<PatId> = f
        .runtime_params(inst.generics.len())
        .map(|p| p.pat)
        .collect();
    let runtime_params: Vec<_> = f
        .params
        .iter()
        .zip(&param_tys)
        .filter(|(p, _)| runtime.contains(&p.pat))
        .collect();
    fcx.r.param_tys = runtime_params.iter().map(|&(_, &t)| t).collect();
    fcx.r.ret_ty = Some(fcx.ret);
    // A function whose signature only exists while compiling is specialised on all its
    // arguments: its body is checked once they're all known.
    let non_const = f.params.iter().zip(&param_tys).filter(|(p, _)| !p.is_const);
    if non_const.clone().any(|(_, &t)| fcx.is_comptime_only(t)) || fcx.is_comptime_only(fcx.ret) {
        fcx.r.comptime_only = true;
        if !runtime_params.is_empty() {
            return Ok(fcx.r);
        }
    }

    for &(param, &ty) in &runtime_params {
        fcx.check_pat_irrefutable(param.pat, ty, "function parameter");
    }
    let body = f.body.expect("only functions with bodies are type-checked");
    let ret = fcx.ret;
    let body_ty = fcx.check_expr(body, Some(ret));
    fcx.coerce_or_report(body, body_ty, ret);
    fcx.finish(errors_before)
}

impl<'a, 'tcx> FnCtxt<'a, 'tcx> {
    /// Checks `body`, code that runs while compiling but isn't a function: a global's
    /// initializer, an associated constant's value, or a `const` block, with `ty` its
    /// declared type, if it has one. It's checked as the body of a function that only runs
    /// while compiling, with no parameters, returning its value.
    fn check_const_body(&mut self, body: ExprId, ty: Option<ExprId>) {
        let declared = ty.map(|ty| self.eval_type(ty));
        self.check_const_body_expecting(body, declared);
    }

    /// Like [`check_const_body`](Self::check_const_body), with the type it must have, if
    /// any, already worked out: for a [`ConstExpr`], what the code around it wants.
    fn check_const_body_expecting(&mut self, body: ExprId, declared: Option<Ty>) {
        self.r.comptime_only = true;
        self.ret = declared.unwrap_or(self.tcx.types.unit);
        let body_ty = self.check_expr(body, declared);
        let ret = match declared {
            Some(ret) => {
                self.coerce_or_report(body, body_ty, ret);
                ret
            }
            None => body_ty,
        };
        self.r.ret_ty = Some(ret);
    }

    /// Ends the check: decides what's left undecided, and checks `match`es are exhaustive.
    /// An error since `errors_before`, or one met again (see [`failed`](Self::failed)),
    /// means there are no results.
    fn finish(mut self, errors_before: usize) -> Result<TypeckResults, ErrorReported> {
        self.writeback();
        if let Some(ret) = self.r.ret_ty {
            self.r.ret_ty = Some(self.resolve(ret));
        }
        if self.has_failed(errors_before) {
            return Err(ErrorReported);
        }
        self.check_exhaustiveness();
        if self.has_failed(errors_before) {
            return Err(ErrorReported);
        }
        Ok(self.r)
    }

    fn emit(&self, mut diag: Diag) {
        if let Some(span) = self.used_at {
            diag = diag.span_note(
                span,
                format!("in `{}`, used here", self.tcx.instance_name(&self.inst)),
            );
        }
        self.tcx.dcx.emit(diag);
    }

    /// Whether something with the visibility `vis`, declared at `decl` and used at `span`,
    /// is visible from the code being checked; if not, reports it. `what` describes it, as
    /// in "field `x` of `Point`".
    fn check_visible(
        &self,
        vis: Visibility,
        code: &'static str,
        what: impl FnOnce() -> String,
        span: Span,
        decl: Span,
    ) -> bool {
        match vis {
            Visibility::Restricted(scope) if !self.tcx.is_inside(self.inst.def, scope) => {
                self.emit(self.tcx.private_diag(code, what(), span, decl, scope));
                false
            }
            _ => true,
        }
    }

    /// Whether every field of the tuple struct `ty`, built or matched positionally at
    /// `span`, is visible here; if not, reports the first that isn't.
    fn check_tuple_fields_visible(&self, ty: Ty, fields: &[FieldInfo], span: Span) -> bool {
        match fields
            .iter()
            .find(|f| !self.tcx.is_visible(f.vis, self.inst.def))
        {
            Some(f) => {
                let what = || format!("field `{}` of `{}`", f.name.symbol, self.ty_str(ty));
                self.check_visible(f.vis, "E0451", what, span, f.name.span)
            }
            None => true,
        }
    }

    fn ty_str(&self, ty: Ty) -> String {
        self.tcx.ty_to_string(self.resolve(ty))
    }

    fn span(&self, id: ExprId) -> Span {
        self.tcx.hir.expr(id).span
    }

    /// The type of something with an error, already reported, which fails the check.
    fn error_ty(&self) -> Ty {
        self.failed.set(true);
        self.tcx.intern(TyKind::Error)
    }

    /// Whether the check has failed since `errors_before` errors had been reported.
    fn has_failed(&self, errors_before: usize) -> bool {
        self.failed.get() || self.tcx.dcx.count(Level::Error) > errors_before
    }

    /// E0308: `found` where `expected` was needed.
    fn mismatch(&self, span: Span, expected: Ty, found: Ty) {
        let (expected_str, found_str) = (self.ty_str(expected), self.ty_str(found));
        let mut diag = Diag::error("mismatched types").code("E0308").primary(
            span,
            format!("expected `{expected_str}`, found `{found_str}`"),
        );
        // Two uses of a `mut` local holding a type: they look the same but aren't.
        if expected_str == found_str
            && let TyKind::Opaque(Opaque::Expr(id)) = self.kind(expected)
        {
            let help = match self.tcx.hir.expr(id).kind {
                ExprKind::Name(..) => {
                    format!("to use one type in several places, name it: `let T = {expected_str};`")
                }
                _ => "to use one type in several places, name it with a `let` (without `mut`)"
                    .to_string(),
            };
            diag = diag
                .secondary(self.span(id), "this is a type of its own")
                .note("each use of a local that may change gives a type of its own, as it may hold another by then")
                .help(help);
        }
        // Into a pattern type from its base type: only checked as the code runs.
        let tcx = self.tcx;
        if let TyKind::Pattern(base, _) = self.kind(expected)
            && tcx.pattern_base(self.resolve(found)) == base
        {
            diag = diag.help(format!(
                "convert it with `as ({expected_str})`, which checks the value as the code runs"
            ));
        }
        // Into a union: which types it takes.
        if let Some(members) = tcx.union_members(self.resolve(expected)) {
            let names: Vec<_> = members
                .iter()
                .map(|&m| format!("`{}`", self.ty_str(m)))
                .collect();
            diag = diag.note(format!(
                "a `{expected_str}` is made from a value of one of its members, {}, or a union of some of them",
                names.join(", ")
            ));
        }
        self.emit(diag);
    }

    // -----------------------------------------------------------------------------------------
    // Inference variables
    // -----------------------------------------------------------------------------------------

    fn new_var(&mut self, float: bool) -> Ty {
        let index = self.vars.len() as u32;
        self.vars.push(Var::Unknown { float });
        let infer = if float {
            InferTy::Float(index)
        } else {
            InferTy::Int(index)
        };
        self.tcx.intern(TyKind::Infer(infer))
    }

    /// `ty`, or if it's a decided variable, what it was decided to be.
    fn shallow(&self, mut ty: Ty) -> Ty {
        while let TyKind::Infer(InferTy::Int(v) | InferTy::Float(v)) = self.tcx.kind(ty) {
            match &self.vars[v as usize] {
                Var::Known(t) => ty = *t,
                Var::Unknown { .. } => break,
            }
        }
        ty
    }

    /// The kind of `ty`, looking through decided variables.
    fn kind(&self, ty: Ty) -> TyKind {
        self.tcx.kind(self.shallow(ty))
    }

    /// `ty` with every decided variable in it replaced by what it was decided to be.
    fn resolve(&self, ty: Ty) -> Ty {
        let ty = self.shallow(ty);
        let tcx = self.tcx;
        match tcx.kind(ty) {
            TyKind::Tuple(tys) => tcx.intern(TyKind::Tuple(
                tys.iter().map(|&t| self.resolve(t)).collect(),
            )),
            TyKind::Ref(m, t) => tcx.intern(TyKind::Ref(m, self.resolve(t))),
            TyKind::Ptr(m, t) => tcx.intern(TyKind::Ptr(m, self.resolve(t))),
            TyKind::Slice(t) => tcx.intern(TyKind::Slice(self.resolve(t))),
            TyKind::Array(t, n) => tcx.intern(TyKind::Array(self.resolve(t), n)),
            TyKind::Range(t) => tcx.intern(TyKind::Range(self.resolve(t))),
            _ => ty,
        }
    }

    /// The undecided variables in `ty`.
    fn unknown_vars(&self, ty: Ty, out: &mut Vec<u32>) {
        match self.kind(ty) {
            TyKind::Infer(InferTy::Int(v) | InferTy::Float(v)) => out.push(v),
            TyKind::Tuple(tys) => tys.iter().for_each(|&t| self.unknown_vars(t, out)),
            TyKind::Ref(_, t)
            | TyKind::Ptr(_, t)
            | TyKind::Slice(t)
            | TyKind::Array(t, _)
            | TyKind::Range(t) => self.unknown_vars(t, out),
            _ => {}
        }
    }

    /// Whether `ty` is or contains the error type.
    fn has_error(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Error => true,
            TyKind::Tuple(tys) => tys.iter().any(|&t| self.has_error(t)),
            TyKind::Ref(_, t)
            | TyKind::Ptr(_, t)
            | TyKind::Slice(t)
            | TyKind::Array(t, _)
            | TyKind::Range(t) => self.has_error(t),
            _ => false,
        }
    }

    fn has_vars(&self, ty: Ty) -> bool {
        let mut vars = vec![];
        self.unknown_vars(ty, &mut vars);
        !vars.is_empty()
    }

    /// Makes `a` and `b` the same type, deciding variables as needed. An integer variable
    /// may become a float type, as an integer literal may; a float variable can't become
    /// an integer type.
    fn unify(&mut self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.shallow(a), self.shallow(b));
        if a == b {
            return true;
        }
        let tcx = self.tcx;
        match (tcx.kind(a), tcx.kind(b)) {
            (TyKind::Error, _) | (_, TyKind::Error) => true,
            (TyKind::Infer(va), TyKind::Infer(vb)) => {
                // An integer variable joins a float one, not the other way around.
                let (from, to) = match (va, vb) {
                    (InferTy::Int(v), _) => (v, b),
                    (_, InferTy::Int(v)) => (v, a),
                    (InferTy::Float(v), _) => (v, b),
                };
                self.vars[from as usize] = Var::Known(to);
                true
            }
            (TyKind::Infer(v), other) | (other, TyKind::Infer(v)) => {
                let target = if matches!(tcx.kind(a), TyKind::Infer(_)) {
                    b
                } else {
                    a
                };
                let fits = matches!(
                    (v, &other),
                    (InferTy::Int(_), TyKind::Int(_) | TyKind::Float(_))
                        | (InferTy::Float(_), TyKind::Float(_))
                );
                if fits {
                    let (InferTy::Int(v) | InferTy::Float(v)) = v;
                    self.vars[v as usize] = Var::Known(target);
                }
                fits
            }
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys.iter()).all(|(&x, &y)| self.unify(x, y))
            }
            (TyKind::Ref(m, x), TyKind::Ref(n, y)) | (TyKind::Ptr(m, x), TyKind::Ptr(n, y)) => {
                m == n && self.unify(x, y)
            }
            (TyKind::Slice(x), TyKind::Slice(y)) | (TyKind::Range(x), TyKind::Range(y)) => {
                self.unify(x, y)
            }
            (TyKind::Array(x, n), TyKind::Array(y, m)) => n == m && self.unify(x, y),
            _ => false,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Kinds of types
    // -----------------------------------------------------------------------------------------

    /// Whether `ty` is or contains an untyped literal's type.
    fn is_untyped(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::UntypedInt | TyKind::UntypedFloat => true,
            TyKind::Tuple(tys) => tys.iter().any(|&t| self.is_untyped(t)),
            TyKind::Array(t, _) | TyKind::Range(t) => self.is_untyped(t),
            _ => false,
        }
    }

    /// Whether values of `ty` only exist while compiling.
    fn is_comptime_only(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Type
            | TyKind::Trait
            | TyKind::Module
            | TyKind::Builtin
            | TyKind::UntypedInt
            | TyKind::UntypedFloat => true,
            TyKind::Tuple(tys) => tys.iter().any(|&t| self.is_comptime_only(t)),
            TyKind::Array(t, _) | TyKind::Range(t) => self.is_comptime_only(t),
            _ => false,
        }
    }

    /// `ty` with each untyped literal type in it replaced by a new inference variable: the
    /// type an untyped value gets when it has to be kept at run time.
    fn runtime_ty(&mut self, ty: Ty) -> Ty {
        let tcx = self.tcx;
        let ty = self.shallow(ty);
        match tcx.kind(ty) {
            TyKind::UntypedInt => self.new_var(false),
            TyKind::UntypedFloat => self.new_var(true),
            TyKind::Tuple(tys) => {
                let tys = tys.iter().map(|&t| self.runtime_ty(t)).collect();
                tcx.intern(TyKind::Tuple(tys))
            }
            TyKind::Array(t, n) => {
                let t = self.runtime_ty(t);
                tcx.intern(TyKind::Array(t, n))
            }
            TyKind::Range(t) => {
                let t = self.runtime_ty(t);
                tcx.intern(TyKind::Range(t))
            }
            _ => ty,
        }
    }

    /// `ty` with each untyped literal type and undecided variable in it given its default
    /// type, `i32` for an integer and `f64` for a float, as when nothing else decides it.
    fn default_ty(&mut self, ty: Ty) -> Ty {
        let tcx = self.tcx;
        let ty = self.shallow(ty);
        let i32 = tcx.intern(TyKind::Int(crate::hir::IntTy::signed(32)));
        let f64 = tcx.intern(TyKind::Float(crate::hir::FloatTy::F64));
        match tcx.kind(ty) {
            TyKind::UntypedInt => i32,
            TyKind::UntypedFloat => f64,
            TyKind::Infer(InferTy::Int(v)) => {
                self.vars[v as usize] = Var::Known(i32);
                i32
            }
            TyKind::Infer(InferTy::Float(v)) => {
                self.vars[v as usize] = Var::Known(f64);
                f64
            }
            TyKind::Tuple(tys) => {
                let tys = tys.iter().map(|&t| self.default_ty(t)).collect();
                tcx.intern(TyKind::Tuple(tys))
            }
            TyKind::Array(t, n) => {
                let t = self.default_ty(t);
                tcx.intern(TyKind::Array(t, n))
            }
            TyKind::Range(t) => {
                let t = self.default_ty(t);
                tcx.intern(TyKind::Range(t))
            }
            _ => ty,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Coercion
    // -----------------------------------------------------------------------------------------

    /// Converts the value of `id`, of type `from`, to `to` where that's implicit:
    ///
    /// - an untyped literal to a type it fits;
    /// - `!` to anything;
    /// - `&mut T` to `&T`, a reference to a raw pointer, `*mut T` to `*T`, and a pointer to
    ///   an array to a pointer to a slice;
    /// - a function to a pointer to it, `fn(..): R`, if the signatures match;
    /// - a tuple of types to `type`;
    /// - a struct type with no fields to its value, as `OutOfMemory` where one is wanted.
    ///
    /// Otherwise the types must be the same, which may decide inference variables. Returns
    /// whether it worked; an error has been reported only if the untyped value didn't fit.
    fn coerce(&mut self, id: ExprId, from: Ty, to: Ty) -> bool {
        let tcx = self.tcx;
        let (from, to) = (self.shallow(from), self.shallow(to));
        if from == to {
            return true;
        }
        match (tcx.kind(from), tcx.kind(to)) {
            (TyKind::Error, _) | (_, TyKind::Error) | (TyKind::Never, _) => return true,
            (TyKind::Tuple(tys), TyKind::Type) if !tys.is_empty() => {
                return tys.iter().all(|&t| self.shallow(t) == tcx.types.type_);
            }
            _ => {}
        }
        // A struct with no fields, named where its value is wanted: `OutOfMemory` is the
        // type, but as a `OutOfMemory` (or a union with it), it's the one value.
        if from == tcx.types.type_
            && let Some(&Value::Type(ty)) = self.r.consts.get(&id)
            && let Some(ty) = tcx.unit_value_for(ty, self.resolve(to))
        {
            self.r.consts.insert(id, Value::Struct(ty, vec![]));
            self.r.expr_tys.insert(id, ty);
            if ty != to {
                self.r.coercions.insert(id, to);
            }
            return true;
        }
        // A pattern type to its base type, or to a pattern type with all its values.
        if let TyKind::Pattern(base, _) = tcx.kind(from)
            && !matches!(tcx.kind(to), TyKind::Infer(_))
            && (tcx.pattern_within(from, to) || base == to)
        {
            self.r.coercions.insert(id, to);
            return true;
        }
        // A literal of the base type to a pattern type, checked now.
        if let TyKind::Pattern(base, _) = tcx.kind(to)
            && from == base
            && matches!(tcx.hir.expr(id).kind, ExprKind::Literal(_))
        {
            let span = self.span(id);
            if let Ok(value) = self.const_value(id)
                && let Ok(value) = self.eval(|ev| ev.check_pattern(value, to, span))
            {
                self.r.consts.insert(id, value);
                self.r.expr_tys.insert(id, to);
            }
            return true;
        }
        // A tuple written out with untyped elements and some known only as the code runs,
        // as `(n, 1)`: each element is converted on its own.
        if self.is_untyped(from)
            && !self.is_constant(id)
            && let ExprKind::Tuple(elems) = &tcx.hir.expr(id).kind
            && let (TyKind::Tuple(froms), TyKind::Tuple(tos)) = (tcx.kind(from), tcx.kind(to))
            && froms.len() == elems.len()
            && tos.len() == elems.len()
        {
            let elems = elems.clone();
            let mut ok = true;
            for ((&e, &f), &t) in elems.iter().zip(froms.iter()).zip(tos.iter()) {
                ok &= self.coerce(e, f, t);
            }
            if ok {
                self.r.expr_tys.insert(id, to);
            }
            return ok;
        }
        // A constant without a type yet, into a union: into the one member it fits, then
        // the union.
        if self.is_untyped(from)
            && let Some(members) = tcx.union_members(to)
        {
            let fits: Vec<Ty> = members
                .into_iter()
                .filter(|&m| self.untyped_fits(from, m))
                .collect();
            match fits.as_slice() {
                [] => return false,
                [member] => {
                    let _ = self.coerce_const(id, *member);
                    self.r.coercions.insert(id, to);
                }
                // A number is reported by the evaluator, which shows how to convert it.
                _ if matches!(tcx.kind(from), TyKind::UntypedInt | TyKind::UntypedFloat) => {
                    let _ = self.coerce_const(id, to);
                }
                many => {
                    let mut names: Vec<_> = many
                        .iter()
                        .map(|&m| format!("`{}`", self.ty_str(m)))
                        .collect();
                    let last = names.pop().expect("more than one");
                    // At the value itself, as `(1, 2)` at the end of a block.
                    let span = match self.untyped_leaves(id).as_slice() {
                        [leaf] => self.span(*leaf),
                        _ => self.span(id),
                    };
                    self.emit(
                        Diag::error(format!(
                            "can't tell which member of `{}` this is",
                            self.ty_str(to)
                        ))
                        .primary(
                            span,
                            format!("this could be {} or {last}", names.join(", ")),
                        )
                        .help(format!(
                            "give it one of their types first, as in `let x: {} = ..`",
                            self.ty_str(many[0])
                        )),
                    );
                }
            }
            return true;
        }
        if self.is_untyped(from) {
            if !self.untyped_fits(from, to) {
                return false;
            }
            if self.has_vars(to) {
                self.pending.push((id, to));
            } else {
                let _ = self.coerce_const(id, to);
            }
            return true;
        }
        if let Some(ok) = self.coerce_ptr(from, to, self.span(id)) {
            if ok {
                self.r.coercions.insert(id, to);
            }
            return ok;
        }
        // A function to a pointer to it, if the signatures match.
        if let (TyKind::FnDef(inst), TyKind::FnPtr(_)) = (tcx.kind(from), tcx.kind(to)) {
            let ok = tcx
                .fn_ptr_ty(&inst)
                .ok()
                .flatten()
                .is_some_and(|ptr| self.unify(ptr, to));
            if ok {
                self.r.coercions.insert(id, to);
            }
            return ok;
        }
        // Into a union: a member's value, or a smaller union's. A number whose type isn't
        // settled yet takes the one number type among the members.
        if tcx.union_members(to).is_some() {
            if tcx.converts_into_union(from, to) {
                self.r.coercions.insert(id, to);
                return true;
            }
            if let TyKind::Infer(InferTy::Int(_) | InferTy::Float(_)) = tcx.kind(from) {
                let untyped = match tcx.kind(from) {
                    TyKind::Infer(InferTy::Int(_)) => tcx.types.untyped_int,
                    _ => tcx.types.untyped_float,
                };
                if let [member] = tcx.union_literal_members(to, untyped).as_slice()
                    && self.unify(from, *member)
                {
                    self.r.coercions.insert(id, to);
                    return true;
                }
            }
        }
        self.unify(from, to)
    }

    /// `ty`, the type of `id`, or if it's a pattern type, its base type, which `id` is
    /// converted to: operators work on that, so `x + 1` is of the base type even where `x`
    /// is narrowed.
    fn convert_to_base(&mut self, id: ExprId, ty: Ty) -> Ty {
        let ty = self.shallow(ty);
        let base = self.tcx.pattern_base(ty);
        if base != ty {
            self.r.coercions.insert(id, base);
        }
        base
    }

    /// Like [`coerce`](Self::coerce), but reports a mismatch.
    fn coerce_or_report(&mut self, id: ExprId, from: Ty, to: Ty) -> bool {
        if self.coerce(id, from, to) {
            return true;
        }
        let tcx = self.tcx;
        if self.shallow(from) == tcx.types.type_
            && let Some(&Value::Type(ty)) = self.r.consts.get(&self.blame_expr(id))
            && tcx.is_unit_struct(ty)
        {
            let name = self.ty_str(ty);
            self.emit(
                Diag::error("mismatched types")
                    .code("E0308")
                    .primary(self.blame_span(id), format!("expected `{}`, found the type `{name}`", self.ty_str(to)))
                    .note(format!("`{name}` has no fields, so it stands for its value, but only where that type (or a union with it) is wanted")),
            );
            self.poison(to);
            return false;
        }
        self.mismatch(self.blame_span(id), to, from);
        self.poison(from);
        self.poison(to);
        false
    }

    /// Decides the undecided variables in `ty`, which a mistake has been reported about,
    /// as the error type, so they aren't reported again as undecided.
    fn poison(&mut self, ty: Ty) {
        let mut vars = vec![];
        self.unknown_vars(ty, &mut vars);
        let error = self.error_ty();
        for v in vars {
            self.vars[v as usize] = Var::Known(error);
        }
    }

    /// Where to point for a mistake in the value of `id`: for a block, at the expression
    /// it ends with.
    fn blame_span(&self, id: ExprId) -> Span {
        self.span(self.blame_expr(id))
    }

    /// The expression to blame for a mistake in the value of `id`: for a block, the
    /// expression it ends with.
    fn blame_expr(&self, id: ExprId) -> ExprId {
        let hir = self.tcx.hir;
        match &hir.expr(id).kind {
            ExprKind::Block(block, None) => match block.stmts.last().map(|s| &s.kind) {
                Some(StmtKind::Expr(tail)) => self.blame_expr(*tail),
                _ => id,
            },
            _ => id,
        }
    }

    /// Checks `id`, expecting `to`, and coerces it to `to`.
    fn check_coerce(&mut self, id: ExprId, to: Ty) -> Ty {
        let ty = self.check_expr(id, Some(to));
        self.coerce_or_report(id, ty, to);
        to
    }

    /// Whether an untyped value of type `from` can become a `to`, deciding variables in `to`
    /// as needed: an untyped float makes an integer variable a float one.
    fn untyped_fits(&mut self, from: Ty, to: Ty) -> bool {
        let tcx = self.tcx;
        let (from, to) = (self.shallow(from), self.shallow(to));
        match (tcx.kind(from), tcx.kind(to)) {
            (_, TyKind::Error) => true,
            (TyKind::UntypedInt, TyKind::Int(_) | TyKind::Float(_) | TyKind::Infer(_)) => true,
            (TyKind::UntypedInt, TyKind::Pattern(base, _)) => {
                matches!(tcx.kind(base), TyKind::Int(_))
            }
            (TyKind::UntypedFloat, TyKind::Float(_) | TyKind::Infer(InferTy::Float(_))) => true,
            // Into a union with a number type among its members: which one is worked out
            // with the value (and if that can't tell, reported there).
            (TyKind::UntypedInt | TyKind::UntypedFloat, TyKind::Adt(_))
                if tcx.union_members(to).is_some() =>
            {
                !tcx.union_literal_members(to, from).is_empty()
            }
            (TyKind::UntypedFloat, TyKind::Infer(InferTy::Int(v))) => {
                let float = self.new_var(true);
                self.vars[v as usize] = Var::Known(float);
                true
            }
            (TyKind::UntypedInt, TyKind::UntypedFloat) => true,
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) if xs.len() == ys.len() => xs
                .iter()
                .zip(ys.iter())
                .all(|(&x, &y)| self.untyped_fits(x, y)),
            (TyKind::Array(x, n), TyKind::Array(y, m)) => n == m && self.untyped_fits(x, y),
            (TyKind::Range(x), TyKind::Range(y)) => self.untyped_fits(x, y),
            _ => from == to || self.unify(from, to),
        }
    }

    /// The implicit pointer conversions, if `from` and `to` are both pointers: `Some` of
    /// whether `from` converts to `to`. A pointer to a value whose type doesn't implement
    /// the trait of the `dyn` wanted is reported here, at `span`.
    fn coerce_ptr(&mut self, from: Ty, to: Ty, span: Span) -> Option<bool> {
        let tcx = self.tcx;
        let (from_m, from_pointee, from_ref) = match tcx.kind(from) {
            TyKind::Ref(m, p) => (m, p, true),
            TyKind::Ptr(m, p) => (m, p, false),
            _ => return None,
        };
        let (to_m, to_pointee, to_ref) = match tcx.kind(to) {
            TyKind::Ref(m, p) => (m, p, true),
            TyKind::Ptr(m, p) => (m, p, false),
            _ => return None,
        };
        use crate::ast::Mutability;
        if (to_ref && !from_ref) || (to_m == Mutability::Mut && from_m == Mutability::Const) {
            return Some(false);
        }
        if self.unify(from_pointee, to_pointee) {
            return Some(true);
        }
        Some(match (self.kind(from_pointee), self.kind(to_pointee)) {
            (TyKind::Array(a, _), TyKind::Slice(b)) => self.unify(a, b),
            // Read-only, a pattern type's value is its base type's.
            (TyKind::Pattern(base, _), _) if to_m == Mutability::Const => {
                self.unify(base, to_pointee)
            }
            // A `dyn Sub` to a `dyn Super`.
            (TyKind::Dyn(_), TyKind::Dyn(_)) => self.unsizes_to_dyn(from_pointee, to_pointee, span),
            (_, TyKind::Dyn(tr)) if self.can_be_dyn(from_pointee) => {
                let ty = self.resolve(from_pointee);
                if !self.tcx.implements(ty, &tr, span).unwrap_or(true) {
                    self.not_implemented(ty, &tr, from, to, span);
                }
                true
            }
            _ => false,
        })
    }

    /// Whether a pointer to a `ty` can become one to a `dyn Trait`: if it's known, and
    /// sized, as the pointer has no room for both its length and a vtable.
    fn can_be_dyn(&self, ty: Ty) -> bool {
        let ty = self.resolve(ty);
        !self.has_vars(ty)
            && !self.is_untyped(ty)
            && !self.tcx.is_unsized(ty)
            && !self.is_comptime_only(ty)
    }

    /// Whether a pointer to a `from` becomes one to a `to` by pointing at a vtable too:
    /// `to` is `dyn Trait`, and `from` implements `Trait`, or is a `dyn` of a trait with
    /// `Trait` among its supertraits.
    fn unsizes_to_dyn(&self, from: Ty, to: Ty, span: Span) -> bool {
        let from = self.resolve(from);
        match (self.tcx.kind(from), self.tcx.kind(to)) {
            // And what `to` says its constants are, it must say too.
            (TyKind::Dyn(a), TyKind::Dyn(b)) => {
                self.tcx.upcast_path(&a, &b, from).is_some()
                    && self.tcx.implements(from, &b, span).unwrap_or(true)
            }
            (_, TyKind::Dyn(tr)) => {
                self.can_be_dyn(from) && self.tcx.implements(from, &tr, span).unwrap_or(true)
            }
            _ => false,
        }
    }

    /// Reports that a pointer of type `from` can't become a `to`, a pointer to a `dyn tr`,
    /// as `ty` doesn't implement `tr`.
    fn not_implemented(&self, ty: Ty, tr: &Instance, from: Ty, to: Ty, span: Span) {
        let (ty, tr) = (self.ty_str(ty), self.tcx.instance_name(tr));
        self.emit(
            Diag::error(format!("the trait bound `{ty}: {tr}` is not satisfied"))
                .code("E0277")
                .primary(span, format!("`{ty}` doesn't implement `{tr}`"))
                .note(format!(
                    "a `{}` becomes a `{}` only if `{ty}` implements `{tr}`",
                    self.ty_str(from),
                    self.ty_str(to)
                )),
        );
    }

    /// Gives the untyped value of `id` the type `to`, which has no variables: it's worked
    /// out and checked to fit. A block, `if`, or `match` is given the type at the values it
    /// ends with, as they may be all of it that's known while compiling.
    fn coerce_const(&mut self, id: ExprId, to: Ty) -> Result<(), ErrorReported> {
        let hir = self.tcx.hir;
        let leaves = self.untyped_leaves(id);
        if leaves != [id] {
            self.r.expr_tys.insert(id, to);
            let mut result = Ok(());
            for leaf in leaves {
                let ty = self.r.expr_tys.get(&leaf).copied().unwrap_or(to);
                if self.is_untyped(ty) {
                    result = result.and(self.coerce_const(leaf, to));
                } else if !self.coerce(leaf, ty, to) {
                    self.mismatch(self.span(leaf), to, ty);
                    result = Err(ErrorReported);
                }
            }
            return result;
        }
        let value = self.const_value(id)?;
        let span = hir.expr(id).span;
        let value = self.eval(|ev| ev.coerce(value, to, span))?;
        self.r.consts.insert(id, value);
        self.r.expr_tys.insert(id, to);
        Ok(())
    }

    /// The expressions whose values make up the value of `id`: the ends of blocks and the
    /// arms of `if` and `match`, or just `id`.
    fn untyped_leaves(&self, id: ExprId) -> Vec<ExprId> {
        let hir = self.tcx.hir;
        let block_tail = |block: &crate::hir::Block| match block.stmts.last().map(|s| &s.kind) {
            Some(StmtKind::Expr(e)) => Some(*e),
            _ => None,
        };
        match &hir.expr(id).kind {
            ExprKind::Block(block, None) => match block_tail(block) {
                Some(tail) => self.untyped_leaves(tail),
                None => vec![],
            },
            // The `const` block that's the whole body: its value is its tail's, as for a
            // block (working out the block itself would be this again).
            ExprKind::Comptime(block) if self.inst.expr.is_some_and(|c| c.expr == id) => {
                match block_tail(block) {
                    Some(tail) => self.untyped_leaves(tail),
                    None => vec![],
                }
            }
            ExprKind::If(_, then, Some(els)) => {
                let taken = self.r.pruned.get(&id).copied();
                let mut leaves = vec![];
                if taken != Some(false) {
                    leaves.extend(block_tail(then).map_or(vec![], |t| self.untyped_leaves(t)));
                }
                if taken != Some(true) {
                    leaves.extend(self.untyped_leaves(*els));
                }
                leaves
            }
            ExprKind::Match(_, arms, _) => arms
                .iter()
                .flat_map(|arm| self.untyped_leaves(arm.body))
                .collect(),
            _ => vec![id],
        }
    }

    /// The type of `if`/`else` or `match` arms, `branches` (each an expression, if there's
    /// one, and its type): the type wanted, if they all fit it, or else the first typed
    /// one's, which the others are coerced to. Untyped ones alone stay untyped if the whole
    /// is `constant`, worked out while compiling, and otherwise give a new variable.
    fn join(
        &mut self,
        branches: &[(Option<ExprId>, Ty, Span)],
        expected: Option<Ty>,
        what: &str,
        constant: bool,
    ) -> Ty {
        let tcx = self.tcx;
        let live: Vec<_> = branches
            .iter()
            .copied()
            .filter(|&(_, ty, _)| self.shallow(ty) != tcx.types.never)
            .collect();
        let Some(&(_, first_ty, _)) = live.first() else {
            return tcx.types.never;
        };
        if let Some(expected) = expected.filter(|&t| !self.is_comptime_only(t) && !self.has_vars(t))
            && live.iter().all(|&(_, ty, _)| self.can_coerce(ty, expected))
        {
            for &(id, ty, _) in &live {
                if let Some(id) = id {
                    self.coerce(id, ty, expected);
                }
            }
            return expected;
        }
        let target = match live.iter().find(|&&(_, ty, _)| !self.is_untyped(ty)) {
            Some(&(_, ty, _)) => ty,
            // All untyped, and worked out while compiling: still untyped, as a constant is,
            // so `const K = if SMALL { 1 } else { 0 };` can be a `u8`. A float if any is.
            None if constant => live
                .iter()
                .map(|&(_, ty, _)| self.shallow(ty))
                .find(|&ty| matches!(tcx.kind(ty), TyKind::UntypedFloat))
                .unwrap_or(first_ty),
            None => self.runtime_ty(first_ty),
        };
        for &(id, ty, span) in &live {
            let ok = match id {
                Some(id) => self.coerce(id, ty, target),
                None => self.unify(ty, target),
            };
            if !ok {
                self.emit(
                    Diag::error(format!("{what} have incompatible types"))
                        .code("E0308")
                        .primary(
                            span,
                            format!(
                                "expected `{}`, found `{}`",
                                self.ty_str(target),
                                self.ty_str(ty)
                            ),
                        ),
                );
                return self.error_ty();
            }
        }
        target
    }

    /// Whether `from` would coerce to `to`, which has no variables, without deciding
    /// anything.
    fn can_coerce(&self, from: Ty, to: Ty) -> bool {
        let tcx = self.tcx;
        let (from, to) = (self.shallow(from), self.shallow(to));
        if from == to {
            return true;
        }
        match (tcx.kind(from), tcx.kind(to)) {
            (TyKind::Error | TyKind::Never, _) | (_, TyKind::Error) => true,
            (TyKind::UntypedInt, TyKind::Int(_) | TyKind::Float(_)) => true,
            (TyKind::UntypedInt, TyKind::Pattern(base, _)) => {
                matches!(tcx.kind(base), TyKind::Int(_))
            }
            (TyKind::Pattern(base, _), _) => base == to || tcx.pattern_within(from, to),
            (TyKind::UntypedFloat, TyKind::Float(_)) => true,
            (TyKind::Infer(InferTy::Int(_)), TyKind::Int(_) | TyKind::Float(_)) => true,
            (TyKind::Infer(InferTy::Float(_)), TyKind::Float(_)) => true,
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) if xs.len() == ys.len() => xs
                .iter()
                .zip(ys.iter())
                .all(|(&x, &y)| self.can_coerce(x, y)),
            (TyKind::Array(x, n), TyKind::Array(y, m)) => n == m && self.can_coerce(x, y),
            (TyKind::Ref(fm, x) | TyKind::Ptr(fm, x), TyKind::Ref(tm, y) | TyKind::Ptr(tm, y)) => {
                let from_ref = matches!(tcx.kind(from), TyKind::Ref(..));
                let to_ref = matches!(tcx.kind(to), TyKind::Ref(..));
                if (to_ref && !from_ref)
                    || (tm == crate::ast::Mutability::Mut && fm == crate::ast::Mutability::Const)
                {
                    return false;
                }
                self.resolve(x) == y
                    || matches!((self.kind(x), tcx.kind(y)), (TyKind::Array(a, _), TyKind::Slice(b)) if self.resolve(a) == b)
                    || self.unsizes_to_dyn(x, y, Span::DUMMY)
            }
            (TyKind::FnDef(inst), TyKind::FnPtr(_)) => {
                tcx.fn_ptr_ty(&inst).ok().flatten() == Some(to)
            }
            _ => false,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Compile-time evaluation
    // -----------------------------------------------------------------------------------------

    /// Runs `f` in an evaluator for this instance, with its compile-time locals bound.
    fn eval<T>(
        &self,
        f: impl FnOnce(&mut Evaluator<'_, '_>) -> EvalResult<T>,
    ) -> Result<T, ErrorReported> {
        let mut ev = Evaluator::new(self.tcx, &self.inst);
        for (&pat, value) in &self.r.comptime_locals {
            ev.bind_local(pat, value.clone());
        }
        f(&mut ev)
    }

    /// Checks that `id` uses no local that's only known at run time, so it can be worked
    /// out while compiling.
    fn check_comptime_known(&self, id: ExprId) -> Result<(), ErrorReported> {
        let hir = self.tcx.hir;
        if let Some((pat, span)) = self.runtime_local_in(id) {
            let name = hir.local_name(pat);
            self.emit(
                Diag::error(format!("`{}` isn't known while compiling", name.symbol))
                    .primary(span, "a run-time value")
                    .secondary(name.span, "declared here")
                    .note("this has to be worked out while compiling"),
            );
            return Err(ErrorReported);
        }
        Ok(())
    }

    /// Whether `id`, an expression of a type that only exists while compiling, is built as
    /// the code runs rather than worked out while checking: in a function that only runs
    /// while compiling, where it uses a local only known as it runs.
    fn is_built(&self, id: ExprId) -> bool {
        self.r.comptime_only && self.runtime_local_in(id).is_some()
    }

    /// Whether `cond`, an `if`'s condition, is known while checking, so only the branch it
    /// picks is checked (see [`TypeckResults::pruned`]). It binds nothing, and uses no local
    /// only known at run time; in a function that runs at run time, it must also be made of
    /// constants, so that working it out now can't run code meant for run time: see
    /// [`is_constant`](Self::is_constant).
    fn known_while_checking(&self, cond: ExprId) -> bool {
        let hir = self.tcx.hir;
        let mut binds = false;
        visit::walk_expr(hir, cond, &mut |node| {
            if let visit::Node::Pat(p) = node
                && let PatKind::Binding { .. } = hir.pat(p).kind
            {
                binds = true;
            }
        });
        !binds
            && self.runtime_local_in(cond).is_none()
            && (self.r.comptime_only || self.is_constant(cond))
    }

    /// Whether the value of `id` is worked out as it's checked, with no code of its own to
    /// run: it's [made of its parts](eval::is_structural), or it's a `const` block, which is
    /// worked out on its own anyway.
    fn folds_in_typeck(&self, id: ExprId) -> bool {
        let hir = self.tcx.hir;
        matches!(hir.expr(id).kind, ExprKind::Comptime(_)) || eval::is_structural(hir, id)
    }

    /// Whether `id` is made of constants: literals, items, immutable globals, compile-time
    /// locals, operators and casts on them, fields, builtins, types, calls of functions that
    /// only run while compiling, blocks, `if`s and `match`es of those, and `const { .. }`
    /// blocks, which may hold anything. Not
    /// calls of other functions, which `const { f(N) }` can make, nor mutable globals or
    /// dereferences.
    fn is_constant(&self, id: ExprId) -> bool {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let all = |ids: &[ExprId]| ids.iter().all(|&e| self.is_constant(e));
        match &hir.expr(id).kind {
            ExprKind::Literal(_)
            | ExprKind::Builtin(_)
            | ExprKind::LangItem(_)
            | ExprKind::Comptime(_)
            | ExprKind::Def(_)
            | ExprKind::InferredMember(_)
            | ExprKind::NeverTy
            | ExprKind::PtrTy(..)
            | ExprKind::SliceTy(_)
            | ExprKind::UnionTy(_)
            | ExprKind::ArrayTy(..)
            | ExprKind::DynTy(_)
            | ExprKind::AssocBinding(..)
            | ExprKind::FnTy(..)
            | ExprKind::Instantiate(..) => true,
            ExprKind::Name(_, Res::Local(pat)) => self.r.comptime_locals.contains_key(pat),
            ExprKind::Name(_, Res::Def(def)) => !matches!(
                &hir.def(*def).kind,
                DefKind::Global(g) if g.mutability == crate::ast::Mutability::Mut
            ),
            ExprKind::Name(..) => true,
            ExprKind::Paren(inner) | ExprKind::Field(inner, _) | ExprKind::Cast(inner, _) => {
                self.is_constant(*inner)
            }
            ExprKind::UnOp(op, inner) => {
                op.value != crate::ast::UnOpKind::Deref && self.is_constant(*inner)
            }
            ExprKind::BinOp(_, a, b) | ExprKind::Index(a, b) => {
                self.is_constant(*a) && self.is_constant(*b)
            }
            ExprKind::Tuple(elems) => all(elems),
            // A block, `if` or `match` made of constants, as `if SMALL { 4096 } else { 0 }`.
            ExprKind::Block(block, None) => self.block_is_constant(block),
            ExprKind::If(cond, then, els) => {
                self.is_constant(*cond)
                    && self.block_is_constant(then)
                    && els.is_none_or(|e| self.is_constant(e))
            }
            ExprKind::Match(scrutinee, arms, _) => {
                self.is_constant(*scrutinee)
                    && arms.iter().all(|arm| {
                        arm.guard.is_none_or(|g| self.is_constant(g)) && self.is_constant(arm.body)
                    })
            }
            // A `let` that made a compile-time constant.
            ExprKind::Let(pat, _, Some(_)) => matches!(
                hir.pat(*pat).kind,
                crate::hir::PatKind::Binding { canonical, .. } if self.r.comptime_locals.contains_key(&canonical)
            ),
            // `&T`, a reference type, rather than a pointer to something.
            ExprKind::AddrOf(_, inner) => {
                self.r.expr_tys.get(&id) == Some(&tcx.types.type_) && self.is_constant(*inner)
            }
            // A builtin, or a function only run while compiling, like `Vec(u8)`. Not one that
            // reads or writes memory, which may be a device's, as `@volatile_read(0x1000 as
            // *u32)`: that's done as the code runs.
            ExprKind::Call(callee, args) => {
                let comptime_callee = matches!(&hir.expr(*callee).kind, ExprKind::Builtin(name) if !matches!(
                    name.symbol.as_str(),
                    "volatile_read" | "volatile_write" | "ptr_read" | "ptr_write" | "drop_in_place" | "memcpy" | "memmove" | "memset"
                )) || self
                    .r
                    .expr_tys
                    .get(&id)
                    .is_some_and(|&t| self.is_comptime_only(self.resolve(t)));
                comptime_callee && self.is_constant(*callee) && all(args)
            }
            _ => false,
        }
    }

    /// Whether each statement of `block` is [made of constants](Self::is_constant).
    fn block_is_constant(&self, block: &crate::hir::Block) -> bool {
        block.stmts.iter().all(|stmt| match stmt.kind {
            StmtKind::Expr(e) | StmtKind::Semi(e) => self.is_constant(e),
        })
    }

    /// The first local `id` uses that's only known at run time (not one it declares
    /// itself), with where it's used.
    fn runtime_local_in(&self, id: ExprId) -> Option<(PatId, Span)> {
        self.runtime_locals_in(id).into_iter().next()
    }

    /// Each local `id` uses that's only known at run time (not one it declares itself),
    /// with where it's first used.
    fn runtime_locals_in(&self, id: ExprId) -> Vec<(PatId, Span)> {
        let hir = self.tcx.hir;
        let mut inner = HashSet::new();
        let mut used = vec![];
        visit::walk_expr(hir, id, &mut |node| match node {
            visit::Node::Pat(p) => {
                if let PatKind::Binding { .. } = hir.pat(p).kind {
                    inner.insert(p);
                }
            }
            visit::Node::Expr(e) => {
                if let ExprKind::Name(_, Res::Local(p)) = hir.expr(e).kind {
                    used.push((p, hir.expr(e).span));
                }
            }
            visit::Node::Def(_) => {}
        });
        let mut seen = HashSet::new();
        used.into_iter()
            .filter(|&(pat, _)| {
                !inner.contains(&pat)
                    && !self.r.comptime_locals.contains_key(&pat)
                    && seen.insert(pat)
            })
            .collect()
    }

    /// Works out `id`, an operator on untyped constants `operands`, from their values with
    /// `op`, and records it.
    fn fold_untyped(
        &mut self,
        id: ExprId,
        operands: &[ExprId],
        op: impl FnOnce(&mut Evaluator<'_, '_>, Vec<Value>, Span) -> eval::EvalResult,
    ) -> Result<(), ErrorReported> {
        let mut values = Vec::with_capacity(operands.len());
        for &operand in operands {
            values.push(self.const_value(operand)?);
        }
        let span = self.span(id);
        let value = self.eval(|ev| op(ev, values, span))?;
        self.r.consts.insert(id, value);
        Ok(())
    }

    /// The value of `id`, worked out while compiling.
    fn const_value(&mut self, id: ExprId) -> Result<Value, ErrorReported> {
        self.const_value_expecting(id, None)
    }

    /// Like [`const_value`](Self::const_value), with the type the context wants of it.
    fn const_value_expecting(
        &mut self,
        id: ExprId,
        expected: Option<Ty>,
    ) -> Result<Value, ErrorReported> {
        if let Some(value) = self.r.consts.get(&id) {
            return Ok(value.clone());
        }
        self.check_comptime_known(id)?;
        let value = self.eval(|ev| ev.eval_const(id, expected))?;
        self.r.consts.insert(id, value.clone());
        Ok(value)
    }

    /// The value of `id`, a `const { .. }` block or the argument of a `const` parameter,
    /// worked out on its own (see [`ConstExpr`]): it isn't checked as part of this code,
    /// which only sees its value. `expected` is what's wanted of it here.
    fn const_expr_value(
        &mut self,
        id: ExprId,
        expected: Option<Ty>,
    ) -> Result<Value, ErrorReported> {
        let tcx = self.tcx;
        if let Some(value) = self.r.consts.get(&id) {
            return Ok(value.clone());
        }
        self.check_comptime_known(id)?;
        // Only a type known in full can be wanted of it on its own.
        let expected = expected.map(|t| self.resolve(t)).filter(|&t| {
            !self.has_vars(t)
                && !self.is_untyped(t)
                && !tcx.has_opaque(t)
                && !matches!(tcx.kind(t), TyKind::Error)
        });
        // The values of the locals it uses, which may be in definitions it refers to.
        let mut captures = Vec::new();
        for &pat in tcx.expr_captures(id).iter() {
            let Some(value) = self.r.comptime_locals.get(&pat) else {
                let name = tcx.hir.local_name(pat);
                self.emit(
                    Diag::error(format!("`{}` isn't known while compiling", name.symbol))
                        .primary(self.span(id), format!("this uses `{}`", name.symbol))
                        .secondary(name.span, "declared here")
                        .note("this has to be worked out while compiling"),
                );
                return Err(ErrorReported);
            };
            captures.push(value.clone());
        }
        let inst = Instance {
            def: self.inst.def,
            captures: captures.into(),
            generics: Rc::new([]),
            expr: Some(ConstExpr { expr: id, expected }),
            self_ty: self.inst.self_ty,
            bindings: Rc::new([]),
        };
        let value = tcx.eval_const_expr(&inst, self.span(id))?;
        self.r.consts.insert(id, value.clone());
        Ok(value)
    }

    /// Evaluates the type expression `id`. In a function that only runs while compiling,
    /// it may use locals only known as the code runs: see [`opaque_type`](Self::opaque_type).
    fn eval_type(&mut self, id: ExprId) -> Ty {
        let tcx = self.tcx;
        if self.r.comptime_only && !self.checking.is_empty() && self.runtime_local_in(id).is_some()
        {
            return self.opaque_type(id);
        }
        if self.check_comptime_known(id).is_err() {
            return self.error_ty();
        }
        match self.eval(|ev| ev.eval_type(id)) {
            Ok(ty) => {
                self.r.consts.insert(id, Value::Type(ty));
                self.r.expr_tys.insert(id, tcx.types.type_);
                ty
            }
            Err(ErrorReported) => self.error_ty(),
        }
    }

    /// The type the type expression `id` is, where it uses locals only known as the code
    /// runs, in a function that only runs while compiling: made of [opaque
    /// types](TyKind::Opaque), whose values are taken as the expression being checked
    /// starts to run.
    ///
    /// If the locals all hold types and don't change, as `T` in `let T = t;`, each is the
    /// same type wherever it's used, so `*T` is a pointer to it. Otherwise, as with a `mut`
    /// local or `[n]t`, the whole expression is a type of its own.
    fn opaque_type(&mut self, id: ExprId) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let anchor = *self.checking.last().expect("checked by the caller");
        let locals = self.runtime_locals_in(id);
        let stable = |this: &Self, pat: PatId| {
            matches!(
                hir.pat(pat).kind,
                PatKind::Binding {
                    mutability: crate::ast::Mutability::Const,
                    ..
                }
            ) && !this.deferred_init.contains(&pat)
                && this.r.local_tys.get(&pat).map(|&t| this.shallow(t)) == Some(tcx.types.type_)
        };
        let mut snapshots = vec![];
        let ty = if locals.iter().all(|&(pat, _)| stable(self, pat)) {
            let opaques: Vec<(PatId, Opaque)> = locals
                .iter()
                .map(|&(pat, _)| (pat, Opaque::Local(pat)))
                .collect();
            let result = self.eval(|ev| {
                for &(pat, opaque) in &opaques {
                    ev.bind_local(pat, Value::Type(tcx.intern(TyKind::Opaque(opaque))));
                }
                ev.eval_type(id)
            });
            let Ok(ty) = result else {
                return self.error_ty();
            };
            snapshots.extend(opaques.into_iter().map(|(_, opaque)| opaque));
            self.r.consts.insert(id, Value::Type(ty));
            self.r.expr_tys.insert(id, tcx.types.type_);
            ty
        } else {
            // Worked out as the code runs, like any other type made from such locals.
            let type_ = tcx.types.type_;
            let ty = self.check_expr(id, Some(type_));
            if !self.coerce(id, ty, type_) {
                self.mismatch(self.span(id), type_, ty);
                return self.error_ty();
            }
            snapshots.push(Opaque::Expr(id));
            tcx.intern(TyKind::Opaque(Opaque::Expr(id)))
        };
        let taken = self.r.snapshots.entry(anchor).or_default();
        for opaque in snapshots {
            if !taken.contains(&opaque) {
                taken.push(opaque);
            }
        }
        ty
    }

    /// Evaluates `id`, a length or count.
    fn eval_usize(&mut self, id: ExprId) -> Option<u64> {
        let tcx = self.tcx;
        self.check_comptime_known(id).ok()?;
        let n = self.eval(|ev| ev.eval_usize(id)).ok()?;
        self.r
            .consts
            .insert(id, Value::Int(tcx.types.usize, n.into()));
        self.r.expr_tys.insert(id, tcx.types.usize);
        Some(n)
    }

    // -----------------------------------------------------------------------------------------
    // The end
    // -----------------------------------------------------------------------------------------

    /// Gives the variables nothing decided their default types (`i32` and `f64`), gives
    /// untyped values with variables in their types the types decided, and replaces the
    /// variables in the tables.
    fn writeback(&mut self) {
        for v in 0..self.vars.len() as u32 {
            if let Var::Unknown { float } = self.vars[v as usize] {
                let infer = if float {
                    InferTy::Float(v)
                } else {
                    InferTy::Int(v)
                };
                let var = self.tcx.intern(TyKind::Infer(infer));
                self.default_ty(var);
            }
        }

        for (id, to) in std::mem::take(&mut self.pending) {
            let to = self.resolve(to);
            if !self.has_vars(to) && !self.has_error(to) {
                let _ = self.coerce_const(id, to);
            }
        }

        // For what an error left undecided: not an error of its own.
        let error = self.tcx.intern(TyKind::Error);
        let finish = |this: &Self, ty: Ty| {
            let ty = this.resolve(ty);
            if this.has_vars(ty) { error } else { ty }
        };
        let expr_tys: Vec<_> = self.r.expr_tys.iter().map(|(&k, &t)| (k, t)).collect();
        for (id, ty) in expr_tys {
            let ty = finish(self, ty);
            self.r.expr_tys.insert(id, ty);
        }
        let local_tys: Vec<_> = self.r.local_tys.iter().map(|(&k, &t)| (k, t)).collect();
        for (id, ty) in local_tys {
            let ty = finish(self, ty);
            self.r.local_tys.insert(id, ty);
        }
        let coercions: Vec<_> = self.r.coercions.iter().map(|(&k, &t)| (k, t)).collect();
        for (id, ty) in coercions {
            let ty = finish(self, ty);
            self.r.coercions.insert(id, ty);
        }
    }
}

impl TyCtxt<'_> {
    /// The types in `results`, for `--types` and tests: each local of the function, in
    /// order, with its type, and the value of any known while compiling.
    pub fn typeck_summary(&self, inst: &Instance, results: &TypeckResults, out: &mut String) {
        use std::fmt::Write;
        let _ = writeln!(out, "fn {}", self.instance_name(inst));
        let mut locals: Vec<_> = results.local_tys.iter().collect();
        locals.sort_by_key(|(p, _)| **p);
        for (&pat, &ty) in locals {
            let name = self.hir.local_name(pat).symbol;
            match results.comptime_locals.get(&pat) {
                Some(value) => {
                    let _ = writeln!(
                        out,
                        "    const {name}: {} = {}",
                        self.ty_to_string(ty),
                        self.value_to_string(value)
                    );
                }
                None => {
                    let _ = writeln!(out, "    {name}: {}", self.ty_to_string(ty));
                }
            }
        }
    }
}
