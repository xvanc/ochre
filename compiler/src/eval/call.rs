//! Calls, builtins, `.member` access, and struct and array literals.

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use crate::{
    ast::Ident,
    diagnostics::{Diag, ErrorReported, similar_name},
    eval::{EvalResult, Evaluator, Frame, MAX_CALL_DEPTH, Pointer, Value},
    hir::{
        ArrayElems, DefId, DefKind, ExprId, ExprKind, FieldInit, IntTy, PatId, PatKind,
        VariantData, Visibility, WherePredicateKind,
    },
    span::Span,
    symbol::Symbol,
    tcx::{FieldInfo, VariantKind},
    ty::{Instance, Ty, TyKind},
};

/// The `@builtins`: name, and number of arguments.
const BUILTINS: [(&str, usize); 29] = [
    ("sizeof", 1),
    ("alignof", 1),
    ("typeof", 1),
    ("typename", 1),
    ("compile_error", 1),
    ("implements", 2),
    // Whether every value of the second type is one of the first: it's the same type, a
    // member of the first, a union, or a smaller union of its members.
    ("includes", 2),
    // The return type of a function, function pointer, or function type.
    ("return_type", 1),
    // `uN` and `iN` for a width `N` worked out: `@unsigned_int(8)` is `u8`. An impl's type
    // can be one with a parameter for the width, to cover every width at once.
    ("unsigned_int", 1),
    ("signed_int", 1),
    // Questions about the value a `dyn` points to (see `tcx::rtti`).
    ("downcast", 2),
    ("dyn_cast", 2),
    ("typename_of", 1),
    ("same_type", 2),
    // Whether a value is known while compiling, without working it out: `true` for a
    // constant, and in code running while compiling; `false` in code running at run time.
    ("is_constant", 1),
    ("is_comptime", 0),
    // Intrinsics, for `core` to build the builtin types' methods on (see `core/`).
    ("metadata", 1),
    ("ptr_offset", 2),
    ("ptr_diff", 2),
    // For `core`'s memory management: moving a value into memory that holds none (with no
    // drop of what was there), moving one out (leaving none), and dropping one where it is.
    ("ptr_write", 2),
    ("ptr_read", 1),
    // A read or write of memory that something else sees or changes, as a device's
    // registers: never left out, merged, or moved past another.
    ("volatile_read", 1),
    ("volatile_write", 2),
    ("drop_in_place", 1),
    // The size and alignment of what a pointer points to, which for a slice, `str` or `dyn`
    // is only known from the pointer.
    ("sizeof_val", 1),
    ("alignof_val", 1),
    // Copying bytes (`memmove`'s may overlap, `memcpy`'s may not), and setting them.
    ("memcpy", 3),
    ("memmove", 3),
    ("memset", 3),
];

/// How many arguments the builtin `@name` takes, if there is one.
pub(crate) fn builtin_arity(name: &str) -> Option<usize> {
    BUILTINS.iter().find(|&&(b, _)| b == name).map(|&(_, n)| n)
}

pub(crate) fn plural(n: usize, word: &str) -> String {
    if n == 1 {
        format!("{n} {word}")
    } else {
        format!("{n} {word}s")
    }
}

impl Evaluator<'_, '_> {
    /// Binds a parameter of the callee's `frame` to its argument's value. A pattern, as in
    /// `(x, y): (u8, u8)`, is matched in the callee's frame.
    fn bind_arg(&mut self, frame: Frame, pat: PatId, value: Value) -> EvalResult<Frame> {
        let hir = self.tcx.hir;
        let span = hir.pat(pat).span;
        self.frames.push(frame);
        if let PatKind::Binding { .. } = hir.pat(pat).kind {
            self.bind_local(pat, value);
            return Ok(self.frames.pop().expect("pushed above"));
        }
        let shown = self.value_str(&value);
        let matched = self.match_value(pat, value);
        let frame = self.frames.pop().expect("pushed above");
        if !matched? {
            return Err(self.error(
                span,
                format!("`{shown}` didn't match this parameter's pattern"),
                "pattern not matched",
            ));
        }
        Ok(frame)
    }

    /// The variables a parameter's pattern `pat`, of the function whose code is running,
    /// binds when it matches `value`.
    pub(crate) fn param_bindings(
        &mut self,
        pat: PatId,
        value: Value,
    ) -> EvalResult<Vec<(PatId, Value)>> {
        let def = self.frame().def;
        let frame = Frame::new(self.tcx, &Instance::mono(def), None);
        let frame = self.bind_arg(frame, pat, value)?;
        Ok(frame.locals.into_iter().collect())
    }

    /// `value.<args>`: a generic function or method with its first `<..>` parameters given.
    pub(crate) fn instantiate_value(
        &mut self,
        value: Value,
        args: &[ExprId],
        span: Span,
    ) -> EvalResult {
        let hir = self.tcx.hir;
        let (bindings, args): (Vec<ExprId>, Vec<ExprId>) = args
            .iter()
            .partition(|&&a| matches!(hir.expr(a).kind, ExprKind::AssocBinding(..)));
        if !bindings.is_empty() {
            return self.bind_assoc(value, &args, &bindings, span);
        }
        let args = args.as_slice();
        match value {
            Value::Fn(inst) => Ok(Value::Fn(self.instantiate(inst, args, span)?)),
            Value::BoundMethod(inst, receiver) => Ok(Value::BoundMethod(
                self.instantiate(inst, args, span)?,
                receiver,
            )),
            // `Option.<u8>`
            Value::Type(ty) if self.is_generic_adt(ty) => {
                let TyKind::Adt(inst) = self.tcx.kind(ty) else {
                    unreachable!("checked it's a struct or enum");
                };
                Ok(Value::Type(
                    self.tcx
                        .intern(TyKind::Adt(self.instantiate(inst, args, span)?)),
                ))
            }
            Value::Alias(inst) => self.expand_alias(inst, args, span),
            // `From.<u8>`
            Value::Trait(inst) if !self.tcx.adt_generics(inst.def).is_empty() => {
                Ok(Value::Trait(self.instantiate(inst, args, span)?))
            }
            other => {
                let what = match other {
                    Value::Type(ty) => ty,
                    _ => self.tcx.type_of_value(&other),
                };
                Err(self.report(
                    Diag::error(format!(
                        "`.<..>` gives the parameters of a generic function, struct, enum, or trait, but this is `{}`",
                        self.ty_str(what)
                    ))
                    .primary(span, ""),
                ))
            }
        }
    }

    /// `Tr<args, Name = value>`: the trait `value` with its `<..>` parameters `args`, and
    /// with what `bindings` say its (or its supertraits') associated constants are.
    fn bind_assoc(
        &mut self,
        value: Value,
        args: &[ExprId],
        bindings: &[ExprId],
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let Value::Trait(mut tr) = value else {
            let first = hir.expr(bindings[0]).span;
            return Err(self.report(
                Diag::error("only a trait's `<..>` can say what associated constants are")
                    .primary(first, "")
                    .note(format!("this is `{}`, not a trait", self.value_str(&value))),
            ));
        };
        if !args.is_empty() {
            tr = self.instantiate(tr, args, span)?;
        }
        let trait_name = tcx.def_name(tr.def);
        // The trait's own constants can be said, and its supertraits': each is known by its
        // place among them all.
        let traits = tcx.supertrait_paths(&tr, tcx.intern(TyKind::Dyn(tr.clone())))?;
        let mut found: Vec<((usize, usize), DefId, Value)> = vec![];
        for &binding in bindings {
            let ExprKind::AssocBinding(name, value) = hir.expr(binding).kind else {
                unreachable!("partitioned out the bindings");
            };
            let item = traits.iter().enumerate().find_map(|(i, (t, _))| {
                let DefKind::Trait(def) = &hir.def(t.def).kind else {
                    unreachable!("a supertrait is a trait");
                };
                let (at, &item) = def.items.iter().enumerate().find(|&(_, &item)| {
                    let d = hir.def(item);
                    d.name.is_some_and(|n| n.symbol == name.symbol)
                        && matches!(d.kind, DefKind::AssocConst { .. })
                })?;
                Some(((i, at), item, t))
            });
            let Some((at, item, of)) = item else {
                return Err(self.report(
                    Diag::error(format!(
                        "associated constant `{}` not found for `{trait_name}`",
                        name.symbol
                    ))
                    .code("E0220")
                    .primary(
                        name.span,
                        format!(
                            "`{trait_name}` has no associated constant `{}`",
                            name.symbol
                        ),
                    )
                    .note("nor do its supertraits"),
                ));
            };
            if found.iter().any(|&(_, d, _)| d == item) {
                return Err(self.report(
                    Diag::error(format!("the value of `{}` is already given", name.symbol))
                        .code("E0719")
                        .primary(hir.expr(binding).span, ""),
                ));
            }
            let ty = super::assoc_const_ty(tcx, &tcx.trait_item_instance(of, item, None))?;
            let mut value_span = hir.expr(value).span;
            let mut v = self.eval_const(value, Some(ty))?;
            if ty != tcx.types.type_ {
                v = self.coerce(v, ty, value_span)?;
            } else if self.as_type(&v).is_none() {
                value_span = hir.expr(binding).span;
                return Err(self.mismatch(value_span, ty, &v));
            }
            found.push((at, item, v));
        }
        found.sort_by_key(|&(at, _, _)| at);
        Ok(Value::Trait(Instance {
            bindings: found.into_iter().map(|(_, d, v)| (d, v)).collect(),
            ..tr
        }))
    }

    /// `inst`, a function, struct, or enum, with its first `<..>` parameters set to `args`.
    /// Each is checked against its parameter's type, which may use those before it:
    /// `<T, const N: T>`.
    pub(crate) fn instantiate(
        &mut self,
        inst: Instance,
        args: &[ExprId],
        span: Span,
    ) -> EvalResult<Instance> {
        let hir = self.tcx.hir;
        self.instantiate_with(inst, args.len(), span, |this, i, ty| {
            let value = this.eval_const(args[i], Some(ty))?;
            Ok((value, hir.expr(args[i]).span))
        })
    }

    /// Like [`instantiate`](Self::instantiate), with the arguments' values.
    pub(crate) fn instantiate_values(
        &mut self,
        inst: Instance,
        args: Vec<Value>,
        span: Span,
    ) -> EvalResult<Instance> {
        self.instantiate_with(inst, args.len(), span, |_, i, _| {
            Ok((args[i].clone(), span))
        })
    }

    /// `inst` with its first `n` `<..>` parameters set to what `arg` gives for each: its
    /// value and span, given its index and the parameter's type.
    fn instantiate_with(
        &mut self,
        mut inst: Instance,
        n: usize,
        span: Span,
        mut arg: impl FnMut(&mut Self, usize, Ty) -> EvalResult<(Value, Span)>,
    ) -> EvalResult<Instance> {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let generics = match &hir.def(inst.def).kind {
            DefKind::Fn(f) => &f.generics,
            DefKind::Struct(_) | DefKind::Enum(_) | DefKind::Trait(_) | DefKind::Alias { .. } => {
                tcx.adt_generics(inst.def)
            }
            _ => unreachable!(
                "only functions, structs, enums, traits, and aliases have `<..>` parameters"
            ),
        };
        let name = tcx.def_name(inst.def);
        if !inst.generics.is_empty() {
            return Err(self.report(
                Diag::error(format!("`{name}` already has its `<..>` parameters"))
                    .primary(span, "")
                    .note("they can only be given once"),
            ));
        }
        if n > generics.len() {
            let mut diag = Diag::error(format!(
                "`{name}` takes {} but {n} {} given",
                plural(generics.len(), "`<..>` parameter"),
                if n == 1 { "was" } else { "were" },
            ))
            .code("E0107")
            .primary(span, "");
            if let Some(first) = generics.first() {
                diag = diag.secondary(first.span, "declared here");
            }
            return Err(self.report(diag));
        }
        let mut frame = Frame::new(tcx, &inst, Some(span));
        let mut values = Vec::with_capacity(n);
        for (i, param) in generics.iter().take(n).enumerate() {
            self.frames.push(frame);
            let ty = self.eval_type(param.ty);
            frame = self.frames.pop().expect("pushed above");
            let ty = ty?;
            let (value, arg_span) = arg(self, i, ty)?;
            let value = self.coerce(value, ty, arg_span)?;
            frame.locals.insert(param.pat, value.clone());
            values.push(value);
        }
        inst.generics = values.into();
        Ok(inst)
    }

    pub(super) fn check_depth(&self, span: Span) -> EvalResult<()> {
        if self.frames.len() >= MAX_CALL_DEPTH {
            return Err(self.report(
                Diag::error("reached the call depth limit while compiling")
                    .primary(span, "")
                    .note(format!(
                        "calls can nest {MAX_CALL_DEPTH} deep; this may be infinite recursion"
                    )),
            ));
        }
        Ok(())
    }

    /// Checks the `where` clause of `f`, the function whose frame is the innermost.
    pub(super) fn check_where(&mut self, f: &crate::hir::Fn) -> EvalResult<()> {
        let tcx = self.tcx;
        for pred in &f.where_clause {
            match &pred.kind {
                WherePredicateKind::Cond(cond) => {
                    if !self.eval_bool(*cond)? {
                        return Err(self.report(
                            Diag::error("`where` clause not satisfied")
                                .primary(pred.span, "this is `false`"),
                        ));
                    }
                }
                WherePredicateKind::Bound(ty, bounds) => {
                    let ty = self.eval_type(*ty)?;
                    for &bound in bounds {
                        let tr = self.eval_trait(bound, Some(ty))?;
                        if !tcx.implements(ty, &tr, pred.span)? {
                            return Err(self.report(
                                Diag::error(format!(
                                    "the trait bound `{}: {}` is not satisfied",
                                    self.ty_str(ty),
                                    tcx.instance_name(&tr)
                                ))
                                .code("E0277")
                                .primary(tcx.hir.expr(bound).span, "required by this bound"),
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The value of `arg`, for a field of type `ty`: `given`, if it's been worked out
    /// already, coerced.
    fn field_arg(&mut self, arg: ExprId, given: Option<Value>, ty: Ty) -> EvalResult {
        let arg_span = self.tcx.hir.expr(arg).span;
        let value = match given {
            Some(value) => value,
            None => self.eval_const(arg, Some(ty))?,
        };
        self.coerce(value, ty, arg_span)
    }

    // -----------------------------------------------------------------------------------------
    // Builtins
    // -----------------------------------------------------------------------------------------

    pub(crate) fn builtin(&self, name: Ident) -> EvalResult {
        if BUILTINS.iter().any(|&(b, _)| b == name.symbol.as_str()) {
            return Ok(Value::Builtin(name.symbol));
        }
        let mut diag =
            Diag::error(format!("unknown builtin `@{}`", name.symbol)).primary(name.span, "");
        if let Some(similar) = similar_name(name.symbol.as_str(), BUILTINS.iter().map(|&(b, _)| b))
        {
            diag = diag.help(format!(
                "a builtin with a similar name exists: `@{similar}`"
            ));
        }
        Err(self.report(diag))
    }

    pub(super) fn call_builtin(&mut self, name: Symbol, args: &[ExprId], span: Span) -> EvalResult {
        let tcx = self.tcx;
        let name = name.as_str();
        let arity = BUILTINS
            .iter()
            .find(|&&(b, _)| b == name)
            .expect("checked in `builtin`")
            .1;
        if args.len() != arity {
            return Err(self.error(
                span,
                format!(
                    "`@{name}` takes {} but {} {} supplied",
                    plural(arity, "argument"),
                    plural(args.len(), "argument"),
                    if args.len() == 1 { "was" } else { "were" },
                ),
                "",
            ));
        }
        match name {
            // While compiling, every value is known.
            "is_constant" | "is_comptime" => Ok(Value::Bool(true)),
            "sizeof" | "alignof" => {
                let ty = self.eval_type(args[0])?;
                let layout = tcx.layout_of(ty, tcx.hir.expr(args[0]).span)?;
                let n = if name == "sizeof" {
                    layout.size
                } else {
                    layout.align
                };
                Ok(Value::Int(tcx.types.usize, BigInt::from(n)))
            }
            "typename" => {
                let ty = self.eval_type(args[0])?;
                Ok(Value::Str(Symbol::new(&self.ty_str(ty))))
            }
            "implements" => {
                let ty = self.eval_type(args[0])?;
                let tr = self.eval_trait(args[1], Some(ty))?;
                Ok(Value::Bool(tcx.implements(ty, &tr, span)?))
            }
            "includes" => {
                let union = self.eval_type(args[0])?;
                let ty = self.eval_type(args[1])?;
                Ok(Value::Bool(tcx.includes(union, ty)))
            }
            "return_type" => {
                let f = self.eval_const(args[0], None)?;
                self.return_type(&f, tcx.hir.expr(args[0]).span)
                    .map(Value::Type)
            }
            "unsigned_int" | "signed_int" => {
                let width = self.eval_const(args[0], Some(tcx.int(IntTy::unsigned(16))))?;
                self.int_type(name == "signed_int", &width, tcx.hir.expr(args[0]).span)
                    .map(Value::Type)
            }
            _ => unreachable!("the other builtins run in MIR"),
        }
    }

    /// What `@unsigned_int(width)` (or `@signed_int`, if `signed`) gives for `width`.
    pub(crate) fn int_type(&self, signed: bool, width: &Value, span: Span) -> EvalResult<Ty> {
        let name = if signed { "signed_int" } else { "unsigned_int" };
        let Value::Int(_, n) = width else {
            return Err(self.error(
                span,
                format!("`@{name}` takes a width, not `{}`", self.value_str(width)),
                "not an integer",
            ));
        };
        match u16::try_from(n) {
            Ok(bits) if bits > 0 => {
                let int = if signed {
                    IntTy::signed(bits)
                } else {
                    IntTy::unsigned(bits)
                };
                Ok(self.tcx.int(int))
            }
            _ => Err(self.report(
                Diag::error(format!("there's no {}-bit integer type", n))
                    .primary(span, "")
                    .note(format!("widths go from 1 to {}", IntTy::MAX_BITS)),
            )),
        }
    }

    /// What `@return_type(f)` gives for `f`: the return type of a function, function
    /// pointer, or function type.
    pub(crate) fn return_type(&self, f: &Value, span: Span) -> EvalResult<Ty> {
        let tcx = self.tcx;
        let fn_ty = match f {
            Value::Type(ty) => *ty,
            value => tcx.type_of_value(value),
        };
        let fn_ty = match tcx.kind(fn_ty) {
            TyKind::FnDef(inst) => match tcx.fn_ptr_ty(&inst)? {
                Some(ptr) => ptr,
                None => {
                    let name = tcx.def_name(inst.def);
                    return Err(self.report(
                        Diag::error(format!(
                            "can't tell what `{name}` returns without its parameters"
                        ))
                        .primary(span, "it's generic")
                        .help(format!("give them, as in `{name}.<..>`")),
                    ));
                }
            },
            _ => fn_ty,
        };
        match tcx.kind(fn_ty) {
            TyKind::FnPtr(sig) => Ok(sig.ret),
            _ => Err(self.error(
                span,
                format!(
                    "`@return_type` takes a function, not `{}`",
                    self.value_str(f)
                ),
                "not a function",
            )),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Members
    // -----------------------------------------------------------------------------------------

    /// The struct fields of `ty`, if it's a struct.
    fn struct_fields(&self, ty: Ty, span: Span) -> EvalResult<Option<Vec<FieldInfo>>> {
        if !self.tcx.is_struct(ty) {
            return Ok(None);
        }
        let fields = self.tcx.adt_fields(ty, span)?;
        Ok(fields.struct_fields().map(<[_]>::to_vec))
    }

    /// How many bytes `b` is before `a`, as an `isize`: they must point into the same
    /// variable.
    pub(super) fn pointer_distance(&self, a: Pointer, b: Pointer, span: Span) -> EvalResult {
        let tcx = self.tcx;
        if a.alloc != b.alloc {
            let describe = |p: Pointer| match p.alloc {
                Some(alloc) => format!("`{}`", tcx.alloc_name(alloc)),
                None => format!("the address {:#x}", p.offset),
            };
            return Err(self.report(
                Diag::error("can't measure the distance between pointers into different variables")
                    .primary(span, "")
                    .note(format!(
                        "one points into {}, the other into {}",
                        describe(a),
                        describe(b)
                    )),
            ));
        }
        let distance = BigInt::from(a.offset) - BigInt::from(b.offset);
        Ok(Value::Int(tcx.intern(TyKind::Int(IntTy::ISIZE)), distance))
    }

    /// Pointer arithmetic. A pointer into memory must stay within its allocation (or just
    /// past its end), so it always points into the variable it came from; one made from
    /// an integer is just an address.
    pub(super) fn offset_pointer(
        &self,
        ty: Ty,
        ptr: Pointer,
        meta: Option<u64>,
        delta: BigInt,
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        let target = BigInt::from(ptr.offset) + &delta;
        let limit = match ptr.alloc {
            Some(alloc) => tcx.memory.borrow().get(alloc).size(),
            None => u64::MAX,
        };
        match target.to_u64().filter(|&t| t <= limit) {
            Some(offset) => Ok(Value::Ptr(ty, Pointer { offset, ..ptr }, meta)),
            None => {
                let diag = match ptr.alloc {
                    Some(alloc) => Diag::error(format!("pointer arithmetic left `{}`", tcx.alloc_name(alloc)))
                        .primary(span, "")
                        .note(format!(
                            "`{}` is {limit} bytes, and this moves a pointer at offset {} by {delta} bytes",
                            tcx.alloc_name(alloc),
                            ptr.offset
                        ))
                        .note("a pointer may point anywhere in its variable, or just past its end"),
                    None => Diag::error(format!("pointer arithmetic overflowed: {:#x} moved by {delta} bytes", ptr.offset))
                        .primary(span, ""),
                };
                Err(self.report(diag))
            }
        }
    }

    /// `base.name`: a field, a method, or (on a type) a variant or associated item.
    /// `module.name`, for a module value, like `Ring(u8, 16).Buf`. (Where the module is
    /// named, lowering resolved this already.) The item gets the values it captures from
    /// the module's.
    fn module_member(&mut self, module: &Instance, name: Ident, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let DefKind::Mod { items } = &hir.def(module.def).kind else {
            unreachable!("module values are only made of modules");
        };
        let found = items
            .iter()
            .copied()
            .find(|&item| hir.def(item).name.is_some_and(|n| n.symbol == name.symbol));
        let Some(item) = found else {
            let names = items
                .iter()
                .filter_map(|&item| hir.def(item).name.map(|n| n.symbol.as_str()));
            let mut diag = Diag::error(format!(
                "cannot find `{}` in `{}`",
                name.symbol,
                tcx.instance_name(module)
            ))
            .code("E0425")
            .primary(name.span, "not found in this module");
            if let Some(similar) = similar_name(name.symbol.as_str(), names) {
                diag = diag.help(format!("a similar name exists: `{similar}`"));
            }
            return Err(self.report(diag));
        };
        let def = hir.def(item);
        // A private item is visible inside its module only; `pub(in path)`, inside `path`.
        let here = self.frames.last().expect("there's always a frame").def;
        if let Visibility::Restricted(scope) = def.vis
            && !tcx.is_inside(here, scope)
        {
            let mut diag = Diag::error(format!("`{}` is private", name.symbol))
                .code("E0603")
                .primary(name.span, "private item")
                .secondary(def.name.map_or(def.span, |n| n.span), "declared here")
                .help("make it `pub` to use it outside its module");
            if scope != module.def {
                diag = diag.note(format!("it's only visible in {}", hir.module_name(scope)));
            }
            return Err(self.report(diag));
        }
        if let DefKind::Global(_) = def.kind
            && !tcx.captures(item).is_empty()
        {
            return Err(self.capturing_global(item, span));
        }
        let module_captures = tcx.captures(module.def);
        let captures = tcx
            .captures(item)
            .iter()
            .map(|pat| {
                let i = module_captures
                    .iter()
                    .position(|p| p == pat)
                    .expect("a module captures what its items do");
                module.captures[i].clone()
            })
            .collect();
        let inst = Instance::new(item, captures);
        match def.kind {
            DefKind::Fn(_)
            | DefKind::Struct(_)
            | DefKind::Enum(_)
            | DefKind::Trait(_)
            | DefKind::Mod { .. }
            | DefKind::Alias { .. } => Ok(self.item_value(inst)),
            DefKind::Const { .. } if !inst.captures.is_empty() => {
                Ok(tcx.eval_const_expr(&inst, span)?)
            }
            _ => Ok(tcx.eval_def(item, span)?),
        }
    }

    /// The value of the item `inst`: a function, type, trait, or module.
    pub(crate) fn item_value(&self, inst: Instance) -> Value {
        let tcx = self.tcx;
        match &tcx.hir.def(inst.def).kind {
            DefKind::Fn(_) => Value::Fn(inst),
            DefKind::Trait(_) => Value::Trait(inst),
            DefKind::Mod { .. } => Value::Module(inst),
            DefKind::Struct(_) | DefKind::Enum(_) => Value::Type(tcx.intern(TyKind::Adt(inst))),
            DefKind::Alias { .. } => Value::Alias(inst),
            _ => unreachable!("not an item with a value of its own"),
        }
    }

    /// The error for a static that uses the `const` parameters of a function it's in.
    pub(crate) fn capturing_global(&mut self, def: DefId, span: Span) -> ErrorReported {
        let tcx = self.tcx;
        let def_span = tcx
            .hir
            .def(def)
            .name
            .map_or(tcx.hir.def(def).span, |n| n.span);
        self.report(
            Diag::error(format!(
                "`{}` uses the parameters of the function it's in, which a static can't",
                tcx.def_name(def)
            ))
            .primary(span, "")
            .secondary(def_span, "defined here")
            .note("a static is one place in memory, so it can't have a value for each of theirs")
            .help("make it a `const`, which can"),
        )
    }

    /// `base.name` where `base` is a value with nothing to drop, as in `P.{ x: 1, y: 2 }.x`:
    /// a field is copied out of it.
    pub(crate) fn temp_member(&mut self, base: Value, name: Ident, span: Span) -> EvalResult {
        let index = match &base {
            Value::Struct(ty, _) => self
                .struct_fields(*ty, span)?
                .and_then(|fields| fields.iter().position(|f| f.name.symbol == name.symbol)),
            Value::Tuple(values) => crate::eval::place::tuple_index(name, values.len()),
            _ => None,
        };
        let Some(i) = index else {
            return self.member(base, name, span);
        };
        let (Value::Struct(_, fields) | Value::Tuple(fields)) = &base else {
            unreachable!("only structs and tuples have fields");
        };
        Ok(fields[i].clone())
    }

    /// Reports something with the visibility `vis`, declared at `decl`, used at `span`, if it
    /// isn't visible from the code being evaluated. `what` describes it, as in "field `x`
    /// of `Point`".
    pub(crate) fn check_visible(
        &self,
        vis: Visibility,
        code: &'static str,
        what: impl FnOnce() -> String,
        span: Span,
        decl: Span,
    ) -> EvalResult<()> {
        let here = self.frames.last().expect("there's always a frame").def;
        match vis {
            Visibility::Restricted(scope) if !self.tcx.is_inside(here, scope) => {
                Err(self.report(self.tcx.private_diag(code, what(), span, decl, scope)))
            }
            _ => Ok(()),
        }
    }

    /// Reports the method or associated constant `inst`, named `name`, if it isn't visible
    /// from the code being evaluated.
    fn check_item_visible(&self, inst: &Instance, name: Ident, ty: Ty) -> EvalResult<()> {
        let def = self.tcx.hir.def(inst.def);
        let kind = match def.kind {
            DefKind::Fn(_) => "method",
            _ => "associated item",
        };
        let what = || format!("{kind} `{}` of `{}`", name.symbol, self.ty_str(ty));
        self.check_visible(
            def.vis,
            "E0624",
            what,
            name.span,
            def.name.map_or(def.span, |n| n.span),
        )
    }

    pub(crate) fn member(&mut self, base: Value, name: Ident, span: Span) -> EvalResult {
        let tcx = self.tcx;
        match &base {
            Value::Type(ty) => return self.type_member(*ty, name, span),
            Value::Module(inst) => return self.module_member(inst, name, span),
            Value::Struct(ty, values) => {
                if let Some(fields) = self.struct_fields(*ty, span)?
                    && let Some(i) = fields.iter().position(|f| f.name.symbol == name.symbol)
                {
                    let what = || format!("field `{}` of `{}`", name.symbol, self.ty_str(*ty));
                    self.check_visible(
                        fields[i].vis,
                        "E0616",
                        what,
                        name.span,
                        fields[i].name.span,
                    )?;
                    return Ok(values[i].clone());
                }
            }
            Value::Tuple(values) => {
                if let Some(i) = crate::eval::place::tuple_index(name, values.len()) {
                    return Ok(values[i].clone());
                }
            }
            _ => {}
        }

        let ty = tcx.type_of_value(&base);
        if let Some(inst) = tcx.find_assoc(ty, name.symbol, span)?
            && matches!(tcx.hir.def(inst.def).kind, DefKind::Fn(_))
        {
            self.check_item_visible(&inst, name, ty)?;
            return Ok(Value::BoundMethod(inst, Box::new(base)));
        }
        // A string literal is a `&str`: its methods are `str`'s.
        if let TyKind::Ref(_, pointee) = tcx.kind(ty)
            && let Some(inst) = tcx.find_assoc(pointee, name.symbol, span)?
            && matches!(tcx.hir.def(inst.def).kind, DefKind::Fn(_))
        {
            self.check_item_visible(&inst, name, pointee)?;
            return Ok(Value::BoundMethod(inst, Box::new(base)));
        }

        let mut diag = Diag::error(format!(
            "no field `{}` on type `{}`",
            name.symbol,
            self.ty_str(ty)
        ))
        .code("E0609")
        .primary(name.span, "unknown field");
        let mut candidates: Vec<String> = vec![];
        if let Some(fields) = self.struct_fields(ty, span)? {
            candidates.extend(fields.iter().map(|f| f.name.symbol.to_string()));
        }
        candidates.extend(self.assoc_names(ty, span)?);
        if let Some(similar) =
            similar_name(name.symbol.as_str(), candidates.iter().map(String::as_str))
        {
            diag = diag.help(format!(
                "a field or method with a similar name exists: `{similar}`"
            ));
        }
        Err(self.report(diag))
    }

    fn assoc_names(&self, ty: Ty, span: Span) -> EvalResult<Vec<String>> {
        let items = self.tcx.assoc_items(ty, span)?;
        Ok(items
            .into_iter()
            .filter_map(|inst| {
                self.tcx
                    .hir
                    .def(inst.def)
                    .name
                    .map(|n| n.symbol.to_string())
            })
            .collect())
    }

    /// `Type.name`: a variant of an enum, or an associated function or constant.
    pub(crate) fn type_member(&mut self, mut ty: Ty, name: Ident, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let mut candidates: Vec<String> = vec![];
        // `Option.Some`: the variant's fields, and so the parameters, are given with it.
        if tcx.is_incomplete(ty) {
            if let TyKind::Adt(inst) = tcx.kind(ty)
                && let DefKind::Enum(e) = &tcx.hir.def(inst.def).kind
                && let Some(index) = e.variants.iter().position(|v| v.name.symbol == name.symbol)
            {
                return match e.variants[index].data {
                    // `Opt.None` for `Opt<T = u8>` is `Opt.<u8>.None`.
                    VariantData::Unit if self.has_defaults(&inst) => {
                        let ty = self.complete_type(ty, span)?;
                        Ok(Value::Variant(ty, index as u32, vec![]))
                    }
                    VariantData::Unit => {
                        let missing = &tcx.adt_generics(inst.def)[inst.generics.len()..];
                        Err(self.cant_tell_generics(ty, missing, span))
                    }
                    _ => Ok(Value::VariantCtor(ty, index as u32)),
                };
            }
            // `Vec.<u8>.new` for `Vec<T, A = Global>`: `Vec.<u8, Global>.new`.
            ty = self.complete_type(ty, span)?;
        }
        if tcx.is_enum(ty) {
            let fields = tcx.adt_fields(ty, span)?;
            let info = fields.enum_info().expect("checked it's an enum");
            if let Some(index) = info
                .variants
                .iter()
                .position(|v| v.name.symbol == name.symbol)
            {
                return Ok(match info.variants[index].kind {
                    VariantKind::Unit => Value::Variant(ty, index as u32, vec![]),
                    _ => Value::VariantCtor(ty, index as u32),
                });
            }
            candidates.extend(info.variants.iter().map(|v| v.name.symbol.to_string()));
        }
        if let Some(inst) = self.scoped_trait_item(ty, name, span)? {
            return match tcx.hir.def(inst.def).kind {
                DefKind::Fn(_) => Ok(Value::Fn(inst)),
                _ => Ok(tcx.assoc_const_value(&inst, ty, span)?),
            };
        }
        if let Some(inst) = tcx.find_assoc(ty, name.symbol, span)? {
            self.check_item_visible(&inst, name, ty)?;
            return match tcx.hir.def(inst.def).kind {
                DefKind::Fn(_) => Ok(Value::Fn(inst)),
                _ => Ok(tcx.assoc_const_value(&inst, ty, span)?),
            };
        }
        if let Some(value) = tcx.builtin_assoc(ty, name.symbol) {
            return Ok(value);
        }
        candidates.extend(self.assoc_names(ty, span)?);

        let what = if tcx.is_enum(ty) {
            "variant or associated item"
        } else {
            "associated item"
        };
        let mut diag = Diag::error(format!(
            "no {what} named `{}` found for `{}`",
            name.symbol,
            self.ty_str(ty)
        ))
        .code("E0599")
        .primary(
            name.span,
            format!("{what} not found in `{}`", self.ty_str(ty)),
        );
        if let Some(similar) =
            similar_name(name.symbol.as_str(), candidates.iter().map(String::as_str))
        {
            diag = diag.help(format!("there is an item with a similar name: `{similar}`"));
        }
        Err(self.report(diag))
    }

    /// `ty.name` as the code it's in narrows it to one trait's item. In a trait, `Self.Output`
    /// is the `Output` of the impl of that trait, with the trait's `<..>` parameters this
    /// code is for: in `Add.<u8>`, it's `Add.<u8>`'s even when `Self` implements `Add.<u16>`
    /// too. Under `where T: Add`, `T.Output` is `Add`'s, whatever other traits give `T` an
    /// `Output`.
    fn scoped_trait_item(
        &mut self,
        ty: Ty,
        name: Ident,
        span: Span,
    ) -> EvalResult<Option<Instance>> {
        if let Some(item) = self.own_trait_item(ty, name, span)? {
            return Ok(Some(item));
        }
        let tcx = self.tcx;
        let mut found: Vec<Instance> = vec![];
        for tr in self.bounds_on(ty) {
            let DefKind::Trait(t) = &tcx.hir.def(tr.def).kind else {
                continue;
            };
            if !t.items.iter().any(|&item| {
                tcx.hir
                    .def(item)
                    .name
                    .is_some_and(|n| n.symbol == name.symbol)
            }) {
                continue;
            }
            let items = tcx.impl_items(ty, Some(&tr), span)?;
            found.extend(items.into_iter().filter(|item| {
                tcx.hir
                    .def(item.def)
                    .name
                    .is_some_and(|n| n.symbol == name.symbol)
            }));
        }
        // With more than one bound giving it, it's as ambiguous as it is without them.
        Ok(if found.len() == 1 { found.pop() } else { None })
    }

    /// The traits the `where` clauses of the code running (its function's, and its
    /// impl's) bound `ty` by.
    fn bounds_on(&mut self, ty: Ty) -> Vec<Instance> {
        let tcx = self.tcx;
        if self.in_bounds {
            return vec![];
        }
        let mut preds = vec![];
        let mut def = self.frames.last().map(|f| f.def);
        while let Some(d) = def {
            match &tcx.hir.def(d).kind {
                DefKind::Fn(f) => preds.extend(&f.where_clause),
                DefKind::Impl(imp) => preds.extend(&imp.where_clause),
                _ => {}
            }
            def = tcx.hir.def(d).parent;
        }
        self.in_bounds = true;
        let mut traits = vec![];
        for pred in preds {
            let WherePredicateKind::Bound(bounded, bounds) = &pred.kind else {
                continue;
            };
            if self.eval_type(*bounded).ok() != Some(ty) {
                continue;
            }
            traits.extend(
                bounds
                    .iter()
                    .filter_map(|&bound| self.eval_trait(bound, Some(ty)).ok()),
            );
        }
        self.in_bounds = false;
        traits
    }

    /// See [`scoped_trait_item`](Self::scoped_trait_item): `Self.name` in a trait, or in an
    /// impl of one, where it's that impl's (or the trait's default), even if other impls of
    /// the trait for other `<..>` arguments give the type a `name` too.
    fn own_trait_item(&mut self, ty: Ty, name: Ident, span: Span) -> EvalResult<Option<Instance>> {
        let tcx = self.tcx;
        if let Some(item) = self.own_impl_item(ty, name, span)? {
            return Ok(Some(item));
        }
        let Some(frame) = self.frames.last() else {
            return Ok(None);
        };
        if frame.self_ty != Some(ty) {
            return Ok(None);
        }
        let mut def = Some(frame.def);
        while let Some(d) = def
            && !matches!(tcx.hir.def(d).kind, DefKind::Trait(_))
        {
            def = tcx.hir.def(d).parent;
        }
        let Some(tr) = def else { return Ok(None) };
        let DefKind::Trait(t) = &tcx.hir.def(tr).kind else {
            unreachable!("found a trait")
        };
        if !t.items.iter().any(|&item| {
            tcx.hir
                .def(item)
                .name
                .is_some_and(|n| n.symbol == name.symbol)
        }) {
            return Ok(None);
        }
        let local = |pat: &PatId| frame.locals.get(pat).cloned();
        let Some(generics) = tcx
            .adt_generics(tr)
            .iter()
            .map(|p| local(&p.pat))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        let Some(captures) = tcx
            .captures(tr)
            .iter()
            .map(local)
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        let tr = Instance {
            generics: generics.into(),
            ..Instance::new(tr, captures.into())
        };
        Ok(tcx
            .impl_items(ty, Some(&tr), span)?
            .into_iter()
            .find(|item| {
                tcx.hir
                    .def(item.def)
                    .name
                    .is_some_and(|n| n.symbol == name.symbol)
            }))
    }

    /// `Self.name` in an impl of a trait, for its type `ty`: the item of that trait.
    fn own_impl_item(&mut self, ty: Ty, name: Ident, span: Span) -> EvalResult<Option<Instance>> {
        let tcx = self.tcx;
        let Some(frame) = self.frames.last() else {
            return Ok(None);
        };
        let mut def = Some(frame.def);
        while let Some(d) = def
            && !matches!(tcx.hir.def(d).kind, DefKind::Impl(_) | DefKind::Trait(_))
        {
            def = tcx.hir.def(d).parent;
        }
        let Some(d) = def else { return Ok(None) };
        let DefKind::Impl(imp) = &tcx.hir.def(d).kind else {
            return Ok(None);
        };
        let Some(of_trait) = imp.of_trait else {
            return Ok(None);
        };
        if self.eval_type(imp.self_ty)? != ty {
            return Ok(None);
        }
        let tr = self.eval_trait(of_trait, Some(ty))?;
        let DefKind::Trait(t) = &tcx.hir.def(tr.def).kind else {
            return Ok(None);
        };
        if !t.items.iter().any(|&item| {
            tcx.hir
                .def(item)
                .name
                .is_some_and(|n| n.symbol == name.symbol)
        }) {
            return Ok(None);
        }
        Ok(tcx
            .impl_items(ty, Some(&tr), span)?
            .into_iter()
            .find(|item| {
                tcx.hir
                    .def(item.def)
                    .name
                    .is_some_and(|n| n.symbol == name.symbol)
            }))
    }

    // -----------------------------------------------------------------------------------------
    // Literals
    // -----------------------------------------------------------------------------------------

    pub(crate) fn eval_struct_lit(
        &mut self,
        ty_expr: Option<ExprId>,
        inits: &[FieldInit],
        expected: Option<Ty>,
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        let target = match ty_expr {
            // `expected` lets `.Rect { .. }` find its enum.
            Some(e) => self.eval_const(e, expected)?,
            None => match expected {
                Some(ty) if tcx.is_struct(ty) => Value::Type(ty),
                _ => {
                    return Err(self.report(
                        Diag::error("can't tell the type of this struct literal")
                            .primary(span, "type needed here")
                            .help("write the type, as in `Point { x: 1, y: 2 }`"),
                    ));
                }
            },
        };
        // A generic struct's `<..>` parameters, if they're not given, are worked out.
        let target = self.complete_value(target, expected);
        let (target, given) = self.infer_struct_lit(target, inits, span)?;
        let mut given = given.map(Vec::into_iter);
        let type_name = match &target {
            Value::Type(ty) => self.ty_str(*ty),
            other => self.value_str(other),
        };
        #[allow(clippy::type_complexity)]
        let (fields, make): (Vec<FieldInfo>, Box<dyn FnOnce(Vec<Value>) -> Value>) = match target {
            Value::Type(ty) if tcx.is_struct(ty) => (
                self.struct_fields(ty, span)?
                    .expect("checked it's a struct"),
                Box::new(move |values| Value::Struct(ty, values)),
            ),
            Value::VariantCtor(ty, index) => {
                let adt = tcx.adt_fields(ty, span)?;
                let variant =
                    &adt.enum_info().expect("variants are of enums").variants[index as usize];
                if variant.kind != VariantKind::Struct {
                    return Err(self.error(
                        span,
                        format!("`{}` is a tuple variant", variant.name.symbol),
                        "use `( .. )` to construct it",
                    ));
                }
                (
                    variant.fields.clone(),
                    Box::new(move |values| Value::Variant(ty, index, values)),
                )
            }
            other => {
                return Err(self.report(
                    Diag::error(format!(
                        "expected struct, found `{}`",
                        self.value_str(&other)
                    ))
                    .code("E0574")
                    .primary(
                        ty_expr.map_or(span, |e| tcx.hir.expr(e).span),
                        "not a struct",
                    ),
                ));
            }
        };
        let mut values: Vec<Option<Value>> = vec![None; fields.len()];
        for init in inits {
            let Some(i) = fields
                .iter()
                .position(|f| f.name.symbol == init.name.symbol)
            else {
                let mut diag = Diag::error(format!(
                    "struct `{type_name}` has no field named `{}`",
                    init.name.symbol
                ))
                .code("E0560")
                .primary(init.name.span, "unknown field");
                if let Some(similar) = similar_name(
                    init.name.symbol.as_str(),
                    fields.iter().map(|f| f.name.symbol.as_str()),
                ) {
                    diag = diag.help(format!("a field with a similar name exists: `{similar}`"));
                }
                return Err(self.report(diag));
            };
            let what = || format!("field `{}` of `{type_name}`", init.name.symbol);
            self.check_visible(
                fields[i].vis,
                "E0451",
                what,
                init.name.span,
                fields[i].name.span,
            )?;
            let value = given.as_mut().and_then(Iterator::next);
            values[i] = Some(self.field_arg(init.value, value, fields[i].ty)?);
        }
        let missing: Vec<_> = fields
            .iter()
            .zip(&values)
            .filter(|(_, v)| v.is_none())
            .map(|(f, _)| format!("`{}`", f.name.symbol))
            .collect();
        if !missing.is_empty() {
            let list = match missing.as_slice() {
                [one] => one.clone(),
                [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
                [] => unreachable!(),
            };
            let fields_word = if missing.len() == 1 {
                "field"
            } else {
                "fields"
            };
            return Err(self.report(
                Diag::error(format!(
                    "missing {fields_word} {list} in initializer of `{type_name}`"
                ))
                .code("E0063")
                .primary(span, format!("missing {list}")),
            ));
        }
        Ok(make(values.into_iter().map(Option::unwrap).collect()))
    }

    pub(crate) fn eval_array_lit(
        &mut self,
        ty_expr: Option<ExprId>,
        elems: &ArrayElems,
        expected: Option<Ty>,
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        // The element type and length, where given.
        let (elem_ty, len) = match ty_expr {
            Some(e) => match tcx.hir.expr(e).kind {
                ExprKind::ArrayTy(len, elem) => {
                    let elem = self.eval_type(elem)?;
                    (Some(elem), len.map(|len| self.eval_usize(len)).transpose()?)
                }
                _ => {
                    let ty = self.eval_type(e)?;
                    match tcx.kind(ty) {
                        TyKind::Array(elem, len) => (Some(elem), Some(len)),
                        _ => {
                            return Err(self.error(
                                tcx.hir.expr(e).span,
                                format!("expected an array type, found `{}`", self.ty_str(ty)),
                                "",
                            ));
                        }
                    }
                }
            },
            None => match expected.map(|ty| tcx.kind(ty)) {
                Some(TyKind::Array(elem, len)) => (Some(elem), Some(len)),
                _ => (None, None),
            },
        };

        let mut values = match elems {
            ArrayElems::List(items) => {
                let mut values = Vec::with_capacity(items.len());
                for &item in items {
                    values.push(self.eval_const(item, elem_ty)?);
                }
                values
            }
            ArrayElems::Repeat(value, count) => {
                let value_span = tcx.hir.expr(*value).span;
                let value = self.eval_const(*value, elem_ty)?;
                let count = self.eval_usize(*count)?;
                let ty = tcx.type_of_value(&value);
                // Copying it would copy what it owns.
                if count > 1 && !tcx.is_copy(ty, value_span) {
                    return Err(self.report(
                        Diag::error(format!("can't repeat a `{}` in an array", self.ty_str(ty)))
                            .code("E0277")
                            .primary(value_span, format!("`{}` isn't `Copy`", self.ty_str(ty)))
                            .note("only a value that can be copied can fill more than one element"),
                    ));
                }
                if count == 0 {
                    self.drop_value(value, value_span)?;
                    vec![]
                } else {
                    vec![value; count as usize]
                }
            }
        };
        if let Some(len) = len
            && values.len() as u64 != len
        {
            return Err(
                self.report(Diag::error("mismatched types").code("E0308").primary(
                    span,
                    format!(
                        "expected an array with {} elements, found {}",
                        len,
                        plural(values.len(), "element")
                    ),
                )),
            );
        }
        // Without a type given, the elements' type: the first one that isn't a bare literal's.
        let elem_ty = match elem_ty {
            Some(ty) => ty,
            None => {
                let types: Vec<Ty> = values.iter().map(|v| tcx.type_of_value(v)).collect();
                match types
                    .iter()
                    .find(|&&t| t != tcx.types.untyped_int)
                    .or(types.first())
                {
                    Some(&ty) => ty,
                    None => {
                        return Err(self.report(
                            Diag::error("can't tell the element type of this empty array")
                                .primary(span, "")
                                .help("write the type, as in `[0]u8 {}`"),
                        ));
                    }
                }
            }
        };
        for value in &mut values {
            *value = self.coerce(std::mem::replace(value, Value::UNIT), elem_ty, span)?;
        }
        Ok(Value::Array(elem_ty, values))
    }
}
