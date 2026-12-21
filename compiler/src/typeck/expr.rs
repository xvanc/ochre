//! Checking expressions.

use crate::{
    ast::{BinOpKind, LiteralKind, Mutability, UnOpKind},
    diagnostics::{Diag, similar_name},
    eval::{Value, plural},
    hir::{
        ArrayElems, Block, DefKind, ExprId, ExprKind, FieldInit, MatchSource, PatKind, Res,
        StmtKind,
    },
    span::Span,
    tcx::{FieldInfo, LangItem, TraitMember, VariantKind, is_overloadable},
    ty::{InferTy, Ty, TyKind},
    typeck::{Autoderef, BreakCtx, FnCtxt},
};

fn is_comparison(op: BinOpKind) -> bool {
    matches!(
        op,
        BinOpKind::Eq
            | BinOpKind::Ne
            | BinOpKind::Lt
            | BinOpKind::Le
            | BinOpKind::Gt
            | BinOpKind::Ge
    )
}

pub(super) fn op_str(op: BinOpKind) -> &'static str {
    match op {
        BinOpKind::Add => "+",
        BinOpKind::Sub => "-",
        BinOpKind::Mul => "*",
        BinOpKind::Div => "/",
        BinOpKind::Rem => "%",
        BinOpKind::And => "&",
        BinOpKind::Or => "|",
        BinOpKind::Xor => "^",
        BinOpKind::Shl => "<<",
        BinOpKind::Shr => ">>",
        BinOpKind::Eq => "==",
        BinOpKind::Ne => "!=",
        BinOpKind::Lt => "<",
        BinOpKind::Le => "<=",
        BinOpKind::Gt => ">",
        BinOpKind::Ge => ">=",
        BinOpKind::LAnd => "&&",
        BinOpKind::LOr => "||",
    }
}

impl FnCtxt<'_, '_> {
    /// Checks `id` and records its type. `expected` is the type the context wants, if it's
    /// known: it gives `.Name` its enum and an array literal its element type, but the
    /// caller still coerces to it.
    pub(super) fn check_expr(&mut self, id: ExprId, expected: Option<Ty>) -> Ty {
        let expected = expected.map(|t| self.member_expected(id, t));
        self.checking.push(id);
        let mut ty = self.check_expr_kind(id, expected);
        self.checking.pop();
        // A struct with no fields, named where its value is wanted, is the value; so is
        // one a block or branch ends with, which is checked with what's wanted too.
        if let Some(expected) = expected
            && !self.heads.contains(&id)
            && self.shallow(ty) == self.tcx.types.type_
            && let Some(&Value::Type(unit)) = self.r.consts.get(&id)
            && let Some(unit) = self.tcx.unit_value_for(unit, self.resolve(expected))
        {
            self.r.consts.insert(id, Value::Struct(unit, vec![]));
            ty = unit;
        }
        self.r.expr_tys.insert(id, ty);
        ty
    }

    /// What to expect of `id` where a `ty` is wanted: if that's a union and `id` is
    /// written for one of its members, that member, as for `.None` or `.{ x: 1 }`. (The
    /// value is then converted to the union.) Otherwise `ty`.
    fn member_expected(&self, id: ExprId, ty: Ty) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let Some(members) = tcx.union_members(self.shallow(ty)) else {
            return ty;
        };
        let span = hir.expr(id).span;
        let has_variant = |m: Ty, name: crate::symbol::Symbol| {
            tcx.is_enum(m)
                && tcx.adt_fields(m, span).is_ok_and(|adt| {
                    adt.enum_info()
                        .is_some_and(|info| info.variants.iter().any(|v| v.name.symbol == name))
                })
        };
        let of_def = |m: Ty, def: crate::hir::DefId| matches!(tcx.kind(m), TyKind::Adt(inst) if inst.def == def);
        // What names the member: `.Name`, or an imported variant like `None`.
        let head = match &hir.expr(id).kind {
            ExprKind::Call(callee, _) => *callee,
            ExprKind::StructLit(Some(ty), _) => *ty,
            _ => id,
        };
        let candidates: Vec<Ty> = match &hir.expr(head).kind {
            ExprKind::InferredMember(name) => members
                .iter()
                .copied()
                .filter(|&m| has_variant(m, name.symbol))
                .collect(),
            ExprKind::Name(_, Res::Variant(def, _)) => members
                .iter()
                .copied()
                .filter(|&m| of_def(m, *def))
                .collect(),
            _ => match &hir.expr(id).kind {
                ExprKind::StructLit(None, _) => members
                    .iter()
                    .copied()
                    .filter(|&m| tcx.is_struct(m))
                    .collect(),
                ExprKind::ArrayLit(None, _) => members
                    .iter()
                    .copied()
                    .filter(|&m| matches!(tcx.kind(m), TyKind::Array(..)))
                    .collect(),
                ExprKind::Tuple(elems) => members
                    .iter()
                    .copied()
                    .filter(
                        |&m| matches!(tcx.kind(m), TyKind::Tuple(tys) if tys.len() == elems.len()),
                    )
                    .collect(),
                _ => vec![],
            },
        };
        match candidates.as_slice() {
            [member] => *member,
            _ => ty,
        }
    }

    /// The type of `id`, an expression building a type (or a struct, enum, trait, or module
    /// defined here) from locals only known as the code runs (see [`Self::is_built`]): only
    /// its parts are checked now, and it's built as the code runs.
    fn check_built(&mut self, id: ExprId) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let type_ = tcx.types.type_;
        let ty = match &hir.expr(id).kind {
            ExprKind::PtrTy(_, inner) | ExprKind::SliceTy(inner) => {
                self.check_coerce(*inner, type_);
                type_
            }
            ExprKind::UnionTy(members) => {
                for &member in members {
                    self.check_coerce(member, type_);
                }
                type_
            }
            ExprKind::ArrayTy(Some(len), elem) => {
                self.check_coerce(*len, tcx.types.usize);
                self.check_coerce(*elem, type_);
                type_
            }
            ExprKind::Instantiate(base, args) => {
                // A generic struct or enum is given its `<..>` parameters as the code runs; a
                // function, whose instance has to be known to check a call of it, is given
                // opaque types for them.
                let generic_adt = match self.const_value(*base) {
                    Ok(Value::Type(ty)) => tcx.is_incomplete(ty),
                    Ok(Value::Fn(inst)) => return self.instantiate_opaque(id, inst, args),
                    _ => return self.error_ty(),
                };
                if !generic_adt {
                    self.emit(
                        Diag::error("`.<..>` needs its parameters known while compiling here")
                            .primary(self.span(id), "")
                            .note(
                                "as the code runs, only a generic struct or enum can be given them",
                            ),
                    );
                    return self.error_ty();
                }
                for &arg in args {
                    self.check_expr(arg, None);
                }
                type_
            }
            ExprKind::Def(def) => match &hir.def(*def).kind {
                DefKind::Struct(_) | DefKind::Enum(_) => type_,
                DefKind::Trait(_) => tcx.types.trait_,
                DefKind::Mod { .. } => tcx.types.module,
                _ => {
                    self.emit(
                        Diag::error(format!(
                            "this {} uses values only known as the code runs, which it can't yet",
                            hir.def(*def).kind.descr()
                        ))
                        .primary(self.span(id), ""),
                    );
                    return self.error_ty();
                }
            },
            kind => unreachable!("`{kind:?}` isn't built as the code runs"),
        };
        self.r.built.insert(id);
        ty
    }

    /// The type of `id`, `f.<..>` where `f` is the function `inst` and some of `args` use
    /// locals only known as the code runs: those are [opaque types](TyKind::Opaque), as in
    /// `zeroed.<t>()`. Which instance it is is worked out as the code runs.
    fn instantiate_opaque(&mut self, id: ExprId, inst: crate::ty::Instance, args: &[ExprId]) -> Ty {
        let tcx = self.tcx;
        let mut values = Vec::with_capacity(args.len());
        for &arg in args {
            let value = if self.runtime_local_in(arg).is_some() {
                Value::Type(self.opaque_type(arg))
            } else {
                match self.const_value(arg) {
                    Ok(value) => value,
                    Err(_) => return self.error_ty(),
                }
            };
            values.push(value);
        }
        let span = self.span(id);
        let Ok(inst) = self.eval(|ev| ev.instantiate_values(inst, values, span)) else {
            return self.error_ty();
        };
        let value = Value::Fn(inst);
        let ty = tcx.type_of_value(&value);
        self.r.consts.insert(id, value);
        ty
    }

    /// The type of `id`, an expression that must be worked out while compiling, as a
    /// value of a compile-time-only type is: it's evaluated, and its value recorded.
    fn check_const(&mut self, id: ExprId) -> Ty {
        match self.const_value(id) {
            Ok(value) => self.tcx.type_of_value(&value),
            Err(_) => self.error_ty(),
        }
    }

    fn check_expr_kind(&mut self, id: ExprId, expected: Option<Ty>) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let expr = hir.expr(id);
        let span = expr.span;
        match &expr.kind {
            ExprKind::Block(block, label) => {
                self.check_block_expr(id, block, label.is_some(), expected)
            }
            ExprKind::Name(_, res) => match res {
                Res::Local(pat) => match self.r.comptime_locals.get(pat) {
                    Some(value) => {
                        let value = value.clone();
                        self.r.consts.insert(id, value.clone());
                        tcx.type_of_value(&value)
                    }
                    None => self
                        .r
                        .local_tys
                        .get(pat)
                        .copied()
                        .unwrap_or_else(|| self.error_ty()),
                },
                Res::Def(def) => {
                    let is_global = matches!(hir.def(*def).kind, DefKind::Global(_));
                    // A static's or constant's type is the one written, or its value's: not
                    // always what its value says (a function pointer's value is the function).
                    // A constant using `const` parameters around it has one per instance, so
                    // that comes from its value.
                    let declared = is_global
                        || matches!(hir.def(*def).kind, DefKind::Const { .. })
                            && tcx.captures(*def).is_empty();
                    // Only looked at, not moved out of: whether it's moved is for how it's
                    // used, which building MIR works out.
                    let value = match self.eval(|ev| ev.eval_res(Res::Def(*def), None, span)) {
                        Ok(value) => value,
                        Err(_) => return self.error_ty(),
                    };
                    let ty = if declared {
                        match tcx.global_ty(*def, span) {
                            Ok(ty) => ty,
                            Err(_) => return self.error_ty(),
                        }
                    } else {
                        tcx.type_of_value(&value)
                    };
                    // A constant whose value is a function but whose type is a pointer to one,
                    // `const P: fn(): u8 = two;`: the function, made a pointer where it's used.
                    if !is_global
                        && matches!(value, Value::Fn(_))
                        && matches!(tcx.kind(ty), TyKind::FnPtr(_))
                    {
                        self.r.coercions.insert(id, ty);
                    }
                    // A static is read at run time, unless its type only exists while
                    // compiling.
                    if !is_global || self.is_comptime_only(ty) {
                        self.r.consts.insert(id, value);
                    }
                    ty
                }
                // An imported variant, as `None`: what's expected gives a generic enum its
                // `<..>` parameters.
                Res::Variant(..) => {
                    let expected = expected
                        .map(|t| self.resolve(t))
                        .filter(|&t| !self.has_vars(t));
                    match self.const_value_expecting(id, expected) {
                        Ok(value) => tcx.type_of_value(&value),
                        Err(_) => self.error_ty(),
                    }
                }
                Res::SelfTy(_) | Res::Prim(_) => self.check_const(id),
                Res::Err => self.error_ty(),
            },
            ExprKind::InferredMember(name) => {
                // A type with an error has been reported.
                if expected.is_some_and(|t| matches!(tcx.kind(self.shallow(t)), TyKind::Error)) {
                    return self.error_ty();
                }
                // Still a union: no one member has this variant (see `member_expected`).
                if let Some(union) = expected.map(|t| self.shallow(t))
                    && let Some(members) = tcx.union_members(union)
                {
                    let with: Vec<String> = members
                        .iter()
                        .filter(|&&m| {
                            tcx.is_enum(m)
                                && tcx.adt_fields(m, span).is_ok_and(|adt| {
                                    adt.enum_info().is_some_and(|info| {
                                        info.variants.iter().any(|v| v.name.symbol == name.symbol)
                                    })
                                })
                        })
                        .map(|&m| self.ty_str(m))
                        .collect();
                    let union_str = self.ty_str(union);
                    let diag = match with.as_slice() {
                        [] => Diag::error(format!(
                            "no member of `{union_str}` has a variant `{}`",
                            name.symbol
                        ))
                        .primary(span, "")
                        .note(format!(
                            "its members are {}",
                            members
                                .iter()
                                .map(|&m| format!("`{}`", self.ty_str(m)))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )),
                        [first, ..] => Diag::error(format!(
                            "can't tell which member of `{union_str}` `.{}` is",
                            name.symbol
                        ))
                        .primary(
                            span,
                            format!(
                                "{} have a variant `{}`",
                                with.iter()
                                    .map(|w| format!("`{w}`"))
                                    .collect::<Vec<_>>()
                                    .join(" and "),
                                name.symbol
                            ),
                        )
                        .help(format!("name the type, as in `{first}.{}`", name.symbol)),
                    };
                    self.emit(diag);
                    return self.error_ty();
                }
                let Some(ty) = expected
                    .map(|t| self.shallow(t))
                    .filter(|&t| tcx.is_enum(t))
                else {
                    self.emit(
                        Diag::error(format!("can't tell what `.{}` is a member of", name.symbol))
                            .primary(span, "type needed here")
                            .help(format!("write the type, as in `Type.{}`", name.symbol)),
                    );
                    return self.error_ty();
                };
                match self.eval(|ev| ev.type_member(ty, *name, span)) {
                    Ok(value) => {
                        let ty = tcx.type_of_value(&value);
                        self.r.consts.insert(id, value);
                        ty
                    }
                    Err(_) => self.error_ty(),
                }
            }
            ExprKind::Def(_)
            | ExprKind::Instantiate(..)
            | ExprKind::PtrTy(..)
            | ExprKind::SliceTy(_)
            | ExprKind::UnionTy(_)
            | ExprKind::ArrayTy(Some(_), _)
                if self.is_built(id) =>
            {
                self.check_built(id)
            }
            // The `const` block that's the whole body, checked on its own.
            ExprKind::Comptime(block) if self.inst.expr.is_some_and(|c| c.expr == id) => {
                self.check_block_expr(id, block, false, expected)
            }
            ExprKind::Comptime(_) => match self.const_expr_value(id, expected) {
                Ok(value) => tcx.type_of_value(&value),
                Err(_) => self.error_ty(),
            },
            ExprKind::Builtin(_)
            | ExprKind::Def(_)
            | ExprKind::Instantiate(..)
            | ExprKind::NeverTy
            | ExprKind::PtrTy(..)
            | ExprKind::SliceTy(_)
            | ExprKind::ArrayTy(..)
            | ExprKind::DynTy(_)
            | ExprKind::UnionTy(_)
            | ExprKind::AssocBinding(..)
            | ExprKind::FnTy(..) => self.check_const(id),
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Bool(_) => tcx.types.bool,
                LiteralKind::Char(_) => tcx.types.char,
                LiteralKind::Str(_) => tcx.types.str_ref,
                LiteralKind::ByteChar(_) => tcx.int(crate::hir::IntTy::unsigned(8)),
                LiteralKind::ByteStr(s) => tcx.bytes_literal_ty(*s, false),
                LiteralKind::CStr(s) => tcx.bytes_literal_ty(*s, true),
                LiteralKind::Int(..) => tcx.types.untyped_int,
                LiteralKind::Float(_) => tcx.types.untyped_float,
            },
            ExprKind::Item(_) | ExprKind::ExternBlock(_) => tcx.types.unit,
            // A `let` is `()`: what it binds belongs to the variables.
            ExprKind::Let(pat, ty, init) => {
                self.check_let(*pat, *ty, *init);
                tcx.types.unit
            }
            ExprKind::Field(base, name) => {
                let base_ty = self.check_expr(*base, None);
                if self.is_comptime_only(base_ty) && !self.is_untyped(base_ty) {
                    // A member of a type or module: `Color.Red`, `core.ptr`. What's expected
                    // gives a generic enum its `<..>` parameters, as in `Option.None`.
                    let expected = expected
                        .map(|t| self.resolve(t))
                        .filter(|&t| !self.has_vars(t));
                    return match self.const_value_expecting(id, expected) {
                        Ok(value) => tcx.type_of_value(&value),
                        Err(_) => self.error_ty(),
                    };
                }
                // A field or associated constant a trait gives the type (through
                // references): an impl's, or through a `dyn`, the trait's.
                if let Err(ty) = self.find_field(base_ty, *name, span)
                    && !self.has_vars(ty)
                {
                    match tcx.find_trait_member(self.resolve(ty), name.symbol, span) {
                        Ok(Some((TraitMember::Const(value), ty))) => {
                            self.r.consts.insert(id, value);
                            return ty;
                        }
                        Ok(Some((member, ty))) => {
                            self.r.trait_members.insert(id, member);
                            return ty;
                        }
                        Ok(None) => {}
                        Err(_) => return self.error_ty(),
                    }
                }
                // A field of what a `Deref` impl leads to.
                if self.find_field(base_ty, *name, span).is_err() {
                    let found =
                        self.autoderef_steps(base_ty, span)
                            .into_iter()
                            .find_map(|(ty, steps)| {
                                let overloaded = steps
                                    .iter()
                                    .any(|s| matches!(s, Autoderef::Overloaded { .. }));
                                let field = self
                                    .find_field(ty, *name, span)
                                    .ok()
                                    .filter(|_| overloaded)?;
                                Some((ty, steps, field))
                            });
                    if let Some((ty, steps, field)) = found {
                        self.record_autoderefs(*base, steps);
                        self.check_field_visible(ty, *name, span);
                        return field;
                    }
                }
                self.field_ty(base_ty, *name, span)
            }
            ExprKind::Paren(inner) => {
                let ty = self.check_expr(*inner, expected);
                // What's known of it is known of the parentheses.
                if let Some(value) = self.r.consts.get(inner).cloned() {
                    self.r.consts.insert(id, value);
                }
                ty
            }
            // `?`'s `Try` and `FromResidual`: the trait `core` marks with `#[lang(..)]`,
            // checked as if it had been named.
            ExprKind::LangItem(item) => {
                let Some(def) = tcx.lang_item(*item) else {
                    self.emit(
                        Diag::error(format!("`core` has no `#[lang({})]` trait", item.name()))
                            .primary(span, "needed for this"),
                    );
                    return self.error_ty();
                };
                let value = match self.eval(|ev| ev.eval_res(Res::Def(def), None, span)) {
                    Ok(value) => value,
                    Err(_) => return self.error_ty(),
                };
                self.r.consts.insert(id, value.clone());
                tcx.type_of_value(&value)
            }

            ExprKind::Break(dest, value) => {
                let Ok(target) = dest.target else {
                    return tcx.types.never;
                };
                self.check_break(target, *value, span);
                tcx.types.never
            }
            ExprKind::Continue(_) => tcx.types.never,
            // Like a statement with `;`: its value is dropped. A body that never finishes
            // doesn't make the `defer` statement diverge: it only runs as the block is left.
            ExprKind::Defer(body) => {
                self.check_expr(*body, None);
                tcx.types.unit
            }
            ExprKind::Return(value) => {
                let ret = self.ret;
                match value {
                    Some(value) => {
                        self.check_coerce(*value, ret);
                    }
                    None => {
                        if !self.can_coerce(tcx.types.unit, ret) {
                            self.emit(
                                Diag::error(
                                    "`return;` in a function whose return type is not `()`",
                                )
                                .code("E0069")
                                .primary(span, format!("return type is `{}`", self.ty_str(ret))),
                            );
                        }
                    }
                }
                tcx.types.never
            }
            ExprKind::If(cond, then, els) => {
                self.check_coerce(*cond, tcx.types.bool);
                // Only the branch taken is checked, when that's known while checking.
                if self.known_while_checking(*cond)
                    && let Ok(Value::Bool(taken)) = self.const_value(*cond)
                {
                    self.r.pruned.insert(id, taken);
                    // Joined alone, so an untyped value gets the type wanted, as two would.
                    let branch = match (taken, els) {
                        (true, Some(_)) => {
                            let (ty, tail) = self.check_block(then, expected);
                            (tail, ty, then.span)
                        }
                        (false, Some(els)) => {
                            (Some(*els), self.check_expr(*els, expected), self.span(*els))
                        }
                        (true, None) => {
                            self.check_block(then, Some(tcx.types.unit));
                            return tcx.types.unit;
                        }
                        (false, None) => return tcx.types.unit,
                    };
                    // Untyped and constant, it stays untyped (see `join`).
                    let constant = self.r.comptime_only
                        || match (taken, els) {
                            (true, _) => self.block_is_constant(then),
                            (false, Some(els)) => self.is_constant(*els),
                            (false, None) => false,
                        };
                    return self.join(&[branch], expected, "`if` and `else`", constant);
                }
                let (then_ty, then_tail) = self.check_block(then, expected);
                match els {
                    None => {
                        if !self.unit_or_never(then_ty) {
                            self.emit(
                                Diag::error("`if` may be missing an `else` clause")
                                    .code("E0317")
                                    .primary(
                                        then_tail.map_or(then.span, |t| self.span(t)),
                                        format!(
                                            "found `{}`, but without an `else` this is `()`",
                                            self.ty_str(then_ty)
                                        ),
                                    ),
                            );
                        }
                        tcx.types.unit
                    }
                    Some(els) => {
                        let else_ty = self.check_expr(*els, expected);
                        let constant = self.r.comptime_only || self.is_constant(id);
                        self.join(
                            &[
                                (then_tail, then_ty, then.span),
                                (Some(*els), else_ty, self.span(*els)),
                            ],
                            expected,
                            "`if` and `else`",
                            constant,
                        )
                    }
                }
            }
            ExprKind::While(cond, body, els, _) => {
                self.breaks.insert(
                    id,
                    BreakCtx {
                        expected,
                        ty: None,
                        broken: false,
                    },
                );
                self.check_coerce(*cond, tcx.types.bool);
                self.check_loop_body(body);
                self.finish_loop_with_else(id, *els, expected)
            }
            ExprKind::Loop(body, _) => {
                self.breaks.insert(
                    id,
                    BreakCtx {
                        expected,
                        ty: None,
                        broken: false,
                    },
                );
                self.check_loop_body(body);
                let ctx = self.breaks.remove(&id).expect("inserted above");
                match (ctx.broken, ctx.ty) {
                    (false, _) => tcx.types.never,
                    (true, Some(ty)) => ty,
                    (true, None) => tcx.types.unit,
                }
            }
            ExprKind::For(pat, iter, body, els, _) => {
                let iter_ty = self.check_expr(*iter, None);
                let elem = match self.kind(iter_ty) {
                    TyKind::Range(t) => t,
                    TyKind::Array(t, _) => t,
                    TyKind::Ref(m, inner) => match self.kind(inner) {
                        TyKind::Array(t, _) | TyKind::Slice(t) => tcx.intern(TyKind::Ref(m, t)),
                        _ => self.not_iterable(*iter, iter_ty),
                    },
                    TyKind::Error => self.error_ty(),
                    _ => self.not_iterable(*iter, iter_ty),
                };
                let elem = if self.is_untyped(elem) {
                    // `for x in .{1, 2}`: the elements need a type at run time.
                    let runtime = self.runtime_ty(iter_ty);
                    self.coerce(*iter, iter_ty, runtime);
                    match self.kind(runtime) {
                        TyKind::Array(t, _) | TyKind::Range(t) => t,
                        _ => self.error_ty(),
                    }
                } else {
                    elem
                };
                self.check_pat_irrefutable(*pat, elem, "`for` loop");
                self.breaks.insert(
                    id,
                    BreakCtx {
                        expected,
                        ty: None,
                        broken: false,
                    },
                );
                self.check_loop_body(body);
                self.finish_loop_with_else(id, *els, expected)
            }
            ExprKind::Range(lo, hi, _) => self.check_range(*lo, *hi, expected, span),
            ExprKind::Match(scrutinee, arms, source) => {
                // `x?`: `match Try.branch(x) { .., .Break(r) => return FromResidual.from_residual(r) }`.
                if matches!(source, MatchSource::Try) {
                    self.try_calls.insert(*scrutinee, id);
                    if let Some(arm) = arms.get(1)
                        && let ExprKind::Return(Some(call)) = hir.expr(arm.body).kind
                    {
                        self.try_calls.insert(call, id);
                    }
                }
                let mut scrutinee_ty = self.check_expr(*scrutinee, None);
                if self.is_untyped(scrutinee_ty) {
                    let runtime = self.runtime_ty(scrutinee_ty);
                    self.coerce(*scrutinee, scrutinee_ty, runtime);
                    scrutinee_ty = runtime;
                }
                self.matches.push((id, scrutinee_ty));
                let mut branches = Vec::with_capacity(arms.len());
                for arm in arms {
                    self.check_pat_top(arm.pat, scrutinee_ty);
                    if let Some(guard) = arm.guard {
                        self.check_coerce(guard, tcx.types.bool);
                    }
                    let ty = self.check_expr(arm.body, expected);
                    branches.push((Some(arm.body), ty, self.span(arm.body)));
                }
                if arms.is_empty() {
                    return tcx.types.never;
                }
                let constant = self.r.comptime_only || self.is_constant(id);
                self.join(&branches, expected, "`match` arms", constant)
            }
            ExprKind::Is(scrutinee, pat) => {
                let mut ty = self.check_expr(*scrutinee, None);
                if self.is_untyped(ty) {
                    let runtime = self.runtime_ty(ty);
                    self.coerce(*scrutinee, ty, runtime);
                    ty = runtime;
                }
                // A type narrowed by the pattern: `u32 is ..=9`.
                if self.shallow(ty) == tcx.types.type_ {
                    return self.check_const(id);
                }
                self.check_pat_top(*pat, ty);
                tcx.types.bool
            }

            ExprKind::Call(callee, args) => self.check_call(id, *callee, args, expected),
            ExprKind::Index(base, index) => {
                let base_ty = self.check_expr(*base, None);
                self.check_coerce(*index, tcx.types.usize);
                let mut ty = base_ty;
                loop {
                    match self.kind(ty) {
                        TyKind::Array(elem, _) | TyKind::Slice(elem) => return elem,
                        TyKind::Ref(_, inner) => ty = inner,
                        TyKind::Error => return ty,
                        _ => {
                            self.emit(
                                Diag::error(format!(
                                    "cannot index into a value of type `{}`",
                                    self.ty_str(base_ty)
                                ))
                                .code("E0608")
                                .primary(span, ""),
                            );
                            return self.error_ty();
                        }
                    }
                }
            }
            ExprKind::Cast(inner, ty) => {
                let target = self.eval_type(*ty);
                let mut from = self.check_expr(*inner, None);
                // A struct with no fields, as itself or a union with it: `A as (A | B)`.
                if self.shallow(from) == tcx.types.type_
                    && let Some(&Value::Type(unit)) = self.r.consts.get(inner)
                    && let Some(unit) = tcx.unit_value_for(unit, target)
                {
                    self.r.consts.insert(*inner, Value::Struct(unit, vec![]));
                    self.r.expr_tys.insert(*inner, unit);
                    from = unit;
                }
                if self.is_untyped(from) {
                    // Untyped values only exist while compiling, so this is done now.
                    let Ok(value) = self.const_value(*inner) else {
                        return self.error_ty();
                    };
                    let cast = self.eval(|ev| ev.cast(value, target, span));
                    if let Ok(value) = cast {
                        self.r.consts.insert(id, value);
                    }
                    return target;
                }
                self.check_cast(from, target, span);
                target
            }
            ExprKind::AddrOf(m, inner) => self.check_addr_of(id, *m, *inner, expected),
            ExprKind::RawDeref(inner) => {
                let ty = self.check_expr(*inner, None);
                match self.kind(ty) {
                    TyKind::Ptr(_, pointee) | TyKind::Ref(_, pointee) => pointee,
                    TyKind::Error => ty,
                    _ => {
                        self.emit(
                            Diag::error(format!(
                                "type `{}` cannot be dereferenced with `->*`",
                                self.ty_str(ty)
                            ))
                            .code("E0614")
                            .primary(span, "")
                            .note("`->*` reads through raw pointers"),
                        );
                        self.error_ty()
                    }
                }
            }
            ExprKind::StructLit(ty_expr, inits) => {
                self.check_struct_lit(*ty_expr, inits, expected, span)
            }
            ExprKind::ArrayLit(ty_expr, elems) => {
                self.check_array_lit(*ty_expr, elems, expected, span)
            }
            ExprKind::Tuple(elems) => {
                let elem_expected: Vec<Option<Ty>> = match expected.map(|t| self.kind(t)) {
                    Some(TyKind::Tuple(tys)) if tys.len() == elems.len() => {
                        tys.iter().map(|&t| Some(t)).collect()
                    }
                    Some(TyKind::Type) => vec![Some(tcx.types.type_); elems.len()],
                    _ => vec![None; elems.len()],
                };
                let tys: Vec<Ty> = elems
                    .iter()
                    .zip(elem_expected)
                    .map(|(&e, exp)| self.check_expr(e, exp))
                    .collect();
                let ty = tcx.intern(TyKind::Tuple(tys.into()));
                if self.is_comptime_only(ty) && !self.is_untyped(ty) {
                    // A tuple of types: a tuple type.
                    let _ = self.const_value(id);
                }
                ty
            }

            ExprKind::Assign(lhs, rhs) => {
                let lhs_ty = self.check_expr(*lhs, None);
                self.check_coerce(*rhs, lhs_ty);
                self.check_assignable(*lhs);
                tcx.types.unit
            }
            ExprKind::AssignOp(op, lhs, rhs) => {
                let lhs_ty = self.check_expr(*lhs, None);
                // On a struct or enum, `a += b` is `a.add_assign(b)`.
                if matches!(self.kind(lhs_ty), TyKind::Adt(_)) {
                    let bin: BinOpKind = op.value.into();
                    self.check_overloaded_op(
                        id,
                        LangItem::OpAssign(bin),
                        op_str(bin),
                        *lhs,
                        lhs_ty,
                        &[*rhs],
                        None,
                    );
                    return tcx.types.unit;
                }
                // The result is of the base type, which needs checking to go back in.
                if let TyKind::Pattern(..) = self.kind(lhs_ty) {
                    let ty = self.ty_str(lhs_ty);
                    let op = op_str(op.value.into());
                    self.emit(
                        Diag::error(format!("`{op}=` can't change a `{ty}` in place"))
                            .primary(span, "")
                            .note(format!("`{op}` works on the base type, `{}`", self.ty_str(tcx.pattern_base(lhs_ty))))
                            .help(format!("write `x = (x {op} y) as ({ty})`, which checks the result as the code runs")),
                    );
                    self.check_expr(*rhs, None);
                    return tcx.types.unit;
                }
                let shift = matches!(op.value.into(), BinOpKind::Shl | BinOpKind::Shr);
                let rhs_ty = self.check_expr(*rhs, if shift { None } else { Some(lhs_ty) });
                let rhs_ty = self.convert_to_base(*rhs, rhs_ty);
                let result = self.binop_ty(op.value.into(), *lhs, lhs_ty, *rhs, rhs_ty, span);
                if !self.unify(result, lhs_ty) {
                    self.mismatch(span, lhs_ty, result);
                }
                self.check_assignable(*lhs);
                tcx.types.unit
            }
            ExprKind::BinOp(op, lhs, rhs) => {
                let op = op.value;
                if matches!(op, BinOpKind::LAnd | BinOpKind::LOr) {
                    self.check_coerce(*lhs, tcx.types.bool);
                    self.check_coerce(*rhs, tcx.types.bool);
                    return tcx.types.bool;
                }
                // An arithmetic result has the type wanted of it; a comparison's operands
                // don't.
                let lhs_expected = if is_comparison(op) {
                    None
                } else {
                    expected.filter(|&t| matches!(self.kind(t), TyKind::Int(_) | TyKind::Float(_)))
                };
                let lhs_ty = self.check_expr(*lhs, lhs_expected);
                // `A | B` on two types, a union: worked out now, unless a side is only known
                // as the code runs (in a function that only runs while compiling).
                if op == BinOpKind::Or && self.shallow(lhs_ty) == tcx.types.type_ {
                    self.check_coerce(*rhs, tcx.types.type_);
                    if self.runtime_local_in(id).is_none()
                        && self
                            .fold_untyped(id, &[*lhs, *rhs], |ev, v, span| {
                                ev.binop_values(op, v[0].clone(), v[1].clone(), span)
                            })
                            .is_err()
                    {
                        return self.error_ty();
                    }
                    return tcx.types.type_;
                }
                // On a struct or enum, `a + b` is `a.add(b)`.
                if is_overloadable(op) && matches!(self.kind(lhs_ty), TyKind::Adt(_)) {
                    return self.check_overloaded_op(
                        id,
                        LangItem::Op(op),
                        op_str(op),
                        *lhs,
                        lhs_ty,
                        &[*rhs],
                        expected,
                    );
                }
                let lhs_ty = self.convert_to_base(*lhs, lhs_ty);
                // Untyped operands stay untyped, as in Go: an operation on two of them is
                // worked out exactly, and only its result takes the type wanted. So
                // `const A: u8 = HUGE >> 98;` is fine, `let x: f64 = 0.1 + 0.2;` is 0.3
                // rounded once, and `200 + 100` as a `u8` is out of range. With a typed
                // operand, an untyped one takes its type (in `binop_ty`).
                let rhs_expected = match op {
                    BinOpKind::Shl | BinOpKind::Shr => None,
                    _ if self.is_untyped(lhs_ty) => lhs_expected,
                    _ => Some(lhs_ty),
                };
                let rhs_ty = self.check_expr(*rhs, rhs_expected);
                let rhs_ty = self.convert_to_base(*rhs, rhs_ty);
                let ty = self.binop_ty(op, *lhs, lhs_ty, *rhs, rhs_ty, span);
                // On untyped constants, worked out now: the value has no type to be
                // computed in at run time.
                let untyped = self.is_untyped(ty)
                    || is_comparison(op) && self.is_untyped(lhs_ty) && self.is_untyped(rhs_ty);
                if untyped
                    && self.runtime_local_in(id).is_none()
                    && self
                        .fold_untyped(id, &[*lhs, *rhs], |ev, v, span| {
                            ev.binop_values(op, v[0].clone(), v[1].clone(), span)
                        })
                        .is_err()
                {
                    return self.error_ty();
                }
                ty
            }
            ExprKind::UnOp(op, inner) => match op.value {
                UnOpKind::Deref => {
                    let ty = self.check_expr(*inner, None);
                    match self.kind(ty) {
                        // `*T`, a pointer type.
                        TyKind::Type => self.check_const(id),
                        TyKind::Ref(_, pointee) => pointee,
                        TyKind::Error => ty,
                        // `*x` through `x`'s `Deref` impl.
                        TyKind::Adt(_)
                            if let Some(target) = self.explicit_overloaded_deref(*inner, ty) =>
                        {
                            target
                        }
                        TyKind::Ptr(..) => {
                            self.emit(
                                Diag::error(format!(
                                    "`*` can't dereference the raw pointer type `{}`",
                                    self.ty_str(ty)
                                ))
                                .primary(span, "")
                                .help("use `->*` (or `->field`) for raw pointers"),
                            );
                            self.error_ty()
                        }
                        _ => {
                            self.emit(
                                Diag::error(format!(
                                    "type `{}` cannot be dereferenced",
                                    self.ty_str(ty)
                                ))
                                .code("E0614")
                                .primary(span, ""),
                            );
                            self.error_ty()
                        }
                    }
                }
                UnOpKind::Neg | UnOpKind::Not => {
                    let numeric = expected
                        .filter(|&t| matches!(self.kind(t), TyKind::Int(_) | TyKind::Float(_)));
                    let ty = self.check_expr(*inner, numeric);
                    // On a struct or enum, `-a` is `a.neg()`.
                    if matches!(self.kind(ty), TyKind::Adt(_)) {
                        let (item, sym) = if op.value == UnOpKind::Neg {
                            (LangItem::Neg, "-")
                        } else {
                            (LangItem::Not, "!")
                        };
                        return self.check_overloaded_op(id, item, sym, *inner, ty, &[], expected);
                    }
                    let mut ty = self.convert_to_base(*inner, ty);
                    // An untyped float takes a float type wanted first, so `-0.0` is negative
                    // zero, which an exact untyped value can't be. (An integer stays untyped,
                    // so `let m: i8 = -128;` fits.)
                    if let Some(t) = numeric
                        && matches!(self.kind(t), TyKind::Float(_))
                        && self.is_untyped(ty)
                        && self.coerce_or_report(*inner, ty, t)
                    {
                        ty = t;
                    }
                    let ok = match self.kind(ty) {
                        TyKind::Error | TyKind::UntypedInt | TyKind::Infer(InferTy::Int(_)) => true,
                        TyKind::Int(int) => op.value == UnOpKind::Not || int.signed,
                        TyKind::Float(_)
                        | TyKind::UntypedFloat
                        | TyKind::Infer(InferTy::Float(_)) => op.value == UnOpKind::Neg,
                        TyKind::Bool => op.value == UnOpKind::Not,
                        _ => false,
                    };
                    if !ok {
                        let sym = if op.value == UnOpKind::Not { "!" } else { "-" };
                        let mut diag = Diag::error(format!(
                            "cannot apply unary operator `{sym}` to type `{}`",
                            self.ty_str(ty)
                        ))
                        .code("E0600")
                        .primary(span, "");
                        if matches!(self.kind(ty), TyKind::Int(int) if !int.signed) {
                            diag = diag.note("unsigned values cannot be negated");
                        }
                        self.emit(diag);
                        return self.error_ty();
                    }
                    if self.is_untyped(ty) && self.runtime_local_in(id).is_none() {
                        let op = op.value;
                        if self
                            .fold_untyped(id, &[*inner], |ev, v, span| {
                                ev.unop(op, v[0].clone(), span)
                            })
                            .is_err()
                        {
                            return self.error_ty();
                        }
                    }
                    ty
                }
            },
            ExprKind::Err => self.error_ty(),
        }
    }

    fn not_iterable(&self, iter: ExprId, ty: Ty) -> Ty {
        self.emit(
            Diag::error(format!("can't iterate over `{}`", self.ty_str(ty))).primary(
                self.span(iter),
                "not a range, an array, or a reference to an array or slice",
            ),
        );
        self.error_ty()
    }

    fn unit_or_never(&self, ty: Ty) -> bool {
        let ty = self.shallow(ty);
        let types = &self.tcx.types;
        ty == types.unit || ty == types.never || matches!(self.tcx.kind(ty), TyKind::Error)
    }

    // -----------------------------------------------------------------------------------------
    // Blocks and loops
    // -----------------------------------------------------------------------------------------

    /// Checks a block's statements. Returns its type and the expression it ends with, if
    /// any.
    pub(super) fn check_block(
        &mut self,
        block: &Block,
        expected: Option<Ty>,
    ) -> (Ty, Option<ExprId>) {
        let tcx = self.tcx;
        let last = block.stmts.len().wrapping_sub(1);
        let mut diverges = false;
        for (i, stmt) in block.stmts.iter().enumerate() {
            match stmt.kind {
                StmtKind::Expr(e) if i == last => {
                    let ty = self.check_expr(e, expected);
                    let ty = if diverges && !self.is_untyped(ty) && self.unit_or_never(ty) {
                        tcx.types.never
                    } else {
                        ty
                    };
                    return (ty, Some(e));
                }
                StmtKind::Expr(e) => {
                    // A block-like expression in the middle of a block, without `;`.
                    let ty = self.check_expr(e, Some(tcx.types.unit));
                    if self.shallow(ty) == tcx.types.never {
                        diverges = true;
                    } else if !self.unit_or_never(ty) {
                        self.emit(
                            Diag::error("mismatched types")
                                .code("E0308")
                                .primary(
                                    self.span(e),
                                    format!("expected `()`, found `{}`", self.ty_str(ty)),
                                )
                                .help("add `;` to drop the value"),
                        );
                    }
                }
                StmtKind::Semi(e) => {
                    let ty = self.check_expr(e, None);
                    if self.shallow(ty) == tcx.types.never {
                        diverges = true;
                    }
                }
            }
        }
        (
            if diverges {
                tcx.types.never
            } else {
                tcx.types.unit
            },
            None,
        )
    }

    /// A block used as an expression, which `break` may leave with a value if it's
    /// labeled.
    fn check_block_expr(
        &mut self,
        id: ExprId,
        block: &Block,
        labeled: bool,
        expected: Option<Ty>,
    ) -> Ty {
        if !labeled {
            return self.check_block(block, expected).0;
        }
        self.breaks.insert(
            id,
            BreakCtx {
                expected,
                ty: None,
                broken: false,
            },
        );
        let (ty, tail) = self.check_block(block, expected);
        let ctx = self.breaks.remove(&id).expect("inserted above");
        match ctx.ty {
            Some(break_ty) if ctx.broken => self.join(
                &[(tail, ty, block.span), (None, break_ty, block.span)],
                expected,
                "the block's end and its `break`s",
                false,
            ),
            None if ctx.broken => self.join(
                &[
                    (tail, ty, block.span),
                    (None, self.tcx.types.unit, block.span),
                ],
                expected,
                "the block's end and its `break`s",
                false,
            ),
            _ => ty,
        }
    }

    fn check_loop_body(&mut self, body: &Block) {
        let unit = self.tcx.types.unit;
        let (ty, tail) = self.check_block(body, Some(unit));
        if !self.unit_or_never(ty) {
            self.emit(Diag::error("mismatched types").code("E0308").primary(
                tail.map_or(body.span, |t| self.span(t)),
                format!("expected `()`, found `{}`", self.ty_str(ty)),
            ));
        }
    }

    /// The type of a `while` or `for` loop `id`, whose body has been checked: `()`, or with
    /// `else`, the `else`'s value or a `break`'s.
    fn finish_loop_with_else(
        &mut self,
        id: ExprId,
        els: Option<ExprId>,
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let ctx = self.breaks.remove(&id).expect("inserted by the caller");
        let Some(els) = els else {
            if let Some(ty) = ctx.ty
                && !self.unit_or_never(ty)
            {
                self.emit(
                    Diag::error("`break` with a value from a loop without `else`")
                        .code("E0571")
                        .primary(self.span(id), "")
                        .help("add an `else` giving the loop's value when it ends without `break`"),
                );
            }
            return tcx.types.unit;
        };
        let else_ty = self.check_expr(els, expected);
        let break_ty = ctx.ty.unwrap_or(tcx.types.unit);
        if !ctx.broken {
            return else_ty;
        }
        self.join(
            &[
                (Some(els), else_ty, self.span(els)),
                (None, break_ty, self.span(id)),
            ],
            expected,
            "the loop's `else` and its `break`s",
            false,
        )
    }

    fn check_break(&mut self, target: ExprId, value: Option<ExprId>, span: Span) {
        let tcx = self.tcx;
        let (expected, known) = match self.breaks.get(&target) {
            Some(ctx) => (ctx.expected, ctx.ty),
            None => (None, None),
        };
        let ty = match value {
            None => tcx.types.unit,
            Some(value) => {
                let want = known.or(expected.filter(|&t| !self.is_comptime_only(t)));
                match want {
                    Some(want) => self.check_coerce(value, want),
                    None => {
                        let ty = self.check_expr(value, None);
                        if self.is_untyped(ty) {
                            let runtime = self.runtime_ty(ty);
                            self.coerce(value, ty, runtime);
                            runtime
                        } else {
                            ty
                        }
                    }
                }
            }
        };
        if let Some(known) = known
            && value.is_none()
            && !self.unify(ty, known)
        {
            self.mismatch(span, known, ty);
        }
        if let Some(ctx) = self.breaks.get_mut(&target) {
            ctx.broken = true;
            if ctx.ty.is_none() {
                ctx.ty = Some(ty);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // `let`
    // -----------------------------------------------------------------------------------------

    fn check_let(&mut self, pat: crate::hir::PatId, ty: Option<ExprId>, init: Option<ExprId>) {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let declared = ty.map(|t| self.eval_type(t));
        match (declared, init) {
            (Some(ty), Some(init)) => {
                self.check_coerce(init, ty);
                self.check_pat_irrefutable(pat, ty, "`let`");
            }
            (Some(ty), None) => {
                self.check_pat_irrefutable(pat, ty, "`let`");
                self.mark_deferred_init(pat);
            }
            (None, Some(init)) => {
                let ty = self.check_expr(init, None);
                if !self.is_comptime_only(ty) {
                    self.check_pat_irrefutable(pat, ty, "`let`");
                    return;
                }
                let constant = matches!(
                    hir.pat(pat).kind,
                    PatKind::Binding {
                        mutability: Mutability::Const,
                        ..
                    }
                );
                // In a function that only runs while compiling, a variable can hold a type
                // too, if it's `mut` or only known as the code runs. (Untyped literals still
                // need a type to be kept in a variable.)
                if self.r.comptime_only
                    && !self.is_untyped(ty)
                    && (!constant || self.runtime_local_in(init).is_some())
                {
                    self.check_pat_irrefutable(pat, ty, "`let`");
                    return;
                }
                // An untyped value made by code that runs, as `{ bump(); 5 }`, is a
                // variable: it can't be worked out while compiling.
                let runs = self.is_untyped(ty) && !self.r.comptime_only && !self.is_constant(init);
                match hir.pat(pat).kind {
                    // A compile-time constant.
                    PatKind::Binding {
                        mutability: Mutability::Const,
                        canonical,
                        ..
                    } if !runs => match self.const_value(init) {
                        Ok(value) => {
                            self.r.comptime_locals.insert(canonical, value);
                            self.r.local_tys.insert(canonical, ty);
                        }
                        Err(_) => {
                            let error = self.error_ty();
                            self.r.local_tys.insert(canonical, error);
                        }
                    },
                    // A variable, which needs a run-time type.
                    _ if self.is_untyped(ty) && !self.is_comptime_only_besides_untyped(ty) => {
                        let runtime = self.runtime_ty(ty);
                        self.coerce(init, ty, runtime);
                        self.check_pat_irrefutable(pat, runtime, "`let`");
                    }
                    _ => {
                        let mut diag = Diag::error(format!(
                            "a `{}` only exists while compiling, so it can't be kept in a variable",
                            self.ty_str(ty)
                        ))
                        .primary(hir.pat(pat).span, "");
                        if let PatKind::Binding {
                            mutability: Mutability::Mut,
                            name,
                            ..
                        } = hir.pat(pat).kind
                        {
                            diag = diag.help(format!(
                                "without `mut`, `{}` is a compile-time constant",
                                name.symbol
                            ));
                        }
                        self.emit(diag);
                        let error = self.error_ty();
                        self.check_pat_top(pat, error);
                    }
                }
            }
            (None, None) => {
                let span = hir.pat(pat).span;
                let mut diag = Diag::error("type annotations needed")
                    .code("E0282")
                    .primary(span, "");
                if let PatKind::Binding { name, .. } = hir.pat(pat).kind {
                    diag = diag.help(format!("give it a type, as in `let {}: u32;`", name.symbol));
                }
                self.emit(diag);
                let error = self.error_ty();
                self.check_pat_top(pat, error);
            }
        }
    }

    /// Whether `ty` holds something only known while compiling other than untyped
    /// literals, like a `type`.
    fn is_comptime_only_besides_untyped(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::UntypedInt | TyKind::UntypedFloat => false,
            TyKind::Tuple(tys) => tys
                .iter()
                .any(|&t| self.is_comptime_only_besides_untyped(t)),
            TyKind::Array(t, _) | TyKind::Range(t) => self.is_comptime_only_besides_untyped(t),
            _ => self.is_comptime_only(ty),
        }
    }

    fn mark_deferred_init(&mut self, pat: crate::hir::PatId) {
        let hir = self.tcx.hir;
        let mut bindings = vec![];
        crate::hir::visit::walk_pat(hir, pat, &mut |node| {
            if let crate::hir::visit::Node::Pat(p) = node
                && let PatKind::Binding { .. } = hir.pat(p).kind
            {
                bindings.push(p);
            }
        });
        self.deferred_init.extend(bindings);
    }

    // -----------------------------------------------------------------------------------------
    // Members
    // -----------------------------------------------------------------------------------------

    /// The type of field `name` of a `base_ty`, through references.
    pub(super) fn field_ty(&mut self, base_ty: Ty, name: crate::ast::Ident, span: Span) -> Ty {
        match self.find_field(base_ty, name, span) {
            Ok(ty) => {
                self.check_field_visible(base_ty, name, span);
                ty
            }
            Err(ty) => {
                self.no_member(ty, name, span, false);
                self.error_ty()
            }
        }
    }

    /// The type of field `name` of a `base_ty`, through references, or the type (after
    /// references) without it.
    pub(super) fn find_field(
        &self,
        base_ty: Ty,
        name: crate::ast::Ident,
        span: Span,
    ) -> Result<Ty, Ty> {
        let tcx = self.tcx;
        let mut ty = base_ty;
        loop {
            match self.kind(ty) {
                TyKind::Adt(_) if tcx.is_struct(self.shallow(ty)) => {
                    let Ok(fields) = tcx.adt_fields(self.shallow(ty), span) else {
                        return Ok(self.error_ty());
                    };
                    let fields = fields.struct_fields().expect("checked it's a struct");
                    return match fields.iter().find(|f| f.name.symbol == name.symbol) {
                        Some(field) => Ok(field.ty),
                        None => Err(ty),
                    };
                }
                TyKind::Tuple(tys) => {
                    return match crate::eval::tuple_index(name, tys.len()) {
                        Some(i) => Ok(tys[i]),
                        None => Err(ty),
                    };
                }
                TyKind::Ref(_, inner) => ty = inner,
                TyKind::Error => return Ok(ty),
                _ => return Err(ty),
            }
        }
    }

    /// Reports field `name` of `base_ty` (a struct, through references), found by
    /// `find_field`, if it isn't visible here.
    pub(super) fn check_field_visible(&self, base_ty: Ty, name: crate::ast::Ident, span: Span) {
        let tcx = self.tcx;
        let mut ty = base_ty;
        while let TyKind::Ref(_, inner) = self.kind(ty) {
            ty = inner;
        }
        let ty = self.shallow(ty);
        if !tcx.is_struct(ty) {
            return;
        }
        let Ok(fields) = tcx.adt_fields(ty, span) else {
            return;
        };
        let fields = fields.struct_fields().expect("checked it's a struct");
        if let Some(f) = fields.iter().find(|f| f.name.symbol == name.symbol) {
            let what = || format!("field `{}` of `{}`", name.symbol, self.ty_str(ty));
            self.check_visible(f.vis, "E0616", what, name.span, f.name.span);
        }
    }

    /// Reports that `ty` has no field (or, for a call, method) `name`.
    pub(super) fn no_member(&self, ty: Ty, name: crate::ast::Ident, span: Span, called: bool) {
        let tcx = self.tcx;
        let ty = self.resolve(ty);
        let methods = tcx.assoc_items(ty, span).unwrap_or_default();
        let mut diag = if called {
            Diag::error(format!(
                "no method named `{}` found for `{}`",
                name.symbol,
                self.ty_str(ty)
            ))
            .code("E0599")
            .primary(name.span, "method not found")
        } else {
            Diag::error(format!(
                "no field `{}` on type `{}`",
                name.symbol,
                self.ty_str(ty)
            ))
            .code("E0609")
            .primary(name.span, "unknown field")
        };
        if !called
            && methods.iter().any(|inst| {
                tcx.hir
                    .def(inst.def)
                    .name
                    .is_some_and(|n| n.symbol == name.symbol)
            })
        {
            diag = diag.help(format!(
                "`{}` is a method: call it, as in `.{}(..)`",
                name.symbol, name.symbol
            ));
        } else {
            let mut candidates: Vec<String> = vec![];
            if tcx.is_struct(ty)
                && let Ok(fields) = tcx.adt_fields(ty, span)
                && let Some(fields) = fields.struct_fields()
            {
                candidates.extend(fields.iter().map(|f| f.name.symbol.to_string()));
            }
            candidates.extend(
                methods
                    .iter()
                    .filter_map(|inst| tcx.hir.def(inst.def).name.map(|n| n.symbol.to_string())),
            );
            if let Some(similar) =
                similar_name(name.symbol.as_str(), candidates.iter().map(String::as_str))
            {
                diag = diag.help(format!(
                    "a field or method with a similar name exists: `{similar}`"
                ));
            }
        }
        self.emit(diag);
    }

    // -----------------------------------------------------------------------------------------
    // Operators
    // -----------------------------------------------------------------------------------------

    /// The type of `lhs op rhs`, where `lhs` and `rhs` have been checked.
    pub(super) fn binop_ty(
        &mut self,
        op: BinOpKind,
        lhs: ExprId,
        lt: Ty,
        rhs: ExprId,
        rt: Ty,
        span: Span,
    ) -> Ty {
        let tcx = self.tcx;
        let bool_ = tcx.types.bool;
        if matches!(self.kind(lt), TyKind::Error) || matches!(self.kind(rt), TyKind::Error) {
            return if is_comparison(op) {
                bool_
            } else {
                self.error_ty()
            };
        }
        let is_int = |this: &Self, t: Ty| {
            matches!(
                this.kind(t),
                TyKind::Int(_) | TyKind::UntypedInt | TyKind::Infer(InferTy::Int(_))
            )
        };
        if matches!(op, BinOpKind::Shl | BinOpKind::Shr) {
            if !is_int(self, lt) || !is_int(self, rt) {
                return self.binop_error(op, lt, rt, span);
            }
            // `1 << n` with `n` known only at run time: the `1` needs a type.
            if self.is_untyped(lt) && !self.is_untyped(rt) {
                let runtime = self.runtime_ty(lt);
                self.coerce(lhs, lt, runtime);
                return runtime;
            }
            return lt;
        }

        // Both sides' type: an untyped side takes the other's.
        let ty = match (self.is_untyped(lt), self.is_untyped(rt)) {
            (true, true) => {
                if matches!(self.kind(lt), TyKind::UntypedFloat) {
                    lt
                } else {
                    rt
                }
            }
            (true, false) => {
                if !self.coerce(lhs, lt, rt) {
                    return self.binop_error(op, lt, rt, span);
                }
                rt
            }
            (false, true) => {
                if !self.coerce(rhs, rt, lt) {
                    return self.binop_error(op, lt, rt, span);
                }
                lt
            }
            (false, false) => {
                if !self.unify(lt, rt) {
                    return self.binop_error(op, lt, rt, span);
                }
                lt
            }
        };
        let ok = match op {
            BinOpKind::Eq | BinOpKind::Ne => {
                !matches!(
                    self.kind(ty),
                    TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(_)
                ) && self.is_comparable(ty, span, &mut vec![])
            }
            BinOpKind::Lt | BinOpKind::Le | BinOpKind::Gt | BinOpKind::Ge => matches!(
                self.kind(ty),
                TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::UntypedInt
                    | TyKind::UntypedFloat
                    | TyKind::Infer(_)
                    | TyKind::Char
                    | TyKind::Bool
            ),
            BinOpKind::And | BinOpKind::Or | BinOpKind::Xor => {
                is_int(self, ty) || self.shallow(ty) == bool_
            }
            _ => matches!(
                self.kind(ty),
                TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::UntypedInt
                    | TyKind::UntypedFloat
                    | TyKind::Infer(_)
            ),
        };
        if !ok {
            self.emit(
                Diag::error(format!(
                    "binary operation `{}` cannot be applied to type `{}`",
                    op_str(op),
                    self.ty_str(ty)
                ))
                .code("E0369")
                .primary(span, ""),
            );
            return if is_comparison(op) {
                bool_
            } else {
                self.error_ty()
            };
        }
        if is_comparison(op) { bool_ } else { ty }
    }

    fn binop_error(&self, op: BinOpKind, lt: Ty, rt: Ty, span: Span) -> Ty {
        self.emit(Diag::error("mismatched types").code("E0308").primary(
            span,
            format!(
                "`{}` and `{}` can't be used together with `{}`",
                self.ty_str(lt),
                self.ty_str(rt),
                op_str(op)
            ),
        ));
        if is_comparison(op) {
            self.tcx.types.bool
        } else {
            self.error_ty()
        }
    }

    /// `lo..hi` or `lo..=hi`, either end optional.
    fn check_range(
        &mut self,
        lo: Option<ExprId>,
        hi: Option<ExprId>,
        expected: Option<Ty>,
        span: Span,
    ) -> Ty {
        let tcx = self.tcx;
        let elem_expected = expected.and_then(|t| match self.kind(t) {
            TyKind::Range(e) => Some(e),
            _ => None,
        });
        let ends: Vec<(ExprId, Ty)> = [lo, hi]
            .into_iter()
            .flatten()
            .map(|e| (e, self.check_expr(e, elem_expected)))
            .collect();
        let Some(&(_, first_ty)) = ends.first() else {
            self.emit(
                Diag::error("can't tell the type of `..`")
                    .primary(span, "")
                    .help("give it an end, as in `0..`"),
            );
            return self.error_ty();
        };
        let elem = match ends.iter().find(|&&(_, t)| !self.is_untyped(t)) {
            Some(&(_, t)) => t,
            None => match elem_expected {
                Some(t) => t,
                None => self.runtime_ty(first_ty),
            },
        };
        for &(e, t) in &ends {
            if !self.coerce(e, t, elem) {
                self.mismatch(self.span(e), elem, t);
            }
        }
        if !matches!(
            self.kind(elem),
            TyKind::Int(_) | TyKind::Infer(InferTy::Int(_)) | TyKind::Error
        ) {
            self.emit(
                Diag::error(format!(
                    "ranges are of integers, not `{}`",
                    self.ty_str(elem)
                ))
                .primary(span, ""),
            );
            return self.error_ty();
        }
        tcx.intern(TyKind::Range(elem))
    }

    /// Checks `from as to`.
    /// Whether `==` can compare values of `ty`: it compares references by what they point
    /// to, through fields too, and a `dyn Trait` can't be compared. `seen` holds the types
    /// being looked at, for types that hold references to themselves.
    fn is_comparable(&self, ty: Ty, span: Span, seen: &mut Vec<Ty>) -> bool {
        let tcx = self.tcx;
        let ty = self.resolve(ty);
        if seen.contains(&ty) {
            return true;
        }
        seen.push(ty);
        let ok = match tcx.kind(ty) {
            TyKind::Ref(_, pointee) => match tcx.kind(pointee) {
                TyKind::Str => true,
                TyKind::Slice(elem) => self.is_comparable(elem, span, seen),
                TyKind::Dyn(_) => false,
                _ => self.is_comparable(pointee, span, seen),
            },
            TyKind::Tuple(tys) => tys.iter().all(|&t| self.is_comparable(t, span, seen)),
            TyKind::Array(elem, _) => self.is_comparable(elem, span, seen),
            TyKind::Adt(_) => match tcx.adt_fields(ty, span) {
                Ok(adt) => {
                    let fields: Vec<Ty> = match adt.enum_info() {
                        Some(info) => info
                            .variants
                            .iter()
                            .flat_map(|v| v.fields.iter().map(|f| f.ty))
                            .collect(),
                        None => adt
                            .struct_fields()
                            .unwrap_or_default()
                            .iter()
                            .map(|f| f.ty)
                            .collect(),
                    };
                    fields
                        .into_iter()
                        .all(|t| self.is_comparable(t, span, seen))
                }
                Err(_) => true,
            },
            _ => true,
        };
        seen.pop();
        ok
    }

    fn check_cast(&self, from: Ty, to: Ty, span: Span) {
        let tcx = self.tcx;
        // As their base types: a cast to a pattern type is checked as the code runs.
        let (from, to) = (tcx.pattern_base(self.resolve(from)), tcx.pattern_base(to));
        // To a pointer to a `dyn` of a trait the value's type doesn't implement.
        if let (TyKind::Ref(_, a) | TyKind::Ptr(_, a), TyKind::Ref(_, b) | TyKind::Ptr(_, b)) =
            (self.kind(from), tcx.kind(to))
            && let TyKind::Dyn(tr) = tcx.kind(b)
            && self.can_be_dyn(a)
            && !tcx.implements(self.resolve(a), &tr, span).unwrap_or(true)
        {
            self.not_implemented(self.resolve(a), &tr, from, to, span);
            return;
        }
        let is_fat = |t: Ty| tcx.is_unsized(t);
        let ok = match (self.kind(from), tcx.kind(to)) {
            _ if self.resolve(from) == to => true,
            (TyKind::Error, _) | (_, TyKind::Error) => true,
            (
                TyKind::Int(_) | TyKind::Infer(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char,
                TyKind::Int(_),
            ) => true,
            (TyKind::Int(_) | TyKind::Infer(_) | TyKind::Float(_), TyKind::Float(_)) => true,
            (TyKind::Int(int), TyKind::Char) => !int.signed && tcx.int_bits(int) == 8,

            (TyKind::Ptr(_, a) | TyKind::Ref(_, a), TyKind::Ptr(_, b)) => {
                let is_dyn = |t: Ty| matches!(self.kind(t), TyKind::Dyn(_));
                match (is_fat(self.resolve(a)), is_fat(b)) {
                    // A vtable is only ever a vtable, and of a supertrait only by upcasting.
                    (true, true) if is_dyn(a) || is_dyn(b) => self.unsizes_to_dyn(a, b, span),
                    (true, true) | (false, false) => true,
                    (true, false) => true,
                    (false, true) => self.unsizes_to_dyn(a, b, span),
                }
                // is_fat(self.resolve(a)) == is_fat(b)
            }

            (TyKind::Int(_) | TyKind::Infer(InferTy::Int(_)), TyKind::Ptr(_, b)) => !is_fat(b),
            (TyKind::Ptr(_, a), TyKind::Int(_)) => !is_fat(self.resolve(a)),
            // A function to a pointer to it, and that to its address.
            (TyKind::FnDef(inst), TyKind::FnPtr(_)) => {
                tcx.fn_ptr_ty(&inst).ok().flatten() == Some(to)
            }
            (TyKind::FnPtr(_), TyKind::Int(_)) => true,
            // A fieldless enum to its discriminant, as in Rust; not one with a destructor,
            // as the cast would be all that's left of it.
            (TyKind::Adt(_), TyKind::Int(_)) => {
                let from = self.resolve(from);
                tcx.adt_fields(from, span).is_ok_and(|adt| {
                    adt.enum_info()
                        .is_some_and(|info| info.variants.iter().all(|v| v.fields.is_empty()))
                }) && !tcx.has_drop_impl(from, span)
            }
            (TyKind::Ref(fm, a), TyKind::Ref(tm, b)) => {
                (tm == Mutability::Const || fm == Mutability::Mut)
                    && (self.resolve(a) == b
                        || matches!((self.kind(a), tcx.kind(b)), (TyKind::Array(x, _), TyKind::Slice(y)) if self.resolve(x) == y)
                        || self.unsizes_to_dyn(a, b, span)
                        // A string's bytes, read-only: writing could leave it invalid UTF-8.
                        || (tm == Mutability::Const
                            && self.kind(a) == TyKind::Str
                            && tcx.kind(b) == TyKind::Slice(tcx.int(crate::hir::IntTy::unsigned(8)))))
            }
            _ => false,
        };
        if !ok {
            self.emit(
                Diag::error(format!(
                    "non-primitive cast: `{}` as `{}`",
                    self.ty_str(from),
                    self.ty_str(to)
                ))
                .code("E0605")
                .primary(span, ""),
            );
        }
    }

    // -----------------------------------------------------------------------------------------
    // References
    // -----------------------------------------------------------------------------------------

    fn check_addr_of(
        &mut self,
        id: ExprId,
        m: Mutability,
        inner: ExprId,
        expected: Option<Ty>,
    ) -> Ty {
        let tcx = self.tcx;
        let pointee_expected = expected.and_then(|t| match self.kind(t) {
            TyKind::Ref(_, p) => Some(p),
            _ => None,
        });
        let mut ty = self.check_expr(inner, pointee_expected);
        // `&(A, B)`: a tuple of types is a type here.
        if let TyKind::Tuple(tys) = self.kind(ty)
            && !tys.is_empty()
            && tys.iter().all(|&t| self.shallow(t) == tcx.types.type_)
            && self.coerce(inner, ty, tcx.types.type_)
        {
            ty = tcx.types.type_;
        }
        match self.kind(ty) {
            // `&T`: a reference type.
            TyKind::Type if self.is_built(id) => {
                self.r.built.insert(id);
                return tcx.types.type_;
            }
            TyKind::Type => return self.check_const(id),
            TyKind::Error => return ty,
            _ => {}
        }
        if self.is_untyped(ty) {
            let target = match pointee_expected {
                Some(p) if self.can_coerce(ty, p) => p,
                _ => self.runtime_ty(ty),
            };
            self.coerce(inner, ty, target);
            ty = target;
        }
        if m == Mutability::Mut {
            self.check_borrow_mut(inner);
        }
        tcx.intern(TyKind::Ref(m, ty))
    }

    // -----------------------------------------------------------------------------------------
    // Literals
    // -----------------------------------------------------------------------------------------

    fn check_struct_lit(
        &mut self,
        ty_expr: Option<ExprId>,
        inits: &[FieldInit],
        expected: Option<Ty>,
        span: Span,
    ) -> Ty {
        let tcx = self.tcx;
        let target = match ty_expr {
            Some(e) => {
                self.heads.insert(e);
                self.check_expr(e, expected);
                match self.const_value(e) {
                    Ok(value) => value,
                    Err(_) => return self.error_ty(),
                }
            }
            None => match expected.map(|t| self.shallow(t)) {
                Some(ty) if tcx.is_struct(ty) => Value::Type(ty),
                // `.{}` is an empty struct literal, or where an array is wanted, an empty
                // array.
                Some(ty) if inits.is_empty() && matches!(tcx.kind(ty), TyKind::Array(..)) => {
                    let TyKind::Array(elem, len) = tcx.kind(ty) else {
                        unreachable!("matched above");
                    };
                    if len != 0 {
                        self.emit(Diag::error("mismatched types").code("E0308").primary(
                            span,
                            format!("expected an array with {len} elements, found 0 elements"),
                        ));
                        return self.error_ty();
                    }
                    return tcx.intern(TyKind::Array(elem, 0));
                }
                Some(ty) if matches!(tcx.kind(ty), TyKind::Error) => {
                    for init in inits {
                        self.check_expr(init.value, None);
                    }
                    return ty;
                }
                _ => {
                    self.emit(
                        Diag::error("can't tell the type of this struct literal")
                            .primary(span, "type needed here")
                            .help("write the type, as in `Point { x: 1, y: 2 }`"),
                    );
                    for init in inits {
                        self.check_expr(init.value, None);
                    }
                    return self.error_ty();
                }
            },
        };
        // A generic struct's `<..>` parameters, if they're not given, are worked out.
        let (target, given_tys) = self.infer_struct_lit(target, inits, expected, span);
        let Some(target) = target else {
            return self.error_ty();
        };
        let (ty, fields): (Ty, Vec<FieldInfo>) = match &target {
            Value::Type(ty) if tcx.is_struct(*ty) => match tcx.adt_fields(*ty, span) {
                Ok(fields) => (
                    *ty,
                    fields
                        .struct_fields()
                        .expect("checked it's a struct")
                        .to_vec(),
                ),
                Err(_) => return self.error_ty(),
            },
            Value::VariantCtor(ty, index) => {
                let Ok(adt) = tcx.adt_fields(*ty, span) else {
                    return self.error_ty();
                };
                let variant =
                    &adt.enum_info().expect("variants are of enums").variants[*index as usize];
                if variant.kind != VariantKind::Struct {
                    self.emit(
                        Diag::error(format!("`{}` is a tuple variant", variant.name.symbol))
                            .primary(span, "use `( .. )` to construct it"),
                    );
                    return self.error_ty();
                }
                (*ty, variant.fields.clone())
            }
            other => {
                self.emit(
                    Diag::error(format!(
                        "expected struct, found `{}`",
                        tcx.value_to_string(other)
                    ))
                    .code("E0574")
                    .primary(ty_expr.map_or(span, |e| self.span(e)), "not a struct"),
                );
                return self.error_ty();
            }
        };
        let type_name = match &target {
            Value::VariantCtor(..) => tcx.value_to_string(&target),
            _ => self.ty_str(ty),
        };
        let mut given = vec![false; fields.len()];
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
                self.emit(diag);
                self.check_expr(init.value, None);
                continue;
            };
            let what = || format!("field `{}` of `{type_name}`", init.name.symbol);
            self.check_visible(
                fields[i].vis,
                "E0451",
                what,
                init.name.span,
                fields[i].name.span,
            );
            if given[i] {
                self.emit(
                    Diag::error(format!(
                        "field `{}` specified more than once",
                        init.name.symbol
                    ))
                    .code("E0062")
                    .primary(init.name.span, "used more than once"),
                );
            }
            given[i] = true;
            self.check_field_arg(
                init.value,
                given_tys.get(&init.value).copied(),
                fields[i].ty,
            );
        }
        let missing: Vec<String> = fields
            .iter()
            .zip(&given)
            .filter(|(_, given)| !**given)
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
            self.emit(
                Diag::error(format!(
                    "missing {fields_word} {list} in initializer of `{type_name}`"
                ))
                .code("E0063")
                .primary(span, format!("missing {list}")),
            );
        }
        ty
    }

    fn check_array_lit(
        &mut self,
        ty_expr: Option<ExprId>,
        elems: &ArrayElems,
        expected: Option<Ty>,
        span: Span,
    ) -> Ty {
        let tcx = self.tcx;
        let hir = tcx.hir;
        // The element type and length, where given.
        let (elem_ty, len) = match ty_expr {
            Some(e) => match hir.expr(e).kind {
                ExprKind::ArrayTy(len, elem) => {
                    let elem = self.eval_type(elem);
                    let len = match len {
                        Some(len) => match self.eval_usize(len) {
                            Some(n) => Some(n),
                            None => return self.error_ty(),
                        },
                        None => None,
                    };
                    (Some(elem), len)
                }
                _ => {
                    let ty = self.eval_type(e);
                    match tcx.kind(ty) {
                        TyKind::Array(elem, len) => (Some(elem), Some(len)),
                        TyKind::Error => return ty,
                        _ => {
                            self.emit(
                                Diag::error(format!(
                                    "expected an array type, found `{}`",
                                    self.ty_str(ty)
                                ))
                                .primary(self.span(e), ""),
                            );
                            return self.error_ty();
                        }
                    }
                }
            },
            None => match expected.map(|t| self.kind(t)) {
                Some(TyKind::Array(elem, len)) => (Some(elem), Some(len)),
                _ => (None, None),
            },
        };
        let given_ty = ty_expr.is_some();

        let (items, count): (Vec<ExprId>, u64) = match elems {
            ArrayElems::List(items) => (items.clone(), items.len() as u64),
            ArrayElems::Repeat(value, count) => {
                let Some(n) = self.eval_usize(*count) else {
                    self.check_expr(*value, elem_ty);
                    return self.error_ty();
                };
                (vec![*value], n)
            }
        };
        if let Some(len) = len
            && count != len
            && (given_ty || matches!(elems, ArrayElems::List(_)))
        {
            self.emit(Diag::error("mismatched types").code("E0308").primary(
                span,
                format!(
                    "expected an array with {len} elements, found {}",
                    plural(count as usize, "element")
                ),
            ));
            return self.error_ty();
        }
        let tys: Vec<Ty> = items
            .iter()
            .map(|&item| self.check_expr(item, elem_ty))
            .collect();
        let elem = match elem_ty.filter(|_| {
            given_ty
                || items
                    .iter()
                    .zip(&tys)
                    .all(|(_, &t)| self.can_coerce(t, elem_ty.unwrap()))
        }) {
            Some(ty) => ty,
            None => match tys.iter().find(|&&t| !self.is_untyped(t)).or(tys.first()) {
                Some(&ty) => ty,
                None => {
                    self.emit(
                        Diag::error("can't tell the element type of this empty array")
                            .primary(span, "")
                            .help("write the type, as in `[0]u8 {}`"),
                    );
                    return self.error_ty();
                }
            },
        };
        for (&item, &ty) in items.iter().zip(&tys) {
            self.coerce_or_report(item, ty, elem);
        }
        tcx.intern(TyKind::Array(elem, count))
    }
}
