//! Lowering expressions.
//!
//! An expression is lowered one of three ways, depending on what its value is wanted for:
//!
//! - [`expr_into`](Builder::expr_into) stores it in a place (or with `None`, only runs it);
//! - [`as_operand`](Builder::as_operand) gives an operand for it, copying a place as it is
//!   or moving the value out of a new temporary;
//! - [`as_place`](Builder::as_place) gives the place it is, or a temporary holding it.

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::{
    ast::{self, BinOpKind, LiteralKind, Mutability, RangeLimits, UnOpKind},
    diagnostics::Diag,
    eval::Value,
    hir::{
        Arm, ArrayElems, Block, DefKind, ExprId, ExprKind, IntTy, MatchSource, PatId, PatKind, Res,
        StmtKind,
    },
    mir::{
        AggregateKind, AssertMsg, BinOp, BlockId, Build, CastKind, Local, Operand, Place, Proj,
        RETURN_PLACE, Rvalue, StatementKind, TerminatorKind, UnOp,
    },
    span::Span,
    tcx::TraitMember,
    ty::{Instance, Opaque, Ty, TyKind},
    typeck::{Autoderef, Receiver},
};

use super::{Breakable, Builder, Cleanup};

fn mir_binop(op: BinOpKind) -> BinOp {
    match op {
        BinOpKind::Add => BinOp::Add,
        BinOpKind::Sub => BinOp::Sub,
        BinOpKind::Mul => BinOp::Mul,
        BinOpKind::Div => BinOp::Div,
        BinOpKind::Rem => BinOp::Rem,
        BinOpKind::And => BinOp::BitAnd,
        BinOpKind::Or => BinOp::BitOr,
        BinOpKind::Xor => BinOp::BitXor,
        BinOpKind::Shl => BinOp::Shl,
        BinOpKind::Shr => BinOp::Shr,
        BinOpKind::Eq => BinOp::Eq,
        BinOpKind::Ne => BinOp::Ne,
        BinOpKind::Lt => BinOp::Lt,
        BinOpKind::Le => BinOp::Le,
        BinOpKind::Gt => BinOp::Gt,
        BinOpKind::Ge => BinOp::Ge,
        BinOpKind::LAnd | BinOpKind::LOr => unreachable!("`&&` and `||` are branches"),
    }
}

/// The integer `n`, if `op` is a constant one.
fn const_int(op: &Operand) -> Option<&BigInt> {
    match op {
        Operand::Const(Value::Int(_, n)) => Some(n),
        _ => None,
    }
}

impl Builder<'_, '_> {
    pub(super) fn span(&self, id: ExprId) -> Span {
        self.tcx.hir.expr(id).span
    }

    /// The type the type checker gave `id`, before any implicit conversion.
    fn ty(&self, id: ExprId) -> Ty {
        *self
            .r
            .expr_tys
            .get(&id)
            .unwrap_or_else(|| panic!("no type for {id}, at {:?}", self.span(id)))
    }

    /// The type of `id`'s value, after any implicit conversion.
    fn value_ty(&self, id: ExprId) -> Ty {
        match self.r.coercions.get(&id) {
            Some(&to) => to,
            None => self.ty(id),
        }
    }

    pub(super) fn place_ty(&self, place: &Place) -> Ty {
        place.ty(self.tcx, &self.locals).ty
    }

    fn operand_ty(&self, op: &Operand) -> Ty {
        match op {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(place),
            Operand::Const(value) => self.tcx.type_of_value(value),
        }
    }

    fn is_untyped(&self, ty: Ty) -> bool {
        matches!(self.tcx.kind(ty), TyKind::UntypedInt | TyKind::UntypedFloat)
    }

    /// The value of `id` if it was worked out while compiling. One still without a type,
    /// like the `2` of `x << 2`, gets `hint` if that's a number type it fits, or else the
    /// default: `i32`, or for a float, `f64`.
    fn const_of(&mut self, id: ExprId, hint: Option<Ty>) -> Option<Value> {
        let value = match self.r.consts.get(&id) {
            Some(value) => value.clone(),
            // A block, `if` or `match` with an untyped value, as `{ let a = 2; a }`, is
            // built as code: evaluating it on its own would build this again.
            None if self
                .r
                .expr_tys
                .get(&id)
                .is_some_and(|&t| self.is_untyped(t))
                && !matches!(
                    self.tcx.hir.expr(id).kind,
                    ExprKind::Block(..) | ExprKind::If(..) | ExprKind::Match(..)
                ) =>
            {
                self.eval(|ev| ev.eval_const(id, None))
                    .unwrap_or(Value::UNIT)
            }
            None => match &self.tcx.hir.expr(id).kind {
                ExprKind::Literal(lit) => match &lit.kind {
                    LiteralKind::Bool(b) => Value::Bool(*b),
                    LiteralKind::Char(c) => Value::Char(*c),
                    LiteralKind::Str(s) => Value::Str(*s),
                    LiteralKind::ByteChar(b) => self.tcx.byte_value(*b),
                    LiteralKind::ByteStr(s) => self.tcx.bytes_literal(*s, false),
                    LiteralKind::CStr(s) => self.tcx.bytes_literal(*s, true),
                    LiteralKind::Int(..) | LiteralKind::Float(_) => return None,
                },
                _ => return None,
            },
        };
        let tcx = self.tcx;
        // Kept as it is where an untyped value is wanted, as code run while compiling may.
        if hint.is_some_and(|t| self.is_untyped(t)) {
            return Some(value);
        }
        let to = match &value {
            Value::Int(ty, _) if *ty == tcx.types.untyped_int => hint
                .filter(|&t| matches!(tcx.kind(t), TyKind::Int(_) | TyKind::Float(_)))
                .unwrap_or_else(|| tcx.int(IntTy::signed(32))),
            Value::UntypedFloat(_) => hint
                .filter(|&t| matches!(tcx.kind(t), TyKind::Float(_)))
                .unwrap_or_else(|| tcx.intern(TyKind::Float(crate::hir::FloatTy::F64))),
            _ => return Some(value),
        };
        let span = self.span(id);
        Some(
            self.eval(|ev| ev.coerce(value, to, span))
                .unwrap_or(Value::UNIT),
        )
    }

    // -----------------------------------------------------------------------------------------
    // The three ways to lower an expression
    // -----------------------------------------------------------------------------------------

    /// Stores the value of `id` in `dest`, or with `None`, runs it for what it does.
    pub(super) fn expr_into(&mut self, dest: Option<&Place>, id: ExprId) {
        let span = self.span(id);
        if let Some(&to) = self.r.coercions.get(&id) {
            let op = self.operand_as_checked(id, None);
            let from = self.operand_ty(&op);
            if from == to {
                self.write(dest, Rvalue::Use(op), span);
            } else if self.tcx.union_members(to).is_some() {
                self.write_into_union(dest, op, to, span);
            } else {
                let kind = self.cast_kind(from, to);
                self.write(dest, Rvalue::Cast(kind, op, to), span);
            }
            return;
        }
        let hint = dest.map(|d| self.place_ty(d));
        if let Some(value) = self.const_of(id, hint) {
            self.write(dest, Rvalue::Use(Operand::Const(value)), span);
            return;
        }
        self.expr_into_inner(dest, id);
    }

    pub(super) fn as_operand(&mut self, id: ExprId) -> Operand {
        self.as_operand_hint(id, None)
    }

    /// Like [`as_operand`](Self::as_operand), giving an untyped constant the type `hint`.
    fn as_operand_hint(&mut self, id: ExprId, hint: Option<Ty>) -> Operand {
        if self.r.coercions.contains_key(&id) {
            let temp = self.temp(self.value_ty(id), self.span(id));
            self.expr_into(Some(&Place::local(temp)), id);
            return Operand::Move(Place::local(temp));
        }
        self.operand_as_checked(id, hint)
    }

    /// Like [`as_operand_hint`](Self::as_operand_hint), but a place is read rather than
    /// moved out of, even if its type isn't `Copy`: for an operation that only looks at
    /// the value.
    fn as_read_operand(&mut self, id: ExprId, hint: Option<Ty>) -> Operand {
        if !self.r.consts.contains_key(&id)
            && !self.r.coercions.contains_key(&id)
            && self.is_place(id)
        {
            return Operand::Copy(self.place_of(id));
        }
        self.as_operand_hint(id, hint)
    }

    /// An operand for `id`, of the type the type checker gave it, before any implicit
    /// conversion.
    fn operand_as_checked(&mut self, id: ExprId, hint: Option<Ty>) -> Operand {
        if let Some(value) = self.const_of(id, hint) {
            return Operand::Const(value);
        }
        if self.is_place(id) {
            let place = self.place_of(id);
            return self.use_place(place, self.span(id));
        }
        let temp = self.temp(self.ty(id), self.span(id));
        self.expr_into_inner(Some(&Place::local(temp)), id);
        Operand::Move(Place::local(temp))
    }

    /// Operands for `ids`, worked out left to right: see [`pin`](Self::pin).
    fn as_operands(&mut self, ids: &[ExprId]) -> Vec<Operand> {
        (0..ids.len())
            .map(|i| {
                let op = self.as_operand(ids[i]);
                self.pin(op, &ids[i + 1..], self.span(ids[i]))
            })
            .collect()
    }

    /// `op`, read into a temporary now if it's a place that `later`, the expressions
    /// lowered after it and before it's used, might change: operands are worked out left to
    /// right, so `c.x + bump(&mut c)` adds the `x` from before the call.
    fn pin(&mut self, op: Operand, later: &[ExprId], span: Span) -> Operand {
        let (Operand::Copy(place) | Operand::Move(place)) = &op else {
            return op;
        };
        // A temporary is only written once.
        if place.projection.is_empty() && self.locals[place.local].var.is_none() {
            return op;
        }
        if !later.iter().any(|&e| self.may_write(e)) {
            return op;
        }
        let temp = self.temp(self.operand_ty(&op), span);
        self.assign(span, Place::local(temp), Rvalue::Use(op));
        Operand::Move(Place::local(temp))
    }

    /// Whether working out `id` might change a place: whether it has a call, an
    /// assignment, or a block or other control flow in it.
    fn may_write(&self, id: ExprId) -> bool {
        if self.r.consts.contains_key(&id) {
            return false;
        }
        // An operator on a struct or enum is a call.
        let call = self.r.callees.contains_key(&id);
        match &self.tcx.hir.expr(id).kind {
            ExprKind::Name(..)
            | ExprKind::Literal(_)
            | ExprKind::Def(_)
            | ExprKind::Item(_)
            | ExprKind::LangItem(_)
            | ExprKind::Builtin(_)
            | ExprKind::InferredMember(_) => false,
            ExprKind::Field(inner, _)
            | ExprKind::Paren(inner)
            | ExprKind::RawDeref(inner)
            | ExprKind::Cast(inner, _)
            | ExprKind::AddrOf(_, inner) => self.may_write(*inner),
            ExprKind::UnOp(_, inner) => call || self.may_write(*inner),
            ExprKind::Index(a, b) => self.may_write(*a) || self.may_write(*b),
            ExprKind::BinOp(_, a, b) => call || self.may_write(*a) || self.may_write(*b),
            ExprKind::Tuple(elems) | ExprKind::ArrayLit(_, ArrayElems::List(elems)) => {
                elems.iter().any(|&e| self.may_write(e))
            }
            ExprKind::StructLit(_, inits) => inits.iter().any(|init| self.may_write(init.value)),
            _ => true,
        }
    }

    /// The value in `place`: a copy if its type is `Copy`, and otherwise moved out, which
    /// leaves the place without a value.
    pub(super) fn use_place(&self, place: Place, span: Span) -> Operand {
        if self.tcx.is_copy(self.place_ty(&place), span) {
            Operand::Copy(place)
        } else {
            Operand::Move(place)
        }
    }

    /// The place `id` is, or a new temporary holding its value.
    pub(super) fn as_place(&mut self, id: ExprId) -> Place {
        if !self.r.consts.contains_key(&id)
            && !self.r.coercions.contains_key(&id)
            && self.is_place(id)
        {
            return self.place_of(id);
        }
        Place::local(self.as_temp(id))
    }

    /// A new temporary holding the value of `id`.
    fn as_temp(&mut self, id: ExprId) -> Local {
        let span = self.span(id);
        if !self.r.coercions.contains_key(&id)
            && let Some(value) = self.const_of(id, None)
        {
            let temp = self.temp(self.tcx.type_of_value(&value), span);
            self.assign(span, Place::local(temp), Rvalue::Use(Operand::Const(value)));
            return temp;
        }
        let temp = self.temp(self.value_ty(id), span);
        self.expr_into(Some(&Place::local(temp)), id);
        temp
    }

    // -----------------------------------------------------------------------------------------
    // Places
    // -----------------------------------------------------------------------------------------

    /// Whether `id`, which isn't a constant, is a place: a variable or global, or a field,
    /// element, or dereference.
    fn is_place(&self, id: ExprId) -> bool {
        let hir = self.tcx.hir;
        match hir.expr(id).kind {
            ExprKind::Name(_, Res::Local(_)) => true,
            ExprKind::Name(_, Res::Def(def)) => matches!(hir.def(def).kind, DefKind::Global(_)),
            ExprKind::Paren(inner) => {
                !self.r.consts.contains_key(&inner)
                    && !self.r.coercions.contains_key(&inner)
                    && self.is_place(inner)
            }
            ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::RawDeref(_) => true,
            ExprKind::UnOp(op, _) => op.value == UnOpKind::Deref,
            _ => false,
        }
    }

    /// The place `id` is: see [`is_place`](Self::is_place).
    fn place_of(&mut self, id: ExprId) -> Place {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let span = self.span(id);
        match hir.expr(id).kind {
            ExprKind::Name(_, Res::Local(pat)) => self.place_of_local(pat),
            ExprKind::Name(_, Res::Def(def)) => {
                let ptr = tcx.intern(TyKind::Ptr(Mutability::Mut, self.ty(id)));
                let temp = self.temp(ptr, span);
                self.assign(span, Place::local(temp), Rvalue::Global(def));
                Place::local(temp).deref()
            }
            ExprKind::Paren(inner) => self.as_place(inner),
            ExprKind::Field(base, name) => {
                let place = self.derefed_place(base);
                let place = self.auto_deref(place);
                // A field or constant a trait gives the type.
                match self.r.trait_members.get(&id).cloned() {
                    Some(TraitMember::Field(path)) => {
                        return path
                            .into_iter()
                            .fold(place, |place, (i, ty)| place.field(i, ty));
                    }
                    Some(TraitMember::DynField(slot)) => {
                        return place.project(Proj::DynField(slot, self.ty(id)));
                    }
                    Some(TraitMember::DynConst(slot)) => {
                        return place.project(Proj::DynConst(slot, self.ty(id)));
                    }
                    Some(TraitMember::Const(_)) => unreachable!("a constant is in `consts`"),
                    None => {}
                }
                let ty = self.place_ty(&place);
                let (index, field_ty) = match tcx.kind(ty) {
                    TyKind::Tuple(tys) => {
                        let i = crate::eval::tuple_index(name, tys.len())
                            .expect("checked by the type checker");
                        (i, tys[i])
                    }
                    _ => {
                        let fields = tcx
                            .adt_fields(ty, span)
                            .expect("checked by the type checker");
                        let fields = fields.struct_fields().expect("checked by the type checker");
                        let i = fields
                            .iter()
                            .position(|f| f.name.symbol == name.symbol)
                            .expect("checked by the type checker");
                        (i, fields[i].ty)
                    }
                };
                place.field(index as u32, field_ty)
            }
            ExprKind::Index(base, index) => {
                let place = self.as_place(base);
                let place = self.auto_deref(place);
                let index_op = self.as_operand(index);
                let usize = tcx.types.usize;
                let (len, known_len) = match tcx.kind(self.place_ty(&place)) {
                    TyKind::Array(_, n) => (Operand::Const(Value::Int(usize, n.into())), Some(n)),
                    TyKind::Slice(_) => {
                        let len = self.temp(usize, span);
                        self.assign(span, Place::local(len), Rvalue::Len(place.clone()));
                        (Operand::Copy(Place::local(len)), None)
                    }
                    _ => unreachable!("checked by the type checker"),
                };
                let in_bounds = matches!((const_int(&index_op), known_len), (Some(i), Some(n)) if *i < BigInt::from(n));
                let index = self.temp(usize, span);
                self.assign(span, Place::local(index), Rvalue::Use(index_op));
                if !in_bounds {
                    let ok = self.temp(tcx.types.bool, span);
                    let index_op = Operand::Copy(Place::local(index));
                    self.assign(
                        span,
                        Place::local(ok),
                        Rvalue::BinaryOp(BinOp::Lt, index_op.clone(), len.clone()),
                    );
                    let msg = AssertMsg::BoundsCheck {
                        len,
                        index: index_op,
                    };
                    self.assert(Operand::Move(Place::local(ok)), true, msg, span);
                }
                place.project(Proj::Index(index))
            }
            ExprKind::RawDeref(inner) => self.as_place(inner).deref(),
            // `*x` through `x`'s `Deref` impl: the step leads to the place.
            ExprKind::UnOp(_, inner) if self.r.autoderefs.contains_key(&inner) => {
                self.derefed_place(inner)
            }
            ExprKind::UnOp(_, inner) => self.as_place(inner).deref(),
            _ => unreachable!("not a place"),
        }
    }

    /// The place `id` leads to through the type checker's
    /// [autoderefs](crate::typeck::TypeckResults::autoderefs) for it, if it has any: each
    /// `Deref` impl's step is a call of `deref` (or `deref_mut`) with a reference to the
    /// place so far, and the place is what it returns points to.
    fn derefed_place(&mut self, id: ExprId) -> Place {
        let tcx = self.tcx;
        let mut place = self.as_place(id);
        let Some(steps) = self.r.autoderefs.get(&id).cloned() else {
            return place;
        };
        let span = self.span(id);
        for step in steps {
            place = match step {
                Autoderef::Ref => place.deref(),
                Autoderef::Overloaded { method, ret } => {
                    let TyKind::Ref(m, _) = tcx.kind(ret) else {
                        unreachable!("`deref` returns a reference");
                    };
                    let arg_ty = tcx.intern(TyKind::Ref(m, self.place_ty(&place)));
                    let arg = self.temp(arg_ty, span);
                    self.assign(span, Place::local(arg), Rvalue::Ref(m, place));
                    let result = self.temp(ret, span);
                    let func = Operand::Const(Value::Fn(method));
                    self.emit_call(
                        Some(&Place::local(result)),
                        func,
                        vec![Operand::Move(Place::local(arg))],
                        ret,
                        span,
                    );
                    Place::local(result).deref()
                }
            };
        }
        place
    }

    /// `place`, through any references it holds: a field or element is found through them.
    fn auto_deref(&self, mut place: Place) -> Place {
        while let TyKind::Ref(..) = self.tcx.kind(self.place_ty(&place)) {
            place = place.deref();
        }
        place
    }

    /// Goes on if `cond` is `expected`; panics with `msg` otherwise.
    fn assert(&mut self, cond: Operand, expected: bool, msg: AssertMsg, span: Span) {
        let next = self.new_block();
        self.terminate(
            span,
            TerminatorKind::Assert {
                cond,
                expected,
                msg,
                target: next,
            },
        );
        self.cur = next;
    }

    /// Panics unless `value`, of the base type of the pattern type `ty`, is one of `ty`'s
    /// values: in one of its ranges, each checked against the ends that aren't the base
    /// type's own.
    fn check_pattern(&mut self, value: Operand, ty: Ty, span: Span) {
        let tcx = self.tcx;
        let TyKind::Pattern(base, ranges) = tcx.kind(ty) else {
            unreachable!("not a pattern type")
        };
        let (min, max) = match tcx.kind(base) {
            TyKind::Int(int) => tcx.int_range(int),
            _ => (BigInt::ZERO, BigInt::from(u32::from(char::MAX))),
        };
        let constant = |n: &BigInt| {
            Operand::Const(match tcx.kind(base) {
                TyKind::Char => Value::Char(
                    u32::try_from(n)
                        .ok()
                        .and_then(char::from_u32)
                        .unwrap_or(char::MAX),
                ),
                _ => Value::Int(base, n.clone()),
            })
        };
        let bool_ = tcx.types.bool;
        let mut any: Option<Operand> = None;
        for (lo, hi) in ranges.iter() {
            let mut both: Option<Operand> = None;
            for (op, end, bound) in [(BinOp::Ge, lo, &min), (BinOp::Le, hi, &max)] {
                if end == bound {
                    continue;
                }
                let test = self.temp(bool_, span);
                self.assign(
                    span,
                    Place::local(test),
                    Rvalue::BinaryOp(op, value.clone(), constant(end)),
                );
                let test = Operand::Move(Place::local(test));
                both = Some(match both {
                    None => test,
                    Some(prev) => self.bool_op(BinOp::BitAnd, prev, test, span),
                });
            }
            let both = both.expect("a pattern type's range isn't all of its base type");
            any = Some(match any {
                None => both,
                Some(prev) => self.bool_op(BinOp::BitOr, prev, both, span),
            });
        }
        let cond = any.expect("a pattern type has a range");
        let msg = AssertMsg::Pattern(value, tcx.ty_to_string(ty).into());
        self.assert(cond, true, msg, span);
    }

    /// `a op b`, of two `bool`s, in a new temporary.
    fn bool_op(&mut self, op: BinOp, a: Operand, b: Operand, span: Span) -> Operand {
        let result = self.temp(self.tcx.types.bool, span);
        self.assign(span, Place::local(result), Rvalue::BinaryOp(op, a, b));
        Operand::Move(Place::local(result))
    }

    // -----------------------------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------------------------

    /// [`expr_into`](Self::expr_into) for `id`, which is neither a constant nor converted.
    /// `id`, which the type checker left to be built as the code runs (see
    /// [`TypeckResults::built`](crate::typeck::TypeckResults::built)).
    fn build_into(&mut self, dest: Option<&Place>, id: ExprId) {
        let tcx = self.tcx;
        let span = self.span(id);
        let (build, ops) = match &tcx.hir.expr(id).kind {
            ExprKind::PtrTy(m, inner) => (Build::PtrTy(*m), vec![self.as_operand(*inner)]),
            ExprKind::AddrOf(m, inner) => (Build::RefTy(*m), vec![self.as_operand(*inner)]),
            ExprKind::SliceTy(inner) => (Build::SliceTy, vec![self.as_operand(*inner)]),
            ExprKind::UnionTy(members) => (
                Build::UnionTy,
                members.iter().map(|&m| self.as_operand(m)).collect(),
            ),
            ExprKind::ArrayTy(Some(len), elem) => {
                let len = self.as_operand_hint(*len, Some(tcx.types.usize));
                (Build::ArrayTy, vec![len, self.as_operand(*elem)])
            }
            ExprKind::Instantiate(base, args) => {
                let mut ops = vec![self.as_operand(*base)];
                ops.extend(args.iter().map(|&arg| self.as_operand(arg)));
                (Build::Instantiate, ops)
            }
            // What it captures, copied.
            ExprKind::Def(def) => {
                let mut ops = vec![];
                for &pat in tcx.captures(*def).iter() {
                    ops.push(match self.r.comptime_locals.get(&pat) {
                        Some(value) => Operand::Const(value.clone()),
                        None => Operand::Copy(self.place_of_local(pat)),
                    });
                }
                (Build::Item(*def), ops)
            }
            kind => unreachable!("`{kind:?}` isn't built as the code runs"),
        };
        self.write(dest, Rvalue::Build(build, ops), span);
    }

    /// Stores the value at `place` in `dest`. Without a `dest`, as for `p->*;`, a `Copy`
    /// value is still read, so a bad pointer is caught; another is left where it is, not
    /// moved out.
    fn read_place_into(&mut self, dest: Option<&Place>, place: Place, span: Span) {
        let ty = self.place_ty(&place);
        match dest {
            Some(_) => {
                let value = self.use_place(place, span);
                self.write(dest, Rvalue::Use(value), span);
            }
            None if self.tcx.is_copy(ty, span) => {
                let temp = self.temp(ty, span);
                self.assign(span, Place::local(temp), Rvalue::Use(Operand::Copy(place)));
            }
            None => {}
        }
    }

    /// Where the local `pat` is: in a guard, the copy the guard sees.
    fn place_of_local(&self, pat: PatId) -> Place {
        if let Some(place) = self.guard_places.get(&pat) {
            return place.clone();
        }
        match self.vars.get(&pat) {
            Some(&local) => Place::local(local),
            None => panic!(
                "`{}` is used before it's declared",
                self.tcx.hir.local_name(pat).symbol
            ),
        }
    }

    /// Takes the snapshots of opaque types that `id` starts with (see
    /// [`TypeckResults::snapshots`](crate::typeck::TypeckResults)): from here on, each is
    /// the type its local or expression holds now.
    fn snapshot(&mut self, id: ExprId) {
        let Some(opaques) = self.r.snapshots.get(&id).cloned() else {
            return;
        };
        let span = self.span(id);
        for opaque in opaques {
            let value = match opaque {
                Opaque::Local(pat) => Operand::Copy(self.place_of_local(pat)),
                Opaque::Expr(e) => self.as_operand(e).to_copy(),
            };
            self.push_stmt(span, StatementKind::Snapshot(opaque, value));
        }
    }

    fn expr_into_inner(&mut self, dest: Option<&Place>, id: ExprId) {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let expr = hir.expr(id);
        let span = expr.span;
        self.snapshot(id);
        if self.r.built.contains(&id) {
            self.build_into(dest, id);
            return;
        }
        match &expr.kind {
            ExprKind::Block(block, None) => self.block_into(dest, block),
            // The `const` block that's the whole body: its code, run while compiling.
            ExprKind::Comptime(block) if self.inst.expr.is_some_and(|c| c.expr == id) => {
                self.block_into(dest, block)
            }
            ExprKind::Block(block, Some(_)) => {
                let exit = self.new_block();
                self.breakables.insert(
                    id,
                    Breakable {
                        depth: self.scopes.len(),
                        break_to: exit,
                        continue_to: None,
                        dest: dest.cloned(),
                    },
                );
                self.block_into(dest, block);
                self.goto(span, exit);
                self.cur = exit;
            }
            ExprKind::Name(..)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::RawDeref(_) => {
                let place = self.place_of(id);
                self.read_place_into(dest, place, span);
            }
            ExprKind::UnOp(op, _) if op.value == UnOpKind::Deref => {
                let place = self.place_of(id);
                self.read_place_into(dest, place, span);
            }
            ExprKind::Paren(inner) => self.expr_into(dest, *inner),
            // Constants, which `const_of` finds: the type checker records what it worked
            // out while compiling. This is in case it didn't need to.
            ExprKind::Literal(_)
            | ExprKind::InferredMember(_)
            | ExprKind::Builtin(_)
            | ExprKind::LangItem(_)
            | ExprKind::Comptime(_)
            | ExprKind::Def(_)
            | ExprKind::Instantiate(..)
            | ExprKind::NeverTy
            | ExprKind::PtrTy(..)
            | ExprKind::SliceTy(_)
            | ExprKind::UnionTy(_)
            | ExprKind::ArrayTy(..)
            | ExprKind::DynTy(_)
            | ExprKind::AssocBinding(..)
            | ExprKind::FnTy(..) => {
                let ty = self.ty(id);
                let value = self
                    .eval(|ev| ev.eval_const(id, Some(ty)))
                    .unwrap_or(Value::UNIT);
                self.write(dest, Rvalue::Use(Operand::Const(value)), span);
            }
            ExprKind::Item(_) | ExprKind::ExternBlock(_) => self.write_unit(dest, span),
            ExprKind::Let(pat, _, init) => {
                self.lower_let(*pat, *init, span);
                self.write_unit(dest, span);
            }

            ExprKind::Break(target, value) => {
                // A `break` without a target is an error lowering reported.
                let Ok(target) = target.target else { return };
                let b = self.breakables[&target].clone();
                match value {
                    Some(value) => self.expr_into(b.dest.as_ref(), *value),
                    None => self.write_unit(b.dest.as_ref(), span),
                }
                self.exit_scopes(b.depth, span);
                self.goto(span, b.break_to);
                self.diverge();
            }
            ExprKind::Continue(target) => {
                let Ok(target) = target.target else { return };
                let b = self.breakables[&target].clone();
                self.exit_scopes(b.depth, span);
                self.goto(span, b.continue_to.expect("`continue` goes to a loop"));
                self.diverge();
            }
            ExprKind::Return(value) => {
                let ret = Place::local(RETURN_PLACE);
                match value {
                    Some(value) => self.expr_into(Some(&ret), *value),
                    None => self.write_unit(Some(&ret), span),
                }
                self.exit_scopes(0, span);
                let block = self.return_block;
                self.goto(span, block);
                self.diverge();
            }
            // As a statement of a block, a `defer` is a cleanup of the block (see
            // `block_into`). Anywhere else it's an error lowering reported.
            ExprKind::Defer(_) => {}
            // Only the branch taken, where that was known while checking.
            ExprKind::If(_, then, els) if let Some(&taken) = self.r.pruned.get(&id) => {
                match (taken, els) {
                    (true, _) => self.block_into(dest, then),
                    (false, Some(els)) => self.expr_into(dest, *els),
                    (false, None) => self.write_unit(dest, span),
                }
            }
            ExprKind::If(cond, then, els) => {
                // A scope for what `is` in the condition binds.
                self.push_scope(span);
                let (then_block, else_block, join) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.cond_into(*cond, then_block, else_block);
                self.cur = then_block;
                self.block_into(dest, then);
                self.goto(span, join);
                self.cur = else_block;
                match els {
                    Some(els) => self.expr_into(dest, *els),
                    None => self.write_unit(dest, span),
                }
                self.goto(span, join);
                self.cur = join;
                self.pop_scope(span);
            }
            ExprKind::While(cond, body, els, _) => {
                let head = self.new_block();
                self.goto(span, head);
                self.cur = head;
                let exit = self.new_block();
                let depth = self.scopes.len();
                self.breakables.insert(
                    id,
                    Breakable {
                        depth,
                        break_to: exit,
                        continue_to: Some(head),
                        dest: dest.cloned(),
                    },
                );
                // An iteration is a scope, for what `is` in the condition binds.
                self.push_scope(span);
                let (body_block, done) = (self.new_block(), self.new_block());
                self.cond_into(*cond, body_block, done);
                self.cur = done;
                self.exit_scopes(depth, span);
                let done = self.cur;
                self.cur = body_block;
                self.block_into(None, body);
                self.pop_scope(span);
                self.goto(span, head);
                self.cur = done;
                self.loop_else(dest, *els, span);
                self.goto(span, exit);
                self.cur = exit;
            }
            ExprKind::Loop(body, _) => {
                let head = self.new_block();
                self.goto(span, head);
                self.cur = head;
                let exit = self.new_block();
                self.breakables.insert(
                    id,
                    Breakable {
                        depth: self.scopes.len(),
                        break_to: exit,
                        continue_to: Some(head),
                        dest: dest.cloned(),
                    },
                );
                self.block_into(None, body);
                self.goto(span, head);
                self.cur = exit;
            }
            ExprKind::For(pat, iter, body, els, _) => {
                self.lower_for(dest, id, *pat, *iter, body, *els, span)
            }
            ExprKind::Range(..) => self.error(
                Diag::error(
                    "a range only exists while compiling, except as what a `for` loop goes over",
                )
                .primary(span, "this range is needed at run time")
                .help("write it in the loop, as in `for i in a..b`"),
            ),
            ExprKind::Match(scrutinee, arms, source) => {
                self.lower_match(dest, *scrutinee, arms, *source, span)
            }
            // As a value, a condition is `true` or `false` depending on where it goes.
            ExprKind::Is(..)
            | ExprKind::BinOp(
                ast::BinOp {
                    value: BinOpKind::LAnd | BinOpKind::LOr,
                    ..
                },
                ..,
            ) => {
                let (if_true, if_false, join) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.cond_into(id, if_true, if_false);
                for (block, value) in [(if_true, true), (if_false, false)] {
                    self.cur = block;
                    self.write(dest, Rvalue::Use(Operand::Const(Value::Bool(value))), span);
                    self.goto(span, join);
                }
                self.cur = join;
            }

            ExprKind::Call(callee, args) => self.lower_call(dest, id, *callee, args, span),
            ExprKind::Cast(inner, _) => {
                let to = self.ty(id);
                let inner_ty = self.ty(*inner);
                // An enum becomes its discriminant first.
                let adt = tcx
                    .is_enum(inner_ty)
                    .then(|| tcx.adt_fields(inner_ty, span).ok())
                    .flatten();
                let op = match adt.as_deref().and_then(|adt| adt.enum_info()) {
                    Some(info) => {
                        let place = self.as_place(*inner);
                        let discr = self.temp(tcx.int(info.repr), span);
                        self.assign(span, Place::local(discr), Rvalue::Discriminant(place));
                        Operand::Move(Place::local(discr))
                    }
                    None => self.as_operand(*inner),
                };
                let from = self.operand_ty(&op);
                // Into a pattern type: to its base type, then checked.
                let base = tcx.pattern_base(to);
                let op = if base != to && !tcx.pattern_within(from, to) {
                    let value = self.temp(base, span);
                    let rvalue = if from == base {
                        Rvalue::Use(op)
                    } else {
                        Rvalue::Cast(self.cast_kind(from, base), op, base)
                    };
                    self.assign(span, Place::local(value), rvalue);
                    self.check_pattern(Operand::Copy(Place::local(value)), to, span);
                    Operand::Move(Place::local(value))
                } else {
                    op
                };
                let from = self.operand_ty(&op);
                let rvalue = if from == to {
                    Rvalue::Use(op)
                } else {
                    Rvalue::Cast(self.cast_kind(from, to), op, to)
                };
                self.write(dest, rvalue, span);
            }
            ExprKind::AddrOf(m, inner) => {
                let place = self.as_place(*inner);
                self.write(dest, Rvalue::Ref(*m, place), span);
            }
            ExprKind::StructLit(ty_expr, inits) => {
                let ty = self.ty(id);
                // `.{}` where an empty array is wanted.
                if let TyKind::Array(elem, _) = tcx.kind(ty) {
                    self.write(
                        dest,
                        Rvalue::Aggregate(AggregateKind::Array(elem), vec![]),
                        span,
                    );
                    return;
                }
                let fields = tcx
                    .adt_fields(ty, span)
                    .expect("checked by the type checker");
                let (variant, fields) = match ty_expr.and_then(|e| self.r.consts.get(&e)) {
                    Some(Value::VariantCtor(_, index)) => {
                        let info = fields.enum_info().expect("variants are of enums");
                        (Some(*index), info.variants[*index as usize].fields.clone())
                    }
                    _ => (
                        None,
                        fields
                            .struct_fields()
                            .expect("checked by the type checker")
                            .to_vec(),
                    ),
                };
                // The fields' values are worked out in the order written, and put in the
                // order declared.
                let mut ops: Vec<Option<Operand>> = vec![None; fields.len()];
                let values: Vec<ExprId> = inits.iter().map(|init| init.value).collect();
                for (n, init) in inits.iter().enumerate() {
                    let i = fields
                        .iter()
                        .position(|f| f.name.symbol == init.name.symbol)
                        .expect("checked by the type checker");
                    let op = self.as_operand(init.value);
                    ops[i] = Some(self.pin(op, &values[n + 1..], self.span(init.value)));
                }
                let ops = ops
                    .into_iter()
                    .map(|op| op.expect("checked by the type checker"))
                    .collect();
                self.write(
                    dest,
                    Rvalue::Aggregate(AggregateKind::Adt(ty, variant), ops),
                    span,
                );
            }
            ExprKind::ArrayLit(_, elems) => {
                let TyKind::Array(elem, len) = tcx.kind(self.ty(id)) else {
                    unreachable!("an array literal is an array");
                };
                let rvalue = match elems {
                    ArrayElems::List(items) => {
                        let ops = self.as_operands(items);
                        Rvalue::Aggregate(AggregateKind::Array(elem), ops)
                    }
                    ArrayElems::Repeat(value, _) => Rvalue::Repeat(self.as_operand(*value), len),
                };
                self.write(dest, rvalue, span);
            }
            ExprKind::Tuple(elems) => {
                let ops = self.as_operands(elems);
                self.write(dest, Rvalue::Aggregate(AggregateKind::Tuple, ops), span);
            }

            ExprKind::Assign(lhs, rhs) => {
                let place = self.as_place(*lhs);
                let value = self.as_operand(*rhs);
                // The value there before is dropped (if it has one, which drop elaboration
                // works out).
                if tcx.needs_drop(self.place_ty(&place), span) {
                    let next = self.new_block();
                    let old = place.clone();
                    self.terminate(
                        span,
                        TerminatorKind::Drop {
                            place: old,
                            target: next,
                        },
                    );
                    self.cur = next;
                }
                self.assign(span, place, Rvalue::Use(value));
                self.write_unit(dest, span);
            }
            // On a struct or enum, `a + b` is `a.add(b)`, `a += b` is `a.add_assign(b)`, and
            // `-a` is `a.neg()`.
            ExprKind::AssignOp(_, lhs, rhs) | ExprKind::BinOp(_, lhs, rhs)
                if self.r.callees.contains_key(&id) =>
            {
                let inst = self.r.callees[&id].clone();
                self.lower_overloaded_op(dest, id, inst, *lhs, &[*rhs], span);
            }
            ExprKind::UnOp(_, inner) if self.r.callees.contains_key(&id) => {
                let inst = self.r.callees[&id].clone();
                self.lower_overloaded_op(dest, id, inst, *inner, &[], span);
            }
            ExprKind::AssignOp(op, lhs, rhs) => {
                let place = self.as_place(*lhs);
                let ty = self.place_ty(&place);
                let rhs = self.as_operand_hint(*rhs, Some(ty));
                let rvalue = self.binop(op.value.into(), Operand::Copy(place.clone()), rhs, span);
                self.assign(span, place, rvalue);
                self.write_unit(dest, span);
            }
            // A comparison only reads its operands, so it leaves a place that isn't `Copy`
            // with its value.
            ExprKind::BinOp(op, lhs, rhs) if mir_binop(op.value).is_comparison() => {
                let lhs_op = self.as_read_operand(*lhs, None);
                let lhs = self.pin(lhs_op, &[*rhs], span);
                let ty = self.operand_ty(&lhs);
                let rhs = self.as_read_operand(*rhs, Some(ty));
                let rvalue = self.binop(op.value, lhs, rhs, span);
                self.write(dest, rvalue, span);
            }
            ExprKind::BinOp(op, lhs, rhs) => {
                let lhs_op = self.as_operand(*lhs);
                let lhs = self.pin(lhs_op, &[*rhs], span);
                let ty = self.operand_ty(&lhs);
                let rhs = self.as_operand_hint(*rhs, Some(ty));
                let rvalue = self.binop(op.value, lhs, rhs, span);
                self.write(dest, rvalue, span);
            }
            ExprKind::UnOp(op, inner) => {
                let value = self.as_operand(*inner);
                let ty = self.operand_ty(&value);
                let op = match op.value {
                    UnOpKind::Neg => UnOp::Neg,
                    UnOpKind::Not => UnOp::Not,
                    UnOpKind::Deref => unreachable!("matched above"),
                };
                if op == UnOp::Neg
                    && let TyKind::Int(int) = tcx.kind(ty)
                    && int.signed
                    && const_int(&value).is_none()
                {
                    let (min, _) = tcx.int_range(int);
                    let is_min = self.temp(tcx.types.bool, span);
                    let eq = Rvalue::BinaryOp(
                        BinOp::Eq,
                        value.to_copy(),
                        Operand::Const(Value::Int(ty, min)),
                    );
                    self.assign(span, Place::local(is_min), eq);
                    let msg = AssertMsg::NegOverflow(value.to_copy());
                    self.assert(Operand::Move(Place::local(is_min)), false, msg, span);
                }
                self.write(dest, Rvalue::UnaryOp(op, value), span);
            }
            ExprKind::Err => {}
        }
    }

    /// Lowers the condition `cond`, going on to `if_true` or `if_false`. `&&`, `||`, and `!`
    /// are jumps rather than values, and `is` goes to `if_true` from where its pattern
    /// matched: so the names `is` binds are only reached where they have values.
    pub(super) fn cond_into(&mut self, cond: ExprId, if_true: BlockId, if_false: BlockId) {
        let tcx = self.tcx;
        let span = self.span(cond);
        let computed = self.r.consts.contains_key(&cond) || self.r.coercions.contains_key(&cond);
        match tcx.hir.expr(cond).kind {
            ExprKind::Paren(inner) if !computed => self.cond_into(inner, if_true, if_false),
            ExprKind::BinOp(op, lhs, rhs)
                if !computed && matches!(op.value, BinOpKind::LAnd | BinOpKind::LOr) =>
            {
                let rhs_block = self.new_block();
                if op.value == BinOpKind::LAnd {
                    self.cond_into(lhs, rhs_block, if_false);
                } else {
                    self.cond_into(lhs, if_true, rhs_block);
                }
                self.cur = rhs_block;
                self.cond_into(rhs, if_true, if_false);
            }
            ExprKind::UnOp(op, inner)
                if !computed && op.value == UnOpKind::Not && self.ty(inner) == tcx.types.bool =>
            {
                self.cond_into(inner, if_false, if_true);
            }
            ExprKind::Is(scrutinee, pat) if !computed => {
                let place = self.as_place(scrutinee);
                let ty = self.place_ty(&place);
                self.match_pat(pat, place, ty, if_false);
                self.goto(span, if_true);
            }
            _ => {
                let op = self.as_operand(cond);
                self.branch(span, op, if_true, if_false);
            }
        }
    }

    /// The `else` of a loop that ended without `break`, or `()`.
    fn loop_else(&mut self, dest: Option<&Place>, els: Option<ExprId>, span: Span) {
        match els {
            Some(els) => self.expr_into(dest, els),
            None => self.write_unit(dest, span),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Blocks and `let`
    // -----------------------------------------------------------------------------------------

    /// Runs `block`'s statements, storing its value in `dest`. Its `defer`s run as it's
    /// left, after the value is stored.
    pub(super) fn block_into(&mut self, dest: Option<&Place>, block: &Block) {
        let hir = self.tcx.hir;
        self.push_scope(block.span);
        let last = block.stmts.len().wrapping_sub(1);
        let mut has_value = false;
        for (i, stmt) in block.stmts.iter().enumerate() {
            let (StmtKind::Expr(e) | StmtKind::Semi(e)) = stmt.kind;
            if let ExprKind::Defer(body) = hir.expr(e).kind {
                self.scopes
                    .last_mut()
                    .expect("in the block's scope")
                    .cleanups
                    .push(Cleanup::Defer(body));
                continue;
            }
            self.push_temp_scope();
            if i == last && matches!(stmt.kind, StmtKind::Expr(_)) {
                self.expr_into(dest, e);
                has_value = true;
            } else {
                self.expr_into(None, e);
            }
            self.pop_scope(hir.expr(e).span);
        }
        if !has_value {
            self.write_unit(dest, block.span);
        }
        self.pop_scope(block.span);
    }

    fn lower_let(&mut self, pat: PatId, init: Option<ExprId>, span: Span) {
        let hir = self.tcx.hir;
        // A compile-time constant: its uses are constants.
        if let PatKind::Binding { canonical, .. } = hir.pat(pat).kind
            && self.r.comptime_locals.contains_key(&canonical)
        {
            return;
        }
        let Some(init) = init else {
            for binding in self.bindings(pat) {
                let local = self.var_local(binding);
                self.storage_live(local, span);
            }
            return;
        };
        if let PatKind::Binding { .. } = hir.pat(pat).kind {
            let local = self.var_local(pat);
            self.storage_live(local, span);
            self.expr_into(Some(&Place::local(local)), init);
            return;
        }
        let place = self.as_place(init);
        let ty = self.place_ty(&place);
        let fail = self.unreachable_block();
        self.match_pat(pat, place, ty, fail);
    }

    // -----------------------------------------------------------------------------------------
    // Loops and `match`
    // -----------------------------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    fn lower_for(
        &mut self,
        dest: Option<&Place>,
        id: ExprId,
        pat: PatId,
        iter: ExprId,
        body: &Block,
        els: Option<ExprId>,
        span: Span,
    ) {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let usize = tcx.types.usize;
        let iter_span = self.span(iter);

        /// What the loop goes over.
        enum Source {
            /// From `counter` (which holds the start) up to `end`, if there is one.
            Range {
                end: Option<Operand>,
                limits: RangeLimits,
            },
            /// The elements of the array or slice `base`, of which there are `len`: copies,
            /// or through a reference, references to them.
            Elems {
                base: Place,
                len: Operand,
                by_ref: Option<Mutability>,
            },
        }

        let iter_ty = self.value_ty(iter);
        let (source, counter) = if let Some(Value::Range(ty, lo, hi, limits)) =
            self.const_of(iter, None)
        {
            let Some(lo) = lo else {
                return self.unbounded_range(iter_span);
            };
            let counter = self.temp(ty, iter_span);
            self.assign(
                iter_span,
                Place::local(counter),
                Rvalue::Use(Operand::Const(Value::Int(ty, lo))),
            );
            let end = hi.map(|hi| Operand::Const(Value::Int(ty, hi)));
            (Source::Range { end, limits }, counter)
        } else {
            match tcx.kind(iter_ty) {
                TyKind::Range(elem) => {
                    let ExprKind::Range(lo, hi, limits) = hir.expr(iter).kind else {
                        return self.error(
                            Diag::error("a range only exists while compiling, except as what a `for` loop goes over")
                                .primary(iter_span, "this range would have to be kept until run time")
                                .help("write the range in the loop, as in `for i in a..b`"),
                        );
                    };
                    let Some(lo) = lo else {
                        return self.unbounded_range(iter_span);
                    };
                    let counter = self.temp(elem, iter_span);
                    let lo = self.as_operand_hint(lo, Some(elem));
                    self.assign(iter_span, Place::local(counter), Rvalue::Use(lo));
                    let end = hi.map(|hi| match self.as_operand_hint(hi, Some(elem)) {
                        op @ Operand::Const(_) => op,
                        op => {
                            let end = self.temp(elem, iter_span);
                            self.assign(iter_span, Place::local(end), Rvalue::Use(op));
                            Operand::Copy(Place::local(end))
                        }
                    });
                    (Source::Range { end, limits }, counter)
                }
                // A copy of the array, as the loop goes over the value it had.
                TyKind::Array(elem, n) => {
                    if !tcx.is_copy(elem, iter_span) {
                        let elem_name = tcx.ty_to_string(elem);
                        return self.error(
                            Diag::error(format!("can't go over an array of `{elem_name}` by value yet"))
                                .primary(iter_span, format!("`{elem_name}` isn't `Copy`, so each element would be moved out"))
                                .help("go over a reference to the array, as in `for x in &arr`, for references to its elements"),
                        );
                    }
                    let array = self.as_temp(iter);
                    let len = Operand::Const(Value::Int(usize, n.into()));
                    let counter = self.temp(usize, iter_span);
                    self.assign(
                        iter_span,
                        Place::local(counter),
                        Rvalue::Use(Operand::Const(Value::Int(usize, 0.into()))),
                    );
                    let source = Source::Elems {
                        base: Place::local(array),
                        len,
                        by_ref: None,
                    };
                    (source, counter)
                }
                TyKind::Ref(m, _) => {
                    let reference = self.as_temp(iter);
                    let base = Place::local(reference).deref();
                    let len = match tcx.kind(self.place_ty(&base)) {
                        TyKind::Array(_, n) => Operand::Const(Value::Int(usize, n.into())),
                        _ => {
                            let len = self.temp(usize, iter_span);
                            self.assign(iter_span, Place::local(len), Rvalue::Len(base.clone()));
                            Operand::Copy(Place::local(len))
                        }
                    };
                    let counter = self.temp(usize, iter_span);
                    self.assign(
                        iter_span,
                        Place::local(counter),
                        Rvalue::Use(Operand::Const(Value::Int(usize, 0.into()))),
                    );
                    (
                        Source::Elems {
                            base,
                            len,
                            by_ref: Some(m),
                        },
                        counter,
                    )
                }
                _ => unreachable!("checked by the type checker"),
            }
        };
        let counter_ty = self.locals[counter].ty;
        let counter_place = Place::local(counter);
        let one = Operand::Const(Value::Int(counter_ty, 1.into()));

        let head = self.new_block();
        self.goto(span, head);
        self.cur = head;
        let (exit, next, body_block, done) = (
            self.new_block(),
            self.new_block(),
            self.new_block(),
            self.new_block(),
        );
        let depth = self.scopes.len();
        self.breakables.insert(
            id,
            Breakable {
                depth,
                break_to: exit,
                continue_to: Some(next),
                dest: dest.cloned(),
            },
        );

        // Whether to go round again.
        let cond = match &source {
            Source::Range {
                end: Some(end),
                limits,
            } => {
                let op = if *limits == RangeLimits::Closed {
                    BinOp::Le
                } else {
                    BinOp::Lt
                };
                Some((op, end.clone()))
            }
            Source::Range { end: None, .. } => None,
            Source::Elems { len, .. } => Some((BinOp::Lt, len.clone())),
        };
        match cond {
            Some((op, end)) => {
                let go_on = self.temp(tcx.types.bool, iter_span);
                let cmp = Rvalue::BinaryOp(op, Operand::Copy(counter_place.clone()), end);
                self.assign(iter_span, Place::local(go_on), cmp);
                self.branch(
                    iter_span,
                    Operand::Move(Place::local(go_on)),
                    body_block,
                    done,
                );
            }
            None => self.goto(iter_span, body_block),
        }

        // The body, in a scope with what the pattern binds.
        self.cur = body_block;
        self.push_scope(span);
        let (elem, elem_ty) = match &source {
            Source::Range { .. } => (counter_place.clone(), counter_ty),
            Source::Elems {
                base, by_ref: None, ..
            } => {
                let elem = base.clone().project(Proj::Index(counter));
                let ty = self.place_ty(&elem);
                (elem, ty)
            }
            Source::Elems {
                base,
                by_ref: Some(m),
                ..
            } => {
                let elem = base.clone().project(Proj::Index(counter));
                let ty = tcx.intern(TyKind::Ref(*m, self.place_ty(&elem)));
                let reference = self.temp(ty, iter_span);
                self.assign(iter_span, Place::local(reference), Rvalue::Ref(*m, elem));
                (Place::local(reference), ty)
            }
        };
        let fail = self.unreachable_block();
        self.match_pat(pat, elem, elem_ty, fail);
        self.block_into(None, body);
        self.pop_scope(span);
        self.goto(span, next);

        // On to the next. Only a range without an end can overflow: otherwise the counter
        // is below the end.
        self.cur = next;
        let step = match &source {
            Source::Range { end: None, .. } => {
                let (ty, bool) = (counter_ty, tcx.types.bool);
                let checked = self.temp(tcx.intern(TyKind::Tuple([ty, bool].into())), iter_span);
                let add = Rvalue::CheckedBinaryOp(
                    BinOp::Add,
                    Operand::Copy(counter_place.clone()),
                    one.clone(),
                );
                self.assign(iter_span, Place::local(checked), add);
                let overflowed = Place::local(checked).field(1, bool);
                let msg =
                    AssertMsg::Overflow(BinOp::Add, Operand::Copy(counter_place.clone()), one);
                self.assert(Operand::Move(overflowed), false, msg, iter_span);
                Rvalue::Use(Operand::Move(Place::local(checked).field(0, ty)))
            }
            Source::Range {
                end: Some(end),
                limits: RangeLimits::Closed,
            } => {
                // `lo..=MAX` stops at the end rather than adding one to it.
                let at_end = self.temp(tcx.types.bool, iter_span);
                let eq =
                    Rvalue::BinaryOp(BinOp::Eq, Operand::Copy(counter_place.clone()), end.clone());
                self.assign(iter_span, Place::local(at_end), eq);
                let step = self.new_block();
                self.branch(iter_span, Operand::Move(Place::local(at_end)), done, step);
                self.cur = step;
                Rvalue::BinaryOp(BinOp::Add, Operand::Copy(counter_place.clone()), one)
            }
            _ => Rvalue::BinaryOp(BinOp::Add, Operand::Copy(counter_place.clone()), one),
        };
        self.assign(iter_span, counter_place, step);
        self.goto(span, head);

        self.cur = done;
        self.loop_else(dest, els, span);
        self.goto(span, exit);
        self.cur = exit;
    }

    fn unbounded_range(&mut self, span: Span) {
        self.error(
            Diag::error("can't go over a range without a start")
                .primary(span, "")
                .help("give it a start, as in `0..`"),
        );
    }

    fn lower_match(
        &mut self,
        dest: Option<&Place>,
        scrutinee: ExprId,
        arms: &[Arm],
        _source: MatchSource,
        span: Span,
    ) {
        let place = self.as_place(scrutinee);
        let ty = self.place_ty(&place);
        let join = self.new_block();
        for arm in arms {
            let next = self.new_block();
            let depth = self.scopes.len();
            self.push_scope(arm.span);
            if let Some(guard) = arm.guard {
                let later = self.match_pat_guarded(arm.pat, place.clone(), ty, next);
                let guard_span = self.span(guard);
                let (body, failed) = (self.new_block(), self.new_block());
                self.cond_into(guard, body, failed);
                self.cur = failed;
                self.exit_scopes(depth, guard_span);
                self.goto(guard_span, next);
                self.cur = body;
                self.bind_after_guard(later);
            } else {
                self.match_pat(arm.pat, place.clone(), ty, next);
            }
            self.expr_into(dest, arm.body);
            self.pop_scope(arm.span);
            self.goto(arm.span, join);
            self.cur = next;
        }
        // The type checker made sure the arms cover every value.
        self.terminate(span, TerminatorKind::Unreachable);
        self.cur = join;
    }

    // -----------------------------------------------------------------------------------------
    // Calls
    // -----------------------------------------------------------------------------------------

    fn lower_call(
        &mut self,
        dest: Option<&Place>,
        id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        span: Span,
    ) {
        let tcx = self.tcx;
        let hir = tcx.hir;
        let ret_ty = self.ty(id);
        // `f.<t>`: the callee isn't lowered, but its opaque types are taken first.
        self.snapshot(callee);
        let (func, ops) = if let Some(inst) = self.r.callees.get(&id).cloned() {
            let receiver = self.r.receivers.contains_key(&id).then(|| {
                let target = match hir.expr(callee).kind {
                    ExprKind::Instantiate(target, _) => target,
                    _ => callee,
                };
                let ExprKind::Field(base, _) = hir.expr(target).kind else {
                    unreachable!("a method call's callee is `base.name`");
                };
                base
            });
            self.call_operands(id, inst, receiver, args, span)
        } else {
            match tcx.kind(self.value_ty(callee)) {
                // The enum or struct is the call's type: a generic one's `<..>` parameters
                // may have been worked out from the arguments, as in `Option.Some(5)`.
                TyKind::VariantCtor(_, index) => {
                    let ops = self.as_operands(args);
                    let rvalue = Rvalue::Aggregate(AggregateKind::Adt(ret_ty, Some(index)), ops);
                    self.write(dest, rvalue, span);
                    return;
                }
                // A tuple struct, `P(1, 2)`.
                TyKind::Type => {
                    let ops = self.as_operands(args);
                    self.write(
                        dest,
                        Rvalue::Aggregate(AggregateKind::Adt(ret_ty, None), ops),
                        span,
                    );
                    return;
                }
                TyKind::Builtin => {
                    let Some(Value::Builtin(name)) = self.r.consts.get(&callee) else {
                        unreachable!("a builtin is a constant");
                    };
                    // Moving into or out of memory: an assignment to or a read of `*p`, with
                    // no drop of what was there before, and no mark that the value has left.
                    match name.as_str() {
                        "ptr_write" => {
                            let target = self.pointee_place(args[0], span);
                            self.expr_into(Some(&target), args[1]);
                            self.write_unit(dest, span);
                            return;
                        }
                        "ptr_read" => {
                            let source = self.pointee_place(args[0], span);
                            self.write(dest, Rvalue::Use(Operand::Copy(source)), span);
                            return;
                        }
                        // Asked of the value without working it out.
                        "is_constant" | "is_comptime" => {
                            let func = Operand::Const(Value::Builtin(*name));
                            self.emit_call(dest, func, vec![], ret_ty, span);
                            return;
                        }
                        _ => {}
                    }
                    let func = Operand::Const(Value::Builtin(*name));
                    (func, self.as_operands(args))
                }
                // A function pointer.
                _ => {
                    let func = self.as_operand(callee);
                    let func = self.pin(func, args, span);
                    (func, self.as_operands(args))
                }
            }
        };
        self.emit_call(dest, func, ops, ret_ty, span);
    }

    /// The callee and arguments of `id`, a call of `inst`: `receiver` is `self`, if it's a
    /// method call, and `args` the rest.
    fn call_operands(
        &mut self,
        id: ExprId,
        inst: Instance,
        receiver: Option<ExprId>,
        args: &[ExprId],
        span: Span,
    ) -> (Operand, Vec<Operand>) {
        let tcx = self.tcx;
        let DefKind::Fn(f) = &tcx.hir.def(inst.def).kind else {
            unreachable!("only functions are called");
        };
        let mut params = f.params.iter();
        let mut ops = vec![];
        // `const` arguments are part of the instance.
        let args: Vec<ExprId> = params
            .clone()
            .skip(usize::from(receiver.is_some()))
            .zip(args)
            .filter(|(param, _)| !param.is_const)
            .map(|(_, &arg)| arg)
            .collect();
        if let Some(base) = receiver {
            params.next();
            // Through `Deref` impls, the receiver is the place they lead to.
            let through_impl = self.r.autoderefs.contains_key(&base);
            ops.push(match self.r.receivers[&id] {
                Receiver::Value if through_impl => {
                    let place = self.derefed_place(base);
                    let op = self.use_place(place, span);
                    self.pin(op, &args, span)
                }
                Receiver::Value => {
                    let op = self.as_operand(base);
                    self.pin(op, &args, span)
                }
                Receiver::Ref(m) => {
                    let place = self.derefed_place(base);
                    let ty = tcx.intern(TyKind::Ref(m, self.place_ty(&place)));
                    let reference = self.temp(ty, self.span(base));
                    self.assign(span, Place::local(reference), Rvalue::Ref(m, place));
                    Operand::Move(Place::local(reference))
                }
                Receiver::Deref => {
                    let place = self.derefed_place(base).deref();
                    let op = self.use_place(place, span);
                    self.pin(op, &args, span)
                }
            });
        }
        ops.extend(self.as_operands(&args));
        (Operand::Const(Value::Fn(inst)), ops)
    }

    /// `a + b` (`id`) or the like, on a struct or enum: a call of `inst`, the method of the
    /// operator's trait, with `receiver` as `self`.
    fn lower_overloaded_op(
        &mut self,
        dest: Option<&Place>,
        id: ExprId,
        inst: Instance,
        receiver: ExprId,
        args: &[ExprId],
        span: Span,
    ) {
        let (func, ops) = self.call_operands(id, inst, Some(receiver), args, span);
        let ret_ty = self.ty(id);
        self.emit_call(dest, func, ops, ret_ty, span);
    }

    /// The call of `func` with `ops`, its result going in `dest`.
    fn emit_call(
        &mut self,
        dest: Option<&Place>,
        func: Operand,
        ops: Vec<Operand>,
        ret_ty: Ty,
        span: Span,
    ) {
        let tcx = self.tcx;
        let dest = match dest {
            Some(dest) => dest.clone(),
            None => Place::local(self.temp(ret_ty, span)),
        };
        let target = (ret_ty != tcx.types.never).then(|| self.new_block());
        self.terminate(
            span,
            TerminatorKind::Call {
                func,
                args: ops,
                dest,
                target,
            },
        );
        match target {
            Some(target) => self.cur = target,
            None => self.diverge(),
        }
    }

    // -----------------------------------------------------------------------------------------
    // Operators
    // -----------------------------------------------------------------------------------------

    /// `a op b`, with the checks it needs: that integer arithmetic doesn't overflow, that
    /// nothing is divided by zero, and that a shift is by less than the width.
    fn binop(&mut self, op: BinOpKind, a: Operand, b: Operand, span: Span) -> Rvalue {
        let tcx = self.tcx;
        let op = mir_binop(op);
        let ty = self.operand_ty(&a);
        let TyKind::Int(int) = tcx.kind(ty) else {
            return Rvalue::BinaryOp(op, a, b);
        };
        let bool = tcx.types.bool;
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let checked = self.temp(tcx.intern(TyKind::Tuple([ty, bool].into())), span);
                let rvalue = Rvalue::CheckedBinaryOp(op, a.to_copy(), b.to_copy());
                self.assign(span, Place::local(checked), rvalue);
                let msg = AssertMsg::Overflow(op, a.to_copy(), b.to_copy());
                self.assert(
                    Operand::Move(Place::local(checked).field(1, bool)),
                    false,
                    msg,
                    span,
                );
                Rvalue::Use(Operand::Move(Place::local(checked).field(0, ty)))
            }
            BinOp::Div | BinOp::Rem => {
                if const_int(&b).is_none_or(|n| n.is_zero()) {
                    let is_zero = self.temp(bool, span);
                    let zero = Operand::Const(Value::Int(ty, 0.into()));
                    self.assign(
                        span,
                        Place::local(is_zero),
                        Rvalue::BinaryOp(BinOp::Eq, b.to_copy(), zero),
                    );
                    let msg = if op == BinOp::Div {
                        AssertMsg::DivByZero(a.to_copy())
                    } else {
                        AssertMsg::RemByZero(a.to_copy())
                    };
                    self.assert(Operand::Move(Place::local(is_zero)), false, msg, span);
                }
                // `MIN / -1` is one more than `MAX`.
                if int.signed && const_int(&b).is_none_or(|n| *n == BigInt::from(-1)) {
                    let (min, _) = tcx.int_range(int);
                    let minus_one = self.temp(bool, span);
                    let rvalue = Rvalue::BinaryOp(
                        BinOp::Eq,
                        b.to_copy(),
                        Operand::Const(Value::Int(ty, (-1).into())),
                    );
                    self.assign(span, Place::local(minus_one), rvalue);
                    let is_min = self.temp(bool, span);
                    let rvalue = Rvalue::BinaryOp(
                        BinOp::Eq,
                        a.to_copy(),
                        Operand::Const(Value::Int(ty, min)),
                    );
                    self.assign(span, Place::local(is_min), rvalue);
                    let both = self.temp(bool, span);
                    let rvalue = Rvalue::BinaryOp(
                        BinOp::BitAnd,
                        Operand::Move(Place::local(minus_one)),
                        Operand::Move(Place::local(is_min)),
                    );
                    self.assign(span, Place::local(both), rvalue);
                    let msg = AssertMsg::Overflow(op, a.to_copy(), b.to_copy());
                    self.assert(Operand::Move(Place::local(both)), false, msg, span);
                }
                Rvalue::BinaryOp(op, a, b)
            }
            BinOp::Shl | BinOp::Shr => {
                self.check_shift(op, &a, &b, int, span);
                Rvalue::BinaryOp(op, a, b)
            }
            _ => Rvalue::BinaryOp(op, a, b),
        }
    }

    /// Checks that `b`, the amount `a` is shifted by, is less than `a`'s width, `int`'s.
    fn check_shift(&mut self, op: BinOp, a: &Operand, b: &Operand, int: IntTy, span: Span) {
        let tcx = self.tcx;
        let bits = BigInt::from(tcx.int_bits(int));
        if let Some(n) = const_int(b)
            && !n.is_negative()
            && *n < bits
        {
            return;
        }
        let b_ty = self.operand_ty(b);
        let TyKind::Int(amount_int) = tcx.kind(b_ty) else {
            unreachable!("shifted by an integer");
        };
        // Compared as unsigned, so a negative amount is too big.
        let unsigned = IntTy::unsigned(tcx.int_bits(amount_int));
        let (_, max) = tcx.int_range(unsigned);
        if max < bits {
            // Every amount fits.
            return;
        }
        let unsigned_ty = tcx.int(unsigned);
        let amount = if amount_int.signed {
            let cast = self.temp(unsigned_ty, span);
            let rvalue = Rvalue::Cast(CastKind::IntToInt, b.to_copy(), unsigned_ty);
            self.assign(span, Place::local(cast), rvalue);
            Operand::Copy(Place::local(cast))
        } else {
            b.to_copy()
        };
        let in_range = self.temp(tcx.types.bool, span);
        let rvalue = Rvalue::BinaryOp(
            BinOp::Lt,
            amount,
            Operand::Const(Value::Int(unsigned_ty, bits)),
        );
        self.assign(span, Place::local(in_range), rvalue);
        let msg = AssertMsg::Overflow(op, a.to_copy(), b.to_copy());
        self.assert(Operand::Move(Place::local(in_range)), true, msg, span);
    }

    /// How a `from` becomes a `to`, which the type checker allowed.
    /// `*p` for the pointer `ptr`, worked out into a temporary first.
    fn pointee_place(&mut self, ptr: ExprId, span: Span) -> Place {
        let op = self.as_operand(ptr);
        let local = self.temp(self.operand_ty(&op), span);
        self.assign(span, Place::local(local), Rvalue::Use(op));
        Place::local(local).deref()
    }

    /// Stores `op`, a value of a member of the union `to` or of another union, in `dest` as
    /// a `to`: a member's value in its variant; another union's moved, by which member it
    /// holds, into that member's variant of `to`. (Another union may have members `to`
    /// doesn't, when a pattern has ruled them out: they can't be reached.)
    pub(super) fn write_into_union(
        &mut self,
        dest: Option<&Place>,
        op: Operand,
        to: Ty,
        span: Span,
    ) {
        let tcx = self.tcx;
        let from = self.operand_ty(&op);
        let Some(members) = tcx.union_members(from) else {
            // A pattern type's value goes in as its base type's.
            let (op, from) = match tcx.union_index(to, from) {
                Some(_) => (op, from),
                None => {
                    let base = tcx.pattern_base(from);
                    let value = self.temp(base, span);
                    self.assign(
                        span,
                        Place::local(value),
                        Rvalue::Cast(CastKind::Retype, op, base),
                    );
                    (Operand::Move(Place::local(value)), base)
                }
            };
            let index = tcx
                .union_index(to, from)
                .expect("the type checker allows only members");
            self.write(
                dest,
                Rvalue::Aggregate(AggregateKind::Adt(to, Some(index)), vec![op]),
                span,
            );
            return;
        };
        let Some(dest) = dest else {
            return;
        };
        let value = self.temp(from, span);
        self.assign(span, Place::local(value), Rvalue::Use(op));
        let adt = tcx
            .adt_fields(from, span)
            .expect("a union's variants are its members");
        let info = adt.enum_info().expect("a union is an enum");
        let discr = self.temp(tcx.int(info.repr), span);
        self.assign(
            span,
            Place::local(discr),
            Rvalue::Discriminant(Place::local(value)),
        );
        let join = self.new_block();
        let mut targets = Vec::with_capacity(members.len());
        let start = self.cur;
        for (i, &member) in members.iter().enumerate() {
            let block = self.new_block();
            targets.push((info.variants[i].discr.clone(), block));
            self.cur = block;
            // A member `to` doesn't have: narrowing, where a pattern has ruled it out.
            let Some(index) = tcx.union_index(to, member) else {
                self.terminate(span, TerminatorKind::Unreachable);
                continue;
            };
            let field = Place::local(value)
                .project(Proj::Downcast(i as u32))
                .field(0, member);
            self.assign(
                span,
                dest.clone(),
                Rvalue::Aggregate(
                    AggregateKind::Adt(to, Some(index)),
                    vec![Operand::Move(field)],
                ),
            );
            self.goto(span, join);
        }
        self.cur = start;
        let otherwise = self.unreachable_block();
        self.terminate(
            span,
            TerminatorKind::SwitchInt {
                discr: Operand::Move(Place::local(discr)),
                targets,
                otherwise,
            },
        );
        self.cur = join;
    }

    fn cast_kind(&self, from: Ty, to: Ty) -> CastKind {
        let tcx = self.tcx;
        // A pattern type's values are its base type's.
        let (from, to) = (tcx.pattern_base(from), tcx.pattern_base(to));
        if from == to {
            return CastKind::Retype;
        }
        match (tcx.kind(from), tcx.kind(to)) {
            (TyKind::Int(_) | TyKind::Bool | TyKind::Char, TyKind::Int(_) | TyKind::Char) => {
                CastKind::IntToInt
            }
            (TyKind::Int(_), TyKind::Float(_)) => CastKind::IntToFloat,
            (TyKind::Float(_), TyKind::Int(_)) => CastKind::FloatToInt,
            (TyKind::Float(_), TyKind::Float(_)) => CastKind::FloatToFloat,
            (TyKind::Ref(_, a) | TyKind::Ptr(_, a), TyKind::Ref(_, b) | TyKind::Ptr(_, b)) => {
                match (tcx.kind(a), tcx.kind(b)) {
                    (TyKind::Array(..), TyKind::Slice(_)) => CastKind::Unsize,
                    (TyKind::Dyn(x), TyKind::Dyn(y)) if x == y => CastKind::PtrToPtr,
                    (_, TyKind::Dyn(_)) => CastKind::Unsize,
                    _ => CastKind::PtrToPtr,
                }
            }
            (TyKind::Ref(..) | TyKind::Ptr(..) | TyKind::FnPtr(_), TyKind::Int(_)) => {
                CastKind::PtrToInt
            }
            (TyKind::FnDef(_), TyKind::FnPtr(_)) => CastKind::ReifyFnPointer,
            (TyKind::Int(_), TyKind::Ptr(..)) => CastKind::IntToPtr,
            _ => unreachable!(
                "the type checker allows no cast from `{}` to `{}`",
                tcx.ty_to_string(from),
                tcx.ty_to_string(to)
            ),
        }
    }
}
