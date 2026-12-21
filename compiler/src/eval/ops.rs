//! Operators, casts, and coercions: integer arithmetic is checked, so overflow while
//! compiling is an error rather than a silent wrap.

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};

use crate::{
    ast::Mutability,
    ast::{AssignOpKind, BinOpKind, UnOpKind},
    diagnostics::{Diag, ErrorReported},
    eval::{EvalResult, Evaluator, Pointer, Value, float},
    hir::{FloatTy, IntTy},
    span::Span,
    ty::{Ty, TyKind},
};

impl From<AssignOpKind> for BinOpKind {
    fn from(op: AssignOpKind) -> BinOpKind {
        match op {
            AssignOpKind::Add => BinOpKind::Add,
            AssignOpKind::Sub => BinOpKind::Sub,
            AssignOpKind::Mul => BinOpKind::Mul,
            AssignOpKind::Div => BinOpKind::Div,
            AssignOpKind::Rem => BinOpKind::Rem,
            AssignOpKind::And => BinOpKind::And,
            AssignOpKind::Or => BinOpKind::Or,
            AssignOpKind::Xor => BinOpKind::Xor,
            AssignOpKind::Shl => BinOpKind::Shl,
            AssignOpKind::Shr => BinOpKind::Shr,
        }
    }
}

fn op_str(op: BinOpKind) -> &'static str {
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

pub(super) fn is_comparison(op: BinOpKind) -> bool {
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

pub(super) fn compare(op: BinOpKind, ord: Ordering) -> bool {
    match op {
        BinOpKind::Eq => ord.is_eq(),
        BinOpKind::Ne => ord.is_ne(),
        BinOpKind::Lt => ord.is_lt(),
        BinOpKind::Le => ord.is_le(),
        BinOpKind::Gt => ord.is_gt(),
        BinOpKind::Ge => ord.is_ge(),
        _ => unreachable!("not a comparison"),
    }
}

/// `a op b` on floats of type `f`, IEEE's way: a comparison with NaN is false, except `!=`.
/// `None` for operators floats don't have.
pub(super) fn float_binop(op: BinOpKind, f: FloatTy, a: u128, b: u128) -> Option<Value> {
    if is_comparison(op) {
        let result = match float::compare(f, a, b) {
            Some(ord) => compare(op, ord),
            None => op == BinOpKind::Ne,
        };
        return Some(Value::Bool(result));
    }
    match op {
        BinOpKind::Add | BinOpKind::Sub | BinOpKind::Mul | BinOpKind::Div | BinOpKind::Rem => {
            Some(Value::Float(f, float::arith(op, f, a, b)))
        }
        _ => None,
    }
}

/// `a == b` for values of the same type. Floats compare as IEEE says, even inside tuples,
/// structs, and arrays, so this isn't `Value`'s `==`, which compares bits.
pub(super) fn values_equal(a: &Value, b: &Value) -> bool {
    let all = |xs: &[Value], ys: &[Value]| {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| values_equal(x, y))
    };
    match (a, b) {
        (Value::Float(f, x), Value::Float(_, y)) => {
            float::compare(*f, *x, *y) == Some(Ordering::Equal)
        }
        (Value::Tuple(xs), Value::Tuple(ys))
        | (Value::Struct(_, xs), Value::Struct(_, ys))
        | (Value::Array(_, xs), Value::Array(_, ys)) => all(xs, ys),
        (Value::Variant(_, i, xs), Value::Variant(_, j, ys)) => i == j && all(xs, ys),
        _ => a == b,
    }
}

impl Evaluator<'_, '_> {
    /// The value of an integer literal's digits: decimal, or `0x`, `0o`, `0b`, with `_`s.
    pub(crate) fn parse_int(&self, digits: &str, span: Span) -> EvalResult<BigInt> {
        let lower = digits.to_ascii_lowercase();
        let (radix, rest) = match lower.get(..2) {
            Some("0x") => (16, &lower[2..]),
            Some("0o") => (8, &lower[2..]),
            Some("0b") => (2, &lower[2..]),
            _ => (10, &lower[..]),
        };
        let cleaned: String = rest.chars().filter(|&c| c != '_').collect();
        BigInt::parse_bytes(cleaned.as_bytes(), radix).ok_or_else(|| {
            let base = match radix {
                16 => "hexadecimal",
                8 => "octal",
                2 => "binary",
                _ => "decimal",
            };
            self.error(
                span,
                format!("invalid digits in {base} literal `{digits}`"),
                "",
            )
        })
    }

    /// E0308 for `found` where a `expected` was needed.
    pub(crate) fn mismatch(&self, span: Span, expected: Ty, found: &Value) -> ErrorReported {
        let found_ty = self.tcx.type_of_value(found);
        self.report(Diag::error("mismatched types").code("E0308").primary(
            span,
            format!(
                "expected `{}`, found `{}`",
                self.ty_str(expected),
                self.ty_str(found_ty)
            ),
        ))
    }

    /// `int`'s range as `min..=max`, with bounds past 128 bits written as powers of two
    /// so that a `u65535`'s doesn't run to 20,000 digits.
    pub(crate) fn range_str(&self, int: IntTy) -> String {
        let bits = self.tcx.int_bits(int);
        if bits <= 128 {
            let (min, max) = self.tcx.int_range(int);
            return format!("{min}..={max}");
        }
        if int.signed {
            let p = bits - 1;
            format!("-2^{p}..=2^{p}-1")
        } else {
            format!("0..=2^{bits}-1")
        }
    }

    /// `n` as a value of the integer type `ty`, if it fits.
    fn int_in_range(&self, ty: Ty, n: BigInt) -> Option<Value> {
        match self.tcx.kind(ty) {
            TyKind::Int(int) => {
                let (min, max) = self.tcx.int_range(int);
                (min <= n && n <= max).then_some(Value::Int(ty, n))
            }
            TyKind::UntypedInt => Some(Value::Int(ty, n)),
            _ => unreachable!("not an integer type"),
        }
    }

    /// Converts `value` to `to` where that's implicit: an integer literal to a typed
    /// integer, an array's elements to the array type's, or a struct type with no fields
    /// to its value. Anything else must already be of type `to`.
    pub(crate) fn coerce(&self, value: Value, to: Ty, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let from = tcx.type_of_value(&value);
        if from == to {
            return Ok(value);
        }
        match (value, tcx.kind(to)) {
            (Value::Int(_, n), TyKind::Int(int)) if from == tcx.types.untyped_int => {
                let note = format!(
                    "the literal `{n}` does not fit into the type `{}` whose range is `{}`",
                    self.ty_str(to),
                    self.range_str(int)
                );
                self.int_in_range(to, n).ok_or_else(|| {
                    self.report(
                        Diag::error(format!("literal out of range for `{}`", self.ty_str(to)))
                            .primary(span, "")
                            .note(note),
                    )
                })
            }
            // A literal gets a float type: rounded, once, to the nearest value of the type.
            (Value::Int(_, n), TyKind::Float(f)) if from == tcx.types.untyped_int => {
                self.literal_to_float(&BigRational::from_integer(n), f, span)
            }
            (Value::UntypedFloat(r), TyKind::Float(f)) => self.literal_to_float(&r, f, span),
            (Value::Array(_, values), TyKind::Array(elem, len)) if values.len() as u64 == len => {
                let values = values
                    .into_iter()
                    .map(|v| self.coerce(v, elem, span))
                    .collect::<EvalResult<_>>()?;
                Ok(Value::Array(elem, values))
            }
            // Each element: `(1, 2)` as a `(u8, u16)`.
            (Value::Tuple(values), TyKind::Tuple(tys)) if values.len() == tys.len() => {
                let values = values
                    .into_iter()
                    .zip(tys.iter())
                    .map(|(v, &ty)| self.coerce(v, ty, span))
                    .collect::<EvalResult<_>>()?;
                Ok(Value::Tuple(values))
            }
            // A tuple of types is a tuple type.
            (value @ Value::Tuple(_), TyKind::Type) => match self.as_type(&value) {
                Some(ty) => Ok(Value::Type(ty)),
                None => Err(self.mismatch(span, to, &value)),
            },
            (Value::Ptr(_, ptr, meta), TyKind::Ref(..) | TyKind::Ptr(..)) => self
                .coerce_ptr(from, to, ptr, meta)
                .ok_or_else(|| self.mismatch(span, to, &Value::Ptr(from, ptr, meta))),
            // A struct with no fields, named where its value is wanted: `OutOfMemory`.
            (Value::Type(ty), _) if let Some(ty) = tcx.unit_value_for(ty, to) => {
                self.coerce(Value::Struct(ty, vec![]), to, span)
            }
            // Into a union: a member's value in its variant, or a smaller union's re-tagged.
            (value, TyKind::Adt(_)) if tcx.union_members(to).is_some() => {
                let (from, value) = match value {
                    Value::Variant(ty, _, mut fields) if tcx.union_members(ty).is_some() => (
                        tcx.type_of_value(&fields[0]),
                        fields.pop().expect("a union's variant has one field"),
                    ),
                    value => (from, value),
                };
                if let Some(index) = tcx.union_index(to, from) {
                    return Ok(Value::Variant(to, index, vec![value]));
                }
                if matches!(tcx.kind(from), TyKind::UntypedInt | TyKind::UntypedFloat) {
                    match tcx.union_literal_members(to, from).as_slice() {
                        [member] => {
                            let value = self.coerce(value, *member, span)?;
                            let index = tcx.union_index(to, *member).expect("a member");
                            return Ok(Value::Variant(to, index, vec![value]));
                        }
                        [] => {}
                        members => {
                            let mut names: Vec<_> = members
                                .iter()
                                .map(|&m| format!("`{}`", self.ty_str(m)))
                                .collect();
                            let last = names.pop().expect("more than one");
                            return Err(self.report(
                                Diag::error(format!(
                                    "can't tell which member of `{}` this is",
                                    self.ty_str(to)
                                ))
                                .primary(
                                    span,
                                    format!("this could be {} or {last}", names.join(", ")),
                                )
                                .help(format!(
                                    "convert it to one, like `{} as {}`",
                                    self.value_str(&value),
                                    self.ty_str(members[0])
                                )),
                            ));
                        }
                    }
                }
                Err(self.mismatch(span, to, &value))
            }
            // A constant of the base type, checked now.
            (value, TyKind::Pattern(base, _)) => {
                let value = self.coerce(value, base, span)?;
                self.check_pattern(value, to, span)
            }
            (value, _) => Err(self.mismatch(span, to, &value)),
        }
    }

    /// `value`, of the base type of the pattern type `ty`, if it's one of `ty`'s values;
    /// it stays a value of the base type, as values of pattern types are while compiling.
    pub(crate) fn check_pattern(&self, value: Value, ty: Ty, span: Span) -> EvalResult {
        if self.tcx.pattern_type_has(ty, &value) {
            return Ok(value);
        }
        Err(self.report(
            Diag::error(format!(
                "`{}` isn't a value of `{}`",
                self.value_str(&value),
                self.ty_str(ty)
            ))
            .primary(span, "outside the pattern"),
        ))
    }

    /// An exact value rounded to the float type `f`. Past `f`'s largest finite value it's an
    /// error, not infinity: a literal that big is a mistake.
    fn literal_to_float(&self, r: &BigRational, f: FloatTy, span: Span) -> EvalResult {
        match float::to_bits(r, f) {
            Some(bits) => Ok(Value::Float(f, bits)),
            None => Err(self.report(
                Diag::error(format!("literal out of range for `{}`", f.name()))
                    .primary(span, "")
                    .note(format!(
                        "the literal `{}` is past `{}`'s largest finite value, `{}`",
                        float::rational_to_string(r),
                        f.name(),
                        float::max_string(f)
                    )),
            )),
        }
    }

    /// A pointer of type `from` as a `to`, where that's implicit: `&mut T` to `&T`, a
    /// reference to a raw pointer, and `&[N]T` to `&[]T`.
    fn coerce_ptr(&self, from: Ty, to: Ty, ptr: Pointer, meta: Option<u64>) -> Option<Value> {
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
        if (to_ref && !from_ref) || (to_m == Mutability::Mut && from_m == Mutability::Const) {
            return None;
        }
        match (tcx.kind(from_pointee), tcx.kind(to_pointee)) {
            _ if from_pointee == to_pointee => Some(Value::Ptr(to, ptr, meta)),
            (TyKind::Array(a, len), TyKind::Slice(b)) if a == b => {
                Some(Value::Ptr(to, ptr, Some(len)))
            }
            _ => None,
        }
    }

    pub(crate) fn binop_values(
        &mut self,
        op: BinOpKind,
        l: Value,
        r: Value,
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        let (l, r) = self.unify_floats(l, r, span)?;
        match (&l, &r) {
            (Value::Int(lt, a), Value::Int(rt, b)) => {
                return self.int_binop(op, *lt, a, *rt, b, span);
            }
            (Value::Float(f, a), Value::Float(g, b)) if f == g => {
                if let Some(value) = float_binop(op, *f, *a, *b) {
                    return Ok(value);
                }
            }
            (Value::UntypedFloat(a), Value::UntypedFloat(b)) => {
                if let Some(value) = self.untyped_float_binop(op, a, b, span)? {
                    return Ok(value);
                }
            }
            (Value::Bool(a), Value::Bool(b)) => {
                let (a, b) = (*a, *b);
                match op {
                    BinOpKind::And => return Ok(Value::Bool(a & b)),
                    BinOpKind::Or => return Ok(Value::Bool(a | b)),
                    BinOpKind::Xor => return Ok(Value::Bool(a ^ b)),
                    _ if is_comparison(op) => return Ok(Value::Bool(compare(op, a.cmp(&b)))),
                    _ => {}
                }
            }
            (Value::Char(a), Value::Char(b)) if is_comparison(op) => {
                return Ok(Value::Bool(compare(op, a.cmp(b))));
            }
            // `A | B` outside a type position, as in `const E = A | B;`: a union too.
            (Value::Type(a), Value::Type(b)) if op == BinOpKind::Or => {
                let mut members = [*a, *b];
                for ty in &mut members {
                    *ty = self.complete_type(*ty, span)?;
                    *ty = self.union_member(*ty, span)?;
                }
                return Ok(Value::Type(tcx.union_ty(members)));
            }
            _ => {}
        }
        let (lt, rt) = (tcx.type_of_value(&l), tcx.type_of_value(&r));
        if matches!(op, BinOpKind::Eq | BinOpKind::Ne) && lt == rt {
            return Ok(Value::Bool(values_equal(&l, &r) == (op == BinOpKind::Eq)));
        }
        if lt != rt {
            return Err(
                self.report(Diag::error("mismatched types").code("E0308").primary(
                    span,
                    format!(
                        "`{}` and `{}` can't be used together with `{}`",
                        self.ty_str(lt),
                        self.ty_str(rt),
                        op_str(op)
                    ),
                )),
            );
        }
        Err(self.error(
            span,
            format!(
                "binary operation `{}` cannot be applied to type `{}`",
                op_str(op),
                self.ty_str(lt)
            ),
            "",
        ))
    }

    /// Gives a literal on one side of a float operation the other side's type: in `x * 2`
    /// with `x: f32`, the `2` is an `f32`; in `1 / 3.0`, the `1` is a `{float}`.
    fn unify_floats(&self, l: Value, r: Value, span: Span) -> EvalResult<(Value, Value)> {
        let untyped_int = self.tcx.types.untyped_int;
        let is_literal = |v: &Value| match v {
            Value::Int(ty, _) => *ty == untyped_int,
            Value::UntypedFloat(_) => true,
            _ => false,
        };
        let exact = |v: Value| match v {
            Value::Int(_, n) => Value::UntypedFloat(BigRational::from_integer(n)),
            v => v,
        };
        Ok(match (l, r) {
            (l @ Value::Float(f, _), r) if is_literal(&r) => {
                let r = self.coerce(r, self.tcx.intern(TyKind::Float(f)), span)?;
                (l, r)
            }
            (l, r @ Value::Float(f, _)) if is_literal(&l) => {
                let l = self.coerce(l, self.tcx.intern(TyKind::Float(f)), span)?;
                (l, r)
            }
            (l @ Value::UntypedFloat(_), r) if is_literal(&r) => (l, exact(r)),
            (l, r @ Value::UntypedFloat(_)) if is_literal(&l) => (exact(l), r),
            pair => pair,
        })
    }

    /// Arithmetic and comparison of untyped floats, which is exact. `None` for operators
    /// floats don't have.
    fn untyped_float_binop(
        &self,
        op: BinOpKind,
        a: &BigRational,
        b: &BigRational,
        span: Span,
    ) -> EvalResult<Option<Value>> {
        if is_comparison(op) {
            return Ok(Some(Value::Bool(compare(op, a.cmp(b)))));
        }
        if matches!(op, BinOpKind::Div | BinOpKind::Rem) && b.is_zero() {
            // Exact values have no infinity to be. A typed float's division by zero is fine.
            return Err(self.report(
                Diag::error(format!(
                    "attempt to divide `{}` by zero",
                    float::rational_to_string(a)
                ))
                .primary(span, "")
                .help("give the operands a float type to get IEEE's infinity or NaN"),
            ));
        }
        Ok(Some(Value::UntypedFloat(match op {
            BinOpKind::Add => a + b,
            BinOpKind::Sub => a - b,
            BinOpKind::Mul => a * b,
            BinOpKind::Div => a / b,
            // Truncating, like `%` on typed floats.
            BinOpKind::Rem => a % b,
            _ => return Ok(None),
        })))
    }

    fn int_binop(
        &self,
        op: BinOpKind,
        lt: Ty,
        a: &BigInt,
        rt: Ty,
        b: &BigInt,
        span: Span,
    ) -> EvalResult {
        let tcx = self.tcx;
        let untyped = tcx.types.untyped_int;
        let shift = matches!(op, BinOpKind::Shl | BinOpKind::Shr);
        // The result's type: whichever side has one. A shift's is the left side's.
        let ty = if shift || rt == untyped {
            lt
        } else if lt == untyped || lt == rt {
            rt
        } else {
            return Err(
                self.report(Diag::error("mismatched types").code("E0308").primary(
                    span,
                    format!(
                        "`{}` and `{}` can't be used together with `{}`",
                        self.ty_str(lt),
                        self.ty_str(rt),
                        op_str(op)
                    ),
                )),
            );
        };
        if is_comparison(op) {
            return Ok(Value::Bool(compare(op, a.cmp(b))));
        }

        // Values are exact, so the only overflow is a typed result out of its type's range.
        let overflow = || {
            let mut diag = Diag::error(format!(
                "attempt to compute `{a} {} {b}`, which would overflow",
                op_str(op)
            ))
            .primary(span, "");
            if let TyKind::Int(int) = tcx.kind(ty) {
                diag = diag.note(format!(
                    "`{}`'s range is `{}`",
                    self.ty_str(ty),
                    self.range_str(int)
                ));
            }
            self.report(diag)
        };
        let result = match op {
            BinOpKind::Add => a + b,
            BinOpKind::Sub => a - b,
            BinOpKind::Mul => a * b,
            BinOpKind::Div | BinOpKind::Rem if b.is_zero() => {
                let msg = if op == BinOpKind::Div {
                    format!("attempt to divide `{a}` by zero")
                } else {
                    format!("attempt to calculate the remainder of `{a}` with a divisor of zero")
                };
                return Err(self.error(span, msg, ""));
            }
            // Both round toward zero, as at run time.
            BinOpKind::Div => a / b,
            BinOpKind::Rem => a % b,
            // Two's complement, as if sign-extended to infinite width.
            BinOpKind::And => a & b,
            BinOpKind::Or => a | b,
            BinOpKind::Xor => a ^ b,
            BinOpKind::Shl | BinOpKind::Shr => {
                // A literal's shift is bounded by the widest type it could become.
                let bits = match tcx.kind(ty) {
                    TyKind::Int(int) => usize::from(tcx.int_bits(int)),
                    _ => usize::from(IntTy::MAX_BITS),
                };
                let Some(amount) = b.to_usize().filter(|&n| n < bits) else {
                    let dir = if op == BinOpKind::Shl {
                        "left"
                    } else {
                        "right"
                    };
                    return Err(self.error(
                        span,
                        format!("attempt to shift {dir} by `{b}`, which would overflow"),
                        "",
                    ));
                };
                if op == BinOpKind::Shr {
                    // Arithmetic for signed values: rounds toward negative infinity.
                    a >> amount
                } else {
                    // Bits shifted out are lost, as at run time.
                    match tcx.kind(ty) {
                        TyKind::Int(int) => self.wrap(int, a << amount),
                        _ => a << amount,
                    }
                }
            }
            _ => unreachable!("handled above"),
        };
        self.int_in_range(ty, result).ok_or_else(overflow)
    }

    /// `n` truncated to the width of `int`, as a cast does.
    pub(crate) fn wrap(&self, int: IntTy, n: BigInt) -> BigInt {
        let bits = usize::from(self.tcx.int_bits(int));
        let modulus = BigInt::one() << bits;
        let mut r = ((n % &modulus) + &modulus) % &modulus;
        if int.signed && r >= (&modulus >> 1usize) {
            r -= modulus;
        }
        r
    }

    pub(crate) fn unop(&self, op: UnOpKind, value: Value, span: Span) -> EvalResult {
        let tcx = self.tcx;
        match (op, value) {
            (UnOpKind::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
            (UnOpKind::Neg, Value::Float(f, bits)) => Ok(Value::Float(f, float::neg(f, bits))),
            (UnOpKind::Neg, Value::UntypedFloat(r)) => Ok(Value::UntypedFloat(-r)),
            (UnOpKind::Not, Value::Int(ty, n)) => match tcx.kind(ty) {
                TyKind::Int(int) => Ok(Value::Int(ty, self.wrap(int, !n))),
                _ => Ok(Value::Int(ty, !n)),
            },
            (UnOpKind::Neg, Value::Int(ty, n)) => {
                if let TyKind::Int(int) = tcx.kind(ty)
                    && !int.signed
                {
                    return Err(self.report(
                        Diag::error(format!(
                            "cannot apply unary operator `-` to type `{}`",
                            self.ty_str(ty)
                        ))
                        .code("E0600")
                        .primary(span, "")
                        .note("unsigned values cannot be negated"),
                    ));
                }
                let msg = format!("attempt to negate `{n}`, which would overflow");
                self.int_in_range(ty, -n)
                    .ok_or_else(|| self.error(span, msg, ""))
            }
            (op, value) => {
                let op = if op == UnOpKind::Not { "!" } else { "-" };
                Err(self.error(
                    span,
                    format!(
                        "cannot apply unary operator `{op}` to type `{}`",
                        self.ty_str(tcx.type_of_value(&value))
                    ),
                    "",
                ))
            }
        }
    }

    /// `value as ty`.
    pub(crate) fn cast(&self, value: Value, ty: Ty, span: Span) -> EvalResult {
        let tcx = self.tcx;
        let from = tcx.type_of_value(&value);
        if from == ty {
            return Ok(value);
        }
        if let TyKind::Pattern(base, _) = tcx.kind(ty) {
            let value = self.cast(value, base, span)?;
            return self.check_pattern(value, ty, span);
        }
        match (tcx.kind(ty), &value) {
            (TyKind::Int(int), Value::Int(_, n)) => {
                return Ok(Value::Int(ty, self.wrap(int, n.clone())));
            }
            (TyKind::Int(int), Value::Bool(b)) => {
                return Ok(Value::Int(ty, self.wrap(int, BigInt::from(u8::from(*b)))));
            }
            (TyKind::Int(int), Value::Char(c)) => {
                return Ok(Value::Int(ty, self.wrap(int, BigInt::from(u32::from(*c)))));
            }
            // Float to integer saturates, as in Rust: toward zero, clamped, and NaN is 0.
            (TyKind::Int(int), Value::Float(f, bits)) => {
                let (min, max) = tcx.int_range(int);
                return Ok(Value::Int(
                    ty,
                    float::to_int_saturating(*f, *bits, &min, &max),
                ));
            }
            (TyKind::Int(int), Value::UntypedFloat(r)) => {
                let (min, max) = tcx.int_range(int);
                return Ok(Value::Int(ty, r.trunc().to_integer().clamp(min, max)));
            }
            // To a float: rounded to nearest, and past the largest value, infinity.
            (TyKind::Float(f), Value::Int(_, n)) => {
                return Ok(Value::Float(
                    f,
                    float::to_bits_saturating(&BigRational::from_integer(n.clone()), f),
                ));
            }
            (TyKind::Float(f), Value::UntypedFloat(r)) => {
                return Ok(Value::Float(f, float::to_bits_saturating(r, f)));
            }
            (TyKind::Float(f), Value::Float(g, bits)) => {
                return Ok(Value::Float(f, float::convert(*g, *bits, f)));
            }
            (TyKind::Char, Value::Int(t, n))
                if (*t == tcx.types.untyped_int
                    || tcx.kind(*t) == TyKind::Int(IntTy::unsigned(8)))
                    && let Some(byte) = n.to_u8() =>
            {
                return Ok(Value::Char(char::from(byte)));
            }

            (TyKind::Ptr(_, pointee), Value::Ptr(_, ptr, meta)) => {
                // A reference casts to a raw pointer too: `&x as *u8`.
                let (TyKind::Ptr(_, from_pointee) | TyKind::Ref(_, from_pointee)) = tcx.kind(from)
                else {
                    unreachable!("a pointer value of type `{}`", tcx.ty_to_string(from))
                };
                match (tcx.is_unsized(from_pointee), tcx.is_unsized(pointee)) {
                    (false, false) | (true, true) => return Ok(Value::Ptr(ty, *ptr, *meta)),
                    (true, false) => return Ok(Value::Ptr(ty, *ptr, None)),
                    (false, true) => (),
                }
            }

            // // Any pointer to a raw pointer, to anything.
            // (TyKind::Ptr(_, pointee), Value::Ptr(_, ptr, meta)) => {
            //     let fat = matches!(tcx.kind(pointee), TyKind::Str | TyKind::Slice(_));
            //     if fat == meta.is_some() {
            //         return Ok(Value::Ptr(ty, *ptr, *meta));
            //     }
            // }
            // An address: a pointer to no memory while compiling.
            (TyKind::Ptr(_, pointee), Value::Int(_, n))
                if !matches!(tcx.kind(pointee), TyKind::Str | TyKind::Slice(_)) =>
            {
                let addr = self
                    .wrap(IntTy::USIZE, n.clone())
                    .to_u64()
                    .expect("wrapped to `usize`");
                return Ok(Value::Ptr(
                    ty,
                    Pointer {
                        alloc: None,
                        offset: addr,
                    },
                    None,
                ));
            }
            (TyKind::Ref(..), Value::Ptr(_, ptr, meta)) => {
                if let Some(value) = self.coerce_ptr(from, ty, *ptr, *meta) {
                    return Ok(value);
                }
            }
            (TyKind::Int(int), Value::Ptr(_, ptr, _)) => {
                if ptr.alloc.is_some() {
                    return Err(self.report(
                        Diag::error("pointers can't be turned into integers while compiling")
                            .primary(span, "")
                            .note("its address is only chosen when the program is linked"),
                    ));
                }
                return Ok(Value::Int(ty, self.wrap(int, BigInt::from(ptr.offset))));
            }
            _ => {}
        }
        Err(self.report(
            Diag::error(format!(
                "non-primitive cast: `{}` as `{}`",
                self.ty_str(from),
                self.ty_str(ty)
            ))
            .code("E0605")
            .primary(span, ""),
        ))
    }
}
