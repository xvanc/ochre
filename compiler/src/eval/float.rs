//! Floats while compiling.
//!
//! A float literal is exact: `0.1` is the rational 1/10, and arithmetic on untyped literals
//! stays exact (like Go's constants). The value is rounded once, to nearest with ties to
//! even, when it gets a type. A typed float is its IEEE 754 bits, and its arithmetic is
//! IEEE's, done in software by `rustc_apfloat` so that it's the same on every host.

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rustc_apfloat::{
    Float, FloatConvert, Round,
    ieee::{Double, Half, Quad, Single},
};

use crate::{ast::BinOpKind, hir::FloatTy};

/// Runs `$body` with `$T` as the `rustc_apfloat` type for the float type `$f`.
macro_rules! ieee {
    ($f:expr, |$T:ident| $body:expr) => {
        match $f {
            FloatTy::F16 => {
                type $T = Half;
                $body
            }
            FloatTy::F32 => {
                type $T = Single;
                $body
            }
            FloatTy::F64 => {
                type $T = Double;
                $body
            }
            FloatTy::F128 => {
                type $T = Quad;
                $body
            }
        }
    };
}

/// Literal exponents are capped so that `1e999999999` can't eat all memory. No float
/// type gets anywhere near: `f128`'s range ends around `1e4932`.
const MAX_LITERAL_EXPONENT: i64 = 100_000;

/// The exact value of a float literal's text: `1.5`, `1_000.25e-3`, `0x1.8p3`.
pub fn parse_literal(text: &str) -> Result<BigRational, String> {
    let s: String = text
        .chars()
        .filter(|&c| c != '_')
        .collect::<String>()
        .to_ascii_lowercase();
    let (radix, mantissa, exponent) = match s.strip_prefix("0x") {
        Some(hex) => {
            let (mantissa, exponent) = hex
                .split_once('p')
                .ok_or("a hex float needs a `p` exponent")?;
            (16, mantissa, Some(exponent))
        }
        None => match s.split_once('e') {
            Some((mantissa, exponent)) => (10, mantissa, Some(exponent)),
            None => (10, &s[..], None),
        },
    };
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = BigInt::parse_bytes(format!("{int}{frac}").as_bytes(), radix)
        .ok_or_else(|| format!("invalid digits in float literal `{text}`"))?;
    let exponent: i64 = match exponent {
        Some(e) => e
            .parse()
            .ok()
            .filter(|e: &i64| e.abs() <= MAX_LITERAL_EXPONENT)
            .ok_or_else(|| format!("the exponent of `{text}` is too large"))?,
        None => 0,
    };
    // Each fraction digit is a power of the base: a tenth, or a sixteenth (four bits).
    let frac_len = frac.len() as i64;
    let value = BigRational::from_integer(digits);
    Ok(if radix == 16 {
        value * pow(2, exponent - 4 * frac_len)
    } else {
        value * pow(10, exponent - frac_len)
    })
}

/// `base` to the power `exp`, which may be negative.
fn pow(base: u32, exp: i64) -> BigRational {
    let p = BigInt::from(base).pow(exp.unsigned_abs() as u32);
    if exp >= 0 {
        BigRational::from_integer(p)
    } else {
        BigRational::new(BigInt::one(), p)
    }
}

fn bias(f: FloatTy) -> i64 {
    (1 << (f.exponent_bits() - 1)) - 1
}

fn sign_bit(f: FloatTy) -> u128 {
    1 << (f.bits() - 1)
}

/// The floor of `log2(r)`, for `r > 0`.
fn ilog2(r: &BigRational) -> i64 {
    let (n, d) = (r.numer(), r.denom());
    // `r` is in `(2^(e-1), 2^(e+1))`; see which half.
    let e = n.bits() as i64 - d.bits() as i64;
    let at_least = if e >= 0 {
        *n >= d << e
    } else {
        (n << -e) >= *d
    };
    if at_least { e } else { e - 1 }
}

/// `r / 2^q`, rounded to the nearest integer, ties to even, for `r >= 0`.
fn round_scaled(r: &BigRational, q: i64) -> BigInt {
    let (mut n, mut d) = (r.numer().clone(), r.denom().clone());
    if q >= 0 {
        d <<= q;
    } else {
        n <<= -q;
    }
    round_div(&n, &d)
}

/// `n / d` rounded to nearest, ties to even, for `n >= 0` and `d > 0`.
fn round_div(n: &BigInt, d: &BigInt) -> BigInt {
    let (q, r) = (n / d, n % d);
    let twice: BigInt = r << 1u32;
    match twice.cmp(d) {
        Ordering::Greater => q + 1,
        Ordering::Equal if q.bit(0) => q + 1,
        _ => q,
    }
}

/// `r` rounded to `f`, to nearest with ties to even. `None` if it rounds past the largest
/// finite value.
pub fn to_bits(r: &BigRational, f: FloatTy) -> Option<u128> {
    let sign = if r.is_negative() { sign_bit(f) } else { 0 };
    let a = r.abs();
    if a.is_zero() {
        return Some(0);
    }
    let p = i64::from(f.mantissa_bits());
    let min_exp = 1 - bias(f);
    let mut e = ilog2(&a).max(min_exp);
    // The mantissa as an integer, with `p` bits after the point. Below the smallest
    // normal exponent, it's subnormal: fewer bits, all at that exponent's scale.
    let mut m = round_scaled(&a, e - p);
    if m.bits() as i64 > p + 1 {
        // Rounded up to the next power of two.
        m >>= 1;
        e += 1;
    }
    if e > bias(f) {
        return None;
    }
    let m = m.to_u128().expect("at most 113 bits");
    let bits = if m >> p == 0 {
        // Subnormal (or zero): the exponent field is 0.
        m
    } else {
        (((e + bias(f)) as u128) << p) | (m & ((1 << p) - 1))
    };
    Some(sign | bits)
}

/// `r` rounded to `f`, as a cast does: past the largest finite value is infinity.
pub fn to_bits_saturating(r: &BigRational, f: FloatTy) -> u128 {
    to_bits(r, f).unwrap_or_else(|| infinity(f) | if r.is_negative() { sign_bit(f) } else { 0 })
}

fn infinity(f: FloatTy) -> u128 {
    ((1 << f.exponent_bits()) - 1) << f.mantissa_bits()
}

/// What a float's bits stand for.
pub enum Class {
    Nan,
    /// Negative if `true`.
    Infinite(bool),
    /// The sign (so that `-0.0` is told apart), and the magnitude.
    Finite(bool, BigRational),
}

pub fn classify(bits: u128, f: FloatTy) -> Class {
    let p = f.mantissa_bits();
    let negative = bits & sign_bit(f) != 0;
    let exp = (bits >> p) & ((1 << f.exponent_bits()) - 1);
    let man = bits & ((1 << p) - 1);
    if exp == (1 << f.exponent_bits()) - 1 {
        return if man == 0 {
            Class::Infinite(negative)
        } else {
            Class::Nan
        };
    }
    let (m, e) = if exp == 0 {
        (man, 1 - bias(f))
    } else {
        (man | (1 << p), exp as i64 - bias(f))
    };
    let value = BigRational::from_integer(BigInt::from(m)) * pow(2, e - i64::from(p));
    Class::Finite(negative, value)
}

/// The exact value of finite bits; `None` for infinities and NaN.
pub fn to_rational(bits: u128, f: FloatTy) -> Option<BigRational> {
    match classify(bits, f) {
        Class::Finite(negative, a) => Some(if negative { -a } else { a }),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// Arithmetic
// ---------------------------------------------------------------------------------------------

/// `a op b` for `+ - * / %`, as IEEE does it: `%` is the remainder of division rounded
/// toward zero, with the sign of `a`, as in C's `fmod` and Rust's `%`.
pub fn arith(op: BinOpKind, f: FloatTy, a: u128, b: u128) -> u128 {
    ieee!(f, |F| {
        let (a, b) = (F::from_bits(a), F::from_bits(b));
        let result = match op {
            BinOpKind::Add => a + b,
            BinOpKind::Sub => a - b,
            BinOpKind::Mul => a * b,
            BinOpKind::Div => a / b,
            BinOpKind::Rem => a % b,
            _ => unreachable!("not float arithmetic"),
        };
        result.value.to_bits()
    })
}

/// How `a` compares to `b`: `None` if either is NaN, and `-0.0` equals `0.0`.
pub fn compare(f: FloatTy, a: u128, b: u128) -> Option<Ordering> {
    ieee!(f, |F| F::from_bits(a).partial_cmp(&F::from_bits(b)))
}

pub fn neg(f: FloatTy, bits: u128) -> u128 {
    bits ^ sign_bit(f)
}

/// `bits` as a float of type `to`, rounded to nearest.
pub fn convert(from: FloatTy, bits: u128, to: FloatTy) -> u128 {
    ieee!(from, |A| ieee!(to, |B| {
        let mut loses_info = false;
        let value: B = A::from_bits(bits)
            .convert_r(Round::NearestTiesToEven, &mut loses_info)
            .value;
        value.to_bits()
    }))
}

/// A float cast to an integer in `min..=max`, as Rust's `as` does it: rounded toward zero,
/// clamped to the range, and NaN is 0.
pub fn to_int_saturating(f: FloatTy, bits: u128, min: &BigInt, max: &BigInt) -> BigInt {
    match classify(bits, f) {
        Class::Nan => BigInt::zero(),
        Class::Infinite(negative) => {
            if negative {
                min.clone()
            } else {
                max.clone()
            }
        }
        Class::Finite(negative, a) => {
            let n = a.trunc().to_integer();
            let n = if negative { -n } else { n };
            n.clamp(min.clone(), max.clone())
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Printing
// ---------------------------------------------------------------------------------------------

/// The fewest decimal digits that round back to `bits`, written as Rust's `{:?}` writes
/// floats: `1.5`, `0.1`, `1e-7`, `inf`, `NaN`.
pub fn to_string(bits: u128, f: FloatTy) -> String {
    let (negative, a) = match classify(bits, f) {
        Class::Nan => return "NaN".to_string(),
        Class::Infinite(negative) => return if negative { "-inf" } else { "inf" }.to_string(),
        Class::Finite(negative, a) => (negative, a),
    };
    let sign = if negative { "-" } else { "" };
    if a.is_zero() {
        return format!("{sign}0.0");
    }
    // The most digits any of the types needs is 36, for `f128`.
    for n in 1..=40 {
        let (digits, exp) = round_to_digits(&a, n);
        let decimal = BigRational::from_integer(digits.clone()) * pow(10, exp - (n as i64 - 1));
        if to_bits(&decimal, f) == to_bits(&a, f) {
            return format!("{sign}{}", format_decimal(&digits.to_string(), exp));
        }
    }
    unreachable!("40 digits round-trip any float up to `f128`")
}

/// An untyped float: exactly, if it has a finite decimal expansion, like `0.1`; otherwise
/// its first 20 digits, then `...`, like `0.33333333333333333333...` for `1.0 / 3.0`.
pub fn rational_to_string(r: &BigRational) -> String {
    let sign = if r.is_negative() { "-" } else { "" };
    let a = r.abs();
    if a.is_zero() {
        return "0.0".to_string();
    }
    // Finite in decimal if the denominator is made of 2s and 5s only.
    let mut d = a.denom().clone();
    let (two, five) = (BigInt::from(2), BigInt::from(5));
    let (mut twos, mut fives) = (0usize, 0usize);
    while (&d % &two).is_zero() {
        d /= &two;
        twos += 1;
    }
    while (&d % &five).is_zero() {
        d /= &five;
        fives += 1;
    }
    if d.is_one() {
        let places = twos.max(fives);
        // `a * 10^places` is a whole number: its digits, with the point `places` from the end.
        let digits = (a * pow(10, places as i64)).to_integer().to_string();
        let trimmed = digits.trim_end_matches('0');
        let exp = digits.len() as i64 - 1 - places as i64;
        return format!("{sign}{}", format_decimal(trimmed, exp));
    }
    let (digits, exp) = round_to_digits(&a, 20);
    format!("{sign}{}...", format_decimal(&digits.to_string(), exp))
}

/// `a > 0` rounded to `n` significant decimal digits: the digits as an integer, and the
/// power of ten of the first.
fn round_to_digits(a: &BigRational, n: u32) -> (BigInt, i64) {
    // Start from `log10(a) ≈ log2(a) * 0.30103`, then correct it.
    let mut exp = (ilog2(a) as f64 * std::f64::consts::LOG10_2).floor() as i64;
    while pow(10, exp) > *a {
        exp -= 1;
    }
    while pow(10, exp + 1) <= *a {
        exp += 1;
    }
    let scaled = a * pow(10, n as i64 - 1 - exp);
    let mut digits = round_div(scaled.numer(), scaled.denom());
    if digits == BigInt::from(10).pow(n) {
        // `9.99` rounded up to `10.0`.
        digits /= 10;
        exp += 1;
    }
    (digits, exp)
}

/// Digits `d.ddd × 10^exp` written as Rust writes floats: plainly from `0.0001` up to
/// `1e16`, and with an exponent outside that.
fn format_decimal(digits: &str, exp: i64) -> String {
    let digits = digits.trim_end_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    if (-4..16).contains(&exp) {
        if exp < 0 {
            format!("0.{}{digits}", "0".repeat((-exp - 1) as usize))
        } else {
            let point = exp as usize + 1;
            if digits.len() <= point {
                format!("{digits}{}.0", "0".repeat(point - digits.len()))
            } else {
                format!("{}.{}", &digits[..point], &digits[point..])
            }
        }
    } else {
        let (first, rest) = digits.split_at(1);
        let rest = if rest.is_empty() {
            String::new()
        } else {
            format!(".{rest}")
        };
        format!("{first}{rest}e{exp}")
    }
}

/// The largest finite value of `f`, for messages: exactly, if that's short (`65504.0` for
/// `f16`, where the shortest that rounds back is `65500.0`), else as `{:?}` prints it.
pub fn max_string(f: FloatTy) -> String {
    let bits = infinity(f) - 1;
    let exact = rational_to_string(&to_rational(bits, f).expect("finite"));
    if exact.len() <= 20 {
        exact
    } else {
        to_string(bits, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(text: &str, f: FloatTy) -> Option<u128> {
        to_bits(&parse_literal(text).unwrap(), f)
    }

    #[test]
    fn rounding_matches_the_host() {
        for text in [
            "0.1",
            "1.5",
            "3.14159",
            "1e-40",
            "1e-45",
            "2.5e-3",
            "3.4028235e38",
            "1e-50",
            "0x1.8p3",
        ] {
            let host = if text.starts_with("0x") {
                12.0f32
            } else {
                text.parse::<f32>().unwrap()
            };
            assert_eq!(
                bits(text, FloatTy::F32),
                Some(u128::from(host.to_bits())),
                "{text}"
            );
        }
        for text in [
            "0.1",
            "1e308",
            "4.9e-324",
            "2.2250738585072014e-308",
            "123456789.123456789",
        ] {
            let host: f64 = text.parse().unwrap();
            assert_eq!(
                bits(text, FloatTy::F64),
                Some(u128::from(host.to_bits())),
                "{text}"
            );
        }
        assert_eq!(bits("3.5e38", FloatTy::F32), None);
        assert_eq!(bits("65504", FloatTy::F16), Some(0x7bff));
        assert_eq!(bits("65520", FloatTy::F16), None);
        assert_eq!(bits("1", FloatTy::F128), Some(0x3fff << 112));
    }

    #[test]
    fn printing() {
        let f32s = [0.1f32, 1.5, 1e-7, 1e16, 123456.7, 3.4028235e38, 1e-45, 0.3];
        for x in f32s {
            assert_eq!(
                to_string(u128::from(x.to_bits()), FloatTy::F32),
                format!("{x:?}")
            );
        }
        let f64s = [0.1f64, 0.1 + 0.2, 1e300, 5e-324, 2.0, 1234.5678, 1e15];
        for x in f64s {
            assert_eq!(
                to_string(u128::from(x.to_bits()), FloatTy::F64),
                format!("{x:?}")
            );
        }
        assert_eq!(to_string(0x3fff << 112, FloatTy::F128), "1.0");
        // `65500.0` is the shortest that rounds back, as Rust prints it, but messages say
        // exactly where the range ends.
        assert_eq!(to_string(0x7bff, FloatTy::F16), "65500.0");
        assert_eq!(max_string(FloatTy::F16), "65504.0");
        assert_eq!(max_string(FloatTy::F32), "3.4028235e38");
        // The smallest normal `f16`, as nightly Rust's `{:?}` prints it.
        assert_eq!(to_string(0x0400, FloatTy::F16), "6.104e-5");
        assert_eq!(rational_to_string(&parse_literal("0.1").unwrap()), "0.1");
        assert_eq!(rational_to_string(&parse_literal("1e20").unwrap()), "1e20");
        let third = BigRational::new(BigInt::from(1), BigInt::from(3));
        assert_eq!(rational_to_string(&third), "0.33333333333333333333...");
    }
}
