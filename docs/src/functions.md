# Functions

```ochre
fn add(a: u32, b: u32): u32 { a + b }
fn log(msg: &str) { }                     // returns ()
```

The return type follows `:`. The body's value is the return value, or `return` gives it
early. A definition is sugar for a constant: `fn add(..) { .. }` is
`const add = fn(..) { .. };`.

Functions are visible throughout the block or module they're defined in, so they can be
used before their definition. Functions can be defined inside other functions.

## Parameters

A parameter is a pattern and a type:

```ochre
struct P { x: u8, y: u8 }
fn first((x, _): (u8, u8)): u8 { x }
fn sum(P { x, y }: P): u8 { x + y }
fn bump(mut n: u8): u8 { n += 1; n }
fn via_ref(&(a, b): &(u8, u8)): u8 { a * b }
```

The pattern must be irrefutable.

## Methods and `self`

Functions in an `impl` are its associated functions. One whose first parameter is `self`
is a method, called with `value.method(..)`.

| Written | Means |
|---|---|
| `self` | `self: Self` |
| `mut self` | `mut self: Self` |
| `&self` | `self: &Self` |
| `&mut self` | `self: &mut Self` |
| `self: *Self` | any type, written out |

```ochre
struct Point { x: i32, y: i32 }
impl Point {
    const ORIGIN: Point = Point { x: 0, y: 0 };
    fn new(x: i32, y: i32): Self { Point { x, y } }
    fn dot(&self, other: Point): i32 { self.x * other.x + self.y * other.y }
    fn bump(&mut self) { self.x += 1; }
}
const D = Point.new(1, 2).dot(Point.new(3, 4));
```

A method call borrows its receiver as it needs: `p.bump()` takes `&mut p`, which needs
`p` to be `mut`. Methods are found through references and `Deref` (see
[Traits](traits.md#deref)). An inherent method comes before a trait's of the same name.

`value.f()` calls a method; to call a function stored in a field, write `(value.f)()`.

A method can also be called as a function: `Point.dot(&a, b)`.

Only `core` can add methods to builtin types. Elsewhere, define a trait and implement it.

## Generic functions

`<..>` parameters are worked out from the arguments, or given with `f.<..>`:

```ochre
fn max<T>(a: T, b: T): T { if a > b { a } else { b } }
fn first<T, const N: usize>(a: [N]T): T { a[0] }

const A = max(9, 7 as u8);                // T = u8
const B = max.<i64>(3, 4);
const C = { let a: [3]u16 = .{ 4, 5, 6 }; first(a) };
```

Each parameter's type is matched against its argument's to find the parameters. Untyped
literals decide last, getting their default types if nothing else does. The type wanted
of the result can decide one too:

```ochre
fn zero<T>(): T { 0 }
fn f(): u32 { let x: u32 = zero(); x }
```

A generic function is checked for each set of parameters it's used with, like a template.
Bounds are still useful: they say what callers must provide, and the error then points at
the call. A mistake that only some instances have is reported for the instance, with a note
saying where it was used.

## `const` parameters

A parameter marked `const` takes a value that must be known while compiling, and is
available as a constant in the body. A `<..>` parameter is `const` too, written
differently.

```ochre
fn Buf(const N: usize): type { [N]u8 }
fn twice(const n: u32): u32 { n * 2 }
const B = Buf(4);                         // [4]u8
```

Types are values, so a type parameter is `const T: type`. See
[Compile-time code](compile-time.md).

## `where` clauses

A `where` clause holds bounds and conditions:

```ochre
trait Dev {}
fn Driver(const T: type): type where T: Dev { struct { dev: T } }
fn Buf(const N: usize): type where N > 0 { [N]u8 }
fn small<T>(_x: T): usize where @sizeof(T) <= 4 { @sizeof(T) }
```

`T: Trait + Other` requires implementations. A `bool` expression is a condition, checked
each time the function is used with known parameters. `fn f<T: Ord>` is short for
`fn f<T> where T: Ord`.

## Function pointers

A function converts to a pointer to it, of type `fn(..): ..`, where one is wanted: in a
variable, a field, an array or an argument.

```ochre
fn one(): i32 { 1 }
fn inc(x: i32): i32 { x + 1 }
fn apply(f: fn(i32): i32, x: i32): i32 { f(x) }
fn main(): i32 {
    let table: [2]fn(): i32 = .{ one, one };
    table[1]() + apply(inc, 3)
}
```

The signatures must match exactly. A generic function converts once its parameters are
given: `let p: fn(u8): u8 = id.<u8>;`.

## `const fn`

Any function can run while compiling if what it does can be done then. `const fn` makes
that a promise in the signature, checked where the function is defined. A `const fn`, and
everything it may call, including the `drop`s it runs, mustn't:

- call a function with no body, such as one declared in an `extern` block;
- call through a function pointer;
- read or write a `static mut`, which while compiling only has its first value.

```ochre
const fn fact(n: u32): u32 { if n == 0 { 1 } else { n * fact(n - 1) } }
const F = fact(5);
```

While compiling, every value is known, so `@is_constant(x)` is `true`. Code that only runs
at run time, the other branch of `if @is_constant(x)`, isn't checked, so it can use what
can't run while compiling:

```ochre
extern "C" { fn abs(x: i32): i32; }
const fn magnitude(x: i32): i32 {
    if @is_constant(x) { if x < 0 { -x } else { x } } else { abs(x) }
}
const M = magnitude(-4);   // 4
```

## `extern` functions

An `extern` block declares functions defined elsewhere, such as in C:

```ochre
extern "C" { fn putchar(c: i32): i32; }
fn main() { putchar(72); }
```

`extern "C" fn name(..) { .. }` defines a function with the C calling convention, exported
under its own name so that C and assembly can call it. Plain `extern` means `extern "C"`.

Only integers, floats, `bool` and raw pointers can cross into C so far; the LLVM backend
can't pass `&str` or other two-word values yet. Integer widths C doesn't have, like `u24`,
can't cross at all. Other ABI strings, such as `"x86-interrupt"`, are parsed, but the
backend can't compile them yet.
