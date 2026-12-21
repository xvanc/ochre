# Control flow

## `if`

```ochre
fn sign(x: i32): i32 {
    if x < 0 { -1 } else if x == 0 { 0 } else { 1 }
}
```

The condition is a `bool`; there are no parentheses around it. With an `else`, both branches
have the same type and the `if` has that value. Without one, the body's type is `()`.

When the condition is made only of constants, only the branch taken is type-checked. So code
for other targets or other generic instances can sit in the other branch:

```ochre
enum Arch { X86, Arm }
impl Copy for Arch {}
const ARCH = Arch.Arm;
mod x86 { pub fn setup(): u32 { 1 } }
fn target(): u32 {
    if ARCH == .X86 { x86.setup(true) } else { 2 }   // the bad call is never checked
}
```

A call of an ordinary function or a read of a `static mut` in the condition means both
branches are checked. Use a `const { }` block to force such a condition to be worked out
while compiling: `if const { is_pow2(N) } { .. }`.

## `match`

```ochre
enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }
fn area(s: Shape): u32 {
    match s {
        .Circle(r) => 3 * r * r,
        .Rect { w, h } => w * h,
        .Empty => 0,
    }
}
fn classify(n: u8): u32 {
    match n { 0 => 0, 1..=9 => 1, 10 | 20 => 2, _ => 3 }
}
```

Arms are tried in order. An arm's body is an expression; a `,` separates arms, and is
optional after a block body. A guard, `pattern if condition =>`, makes the arm apply only
when the condition holds. A `match` must cover every value, and an arm no value can reach
gets a warning. See [Patterns](patterns.md).

## `is`

`x is pattern` is `true` if `x` matches the pattern. Names the pattern binds are in scope
where the `is` is known to be true: the rest of an `&&` chain, and the body of an `if` or
`while`.

```ochre
enum Opt { None, Some(u32) }
fn big(o: Opt): u32 {
    if o is .Some(n) && n > 2 { n } else { 0 }
}
```

`is` binds looser than comparisons and tighter than `&&`, so `a is .Some(x) && x > 3` needs
no parentheses.

## Loops

```ochre
fn sum(n: u32): u32 {
    let mut s: u32 = 0;
    for i in 0..n { s += i; }
    s
}
fn first_square_over(n: u32): u32 {
    let mut i: u32 = 0;
    loop {
        if i * i > n { break i; }
        i += 1;
    }
}
```

- `loop { }` runs until a `break`. Its value is what the `break` gives.
- `while cond { }` runs while the condition holds.
- `for pat in iter { }` goes over a range (`0..n`, `0..=n`, `a..`), an array, or a reference
  to an array or slice. Over an array the pattern gets each element, and over a reference
  each element's reference. It doesn't use `core.iter.Iterator` yet.

`while` and `for` can have an `else`, which gives the loop's value when it finishes without
a `break`:

```ochre
fn find(n: u32): u32 {
    'outer: for i in 1..10 {
        for j in 1..10 {
            if i * j == n { break 'outer i; }
        }
    } else { 0 }
}
```

`break` and `continue` apply to the innermost loop, or to the one named by a label:
`'name: loop { .. break 'name; }`. A labeled block can be left early too:

```ochre
const LB = 'a: { if true { break 'a 5 as u8; } 6 };
```

A range only exists while compiling, except as what a `for` loop goes over.

## `return`

`return value` leaves the function. `return` alone returns `()`.

## `defer`

`defer expr` runs `expr` when the enclosing block is left, however it's left: the end of
the block, `return`, `break`, `continue`, or `?`. Several run in reverse order. A `defer`
that isn't reached doesn't run.

```ochre
fn order(): u32 {
    let mut log: u32 = 0;
    {
        defer log = log * 10 + 1;
        defer { log = log * 10 + 2; }
        log = log * 10 + 3;
    }
    log                         // 321
}
```

Deferred code runs after the block's value is worked out, and interleaved with drops in
reverse order of declaration (see [Memory](memory.md#drops)).

## `?`

`x?` on a `Result` gives the `Ok` value, or returns the `Err` from the function:

```ochre
fn half(x: u32): Result<u32, u8> {
    if x % 2 == 0 { .Ok(x / 2) } else { .Err(x as u8) }
}
fn quarter(x: u32): Result<u32, u8> {
    let h = half(x)?;
    .Ok(half(h)?)
}
```

The error is converted to the function's error type. It goes straight in if the function's
error type includes it (the same type, or a [union](unions.md) with it as a member).
Otherwise it goes through `From`.

`?` works on any type implementing `core.ops.Try`; the return type must implement
`FromResidual` for what `?` returns early. `core` implements these for `Result`.
