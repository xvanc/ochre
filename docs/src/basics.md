# Basics

## Source files

A program is a package: a root file, `main.oc` or any other name, and the files its
modules live in (see [Modules and packages](modules.md)). Files are UTF-8 and end in `.oc`.

The top level of a file holds only definitions: functions, types, constants, statics,
modules, `use`s and impls. Code that runs goes in functions, or in a `const { }` block to
run it while compiling.

## Comments

```ochre
// A line comment.
/* A block comment. /* They nest. */ Still a comment. */
```

## Names

A name is letters, digits and `_`, not starting with a digit. These words are keywords:

```
as break const continue defer dyn else enum extern false fn for if impl in is let loop
match mod mut pub return static struct trait true use where while
```

`Self` and `self` have their usual meanings in impls and traits. Names starting with `@`
are builtins (`@sizeof`) or module paths (`@root`, `@super`).

The builtin type names, such as `u8`, `bool` and `str`, are ordinary names. A definition
can shadow them.

## Literals

| Literal | Examples | Type |
|---|---|---|
| Integer | `42`, `0xFF`, `0o17`, `0b1010`, `1_000_000` | an untyped integer, see below |
| Float | `1.5`, `1e10`, `2.5e-3`, `0x1.8p3` | an untyped float |
| Boolean | `true`, `false` | `bool` |
| Character | `'a'`, `'\n'`, `'\u{e9}'` | `char` |
| String | `"hello\n"` | `&str` |
| Byte | `b'a'`, `b'\xff'` | `u8` |
| Byte string | `b"hi\xff"` | `&[N]u8`, where `N` is the byte count |
| C string | `c"hi"` | `*u8`, pointing at the bytes followed by a NUL |

`_` can separate digits anywhere after the first one. Escapes are `\n \r \t \0 \\ \' \"`,
`\xHH`, and `\u{HHHHHH}`. In a string or character, `\xHH` goes up to `\x7F`. In a byte or
byte string, it goes up to `\xFF`.

### Untyped constants

An integer or float literal has no type of its own until something gives it one:

```ochre
const A = 2 + 3 * 4;          // {integer} = 14
const B: u8 = A - 4;          // u8 = 10
const C = 0.1 + 0.2;          // {float}, computed exactly: 0.3
const D: f64 = 0.1 + 0.2;     // f64 = 0.3, rounded once
const PAGE_SIZE = 4096;
fn pages(bytes: usize): usize { (bytes + PAGE_SIZE - 1) / PAGE_SIZE }   // usize here
```

Arithmetic on untyped constants is exact, at any size. Only the result takes the type
wanted, and it must fit that type. So `const HUGE = 1 << 100; const X: u8 = HUGE >> 98;`
is fine, and `const Y: u8 = 200 + 100;` is an error, as 300 doesn't fit. When an untyped
constant meets a typed value, as in `x + 1`, it takes that value's type.

An `if` or `match` whose branches are untyped, and which can be worked out while
compiling, is untyped too: `const K = if SMALL { 4096 } else { 2097152 };` can be used as
any integer type it fits.

In a function, a local holding a literal takes its type from how it's used later:

```ochre
fn sum(xs: &[]u32): u32 {
    let mut total = 0;            // u32, from `total += xs[i]`
    let mut i = 0;                // usize, from `i < xs.len()`
    while i < xs.len() { total += xs[i]; i += 1; }
    total
}
```

If nothing decides, an integer is an `i32` and a float an `f64`.

## Statements and expressions

Almost everything is an expression. A block `{ .. }` runs its statements in order, and its
value is its last expression if that has no `;` after it:

```ochre
fn f(): u32 {
    let x = {
        let a: u32 = 2;
        a * 10
    };
    x + 1
}
```

A block-like expression, such as `if`, `match`, a loop or a block, ends a statement without
`;` when its value is `()`.

### `let`

```ochre
fn f() {
    let x = 5;                    // immutable
    let mut y: u32 = 1;           // mutable, with a type
    y += x;
    let z: u8;                    // no value yet: assigned exactly once before it's read
    z = 3;
    let (a, b) = (1, 2);          // any irrefutable pattern
}
```

A `let` names its variable from that point on, and a later `let` of the same name
shadows it. An immutable `let` of an untyped constant is itself a constant: it can be used
where a value must be known while compiling, such as an array length. That's only when
its value can be worked out while compiling: `let x = { bump(); 5 };` runs `bump()`, so
`x` is a variable, an `i32` unless its uses decide otherwise.

```ochre
fn count(): u8 {
    let n = 4;
    let arr: [n]u8 = .{ 1, 2, 3, 4 };
    arr[0]
}
```

`const` and `static` can also appear in blocks. Unlike a `let`, they're visible throughout
the block, as definitions are. See [Compile-time code](compile-time.md) and
[Memory](memory.md#statics).

### Assignment

`=` and the compound forms `+= -= *= /= %= &= |= ^= <<= >>=` assign to a place: a mutable
local, a field or index of one, `*reference`, or `pointer->*`. An assignment's value is
`()`.

## Operators

From tightest to loosest:

| Operators | |
|---|---|
| `x.f`, `x.f()`, `x[i]`, `x()`, `x?`, `p->f`, `p->*` | postfix |
| `-x`, `!x`, `*x`, `&x`, `&mut x` | prefix |
| `x as T` | cast |
| `*`, `/`, `%` | |
| `+`, `-` | |
| `<<`, `>>` | |
| `&` | bitwise and |
| `^` | bitwise xor |
| `\|` | bitwise or; on two types, a [union](unions.md) |
| `==`, `!=`, `<`, `>`, `<=`, `>=` | |
| `x is pattern` | see [Control flow](control-flow.md#is) |
| `&&` | short-circuit and |
| `\|\|` | short-circuit or |
| `..`, `..=` | ranges |
| `=`, `+=`, ... | assignment, right to left |

Arithmetic is checked. Overflow, division by zero, and shifting by the type's width or
more stop the program: an error while compiling, and a trap at run time. `!` on an integer
is bitwise not. `-` works on signed integers and floats. Operands are worked out left to
right.

Both operands of an arithmetic operator have the same type; there are no implicit
widenings between integer types. An untyped constant takes the other operand's type.
Shifts are the exception: the amount can be any integer type.

Operators on structs and enums call the traits in `core.ops`. See
[Traits](traits.md#operators).

## Casts

`x as T` converts between:

| From | To | What happens |
|---|---|---|
| an integer | an integer | Truncated or extended to the width: `300 as u8` is `44`, `255 as i4` is `-1` |
| an integer | a float | Rounded to the nearest float |
| a float | an integer | Rounded toward zero and saturated: `300.7 as u8` is `255`, NaN is `0` |
| a float | a float | Rounded |
| `bool` | an integer | `0` or `1` |
| `char` | an integer | Its code point |
| an integer | `char` | Must be a valid code point |
| a fieldless enum | an integer | Its discriminant (see [Structs and enums](structs-and-enums.md)) |
| a reference | a raw pointer | `&x as *u8`, `&mut x as *mut u8` |
| a raw pointer | a raw pointer | Any pointee: `p as *u8` |
| a raw pointer | an integer | Its address (run time only) |
| an integer | a raw pointer | `0xb8000 as *mut u16` |
| `&str` | `&[]u8` | Its bytes, read-only |
| a value | a [pattern type](pattern-types.md) | Checked: a trap if the value isn't in the pattern |
| a function | a function pointer | `f as fn(u8): u8`, with the same signature |

A few conversions happen without `as`, where the type is clear from context:
- `&mut T` to `&T`;
- a reference to a raw pointer;
- `&[N]T` to `&[]T`;
- a function to a function pointer;
- a value into a union that has its type as a member.
