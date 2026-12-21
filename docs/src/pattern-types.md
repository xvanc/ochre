# Pattern types

`T is P` is the type `T` narrowed to the values the pattern `P` matches. `T` is an integer
or `char` type, and `P` is made of values and ranges joined with `|`.

```ochre
const Digit: type = u8 is 0..=9;
const Lower: type = char is 'a'..='z' | '_';
struct Id(u32 is ..=0xFFFF_FFFE);
```

As a parameter or return type it needs no parentheses: `fn f(x: u32 is 1..=10)`. After
`as`, or as a member of a union, it does: `n as (u32 is 1..=10)`.

## Values in and out

A value of the pattern type converts to its base type freely. Arithmetic works in the base
type, so `x + 1` on a `u32 is 1..=10` is a `u32`. Going in is checked:

- A constant is checked while compiling: `const Y: u8 is 1..=9 = 0;` is an error.
- A value of another pattern type over the same base converts when every value it allows
  fits: `u8 is 3..=4` converts to `u8 is 1..=9`.
- Anything else needs `as`, which is checked as the code runs. A value outside the pattern
  stops the program.

```ochre
fn check(n: u32): u32 is 1..=10 {
    (n % 10 + 1) as (u32 is 1..=10)
}
```

Changing one in place, such as with `x += 1`, isn't allowed, because the result may leave
the pattern. A `&mut` to one doesn't convert to a `&mut` to its base type, for the same
reason.

## Matching

A `match` on a pattern type only has to cover the pattern's values:

```ochre
fn sign(x: i8 is -10..=10): u32 {
    match x { -10..=-1 => 1, 0 => 2, 1..=10 => 3 }
}
```

## Niches

The values a pattern type leaves out are a niche that enums can use for their tag. Today
the largest gap between the pattern's ranges is used. So `Option<u32 is ..=0xFFFF_FFFE>` is
4 bytes, with `None` as `0xFFFF_FFFF`. This doesn't work for odd widths: the bits past a
width like `u24` are as C's `_BitInt` leaves them, so `Option<u24 is ..=5>` is 8 bytes.

## How it's shown

The pattern is shown with ranges merged and sorted: `u8 is 5 | 0..=3 | 4` is
`u8 is ..=5`. `T is _` is `T`.
