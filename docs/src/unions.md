# Unions

`A | B` is a value of any one of the types `A` and `B`, tagged with which one it is. Unlike
an enum, a union has no variant names of its own: its members are the types themselves.

```ochre
enum IoError { Timeout, BadSector(u32) }
enum ParseError { Eof, Bad(u8) }

fn load(n: u32): Result<u32, IoError | ParseError> { .Ok(n) }
```

## The union type

In a type position, `|` between types makes a union. Elsewhere, `|` is bitwise or, which
on two types also makes a union: `const E = IoError | u8;`. After `as`, a union must be in
parentheses, `x as (u8 | bool)`, as must a pattern type inside one, `(u8 is 1..) | bool`.

Each set of members has one union type:
- nested unions are flattened;
- repeats and `!` are dropped;
- the members are sorted.

So `(bool | u8) | u8` and `u8 | bool` are the same type, written `bool | u8`. A union of
one member is that member, and of none is `!`.

Every member must have a size: `str | u8` is an error, so use `&str | u8`. A union is
`Copy` if all its members are. Its layout is that of an enum with one variant for each
member, in sorted order.

## Making a union

A value of a member converts to the union, and so does a smaller union of its members:

```ochre
fn widen(x: u8 | bool): u8 | bool | u32 { x }
const A: u8 | bool = 5;                   // the u8
const B: u8 | bool = true;
const C = widen(A);
```

Where a union is expected, what's written decides the member:
- An untyped literal goes to the one member it fits. `const X: u8 | u16 = 1;` is an error:
  `can't tell which member of \`u16 | u8\` this is`. Write `1 as u16` to choose.
- `.Name` goes to the one member with a variant `Name`.
- `.{ .. }`, a tuple and an array literal go to the one member of that shape.
- A value of a pattern type goes to the member that is its base type.

## Matching

A pattern on a union is for one member. For a variant, a value, a range or a struct, it's
the member the pattern can belong to. A member's type name matches every value of that
member, and `as` binds what it matched:

```ochre
enum IoError { Timeout, BadSector(u32) }
enum ParseError { Eof, Bad(u8) }
fn code(e: IoError | ParseError | u8): u32 {
    match e {
        .Timeout => 1,
        .BadSector(n) if n > 10 => 100 + n,
        IoError => 50,
        ParseError | u8 as rest => narrow(rest),
    }
}
fn narrow(x: ParseError | u8): u32 {
    if x is u8 as n { n as u32 } else { 7 }
}
```

`as` narrows to what its pattern allows: `IoError as e` binds an `IoError`, and
`ParseError | u8 as rest` binds a `ParseError | u8`. When a pattern could be for more than
one member, such as `.Bad(_)` above, which both enums have, write the type:
`ParseError.Bad(_)`.

A whole-member pattern is a lone type name. For a member like `[2]u8`, name it with a
constant first: `const Pair = [2]u8;`.

Matching through a reference to a union works too, though `as` narrowing through a
reference only works for a single member.

Types are values, so `match` also works on a `type` while compiling:

```ochre
fn kind(t: type): u32 { match t { u8 => 1, bool => 2, _ => 0 } }
```

## `?` widens into unions

`?` converts an error into the function's error type, if that's a union that includes it:

```ochre
enum IoError { Timeout, BadSector(u32) }
enum ParseError { Eof, Bad(u8) }
fn read(n: u32): Result<u32, IoError> { if n == 0 { .Err(.Timeout) } else { .Ok(n) } }
fn parse(n: u32): Result<u32, ParseError> { if n == 7 { .Err(.Bad(7)) } else { .Ok(n * 2) } }
fn load(n: u32): Result<u32, IoError | ParseError> {
    .Ok(parse(read(n)?)?)
}
```

`@includes(U, T)` asks whether every value of `T` fits in `U`, and `@return_type(f)` gives
a function's return type, so an error type can be built from what a callee returns:

```ochre
enum IoError { Timeout, BadSector(u32) }
fn load(n: u32): Result<u32, IoError> { .Ok(n) }
fn outer(n: u32): Result<u32, u8 | @return_type(load).Error> {
    let x = load(n)?;
    if x == 4 { return .Err(9); }
    .Ok(x)
}
```
