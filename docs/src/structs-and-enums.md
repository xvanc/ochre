# Structs and enums

## Structs

```ochre
struct Point { x: i32, y: i32 }
struct Pair(u8, u16);                 // a tuple struct: fields `0` and `1`
struct Empty {}

const P = Point { x: 1, y: 2 };
const Q = Pair(1, 2);
const E = Empty {};
```

### Structs with no fields

`struct S;` is a struct with no fields, like `struct S {}`. `S` alone is the type, as for
any struct. But where a value of a struct with no fields is wanted, its name stands for its
one value. This also works where a union with it as a member is wanted, so errors can be
made and matched by name:

```ochre
struct OutOfMemory;
struct BadAlign;

fn alloc(n: u32): Result<u32, OutOfMemory | BadAlign> {
    if n == 0 { return .Err(OutOfMemory); }    // the value
    .Ok(n)
}

fn code(n: u32): u8 {
    match alloc(n) {
        .Ok(_) => 0,
        .Err(OutOfMemory) => 1,                  // a member's type name matches it
        .Err(BadAlign) => 2,
    }
}

const T = OutOfMemory;                           // nothing wanted: the type
const V: OutOfMemory = OutOfMemory;              // the value
```

When nothing says what's wanted, as in `let x = OutOfMemory;`, the name is the type. So
`fn f(): u8 { OutOfMemory }` is an error. The literal `S {}` works too. A generic struct
with no fields takes its `<..>` parameters from what's wanted, so `M` stands for `M.<u8> {}`
where an `M.<u8>` is wanted.

In a literal every field is given, in any order. `name` alone is short for `name: name`.
Where the type is known, `.{ x: 1, y: 2 }` leaves it out:

```ochre
struct Point { x: i32, y: i32 }
fn origin(): Point { .{ x: 0, y: 0 } }
```

Fields are read with `p.x`, and tuple fields with `p.0`.

Fields are private to the module the struct is in, unless marked `pub` or `pub(in path)`.
See [Modules](modules.md#visibility).

A definition is sugar for a constant: `struct Point { .. }` is
`const Point = struct { .. };`. A generic one's parameters go after `struct`, since the
constant holds the generic type: `struct Foo<T> { inner: T }` is
`const Foo = struct<T> { inner: T };`, and the same goes for `enum<T>`. So a struct type
can also be made by an expression, such as
a function that returns one (see [Compile-time code](compile-time.md)).

## Enums

```ochre
enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }

const A = Shape.Circle(2);
const B: Shape = .Rect { w: 4, h: 5 };
```

A variant is a unit (`Empty`), a tuple (`Circle(u32)`) or a struct (`Rect { .. }`).
`Enum.Variant` names one, or `.Variant` where the type is known: in a typed `let`, an
argument, a return value, a field, a pattern, or a comparison with a value of the enum. A
variant with fields is built like a call or a struct literal.

`use Shape.*` or `use Shape.{Circle, Empty}` imports variants, so they can be written alone.

### Discriminants

Each variant has an integer discriminant: by default 0 for the first, and one more than
the previous for the rest. `= value` sets one. `enum E: u16 { .. }` sets the integer type
that holds the tag; it's the smallest one that fits otherwise.

```ochre
enum Color { Red, Green = 5, Blue }       // 0, 5, 6
enum E: i8 { A = -1, B = 5, C }
const X = E.A as u8;                      // 255
```

An enum whose variants have no fields casts to an integer with `as`, unless it implements
`Drop`.

## Generic structs and enums

`<..>` parameters make a family of types:

```ochre
enum Maybe<T> { Just(T), Nothing }
struct Pair<A, B> { a: A, b: B }
struct Buf<const N: usize> { data: [N]u8 }
```

In a type position, give the parameters with `Pair<u8, bool>`. In an expression, use
`Pair.<u8, bool>`, because `<` would otherwise be less-than. A builtin's argument is an
expression too: `@sizeof(Pair.<u8, bool>)`. Where a value is made, the
parameters can be left out. They're then worked out:
1. from the type the context wants;
2. otherwise from the fields' types. Typed values decide first, then defaults, and untyped
   literals last, with their default types.

```ochre
enum Maybe<T> { Just(T), Nothing }
struct Pair<A, B> { a: A, b: B }
const A = Maybe.Just(5 as u16);           // Maybe.<u16>
const B: Maybe<u8> = .Nothing;
const C = Pair { a: 1 as u8, b: true };   // Pair.<u8, bool>
const D = Maybe.<u64>.Just(9);
```

`Maybe.Nothing` with nothing saying what `T` is gets an error: `can't work out \`T\` for
\`Maybe\``. Generic struct and enum parameters can't have bounds; put the bound on the
impl or function that needs it.

### Defaults

A parameter can have a default, used where it's left out. A default can use the
parameters before it.

```ochre
struct Global {}
struct Vec<T, A = Global> { len: usize, alloc: A, first: T }
struct Pair<T, U = T> { a: T, b: U }

fn take(v: Vec<u8>): usize { v.len }      // Vec<u8, Global>
const P = Pair.<u16> { a: 1, b: 2 };       // Pair.<u16, u16>
```

Type names leave out parameters that equal their defaults, so `Vec.<u8, Global>` prints
as `Vec.<u8>`. An impl for `Vec<T>` is for `Vec<T, Global>` only.

### Items of a generic type

`Type.item(args)` works without the parameters when the arguments decide them:

```ochre
struct W<T> { x: T }
impl<T> W<T> {
    fn with(x: T): Self { W { x } }
}
const A = W.with(5 as u8);                 // W.<u8>
```

### Aliases

A `const` with `<..>` parameters is an alias: each use stands for the type its value
makes of them. Its parameters can have defaults, as a struct's can.

```ochre
struct IoError;
const Result<T, E = IoError> = core.result.Result<T, E>;

fn read(): Result<u8> { .Ok(1) }           // core.result.Result.<u8, IoError>
fn or<T>(r: Result<T>, d: T): T { match r { .Ok(v) => v, .Err(_) => d } }
const X = or(read(), 0);                   // T is u8
```

An alias isn't a new type: `Result<u8>` and `core.result.Result<u8, IoError>` are the same
type, and messages show the second. Types are matched through it, so `T` is found in
`or(read(), 0)`, and `impl<T> Tr for Result<T>` covers every `core.result.Result<T,
IoError>`. For that, its value is made only of `<..>`, pointers, references, arrays, slices
and tuples: `const V<T> = Vec(T);` is an error. A type worked out by code is a function's
job (see [Compile-time code](compile-time.md#functions-or-structs)).

## `Self`

Inside a struct or enum definition, `Self` is the type being defined, so it can refer to
itself through a pointer:

```ochre
enum Tree<T> { Leaf(T), Node(*Self, *Self) }
```

A type can't contain itself directly: `recursive type \`A\` has infinite size`.

## Layout

The layout of structs, tuples and enums is unspecified, so the compiler may change it.
Today, fields are placed in decreasing order of alignment, which leaves the least padding.
An enum is its tag followed by its largest variant's fields. `#[repr(C)]` keeps fields in
the order written, each at the next offset aligned for it, as C does.

An enum can have no tag when its largest variant holds a value with spare bit patterns
(a *niche*). The other variants are then stored as those values. This is promised for an
enum with one variant holding data and the others holding none:

| Type | Size | `None` is |
|---|---|---|
| `Option<&T>`, `Option<fn()>` | a pointer | null |
| `Option<bool>` | 1 byte | 2 |
| `Option<char>` | 4 bytes | past `0x10FFFF` |
| `Option<u32 is ..=0xFFFF_FFFE>` | 4 bytes | `0xFFFF_FFFF` |

Plain integers have no niche. An enum with `#[repr(C)]` or an explicit tag type always has
a tag. See [Memory](memory.md#layout) for sizes and alignment of the builtin types.

## Copying and dropping

A struct or enum is moved, not copied, unless it implements `Copy`
(`impl Copy for Point {}`). It can if all its fields are `Copy` and it has no `Drop` impl.
See [Memory](memory.md).

## Equality

`==` and `!=` work on structs, enums, tuples and arrays, comparing field by field. A
reference compares what it points to; a raw pointer compares addresses. Values holding a
`dyn` can't be compared.
