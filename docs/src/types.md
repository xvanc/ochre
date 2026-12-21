# Types

Types are values of type `type`, worked out while compiling (see
[Compile-time code](compile-time.md)). So a type can be named by a constant, passed to a
function, and compared with `==`.

```ochre
const Byte = u8;
const SAME = Byte == u8;              // true
const NAME = @typename(*mut [4]u8);   // "*mut [4]u8"
```

## Integers

`uN` and `iN` are unsigned and signed integers of `N` bits, for any `N` from 1 to 65535:
`u1`, `u3`, `u8`, `i5`, `u24`, `i32`, `u256`, `i65535`.

`usize` is for sizes, lengths, indices and addresses: the size of any value, the length of
any slice and any address fit in it. `isize` is for the difference between two of them. How
wide they are depends on the target.

```ochre
const A: u3 = 7;
const B: i5 = -16;
const BIG: u256 = (1 as u256) << 200;
```

Integers are laid out as C's `_BitInt(N)` on the target. On x86-64, a width up to 64 bits takes the next power of two in bytes and is
aligned to its size (`u3` is 1 byte, `u24` is 4, `u48` is 8). A wider one takes whole
8-byte chunks, aligned to 8 (`u65` is 16 bytes, `u129` is 24). The exception is 128 bits,
which is 16 bytes aligned to 16, like C's `__int128`.

Compile-time arithmetic is exact at every width. Overflow is an error, as at run time.

## Floats

`f16`, `f32`, `f64` and `f128`, in IEEE formats. Float arithmetic follows IEEE rules: NaN is
not equal to itself, and `0.0 == -0.0`. Dividing a typed float by zero gives infinity.
Dividing an untyped float constant by zero is an error, because untyped arithmetic is
exact. That includes `let n: f64 = 0.0 / 0.0;`, which is untyped until its result is
given the type. Write `0.0 as f64 / 0.0` for NaN.

## `bool` and `char`

`bool` is `true` or `false`, one byte. `char` is a Unicode scalar value, four bytes.

## `str`

`str` is UTF-8 text of unknown length, used behind a pointer: `&str` holds the address and
the length in bytes. A string literal is a `&str`. `s.len()` gives the length in bytes, and
`s as &[]u8` or `s.as_bytes()` the bytes.

## The unit type and the never type

`()` is the type with one value, also written `()`. A function with no return type returns
it.

`!` is the type of expressions that never finish, such as `return`, `break`, `loop {}`
without a `break`, and a call of a function returning `!`. A `!` value converts to any
type. Where a value is written, `!` with nothing after it to apply to is the type, as in
`const Error: type = !;` or `Result.<u8, !>`; with an operand, it's `not`.

```ochre
fn forever(): ! { loop {} }
```

## Tuples

```ochre
const T: (u8, bool, char) = (1, true, 'x');
const ONE: (u8,) = (5,);
const FIRST = T.0;
```

A tuple of types is a tuple type: `(u8, u16)`.

## Arrays

`[N]T` holds `N` values of type `T` in a row. `N` is any compile-time `usize`.

```ochre
const A: [4]u8 = .{ 1, 2, 3, 4 };
const Z = [3]u16 { 0; 3 };            // three zeros
const L = A.len();                    // 4
const E = A[2];                       // 3
```

The literal is `Type { elements }`, or `.{ elements }` where the type is known. `{ value;
count }` repeats a value. `[_]T { .. }` counts the elements for you. Indexing is checked:
out of bounds stops the program.

## Slices

`[]T` is a run of `T`s of unknown length, used behind a pointer. `&[]T` holds the address
and the length. A reference to an array converts to one:

```ochre
fn total(xs: &[]u32): u32 {
    let mut s: u32 = 0;
    for x in xs { s += *x; }
    s
}
fn main(): u32 {
    let a: [3]u32 = .{ 1, 2, 3 };
    total(&a)
}
```

There's no slicing syntax yet.

## References

`&T` and `&mut T` point to a `T`. A reference is never null and always aligned, but there's
no borrow checker: nothing tracks how long the value it points to lives. `&mut T` converts
to `&T`.

`&x` and `&mut x` make one. `*r` reads or writes what it points to. Fields and methods are
found through references, so `r.x` and `r.len()` work on `r: &P`. References compare what
they point to: `&a == &b` compares `a` and `b`.

A reference to an unsized type (`&str`, `&[]T`, `&dyn Trait`) is two words: the address
plus the length or vtable.

## Raw pointers

`*T` (read-only) and `*mut T` point to a `T` with no guarantees: they can be null,
unaligned or dangling. `p->*` reads or writes what `p` points to, and `p->field` is a field
of it. `*p` doesn't work on raw pointers, so each raw access is visible in the code.

```ochre
fn raw(): u8 {
    let mut a: [4]u8 = .{ 1, 2, 3, 4 };
    let p = &mut a[2] as *mut u8;
    p->* = 9;
    a[2]
}
```

Raw pointers compare their addresses. `core` gives them methods for pointer arithmetic:
see [Memory](memory.md#pointer-arithmetic).

## Function types

`fn(u8, u16): u32` is a pointer to a function with that signature. Parameter names can be
written for documentation: `fn(len: usize): u8`. `extern "C" fn(i32): i32` is one with the
C calling convention. See [Functions](functions.md#function-pointers).

## `dyn Trait`

`dyn Trait` is a value of some type that implements `Trait`, used behind a pointer that
also carries a vtable. See [Traits](traits.md#dyn).

## `type` and `module`

`type` is the type of types, and `module` the type of modules. Values of these types only
exist while compiling.

## Unions and pattern types

`A | B` is a value of any one of its member types, tagged with which one: see
[Unions](unions.md). `T is P` is `T` narrowed to the values the pattern `P` matches: see
[Pattern types](pattern-types.md).

## Structs, enums and traits

See [Structs and enums](structs-and-enums.md) and [Traits](traits.md).

## Sized and unsized types

`str`, `[]T` and `dyn Trait` have no size known while compiling. They can't be held in a
variable, a field or an array, only pointed to.
