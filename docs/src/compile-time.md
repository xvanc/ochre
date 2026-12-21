# Compile-time code

The compiler runs Ochre code while compiling: to work out constants, statics, array
lengths, `where` clauses, and types. It's the same language as at run time, with the same
checks. Overflow, out-of-bounds indexing and dangling pointers are errors while compiling,
reported with the calls that led to them.

## Types are values

A type is a value of type `type`, so a function can return one:

```ochre
fn Vec(const T: type): type { struct { data: *mut T, len: usize } }

const SAME = Vec(u8) == Vec(u8);         // true: the same arguments, the same type
const DIFF = Vec(u8) == Vec(u16);        // false
const NAME = @typename(Vec(u8));         // "Vec(u8)"
```

A struct defined in a function is a new type for each set of values it uses from the
function, not each set of arguments. So an argument its fields don't use doesn't make a
new type:

```ochre
fn F(T: type, const N: usize): type { struct { x: T } }
const SAME = F(u8, 1) == F(u8, 2);       // true: the struct only uses `T`
```

A function that only runs while compiling (because it takes or returns a `type`, a
`module`, or something else that only exists then) is specialised on all its arguments:
every argument is known in its body, not just the `const` ones. Types can be built by
loops and variables:

```ochre
fn Deep(n: usize): type {
    let mut t = u8;
    let mut i: usize = 0;
    while i < n { t = [2]t; i += 1; }
    t
}
const D = Deep(3);                        // [2][2][2]u8
```

Only the branch taken is checked when its condition is known, so recursion ends:

```ochre
fn Nested(const n: usize): type { if n == 0 { u8 } else { [2]Nested(n - 1) } }
const S = @sizeof(Nested(3));             // 8
```

The body is still type-checked before it runs, so a mistake on a path it doesn't take is
found.

A type held in a `mut` local is *opaque* where it's used: checked knowing nothing about
it, and made the type it holds as the code runs. So it has no fields and implements no
traits while being checked.

## Functions or structs

A generic struct and a function returning a type overlap, but they do different jobs:

- A **struct** defines a type. `struct S<T>` is something types can be matched against,
  so `T` is inferred (`S { inner: 3 as u8 }` is an `S.<u8>`), one `impl<T> .. for S<T>`
  covers every instance, and its parameters can have defaults.
- A **function** decides which type to use. It can branch, recurse, check its arguments
  and return any type. But a type it returns can't be matched back to its arguments, so
  `T` is never inferred through `F(T)`. `impl<T> .. for F(T)` is an error: `this impl
  would never apply`.
- An **alias** renames a type, with some of its parameters fixed or given defaults:
  `const IoResult<T> = Result<T, IoError>;`. It's matched as what it stands for, so `T`
  is inferred through `IoResult<T>`, as it isn't through a function's `IoResult(T)`. See
  [Aliases](structs-and-enums.md#aliases).

They work best together: functions decide, structs define. Use a struct for a plain
container:

```ochre
struct Pair<A, B> { a: A, b: B }
impl<A, B> Pair<A, B> {
    fn swap(self): Pair<B, A> { Pair { a: self.b, b: self.a } }
}
const P = Pair { a: 1 as u8, b: true }.swap();      // a `Pair.<bool, u8>`
```

Use a function to choose among types that already exist:

```ochre
fn Index(const N: usize): type {
    if N <= 0xff { u8 } else if N <= 0xffff { u16 } else { u32 }
}
const SMALL = @sizeof(Index(200));       // 1
const BIG = @sizeof(Index(70000));       // 4
```

A struct's field can have a type a function works out. The struct is still generic, with
generic impls:

```ochre
fn Index(const N: usize): type {
    if N <= 0xff { u8 } else if N <= 0xffff { u16 } else { u32 }
}
struct ArrayVec<T, const N: usize> { len: Index(N), data: [N]T }
impl<T, const N: usize> ArrayVec<T, N> {
    fn count(&self): usize { self.len as usize }
}
```

A function can check its arguments, then return a struct's instance. The result is that
instance, so the struct's impls apply to it:

```ochre
struct RingBuf<T, const N: usize> { head: usize, data: [N]T }
impl<T, const N: usize> RingBuf<T, N> {
    fn slot(&self, i: usize): usize { (self.head + i) & (N - 1) }
}
fn Ring(T: type, const N: usize): type {
    if N == 0 || N & (N - 1) != 0 { @compile_error("a ring's size must be a power of two") }
    RingBuf.<T, N>
}
const SAME = Ring(u8, 8) == RingBuf.<u8, 8>;     // true
```

`Ring(u8, 6)` is an error: `a ring's size must be a power of two`.

Use a function when a type's shape depends on a value, as page tables' does on their
level. A struct's parameters can't do that:

```ochre
fn Table(const LEVEL: u8): type {
    if LEVEL == 1 { [512]u64 } else { [512]*Table(LEVEL - 1) }
}
```

A struct defined in a function, as `Vec` above, has a function's limits and none of a
generic struct's strengths. Use one when its fields differ by branch. Otherwise, define a
generic struct and have the function return its instance, as `Ring` does.

## `const`

`const NAME = value;` names a value worked out while compiling. It has no address of its
own: each use is the value. It's visible throughout the block or module it's in, so order
doesn't matter, but constants mustn't depend on themselves: `cycle detected`.

```ochre
const MAX = LIMIT * 2;
const LIMIT = 8;
```

A constant can hold anything, including pointers to memory made for it:

```ochre
const KEPT: &u8 = &7;
const S: &str = "hi";
const VGA = 0xb8000 as *mut u16;
```

## `const { }` blocks

A `const { .. }` block in code is worked out once, while compiling, and its value is used
where it is. It can use constants and the compile-time parameters around it, but not
run-time locals.

```ochre
fn sq(n: u32): u32 { n * n }
fn get<const N: u32>(): u32 { const { sq(N) + 1 } }
const A = get.<4>();                      // 17
```

At the top level, `const { .. }` runs code while compiling for its checks:
`const { check(5); }`.

## What can run while compiling

Almost everything. What can't:

- calling a function with no body (an `extern` one) or through a pointer to one that has
  no body;
- writing to a `static`, or reading a `static mut` (only its first value is known);
- turning a pointer into an integer, or reading part of a pointer as bytes;
- reading or writing at an address made from an integer.

Pointers into compile-time memory stay within what they point into. Pointer arithmetic
that leaves a variable, reading uninitialized memory or padding, and using a pointer
after what it points to is gone are all errors.

Evaluation has limits: a loop that runs too long stops with `evaluation took too long`,
and recursion stops at a depth limit.

`@compile_error("message")` reports an error where it's reached while compiling, with the
calls that led there. In compiled code it isn't an error. Reaching it at run time traps.

```ochre
fn check(const n: u8) { if n > 3 { @compile_error("too big") } }
```

## Statics

`static NAME: T = value;` is one place in memory, whose first value is worked out while
compiling. See [Memory](memory.md#statics).
