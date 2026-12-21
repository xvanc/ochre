# Traits

A trait is a set of items that types implement: methods, associated constants (including
types), and fields.

```ochre
trait Shape {
    fn area(&self): u32;
    fn twice(&self): u32 { self.area() * 2 }    // a default
}

struct Sq { side: u32 }
impl Shape for Sq {
    fn area(&self): u32 { self.side * self.side }
}

const A = Sq { side: 3 }.twice();               // 18
```

An impl gives every item without a default, and may replace defaults. Its items must match
the trait's: the same kinds, names and types. A default method is checked for each type
whose impl leaves it out, even if nothing calls it.

A trait's methods are called on values (`s.area()`), on the type (`Sq.area(&s)`), or
through the trait (`Shape.area(&s)`). The last form picks the impl from the argument for
`self`, or for a function returning `Self`, from the type wanted:

```ochre
trait Make { fn make(): Self; }
struct A { x: i32 }
impl Make for A { fn make(): A { A { x: 40 } } }
fn g(): i32 { let a: A = Make.make(); a.x }
```

When two traits give a type methods of the same name, `value.name()` is ambiguous. Call
through the trait to choose.

A type implements a trait at most once. Impls mustn't overlap, including generic ones.

## Bounds

`T: Trait` in a `where` clause or `<..>` requires an impl. `@implements(T, Trait)` asks
whether there is one, while compiling.

```ochre
trait Show { fn show(&self): i32; }
fn get<T: Show>(t: &T): i32 { t.show() }
```

## Supertraits

`trait Pet: Named + Animal { .. }` requires every type implementing `Pet` to implement
`Named` and `Animal` too. `Pet`'s defaults can call their methods, and a `dyn Pet` has them.

## Associated constants and types

```ochre
trait Device {
    const ID: u32;
    const NAME: &str = "dev";                   // a default
    const KIND: type;                           // an associated type
}
struct Nic {}
impl Device for Nic {
    const ID: u32 = 40;
    const KIND = u8;                            // the trait gives the type
}
const N = Nic.ID;
```

An associated type is an associated constant of type `type`. Read one with `T.KIND`, or
`Self.KIND` in the trait. A `where` clause on one constrains every impl's value:

```ochre
trait Small {}
impl Small for u8 {}
trait It {
    const Item: type where Item: Small, @sizeof(Item) <= 2;
    const N: usize where N > 0 = 3;
}
```

An inherent impl can have associated constants too: `impl Point { const ORIGIN: Point = .. }`.

## Trait fields

A trait can require a field. Each impl maps it to a field of `self`, reached without going
through a pointer, and the vtable stores its offset:

```ochre
trait Device { irq: u32; }
struct Cfg { pad: u8, irq: u32 }
struct Nic { cfg: Cfg, slot: u8 }
impl Device for Nic { irq = self.cfg.irq; }

fn bump(d: &mut dyn Device) { d.irq += 1; }
```

## Generic traits

A trait can take `<..>` parameters, and a type can implement it once for each:

```ochre
trait Conv<T> { fn conv(t: T): Self; }
struct A { x: i32 }
impl Conv<u8> for A { fn conv(_t: u8): A { A { x: 1 } } }
impl Conv<u16> for A { fn conv(_t: u16): A { A { x: 2 } } }

const X = A.conv(3 as u16).x;                   // 2: picked by the argument's type
```

The argument types pick the impl. When they can't, `Conv.<u8>.conv(3)` says which. A
trait's parameter can have a default, as in `trait Add<Rhs = Self>`, where `Self` is the
implementing type.

## Generic impls

An impl can take its own parameters, found by matching its type, and its trait's
parameters:

```ochre
trait Sum { fn total(&self): i32; }
impl<const N: usize> Sum for [N]i32 {
    fn total(&self): i32 {
        let mut s: i32 = 0;
        for x in self { s += *x; }
        s
    }
}
trait Name { fn name(&self): &str; }
impl<T> Name for *T where @sizeof(T) == 1 { fn name(&self): &str { "byte pointer" } }
```

An impl with a `where` clause applies only where the clause holds. Each parameter must
appear in the impl's type or trait.

`@unsigned_int(N)` and `@signed_int(N)` match integer types by width, so one impl covers
every `uN`. `usize` and `isize` aren't matched: their width depends on the target.

```ochre
trait Max { const MAX: Self; }
impl<const N: u16> Max for @unsigned_int(N) { const MAX: Self = !(0 as Self); }
// u3.MAX == 7
```

A parameter only the trait has is found from a call's arguments, so `u8.conv(x)` finds
`impl<const N: u16, const M: u16> Conv<@unsigned_int(M)> for @unsigned_int(N)` with `M`
the width of `x`.

## Operators

The operators call the traits in `core.ops`, on structs and enums:

| Operator | Trait | Method |
|---|---|---|
| `a + b` | `Add<Rhs = Self>` | `add(self, rhs): Self.Output` |
| `a - b`, `a * b`, `a / b`, `a % b` | `Sub`, `Mul`, `Div`, `Rem` | |
| `a & b`, `a \| b`, `a ^ b`, `a << b`, `a >> b` | `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr` | |
| `-a`, `!a` | `Neg`, `Not` | |
| `a += b`, ... | `AddAssign`, ... | `add_assign(&mut self, rhs)` |
| `*a`, method and field lookup | `Deref`, `DerefMut` | see below |
| `x?` | `Try`, `FromResidual` | see [Control flow](control-flow.md) |

```ochre
use core.ops.Add;
struct V { x: i32, y: i32 }
impl Copy for V {}
impl Add for V {
    const Output = V;
    fn add(self, rhs: V): V { V { x: self.x + rhs.x, y: self.y + rhs.y } }
}
const S = V { x: 1, y: 2 } + V { x: 3, y: 4 };
```

The builtin types implement the operators they have, so `fn sum<T>(a: T, b: T): T.Output
where T: Add` works for `i32` and for `V`. `==` and `<` aren't traits: they work on the
builtin types, and `==` on structs and enums field by field.

## `Deref`

```ochre
use core.ops.{Deref, DerefMut};
struct Spanned<T> { span: u32, value: T }
impl<T> Deref for Spanned<T> {
    const Target = T;
    fn deref(&self): &Self.Target { &self.value }
}
impl<T> DerefMut for Spanned<T> {
    fn deref_mut(&mut self): &mut Self.Target { &mut self.value }
}
```

`*s` is `*s.deref()`, and fields and methods that `Spanned` doesn't have are looked for
through `deref`. So with `s: Spanned<Inner>`, `s.n` reads `Inner`'s field `n` and
`s.get()` calls `Inner`'s method. Several `Deref`s in a row are followed. Where what it leads to is
changed, `deref_mut` is called instead, which needs a `DerefMut` impl.

## `dyn`

`dyn Trait` is a value of some type implementing `Trait`, behind a pointer that carries a
vtable: `&dyn Trait`, `&mut dyn Trait` or `*dyn Trait`. A pointer to a value of a type
implementing the trait converts to one.

```ochre
trait Shape { fn area(&self): u32; }
struct Sq { side: u32 }
impl Shape for Sq { fn area(&self): u32 { self.side * self.side } }
struct Rect { w: u32, h: u32 }
impl Shape for Rect { fn area(&self): u32 { self.w * self.h } }

fn total(shapes: &[]&dyn Shape): u32 {
    let mut sum: u32 = 0;
    for s in shapes { sum += s.area(); }
    sum
}
fn main(): u32 {
    let a = Sq { side: 2 };
    let b = Rect { w: 2, h: 3 };
    total(&.{ &a as &dyn Shape, &b })
}
```

Through a raw pointer, call with `->`: `p->area()`.

A `dyn` can only call methods that have a vtable slot. That leaves out methods that take
`self` by value, have `<..>` parameters, or take `Self` other than as the receiver. A
default with `<..>` parameters can still be called; it runs for the `dyn` type itself.

A `dyn` of a trait with associated constants that are types must say what they are:
`dyn Iterator<Item = u8>`. Its other constants and its fields are read through the vtable:
`d.ID`, `d.irq`.

A `dyn Sub` converts to a `dyn` of any of `Sub`'s supertraits, directly or with `as` on raw
pointers, but not the other way round. To go from a `dyn` to something more specific, use
the run-time type information below.

## Run-time type information

A `dyn` can be asked about the type of the value it points to:

| Builtin | Gives |
|---|---|
| `@downcast(T, d)` | `Option` of a pointer to the value as a `T`, if that's its type |
| `@dyn_cast(dyn B, d)` | `Option` of a `dyn B` pointer to the value, if its type implements `B` |
| `@typename_of(d)` | the name of the value's type, a `&str` |
| `@same_type(a, b)` | whether two `dyn`s point to values of the same type |

`@dyn_cast` only looks for traits marked `#[queryable]`, so other traits' vtables aren't
made for every type just in case. A `#[queryable]` trait has no `<..>` parameters. The
pointer given back is the same kind as the one passed: `&`, `&mut` or raw.

```ochre
trait Device { fn id(&self): u32; }
#[queryable]
trait Irq { fn irq(&self): u32; }
struct Nic { n: u32 }
impl Device for Nic { fn id(&self): u32 { self.n } }
impl Irq for Nic { fn irq(&self): u32 { 11 } }

fn score(d: &dyn Device): u32 {
    let mut s = d.id();
    match @downcast(Nic, d) { .Some(n) => s += n.n * 10, .None => {} }
    match @dyn_cast(dyn Irq, d) { .Some(i) => s += i.irq(), .None => {} }
    s
}
```

`@downcast` works across separately compiled code: it compares type descriptors by
address, then by a hash of the type.
