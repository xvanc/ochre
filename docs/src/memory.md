# Memory

## Moves and copies

Using a value moves it, unless its type is `Copy`. After a move, the old place can't be
used until it's given a new value.

`Copy` types are the integers, floats, `bool`, `char`, references, raw pointers, function
pointers, and tuples, arrays and unions of `Copy` types. A struct or enum is `Copy` if it
says so with `impl Copy for T {}`. It can if all its fields are `Copy` and it has no `Drop`
impl.

```ochre
struct R { id: u32 }
fn take(_r: R) {}
fn f() {
    let a = R { id: 1 };
    take(a);
    // take(a);                // error: use of moved value: `a`
}
```

Moving a field out of a struct leaves the rest usable, but not the struct as a whole.
Values behind a reference can't be moved out of. Comparisons (`==`, `<`) only read their
operands. Methods taking `&self` borrow the receiver, and methods taking `self` move it.

There's no borrow checker. References don't track how long what they point to lives, so
keeping one past its value's end is a bug that the compiler only catches while compiling:
`dangling pointer: \`x\` no longer exists`.

## Drops

A type with a `Drop` impl runs its `drop` when a value of it goes away:

```ochre
struct File { fd: i32 }
impl Drop for File {
    fn drop(&mut self) { /* close it */ }
}
```

A value is dropped:
- at the end of the scope that owns it. Locals go in reverse order of declaration, and a
  struct's fields in order;
- when it's assigned over, in which case the old value goes;
- at the end of its statement, for a temporary.

A moved value is dropped where it was moved to, not where it came from. A value moved on
only some paths is dropped at the end of its scope only if it wasn't moved. What's left of
a partly moved struct is dropped field by field. `defer`s run interleaved with the drops,
in reverse order.

Dropping a struct or enum drops its fields after running its own `drop`, if it has one.

`Drop` is only for structs and enums, and a `Drop` impl must apply to every instance of its
type: `impl<T, A> Drop for Box<T, A>`, not `impl Drop for Box<u8>` and not with a bound on
`A`. A generic `drop` is checked for each type it's used with, so it can use `A`'s methods
without a bound.

## References and raw pointers

| | `&T`, `&mut T` | `*T`, `*mut T` |
|---|---|---|
| Null | never | may be |
| Aligned | always | may not be |
| Read and write | `*r`, `r.field`, methods | `p->*`, `p->field`, `p->method()` |
| Write through | `&mut` only | `*mut` only |
| `==` compares | what they point to | addresses |

`&x` makes a reference, and `&mut x` needs `x` to be `mut`. A reference converts to a raw
pointer implicitly; a raw pointer becomes a reference only by going through what it points
to: `&p->*`.

Assigning through a raw pointer, as in `p->* = v`, drops the old value first, like any
assignment. For memory that holds no value yet, use `@ptr_write`.

## Pointer arithmetic

`core.ptr` gives raw pointers methods:

| Method | |
|---|---|
| `p.add(n)`, `p.sub(n)` | `n` elements forward or back |
| `p.offset(n)` | `n` elements either way (`isize`) |
| `p.byte_add(n)`, `p.byte_sub(n)` | `n` bytes |
| `p.offset_from(q)` | how many elements `q` is before `p` |

```ochre
fn sum(p: *u32, n: usize): u32 {
    let mut s: u32 = 0;
    for i in 0..n { s += p.add(i)->*; }
    s
}
```

While compiling, a pointer must stay within the variable it points into, or one past its
end.

## Statics

```ochre
static LIMIT: u32 = 10;
static mut COUNT: u32 = 0;
static NAMES: [3]&str = .{ "a", "bb", "ccc" };

fn bump(): u32 { COUNT += 1; COUNT }
```

A static is one place in memory: read-only, or with `mut`, writable. Its first value is
worked out while compiling, along with anything it points to. A static in a function is
still one place, however often the function runs. Statics can't be moved out of.

## Layout

| Type | Size | Alignment |
|---|---|---|
| `uN`, `iN` | see [Types](types.md#integers) | |
| `f16`, `f32`, `f64`, `f128` | 2, 4, 8, 16 | the same |
| `bool` | 1 | 1 |
| `char` | 4 | 4 |
| `&T`, `*T`, `fn()` | a pointer | a pointer |
| `&str`, `&[]T`, `&dyn T` | two pointers | a pointer |
| `[N]T` | `N` times `T`'s | `T`'s |
| `()` | 0 | 1 |

For structs, enums and niches, see
[Structs and enums](structs-and-enums.md#layout). `@sizeof(T)` and `@alignof(T)` give a
type's size and alignment.

## Allocation

The language has no allocator; containers are library code. These builtins are what such
code needs:

| Builtin | Does |
|---|---|
| `@ptr_write(p, v)` | moves `v` into `*p`, without dropping what was there |
| `@ptr_read(p)` | moves the value out of `*p`, leaving it to be written again |
| `@drop_in_place(p)` | drops the value at `p`, which may be a `*mut dyn` |
| `@sizeof_val(p)`, `@alignof_val(p)` | the size and alignment of what `p` points to, for slices, `str` and `dyn` too |
| `@memcpy(dst, src, n)` | copies `n` bytes; they mustn't overlap |
| `@memmove(dst, src, n)` | copies `n` bytes, which may overlap |
| `@memset(dst, byte, n)` | sets `n` bytes |

```ochre
extern "C" { fn malloc(n: usize): *mut u8; fn free(p: *mut u8); }

struct Box<T> { ptr: *mut T }
impl<T> Box<T> {
    fn new(value: T): Box<T> {
        let p = malloc(@sizeof(T)) as *mut T;
        @ptr_write(p, value);
        Box { ptr: p }
    }
    fn into_inner(self): T {
        let v = @ptr_read(self.ptr);
        free(self.ptr as *mut u8);
        v
    }
}
```
