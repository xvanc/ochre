# Builtins and attributes

## Builtins

A builtin is called like a function, with `@` before its name. Its arguments are
expressions, so a generic type is written `Option.<u8>`, not `Option<u8>`.

### Types

| Builtin | Gives |
|---|---|
| `@sizeof(T)` | `T`'s size in bytes, a `usize` |
| `@alignof(T)` | `T`'s alignment in bytes |
| `@typeof(x)` | the type of `x`, without running it |
| `@typename(T)` | `T`'s name as written in messages, a `&str` |
| `@implements(T, Trait)` | whether `T` implements `Trait`, a `bool` |
| `@includes(U, T)` | whether every value of `T` fits in `U`: the same type, a member of the union `U`, or a smaller union of its members |
| `@return_type(f)` | the return type of a function, function pointer or function type |
| `@unsigned_int(n)`, `@signed_int(n)` | `uN` and `iN` for a width `n` from 1 to 65535, a `u16`: `@unsigned_int(8)` is `u8`. An impl's type can take the width as a parameter (see [Traits](traits.md#generic-impls)) |

### Compile-time

| Builtin | Does |
|---|---|
| `@compile_error("msg")` | reports `msg` as an error where it's reached while compiling. Reaching it at run time traps. Its type is `!` |
| `@is_constant(x)` | whether `x`'s value is known while compiling, without running `x`: `true` for a constant, and for anything in code running while compiling; `false` for a variable in code running at run time |

### `dyn` values

See [Traits](traits.md#run-time-type-information).

| Builtin | Gives |
|---|---|
| `@downcast(T, d)` | `Option` of a pointer to `d`'s value as a `T` |
| `@dyn_cast(dyn B, d)` | `Option` of a `dyn B` pointer to `d`'s value, for a `#[queryable]` `B` |
| `@typename_of(d)` | the name of the type of `d`'s value |
| `@same_type(a, b)` | whether `a` and `b` point to values of the same type |

### Pointers and memory

See [Memory](memory.md#allocation).

| Builtin | Does |
|---|---|
| `@metadata(p)` | the length in a slice or `str` pointer |
| `@ptr_offset(p, n)` | `p` moved by `n` bytes (`isize`) |
| `@ptr_diff(p, q)` | how many bytes `q` is before `p` |
| `@ptr_write(p, v)` | moves `v` into `*p`, without dropping what was there |
| `@ptr_read(p)` | moves the value out of `*p` |
| `@volatile_read(p)`, `@volatile_write(p, v)` | reads or writes `*p` in one access that's never left out, merged with another, or moved past one, for memory something else sees or changes, such as a device's registers. `*p` is an integer, float, `bool`, `char` or thin pointer. Run time only |
| `@drop_in_place(p)` | drops the value at `p`, a `*mut T` or `*mut dyn` |
| `@sizeof_val(p)`, `@alignof_val(p)` | the size and alignment of what `p` points to |
| `@memcpy(dst, src, n)` | copies `n` bytes that don't overlap |
| `@memmove(dst, src, n)` | copies `n` bytes that may overlap |
| `@memset(dst, byte, n)` | sets `n` bytes to `byte` |

`core` builds the pointer methods (`add`, `offset_from`) and the `len` methods on
`@metadata`, `@ptr_offset` and `@ptr_diff`. Prefer those.

## Attributes

An attribute goes before what it applies to: `#[name]`, `#[name(args)]` or
`#[name = value]`. Attributes can go on any definition, and on struct fields, enum
variants, and trait and impl items.

| Attribute | On | Does |
|---|---|---|
| `#[repr(C)]` | a struct or enum | lays fields out in the order written, as C does, and gives an enum a tag |
| `#[queryable]` | a trait | lets `@dyn_cast` look for it |
| `#[lang(name)]` | an item in `core` | marks a lang item, such as `#[lang(drop)]` on `Drop`; only `core` can |
| `#[align(N)]` | a struct or enum | aligns every value to at least `N`, a power of two up to 2^32: the size becomes a multiple of it. `#[align(4096)] struct PageTable { .. }` |
| `#[align(N)]` | a function or `static` | aligns its address to at least `N` |
| `#[link_section = ".x"]` | a function or `static` | puts it in the section `.x`, for a linker script to place. It's kept even if nothing refers to it |
| `#[no_mangle]` | a function or `static` | exports it under its own name, so a linker script, assembly or C can refer to it. It keeps Ochre's calling convention; `extern "C" fn` is for C's. Two definitions can't be exported under one name |

`#[align]`, `#[link_section]` and `#[no_mangle]` take their values written out. On a
function, it can't be generic or a trait's, as such a function has no one place in the
object file. A `static` with `#[link_section]` or `#[no_mangle]` is emitted even if no code
uses it.

Other attributes are parsed but don't do anything yet. That includes `#[repr(packed)]`.
