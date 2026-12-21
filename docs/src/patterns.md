# Patterns

Patterns appear in `match` arms, `is`, `let`, `for` and function parameters.

| Pattern | Matches |
|---|---|
| `_` | anything, binding nothing |
| `name`, `mut name` | anything, binding it to `name` |
| `5`, `-1`, `'a'`, `"hi"`, `true`, `b'x'` | that value |
| `1..=9`, `'a'..='z'`, `10..`, `..=-1` | a range of values; the ends are literals or constants |
| `CONST`, `m.LIMIT` | the value of a constant |
| `.Red`, `Color.Red` | a unit variant |
| `.Rgb(r, g, b)`, `.Rgb(r, ..)` | a tuple variant, its fields matched in turn |
| `.Rect { w, h: 0, .. }` | a struct variant |
| `P(a, b)`, `P { x, .. }` | a tuple struct, a struct |
| `(a, b)`, `(first, .., last)` | a tuple |
| `a \| b` | either |
| `&p`, `&mut p` | what a reference points to |
| `u8`, `IoError` | a union member of that type: see [Unions](unions.md#matching) |
| `p as name`, `p as mut name` | `p`, binding what it matched to `name` |

`..` in a tuple, tuple struct or tuple variant pattern stands for the fields not written.
In a struct pattern, `..` means the fields not named aren't matched; without it, every field
must be named. `name` alone in a struct pattern is short for `name: name`.

## Names and constants

A lone name is a binding, unless it names a constant, an imported variant, or a struct or
enum type. Then it matches that value, as in Rust:

```ochre
const LIMIT: u8 = 10;
fn f(n: u8): u8 { match n { LIMIT => 0, _ => 1 } }
```

A misspelled constant binds a new name and matches everything. The compiler warns when
that makes later arms unreachable.

Variants are written with a dot (`.Red`, `Color.Red`) unless they've been imported
(`use Color.*`).

## `.Name`

`.Name` leaves the type to what's matched, so `.Some(x)` works on any enum with a `Some`
variant.

## Or-patterns

Every alternative binds the same names, with the same types.

```ochre
fn f(n: u8): bool { n is 1 | 3 | 5 }
```

## `as`

`p as name` matches `p` and binds the whole value it matched. It applies to the whole
or-pattern before it, so `1 | 2 as n` binds `n` for both. On a union it narrows to what
`p` allows; see [Unions](unions.md#matching).

## Matching through references

A pattern that isn't a reference pattern can match through references: its bindings then
bind references to the parts.

```ochre
enum Opt { None, Some(u32) }
fn bump(o: &mut Opt) {
    if o is .Some(n) { *n += 1; }       // n: &mut u32
}
```

`&p` matches what a reference points to, and names inside bind copies:

```ochre
enum Opt { None, Some(u32) }
fn get(o: &Opt): u32 { match o { &.Some(n) => n, _ => 0 } }   // n: u32
```

`mut name` can't bind a reference this way, and `&mut p` can't match through a `&`
reference.

## Exhaustiveness

A `match` must cover every value of its type. A `let`, a `for` pattern and a parameter must
be irrefutable, matching every value. When one isn't, the error says which values are
missed:

```
non-exhaustive patterns: `.Rect { w: 1.., .. }` not covered
refutable pattern in `let`: `.None` not covered
```

Integer ranges, `char` ranges, nested variants, tuples and union members are all taken into
account. An arm with a guard covers nothing, because the guard may fail. A variant whose
fields include a type with no values, such as `enum Never {}`, needs no arm.

A pattern that can't match anything not matched before it gets a warning: `unreachable
pattern`.
