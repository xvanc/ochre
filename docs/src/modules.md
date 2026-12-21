# Modules and packages

## Modules

```ochre
mod shapes {
    pub enum Kind { Circle, Square }
    pub struct Shape { pub kind: Kind, pub size: u8 }
    pub fn area(s: Shape): u16 { s.size as u16 * s.size as u16 }
}

use shapes.{Shape, area};
const A = area(Shape { kind: .Square, size: 4 });
const B = shapes.Kind.Circle;
```

Paths use `.`. `@root` is the package's root module, and `@super` the module containing
this one: `@root.config.LIMIT`, `@super.helper()`. A module is a value of type `module`.

## Files

`mod name;` loads the module from a file. With `main.oc` as the root, `mod net;` is
`net/mod.oc` if there is one, or else `net.oc` next to it. Either way, `net`'s own modules
are in `net/`: `mod tcp;` inside it is `net/tcp.oc` (or `net/tcp/mod.oc`). An inline
`mod a { mod b; }` counts as a directory too: `b` is `a/b.oc`.

## `use`

```ochre
use shapes.Shape;                 // one item
use shapes.Shape as S;            // renamed
use shapes.{Kind, area as a};     // several
use shapes.*;                     // every public item
use Kind.*;                       // an enum's variants
```

A `use` can be in any block, and applies to that block. `pub use` re-exports an item, as
far as the item itself is visible.

## Visibility

Items, struct fields and impl items are private to the module they're in, and visible in
the modules inside it. Making one visible further out:

| Written | Visible in |
|---|---|
| `pub` | everywhere the module is |
| `pub(@super)` | the parent module |
| `pub(@root)` | the whole package |
| `pub(in path)` | the module `path`, which must contain the item |

A trait impl's items are as visible as the trait. An enum's variants and their fields are
as visible as the enum.

## Generic modules

A function returning `mod { .. }` makes a generic module. Its items use the function's
parameters, and the same arguments give the same items:

```ochre
fn Ring(const T: type, const N: usize): module {
    mod {
        pub struct Buf { pub data: [N]T, pub len: usize }
        pub fn new(): Buf { Buf { data: .{ 0; N }, len: 0 } }
        pub fn push(b: &mut Buf, x: T) { b.data[b.len] = x; b.len += 1; }
    }
}

const R = Ring(u8, 16);
const SAME = Ring(u8, 16).Buf == R.Buf;           // true
const LEN = { let mut b = R.new(); R.push(&mut b, 5); b.len };
```

Every item of the module captures all of the module's parameters, so `Ring(u8, 4).Buf` and
`Ring(u8, 8).Buf` differ even in items that don't use `N`. Impls inside the module work on
its types. A `static` in one can't use the parameters, as it's one place in memory.

## Packages and `core`

A package is a root file and its module files. `core` is a package every program can
use: its name starts a path anywhere (`core.ops.Add`), and its `prelude` module's public
items are in scope everywhere, behind every other name. The prelude has `Option`,
`Result`, `Copy`, `Drop`, `From`, `Iterator`, and `todo()`, which is an error if it's
reached while compiling and traps if it's reached at run time.

`core` also has:

| Module | Has |
|---|---|
| `core.ops` | the operator traits, `Deref`, `DerefMut`, `Drop`, `Try`, `FromResidual`, `ControlFlow` |
| `core.marker` | `Copy` |
| `core.option`, `core.result` | `Option`, `Result` |
| `core.convert` | `From` |
| `core.iter` | `Iterator` |
| `core.ptr` | pointer arithmetic methods |
| `core.slice`, `core.str`, `core.char`, `core.int` | methods of the builtin types |

Only `core` can add methods to builtin types, and only `core` can mark lang items with
`#[lang(..)]`.

## Importing packages

Any other package is imported by the code that uses it, with `@import`:

```ochre
const mem = @import("mem");                  // the sysroot's `mem`, `<sysroot>/mem/lib.oc`
pub const json = @import("../vendor/json");  // `../vendor/json/lib.oc`, from this file
const util = @import("./util.oc");           // a package that's one file
use json.Value;
```

`@import("name")` is the sysroot's package of that name, and a path starting with `./`,
`../` or `/` is a package's directory, whose root file is `lib.oc`, or its root file
itself. The string has to be written out: packages are loaded before anything else is
worked out. `ochrec main.oc` finds every package from there, with no manifest or flags
beyond `--sysroot`.

`const name = @import(..)` among a module's items is an import, like `use`: `pub`
re-exports it, and `use name.item` works. Anywhere else, `@import(..)` is the package's
root module, as a value.

A package sees only `core` and what it imports, so it can't use another package unless it
imports it. A package is known by its root file, so two imports of the same one, from
anywhere and by any path, are one package with one copy of each type. `@root` in a
package's code is that package's root.
