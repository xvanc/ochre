use crate::{
    diagnostics::{Diag, DiagCtxt, Level},
    hir::{self, Hir},
    lexer::Lexer,
    parser::Parser,
    span::BytePos,
};

/// Parses and lowers `src`, which must parse cleanly.
fn lower(src: &str) -> (Hir, Vec<Diag>) {
    let dcx = DiagCtxt::new();
    let tokens = Lexer::new(src, BytePos::new(1)).collect();
    let ast = Parser::new(tokens, BytePos::new(1 + src.len() as u32), &dcx).parse_source_file();
    assert!(
        !dcx.has_errors(),
        "{src:?} failed to parse: {:#?}",
        dcx.take()
    );
    let hir = hir::lower(&ast, &[], &Default::default(), &dcx);
    (hir, dcx.take())
}

/// The printed HIR of `src`, which must lower without errors or warnings.
fn print_ok(src: &str) -> String {
    let (hir, diags) = lower(src);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    hir::pretty::print(&hir)
}

/// The messages of the diagnostics `src` produces, prefixed `error: ` or `warning: `.
fn messages(src: &str) -> Vec<String> {
    let (_, diags) = lower(src);
    diags
        .iter()
        .map(|d| format!("{}: {}", d.level.as_str(), d.msg))
        .collect()
}

fn helps(src: &str) -> Vec<String> {
    let (_, diags) = lower(src);
    diags
        .iter()
        .flat_map(|d| d.children.iter())
        .filter(|c| c.level == Level::Help)
        .map(|c| c.msg.clone())
        .collect()
}

#[test]
fn params_locals_and_shadowing() {
    assert_eq!(
        print_ok("fn f(a: u8): u8 { let a = a + 1; a }"),
        "\
fn f@d1(a@p0: u8): u8 {
    let a@p1 = (a@p0 + 1);
    a@p1
}
"
    );
}

#[test]
fn definitions_are_visible_throughout_their_scope() {
    // `helper` is used before it's defined, at the top level and in a block.
    assert_eq!(
        print_ok("fn main() { helper(); inner(); fn inner() {} }\nfn helper() {}"),
        "\
fn main@d1() {
    helper@d2();
    inner@d3();
    fn inner@d3() {}
}
fn helper@d2() {}
"
    );
}

#[test]
fn plain_let_is_in_order() {
    assert_eq!(
        messages("fn f() { x; let x = 1; x; }"),
        ["error: cannot find `x` in this scope"]
    );
}

#[test]
fn globals() {
    assert_eq!(
        print_ok(
            "static mut COUNT: u32 = 0;\nfn bump() { COUNT += 1; }\nconst MAX = LIMIT * 2;\nconst LIMIT = 8;"
        ),
        "\
static mut COUNT@d1: u32 = 0;
fn bump@d2() {
    COUNT@d1 += 1;
}
const MAX@d3 = (LIMIT@d4 * 2);
const LIMIT@d4 = 8;
"
    );
}

#[test]
fn top_level_let_of_a_definition_names_it() {
    // `let Point = struct { .. }` defines `Point` directly, like `struct Point { .. }`.
    assert_eq!(
        print_ok("const Point = struct { x: i32 };\nconst origin = Point { x: 0 };"),
        "\
struct Point@d1 {
    x: i32,
}
const origin@d2 = Point@d1{ x: 0 };
"
    );
}

#[test]
fn similar_names_are_suggested() {
    assert_eq!(
        helps("fn f() { let count = 1; count; cuont; }"),
        ["a local variable with a similar name exists: `count`"]
    );
    assert_eq!(
        helps("fn helper() {}\nfn f() { helpr(); }"),
        ["a function with a similar name exists: `helper`"]
    );
    assert_eq!(
        helps("fn f(_x: bol) {}"),
        ["a builtin type with a similar name exists: `bool`"]
    );
    // Nothing close enough.
    assert!(helps("fn f() { zzz; }").is_empty());
    // Integer types stop at 65535 bits, and widths are written without leading zeros.
    assert_eq!(
        messages("fn f(_a: u65535, _b: u65536, _c: u08) {}"),
        [
            "error: cannot find `u65536` in this scope",
            "error: cannot find `u08` in this scope"
        ]
    );
}

#[test]
fn duplicate_definitions() {
    assert_eq!(
        messages("fn a() {}\nstruct a {}"),
        ["error: the name `a` is defined multiple times"]
    );
    assert_eq!(
        messages("struct S { x: u8, x: u8 }"),
        ["error: field `x` is already declared"]
    );
    assert_eq!(
        messages("enum E { A, A }"),
        ["error: the name `A` is defined multiple times"]
    );
    assert_eq!(
        messages("fn f(a: u8, a: u8) { a; }"),
        ["error: identifier `a` is bound more than once in this parameter list"]
    );
    // Also across a pattern and a name.
    assert_eq!(
        messages("fn f((a, b): (u8, u8), a: u8) { a; b; }"),
        ["error: identifier `a` is bound more than once in this parameter list"]
    );
    assert_eq!(
        messages("struct S { x: u8 }\nconst s = S { x: 1, x: 2 };"),
        ["error: field `x` specified more than once"]
    );
    // A local `let` may shadow, though.
    print_ok("fn f() { let a = 1; let a = a; a; }");
}

#[test]
fn self_type() {
    assert_eq!(
        print_ok(
            "struct Node { next: *mut Self }\nimpl Node { fn get(self: &Self): &Self { self } }"
        ),
        "\
struct Node@d1 {
    next: *mut Self@d1,
}
impl@d2 Node@d1 {
    fn get@d3(self@p0: &Self@d2): &Self@d2 {
        self@p0
    }
}
"
    );
    let (_, diags) = lower("fn f(): Self {}");
    assert_eq!(diags[0].msg, "cannot find `Self` in this scope");
    assert_eq!(
        diags[0].children[0].msg,
        "`Self` is only available in structs, enums, traits, and impls"
    );
}

#[test]
fn const_generics() {
    // `T` is visible in the struct the function returns.
    assert_eq!(
        print_ok("fn Vec(const T: type): type { struct { data: *mut T, len: usize } }"),
        "\
fn Vec@d1(const T@p0: type): type {
    struct@d2 {
        data: *mut T@p0,
        len: usize,
    }
}
"
    );
    // `<..>` parameters come before the others, and their bounds go into `where`.
    assert_eq!(
        print_ok("fn max<T: Ord, const N: usize>(_a: [N]T): *T { max.<u8, 4>; }\ntrait Ord {}"),
        "\
fn max@d1<const T@p0: type, const N@p1: usize>(_a@p2: [N@p1]T@p0): *T@p0 where T@p0: Ord@d2 {
    max@d1.<u8, 4>;
}
trait Ord@d2 {}
"
    );
}

#[test]
fn self_parameter_shorthands() {
    // `self`, `mut self`, `&self`, and `&mut self` are `self: Self`, `mut self: Self`,
    // `self: &Self`, and `self: &mut Self`; with a `:`, `self` is an ordinary parameter.
    let src = "\
struct P { x: u8 }
impl P {
    fn a(self) {}
    fn b(mut self) {}
    fn c(&self, _n: u8) {}
    fn d(&mut self) {}
    fn e(self: *Self) {}
}";
    assert_eq!(
        print_ok(src),
        "\
struct P@d1 {
    x: u8,
}
impl@d2 P@d1 {
    fn a@d3(self@p0: Self@d2) {}
    fn b@d4(mut self@p1: Self@d2) {}
    fn c@d5(self@p2: &Self@d2, _n@p3: u8) {}
    fn d@d6(self@p4: &mut Self@d2) {}
    fn e@d7(self@p5: *Self@d2) {}
}
"
    );
}

#[test]
fn generic_impls_and_trait_properties() {
    let src = "\
trait Device { const CLASS: u32; name: str; fn probe(self: &Self): bool; }
struct Disk { info: Info }
struct Info { name: str }
impl<T: Device> Device for Disk {
    const CLASS: u32 = 1;
    name = self.info.name;
    fn probe(self: &Self): bool { true }
}";
    let (hir, diags) = lower(src);
    // The top-level names are registered first (d1, d2, d3), then each definition's items
    // as it's lowered. `self` is unused in `probe`, which isn't worth a warning.
    assert!(diags.is_empty(), "{diags:#?}");
    assert_eq!(
        hir::pretty::print(&hir),
        "\
trait Device@d1 {
    const CLASS@d4: u32;
    name@d5: str;
    fn probe@d6(self@p0: &Self@d1): bool;
}
struct Disk@d2 {
    info: Info@d3,
}
struct Info@d3 {
    name: str,
}
impl@d7<const T@p1: type> Device@d1 for Disk@d2 where T@p1: Device@d1 {
    const CLASS@d8: u32 = 1;
    name@d9 = self@p2.info.name;
    fn probe@d10(self@p3: &Self@d7): bool {
        true
    }
}
"
    );
}

#[test]
fn labels() {
    assert_eq!(
        print_ok("fn f() { 'outer: loop { while true { break 'outer; continue; } } }"),
        "\
fn f@d1() {
    'outer@e0: loop {
        while@e2 true {
            break 'outer@e0;
            continue@e2;
        }
    }
}
"
    );
    assert_eq!(
        messages("fn f() { break; }"),
        ["error: `break` outside of a loop or labeled block"]
    );
    assert_eq!(
        messages("fn f() { loop { break 'nope; } }"),
        ["error: use of undeclared label `'nope`"]
    );
    assert_eq!(
        messages("fn f() { 'a: loop { fn g() { break 'a; } } }"),
        ["error: use of unreachable label `'a`"]
    );
    assert_eq!(
        messages("fn f() { 'b: { continue 'b; } }"),
        ["error: `continue` pointing to a labeled block"]
    );
    // An unlabeled `break` skips labeled blocks to reach the loop.
    print_ok("fn f() { loop { 'b: { break; break 'b; } } }");
}

#[test]
fn return_outside_function() {
    assert_eq!(
        messages("const X = return 1;"),
        ["error: return statement outside of function body"]
    );
    // `?` returns on failure, so it's allowed only where `return` is.
    assert_eq!(
        messages("fn f() {}\nconst X = f()?;\nfn g() { defer { f()?; } }"),
        [
            "error: the `?` operator can only be used in a function",
            "error: can't `?` out of a `defer`"
        ]
    );
}

#[test]
fn question_mark_is_lowered_to_a_match() {
    // `Try.branch(x)`, and on `.Break`, `FromResidual.from_residual`'s result returned.
    let hir = print_ok("fn f(x: u8): u8 { x? }");
    assert!(hir.contains("match /* ? */ @lang(try).branch(x"), "{hir}");
    assert!(
        hir.contains("return @lang(from_residual).from_residual(residual"),
        "{hir}"
    );
}

#[test]
fn defer() {
    // `defer { .. }` ends its statement at the `}`, like a block; `defer expr` needs `;`.
    assert_eq!(
        print_ok("fn f() { defer { g(); } defer g(); }\nfn g() {}"),
        "\
fn f@d1() {
    defer {
        g@d2();
    }
    defer g@d2();
}
fn g@d2() {}
"
    );
    // Deferred code runs as its block is left, so it can't leave another way. Loops of
    // its own are fine.
    assert_eq!(
        messages(
            "fn f() {\n\
                 defer return;\n\
                 loop { defer { break; } }\n\
                 'a: loop { defer { for _ in 0..3 { break; } loop { continue 'a; } } break; }\n\
                 defer fn() { return; };\n\
             }"
        ),
        [
            "error: can't `return` out of a `defer`",
            "error: can't `break` out of a `defer`",
            "error: can't `continue` out of a `defer`",
        ]
    );
    assert_eq!(
        messages("fn f() { let _x = defer f(); }"),
        ["error: `defer` is only allowed as a statement of a block"]
    );
}

#[test]
fn only_definitions_at_top_level() {
    assert_eq!(
        messages("fn f() {}\nf();"),
        ["error: only definitions can appear at the top level of a module"]
    );
    print_ok("fn f() {}\nconst { f(); }");
    // `let` is for locals: globals are `static`, constants `const`.
    assert_eq!(
        messages("let X = 1;"),
        ["error: a `let` can't be among a module's items"]
    );
}

#[test]
fn or_patterns() {
    // Every alternative binds the same `x`.
    assert_eq!(
        print_ok("fn f(v: u8): u8 { match v { .A(x) | .B(x) => x, _ => 0 } }"),
        "\
fn f@d1(v@p0: u8): u8 {
    match v@p0 {
        .A(x@p1) | .B(x@p1) => x@p1,
        _ => 0,
    }
}
"
    );
    assert_eq!(
        messages("fn f(v: u8) { match v { .A(x) | .B => x, _ => 0 }; }"),
        ["error: variable `x` is not bound in all patterns"]
    );
    assert_eq!(
        messages("fn f(v: u8) { match v { .A(x, x) => x, _ => 0 }; }"),
        ["error: identifier `x` is bound more than once in the same pattern"]
    );
}

#[test]
fn is_binds_in_conditions() {
    // `v` is visible in the rest of the chain and the `then` block, not in `else`.
    assert_eq!(
        messages("fn f(o: u8) { if o is .Some(v) && v > 0 { v; } else { v; } }"),
        ["error: cannot find `v` in this scope"]
    );
    // In a `&&` chain outside a condition, only within the chain.
    assert_eq!(
        messages("fn f(o: u8) { let ok = o is .Some(v) && v > 0; ok; v; }"),
        ["error: cannot find `v` in this scope"]
    );
    print_ok("fn f(o: u8) { while o is .Some(v) { v; } }");
}

#[test]
fn unused_variables() {
    assert_eq!(
        messages("fn f(a: u8, _b: u8) { let c = 1; let _d = 2; }"),
        [
            "warning: unused variable: `a`",
            "warning: unused variable: `c`",
        ]
    );
    assert_eq!(
        helps("fn f() { let c = 1; }"),
        ["if this is intentional, prefix it with an underscore: `_c`"]
    );
    // Declarations without bodies have nothing to use their parameters in.
    print_ok("extern { fn puts(s: *u8): i32; }\ntrait T { fn f(x: u8); }");
}

#[test]
fn attributes() {
    // Bare words in attributes don't need to resolve, and the attributes go on the
    // definition.
    assert_eq!(
        print_ok(
            "#[repr(C, packed)] struct S {}\n#[align(SIZE)] const BUF = 0;\nconst SIZE = 4096;"
        ),
        "\
#[repr(C@err, packed@err)]
struct S@d1 {}
#[align(SIZE@d3)]
const BUF@d2 = 0;
const SIZE@d3 = 4096;
"
    );
}

#[test]
fn primitives_can_be_shadowed() {
    assert_eq!(
        print_ok("struct u8 {}\nconst x: u8 = u8 {};\nconst y: u16 = 0;"),
        "\
struct u8@d1 {}
const x@d2: u8@d1 = u8@d1{  };
const y@d3: u16 = 0;
"
    );
}

#[test]
fn modules_resolve_paths_and_imports() {
    // `a.f` and `use`s resolve to the definition; private items are visible inside.
    assert_eq!(
        print_ok(
            "mod a { pub fn f(): u8 { g() } fn g(): u8 { 1 } pub mod b { pub fn h(): u8 { @super.g() } } }\n\
             use a.b.{h, h as h2};\nconst X = a.f() + h() + h2() + @root.a.b.h();"
        ),
        "\
mod a@d1 {
    fn f@d2(): u8 {
        g@d3()
    }
    fn g@d3(): u8 {
        1
    }
    mod b@d4 {
        fn h@d5(): u8 {
            g@d3()
        }
    }
}
const X@d6 = (((f@d2() + h@d5()) + h2@d5()) + h@d5());
"
    );
    // A module doesn't see the items of the one it's in.
    assert_eq!(
        messages("fn top() {}\nmod a { fn f() { top(); } }"),
        ["error: cannot find `top` in this scope"]
    );
    // Its own names shadow what a glob brings in.
    print_ok("mod a { pub fn f() {} }\nuse a.*;\nfn f() {}\nconst { f(); }");
    // Imports can depend on each other in any order, through modules.
    print_ok(
        "use b.y as z;\nmod b { pub use @super.a.x as y; }\nmod a { pub fn x() {} }\nconst { z(); }",
    );
}

#[test]
fn module_errors() {
    assert_eq!(
        messages(
            "mod a { fn private() {} pub fn public() {} }\nmod b { pub fn public() {} }\n\
             use a.*;\nuse b.*;\nuse a.nope;\nuse c1 as c2;\nuse c2 as c1;\n\
             const { a.private(); a.pubic(); public(); }\npub impl a {}"
        ),
        [
            "error: unresolved import `a.nope`",
            "error: unresolved import `c1`",
            "error: unresolved import `c2`",
            "error: `private` is private",
            "error: cannot find `pubic` in module `a`",
            "error: `public` is ambiguous",
            "error: `pub` isn't allowed here",
        ]
    );
    assert_eq!(
        messages("mod a {}\nfn a() {}"),
        ["error: the name `a` is defined multiple times"]
    );
    assert_eq!(
        messages("use @super.x;"),
        ["error: unresolved import `@super.x`"]
    );
    // An enum's variants can be imported, but they have nothing to import from.
    assert_eq!(
        messages("enum M { A }\nuse M.B;\nuse M.A.x;"),
        [
            "error: unresolved import `M.B`",
            "error: unresolved import `M.A.x`"
        ]
    );
    assert_eq!(
        messages("mod a { use x.@super.y; }"),
        ["error: unresolved import `x.@super.y`"]
    );
    assert_eq!(
        messages("fn f() { pub let x = 1; x; }"),
        ["error: `pub` only applies to the items of a module"]
    );
}

#[test]
fn restricted_visibility() {
    // `pub(in path)` makes an item visible inside an enclosing module.
    print_ok(
        "mod a {
             pub(@root) fn r() {}
             pub mod b {
                 pub(@super) fn s() {}
                 pub(in @root.a) fn t() {}
                 pub(in @super.@super) fn u() {}
                 pub(in @root.a.b) fn v() {}
                 pub mod c { fn w() { @super.v(); } }
             }
             fn g() { b.s(); b.t(); }
             // It can be re-exported as far as it's visible.
             pub(in @root.a) use b.s as s2;
             use b.t;
         }
         const { a.r(); a.b.u(); }",
    );
    assert_eq!(
        messages(
            "mod a { pub mod b { pub(@super) fn s() {} pub(in @root.a.b) fn v() {} } }
             const { a.b.s(); a.b.v(); }"
        ),
        ["error: `s` is private", "error: `v` is private"]
    );

    // The path must lead to a module the item is in.
    assert_eq!(
        messages(
            "mod a { pub(in @root.c) fn f() {} pub(in a) fn g() {} pub(in @root.nope) fn h() {} }
             mod c {}
             pub(@super) fn i() {}
             mod d { pub(in @root.d.@super) fn j() {} }"
        ),
        [
            "error: can't restrict visibility to `@root.c`",
            "error: can't restrict visibility to `a`",
            "error: can't restrict visibility to `@root.nope`",
            "error: can't restrict visibility to `@super`",
            "error: can't restrict visibility to `@root.d.@super`",
        ]
    );
    // An `extern` block's functions share one `pub(in ..)`, and one error.
    assert_eq!(
        messages("pub(in x) extern { fn f(); fn g(); }"),
        ["error: can't restrict visibility to `x`"]
    );

    // A `use` can't make an item more visible than it's declared.
    assert_eq!(
        messages(
            "mod a {
                 fn f() {}
                 pub use f as g;
                 pub mod b { pub(@super) fn s() {} }
                 pub(@root) use b.s;
                 pub(in @root.a) use b.s as s2;
             }"
        ),
        [
            "error: `f` can't be re-exported more widely than it's visible",
            "error: `s` can't be re-exported more widely than it's visible",
        ]
    );
    // Fields and an impl's items take `pub(in ..)` too, but an enum variant's fields and a
    // trait impl's items can't be `pub`: they're as visible as the enum or the trait.
    print_ok(
        "mod a { pub struct S { pub(@root) x: u8, pub(in @root.a) y: u8 } impl S { pub(@super) fn f() {} } }",
    );
    assert_eq!(
        messages(
            "mod a { pub struct S { pub(in @root.b) x: u8 } }\nmod b {}\n\
             enum E { A { pub x: u8 } }\ntrait T { fn f(); }\nstruct U {}\nimpl T for U { pub fn f() {} }"
        ),
        [
            "error: can't restrict visibility to `@root.b`",
            "error: `pub` isn't allowed here",
            "error: `pub` isn't allowed here",
        ]
    );
    // Through a glob, a name is only found where it's visible.
    assert_eq!(
        messages(
            "mod a { pub mod b { pub(@super) fn s() {} pub fn p() {} } pub use b.*; }\nconst { a.p(); a.s(); }"
        ),
        ["error: cannot find `s` in module `a`"]
    );
}

#[test]
fn modules_and_use_in_blocks() {
    // A block's modules and imports are visible throughout it, in any order, and its `use`s
    // can go through its own modules and each other.
    assert_eq!(
        print_ok(
            "mod top { pub fn t(): u8 { 1 } }\n\
             fn f(): u8 { let x = g() + h() + t(); use inner.{g, h2 as h}; use top.*; mod inner { pub fn g(): u8 { @super.top.t() } pub use g as h2; } x }"
        ),
        "\
mod top@d1 {
    fn t@d2(): u8 {
        1
    }
}
fn f@d3(): u8 {
    let x@p0 = ((g@d5() + h@d5()) + t@d2());
    ();
    ();
    mod inner@d4 {
        fn g@d5(): u8 {
            t@d2()
        }
    }
    x@p0
}
"
    );
    // A module in a function sees the function's locals, so a function can make a generic
    // one, but not the items of its block, as it doesn't see those of the module around it.
    assert_eq!(
        messages("fn f() { let x = 1; fn helper() {} mod m { fn g() { x; helper(); } } x; }"),
        ["error: cannot find `helper` in this scope"]
    );
    // An item of the module around is reached with `@super`, which the error suggests.
    assert_eq!(
        helps("const X: u8 = 1;\nfn f(): module { mod { pub fn g(): u8 { X } } }"),
        ["write `@super.X`"]
    );
    print_ok("const X: u8 = 1;\nfn f(): module { mod { pub fn g(): u8 { @super.X } } }");
    assert_eq!(
        messages("fn f(y: u8) { use nowhere.x; use y as z; y; }"),
        [
            "error: unresolved import `y`",
            "error: unresolved import `nowhere.x`"
        ]
    );
}

/// Loads a package from in-memory `files`, the first being the root, and returns its
/// diagnostics' messages and the printed HIR.
fn load_package(files: &[(&str, &str)]) -> (Vec<String>, String) {
    let dcx = DiagCtxt::new();
    let mut source_map = crate::source_map::SourceMap::new();
    let mut read = crate::package::read_from(files);
    let mut loader = crate::package::Loader::new(&mut source_map, &dcx, &mut read);
    let ast = loader
        .load_package(std::path::Path::new(files[0].0))
        .unwrap();
    let hir = hir::lower(&ast, &[], &Default::default(), &dcx);
    let messages = dcx.take().iter().map(|d| d.msg.clone()).collect();
    (messages, hir::pretty::print(&hir))
}

#[test]
fn modules_in_files() {
    // The root's modules are beside it; a module's own are in a directory named after it.
    let (messages, hir) = load_package(&[
        (
            "src/main.oc",
            "mod net;\nmod a { pub mod b; }\nconst X = net.tcp.PORT + a.b.Y;",
        ),
        ("src/net.oc", "pub mod tcp;"),
        ("src/net/tcp.oc", "pub const PORT: u16 = 80;"),
        ("src/a/b.oc", "pub const Y: u16 = 1;"),
    ]);
    assert!(messages.is_empty(), "{messages:?}");
    assert!(hir.ends_with("const X@d7 = (PORT@d3 + Y@d6);\n"), "{hir}");

    // `net/mod.oc` instead of `net.oc`, and over it if both are there, with a warning. Its
    // modules are in `net/` too.
    let (messages, hir) = load_package(&[
        ("src/main.oc", "mod net;\nconst X = net.tcp.PORT + net.N;"),
        ("src/net/mod.oc", "pub mod tcp;\npub const N: u16 = 1;"),
        ("src/net.oc", "pub const N: u16 = 2;"),
        ("src/net/tcp/mod.oc", "pub const PORT: u16 = 80;"),
    ]);
    assert_eq!(messages, ["module `net` has two files"]);
    assert!(hir.contains("const N@d4: u16 = 1;"), "{hir}");
    assert!(hir.ends_with("const X@d5 = (PORT@d3 + N@d4);\n"), "{hir}");

    let (messages, _) = load_package(&[("main.oc", "mod gone;")]);
    assert_eq!(messages, ["couldn't read the file of module `gone`"]);
}

#[test]
fn extern_functions_are_visible_throughout() {
    assert_eq!(
        print_ok("fn main() { puts(\"hi\"); }\nextern \"C\" { fn puts(s: *u8): i32; }"),
        "\
fn main@d1() {
    puts@d2(\"hi\");
}
extern \"C\" fn puts@d2(s@p0: *u8): i32;
"
    );
}

#[test]
fn names_in_patterns_match_constants() {
    // A `const` is matched; anything else binds.
    let hir = print_ok("const EOF: u8 = 0;\nfn f(c: u8): bool { c is 10 | EOF }");
    assert!(hir.contains("(c@p0 is 10 | EOF@d1)"), "{hir}");
    // A `static` can't be, `mut` or not, nor through a path.
    assert_eq!(
        messages(
            "static mut COUNT: u32 = 0;\nfn f(n: u32): u32 { match n { COUNT => 1, _ => 0 } }"
        ),
        ["error: a pattern can't match the static `COUNT`"]
    );
    assert_eq!(
        messages(
            "mod m { pub static LIMIT: u32 = 3; }\nfn f(n: u32): u32 { match n { m.LIMIT => 1, _ => 0 } }"
        ),
        ["error: a pattern can't match the static `LIMIT`"]
    );
    // A name that looks like a constant, but binds, in a `match` or `is`; not in a parameter.
    assert_eq!(
        messages("fn f(n: u32, N: u32): u32 { match n { LIMT => LIMT + N } }"),
        ["warning: `LIMT` binds a new variable, which matches anything"]
    );
}

#[test]
fn const_fns() {
    assert_eq!(print_ok("const fn f() {}"), "const fn f@d1() {}\n");
    assert_eq!(
        messages("const fn f();"),
        ["error: a `const fn` needs a body"]
    );
}

/// Loads a program from in-memory `files`, the first being the root, with the sysroot at
/// `sys`, and returns its diagnostics' messages and the printed HIR.
fn load_program(files: &[(&str, &str)]) -> (Vec<String>, String) {
    let dcx = DiagCtxt::new();
    let mut source_map = crate::source_map::SourceMap::new();
    let mut read = crate::package::read_from(files);
    let mut loader = crate::package::Loader::new(&mut source_map, &dcx, &mut read);
    let program = loader
        .load_program(
            std::path::Path::new(files[0].0),
            std::path::Path::new("sys"),
        )
        .unwrap();
    let hir = hir::lower(&program.root, &program.deps(), &program.imports, &dcx);
    let messages = dcx.take().iter().map(|d| d.msg.clone()).collect();
    (messages, hir::pretty::print(&hir))
}

#[test]
fn packages_are_imported() {
    // From the sysroot by name, or by a path from the importing file. A package imported
    // twice, even by different paths, is one package.
    let (messages, hir) = load_program(&[
        (
            "app/main.oc",
            "const mem = @import(\"mem\");\npub const json = @import(\"../vendor/json\");\nuse mem.Cell;\nconst A = json.B + mem.N + @import(\"./../vendor/json/lib.oc\").B;",
        ),
        ("sys/core/lib.oc", ""),
        (
            "sys/mem/lib.oc",
            "pub const N = 1;\npub struct Cell { v: u8 }",
        ),
        (
            "vendor/json/lib.oc",
            "const mem = @import(\"mem\");\npub const B = mem.N + 1;",
        ),
    ]);
    assert!(messages.is_empty(), "{messages:?}");
    assert!(
        hir.contains("const A@d4 = ((B@d7 + N@d5) + B@d7);"),
        "{hir}"
    );
    // Only `core` is in scope everywhere: another package is reached through an import.
    let (messages, _) = load_program(&[
        (
            "main.oc",
            "const json = @import(\"./json\");\nconst A = mem.N;",
        ),
        ("sys/core/lib.oc", ""),
        ("json/lib.oc", "const X = core;"),
    ]);
    assert_eq!(messages, ["cannot find `mem` in this scope"]);
}

#[test]
fn imports_that_cant_be_loaded() {
    let (messages, _) = load_program(&[
        (
            "main.oc",
            "const a = @import(\"nope\");\nconst b = @import(\"../gone\");\nconst c = @import(\"a b\");",
        ),
        ("sys/core/lib.oc", ""),
    ]);
    assert_eq!(
        messages,
        [
            "can't find the sysroot's package `nope`",
            "can't find the package at `../gone`",
            "`a b` isn't a package"
        ]
    );
    let (messages, _) = load_program(&[
        ("main.oc", "const N = \"x\";\nconst a = @import(N);"),
        ("sys/core/lib.oc", ""),
    ]);
    assert_eq!(messages, ["`@import` takes a string written out"]);
}
