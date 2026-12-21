use crate::{diagnostics::Level, eval::tests::check_mir};

/// What `--mir` prints for `src`, which must compile without errors.
fn mir(src: &str) -> String {
    let (mir, diags) = check_mir(src);
    assert!(
        diags.iter().all(|d| d.level != Level::Error),
        "unexpected errors: {diags:#?}"
    );
    mir
}

/// The message of each error for `src`.
fn errors(src: &str) -> Vec<String> {
    check_mir(src)
        .1
        .into_iter()
        .filter(|d| d.level == Level::Error)
        .map(|d| d.msg)
        .collect()
}

#[test]
fn arithmetic_is_checked() {
    assert_eq!(
        mir("fn add(a: u32, b: u32): u32 { a + b }\n\
             fn div(a: i8, b: i8): i8 { a / b }\n\
             fn shl(a: u8, b: u8, c: u8): u8 { a << b << 3 }\n\
             fn get(xs: [4]u8, i: usize): u8 { xs[i] | xs[3] }"),
        "\
fn add(a@_1: u32, b@_2: u32): u32 {
    let _3: (u32, bool);

    bb0: {
        _3 = checked_add(copy _1, copy _2);
        assert(!move _3.1, \"attempt to compute `{} + {}`, which would overflow\", copy _1, copy _2) -> bb1;
    }

    bb1: {
        _0 = move _3.0;
        return;
    }
}

fn div(a@_1: i8, b@_2: i8): i8 {
    let _3: bool;
    let _4: bool;
    let _5: bool;
    let _6: bool;

    bb0: {
        _3 = eq(copy _2, const 0_i8);
        assert(!move _3, \"attempt to divide `{}` by zero\", copy _1) -> bb1;
    }

    bb1: {
        _4 = eq(copy _2, const -1_i8);
        _5 = eq(copy _1, const -128_i8);
        _6 = bit_and(move _4, move _5);
        assert(!move _6, \"attempt to compute `{} / {}`, which would overflow\", copy _1, copy _2) -> bb2;
    }

    bb2: {
        _0 = div(copy _1, copy _2);
        return;
    }
}

fn shl(a@_1: u8, b@_2: u8, c@_3: u8): u8 {
    let _4: u8;
    let _5: bool;

    bb0: {
        _5 = lt(copy _2, const 8_u8);
        assert(move _5, \"attempt to shift left by `{}`, which would overflow\", copy _2) -> bb1;
    }

    bb1: {
        _4 = shl(copy _1, copy _2);
        _0 = shl(move _4, const 3_u8);
        return;
    }
}

fn get(xs@_1: [4]u8, i@_2: usize): u8 {
    let _3: usize;
    let _4: bool;
    let _5: usize;

    bb0: {
        _3 = copy _2;
        _4 = lt(copy _3, const 4_usize);
        assert(move _4, \"index out of bounds: the length is {} but the index is {}\", const 4_usize, copy _3) -> bb1;
    }

    bb1: {
        _5 = const 3_usize;
        _0 = bit_or(copy _1[_3], copy _1[_5]);
        return;
    }
}
"
    );
}

#[test]
fn defer_runs_on_every_exit() {
    // The `return` takes `n` before the deferred code changes it; the block's end runs
    // the deferred code first.
    assert_eq!(
        mir("fn f(c: bool): u8 {\n\
                 let mut n: u8 = 0;\n\
                 {\n\
                     defer n = 1;\n\
                     if c { return n; }\n\
                 }\n\
                 n\n\
             }"),
        "\
fn f(c@_1: bool): u8 {
    let mut n@_2: u8;

    bb0: {
        storage_live(_2);
        _2 = const 0_u8;
        switch(copy _1) -> [0: bb2, otherwise: bb1];
    }

    bb1: {
        _0 = copy _2;
        _2 = const 1_u8;
        storage_dead(_2);
        goto -> bb3;
    }

    bb2: {
        _2 = const 1_u8;
        _0 = copy _2;
        storage_dead(_2);
        goto -> bb3;
    }

    bb3: {
        return;
    }
}
"
    );
}

#[test]
fn patterns_are_tests() {
    // A guard that fails ends the arm's bindings and goes on to the next arm; after the
    // last, nothing is left.
    assert_eq!(
        mir("enum E { A(u8), B }\n\
             fn g(e: E): u8 {\n\
                 match e {\n\
                     .A(x) if x > 1 => x,\n\
                     .A(_) | .B => 0,\n\
                 }\n\
             }"),
        "\
fn g(e@_1: E): u8 {
    let _2: u8;
    let x@_3: u8;
    let _4: bool;
    let _5: u8;
    let _6: u8;

    bb0: {
        _2 = discriminant(_1);
        switch(move _2) -> [0: bb1, otherwise: bb4];
    }

    bb1: {
        storage_live(_3);
        _3 = copy (_1 as A).0;
        _4 = gt(copy _3, const 1_u8);
        switch(move _4) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _0 = copy _3;
        storage_dead(_3);
        goto -> bb8;
    }

    bb3: {
        storage_dead(_3);
        goto -> bb4;
    }

    bb4: {
        _5 = discriminant(_1);
        switch(move _5) -> [0: bb7, otherwise: bb5];
    }

    bb5: {
        _6 = discriminant(_1);
        switch(move _6) -> [1: bb7, otherwise: bb6];
    }

    bb6: {
        unreachable;
    }

    bb7: {
        _0 = const 0_u8;
        goto -> bb8;
    }

    bb8: {
        return;
    }
}
"
    );
}

#[test]
fn loops_count() {
    // `for` over an array copies it, and counts along it; `let T = u8;` is gone, as `T`
    // is only known while compiling.
    assert_eq!(
        mir("fn h(xs: [4]u8): u8 {\n\
                 let T = u8;\n\
                 let mut last: T = 0;\n\
                 for x in xs { if x == 0 { break; } last = x; }\n\
                 last\n\
             }"),
        "\
fn h(xs@_1: [4]u8): u8 {
    let mut last@_2: u8;
    let _3: [4]u8;
    let _4: usize;
    let _5: bool;
    let x@_6: u8;
    let _7: bool;

    bb0: {
        storage_live(_2);
        _2 = const 0_u8;
        _3 = copy _1;
        _4 = const 0_usize;
        goto -> bb1;
    }

    bb1: {
        _5 = lt(copy _4, const 4_usize);
        switch(move _5) -> [0: bb4, otherwise: bb2];
    }

    bb2: {
        storage_live(_6);
        _6 = copy _3[_4];
        _7 = eq(copy _6, const 0_u8);
        switch(move _7) -> [0: bb5, otherwise: bb3];
    }

    bb3: {
        storage_dead(_6);
        goto -> bb4;
    }

    bb4: {
        _0 = copy _2;
        storage_dead(_2);
        return;
    }

    bb5: {
        _2 = copy _6;
        storage_dead(_6);
        _4 = add(copy _4, const 1_usize);
        goto -> bb1;
    }
}
"
    );
    // `..=` stops at its end rather than going past it, so `0..=255` as a `u8` doesn't
    // overflow; a range without an end checks each step.
    let closed = mir("fn f() { for i in 0..=255 { let x: u8 = i; } }");
    assert!(closed.contains(" = eq(copy _1, const 255_u8);"), "{closed}");
    assert!(!closed.contains("checked_add"), "{closed}");
    let open = mir("fn f() { for i in 0.. { let x: u8 = i; } }");
    assert!(open.contains("checked_add(copy _1, const 1_u8)"), "{open}");
}

#[test]
fn variables_have_values_where_used() {
    // Given a value on every path, or before each use, is fine.
    mir(
        "fn f(c: bool): u8 { let x: u8; if c { x = 1; } else { x = 2; } x }\n\
         fn g(c: bool): u8 { let x: u8; if c { x = 1; return x; } 0 }\n\
         fn h(c: bool): u8 { let x: u8; loop { if c { x = 3; break; } } x }\n\
         fn i(): u8 { let mut x: u8; x = 1; x = 2; x }",
    );
    assert_eq!(
        errors("fn f(): u8 { let x: u8; x }"),
        ["used binding `x` isn't initialized"]
    );
    assert_eq!(
        errors("fn f(c: bool): u8 { let x: u8; if c { x = 1; } x }"),
        ["used binding `x` is possibly-uninitialized"]
    );
    // Taking a reference is a use, and so is the code a `defer` runs on a path where the
    // value hasn't been given yet.
    assert_eq!(
        errors("fn f() { let x: u8; let r = &x; }"),
        ["used binding `x` isn't initialized"]
    );
    assert_eq!(
        errors(
            "fn take(x: u8) {}\nfn f(c: bool) { let x: u8; defer take(x); if c { return; } x = 1; }"
        ),
        ["used binding `x` isn't initialized"]
    );
    // Each variable is reported once.
    assert_eq!(
        errors("fn f(): u8 { let x: u8; x + x }"),
        ["used binding `x` isn't initialized"]
    );
}

#[test]
fn immutable_variables_are_given_one_value() {
    assert_eq!(
        errors("fn f(): u8 { let x: u8; x = 1; x = 2; x }"),
        ["cannot assign twice to immutable variable `x`"]
    );
    assert_eq!(
        errors("fn f(c: bool): u8 { let x: u8; if c { x = 1; } x = 2; x }"),
        ["cannot assign twice to immutable variable `x`"]
    );
    assert_eq!(
        errors("fn f() { let x: u8; loop { x = 1; } }"),
        ["cannot assign twice to immutable variable `x`"]
    );
    // A variable declared in the loop is a new one each time round.
    mir("fn f() { loop { let x: u8; x = 1; } }");
    assert_eq!(
        errors("struct P { x: u8, y: u8 }\nfn f(): P { let mut p: P; p.x = 1; p.y = 2; p }"),
        ["partially assigned binding `p` isn't fully initialized"]
    );
}

const MOVES: &str = "struct B { n: u8 }\n\
                     enum Opt { None, Some(B) }\n\
                     struct Two { a: B, b: B }\n\
                     fn take(b: B) {}\n";

#[test]
fn values_are_moved_unless_copy() {
    let out = mir(&format!(
        "{MOVES}struct C {{ n: u8 }}\nimpl Copy for C {{}}\n\
         fn f(b: B, c: C): (B, C, C) {{ (b, c, c) }}"
    ));
    assert!(out.contains("_0 = (move _1, copy _2, copy _2);"), "{out}");
    // Builtin types are `Copy`, references of both kinds included.
    mir(
        "fn f(r: &mut u8, p: *u8, x: (u8, [2]bool)): (&mut u8, &mut u8, *u8, *u8, (u8, [2]bool)) { (r, r, p, p, x) }\n\
         fn g(x: (u8, [2]bool)): (u8, [2]bool) { let y = x; x }",
    );
}

#[test]
fn moved_values_are_not_used() {
    let errors = |src: &str| errors(&format!("{MOVES}{src}"));
    // A part moved out can be given back, and the rest used meanwhile.
    assert_eq!(
        errors(
            "fn f(t: Two): Two { let mut t = t; take(t.a); let n = t.b.n; t.a = B { n: n }; t }\n\
             fn g(o: Opt): u8 { match o { .Some(b) if b.n > 3 => b.n, .Some(b) => b.n + 1, .None => 0 } }"
        ),
        [] as [&str; 0]
    );
    assert_eq!(
        errors("fn f(b: B): B { take(b); b }"),
        ["use of moved value: `b`"]
    );
    assert_eq!(
        errors("fn f(b: B) { take(b); let r = &b; }"),
        ["borrow of moved value: `b`"]
    );
    assert_eq!(
        errors("fn f(b: B) { loop { take(b); } }"),
        ["use of moved value: `b`"]
    );
    assert_eq!(
        errors("fn f(c: bool, b: B): B { if c { take(b); } b }"),
        ["use of moved value: `b`"]
    );
    assert_eq!(
        errors("fn f(t: Two): Two { take(t.a); t }"),
        ["use of partially moved value: `t`"]
    );
    assert_eq!(
        errors("fn f(o: Opt): Opt { match o { .Some(b) => take(b), .None => {} } o }"),
        ["use of partially moved value: `o`"]
    );
    assert_eq!(
        errors("fn f(t: Two) { let mut t = t; let u = t; t.a = B { n: 3 }; }"),
        ["assign to part of moved value: `t`"]
    );
    assert_eq!(
        errors("impl B { fn eat(self) {} }\nfn f(b: B) { b.eat(); b.eat(); }"),
        ["use of moved value: `b`"]
    );
}

#[test]
fn moves_out_of_what_isnt_owned() {
    let errors = |src: &str| errors(&format!("{MOVES}{src}"));
    assert_eq!(
        errors("fn f(r: &B): B { *r }"),
        ["cannot move out of a value behind a `&` reference"]
    );
    assert_eq!(
        errors("fn f(r: &mut Two): B { r.a }"),
        ["cannot move out of a value behind a `&mut` reference"]
    );
    assert_eq!(
        errors("fn f(p: *B): B { p->* }"),
        ["cannot move out of a value behind a pointer"]
    );
    assert_eq!(
        errors("fn f(xs: [2]B): B { xs[0] }"),
        ["cannot move out of an element of `[2]B`"]
    );
    assert_eq!(
        errors("static G: B = B { n: 1 };\nfn f(): B { G }"),
        ["cannot move out of static `G`"]
    );
    assert_eq!(
        errors(
            "struct D { b: B }\nimpl Drop for D { fn drop(&mut self) {} }\nfn f(d: D): B { d.b }"
        ),
        ["cannot move out of type `D`, which implements the `Drop` trait"]
    );
    assert_eq!(
        errors("fn f(xs: [2]B) { for x in xs {} }"),
        ["can't go over an array of `B` by value yet"]
    );
    assert_eq!(
        errors("fn f(xs: &[2]B): u8 { let mut n: u8 = 0; for x in xs { n += x.n; } n }"),
        [] as [&str; 0]
    );
}

const DROPS: &str = "struct R { n: u8 }\n\
                     impl Drop for R { fn drop(&mut self) {} }\n\
                     struct Two { a: R, b: R }\n\
                     enum E { A(R, R), B(u8) }\n\
                     fn make(): R { R { n: 1 } }\n\
                     fn take(r: R) {}\n";

/// The MIR of the functions in `src`, after [`DROPS`]'s.
fn drops_mir(src: &str) -> String {
    let out = mir(&format!("{DROPS}{src}"));
    let start = out.find("\nfn f").expect("`f` is printed") + 1;
    let end = out.find("\nfn drop(").expect("`drop` is printed");
    out[start..end].to_string()
}

#[test]
fn values_are_dropped_where_they_are() {
    // Dropped at the end of its scope, unless it was moved somewhere else.
    assert_eq!(
        drops_mir("fn f() { let r = make(); }\nfn f2() { let r = make(); take(r); }"),
        "\
fn f() {
    let r@_1: R;

    bb0: {
        storage_live(_1);
        _1 = make() -> bb1;
    }

    bb1: {
        _0 = const ();
        drop(_1) -> bb2;
    }

    bb2: {
        storage_dead(_1);
        return;
    }
}

fn f2() {
    let r@_1: R;
    let _2: ();

    bb0: {
        storage_live(_1);
        _1 = make() -> bb1;
    }

    bb1: {
        _2 = take(move _1) -> bb2;
    }

    bb2: {
        _0 = const ();
        storage_dead(_1);
        return;
    }
}
"
    );
}

#[test]
fn drop_flags_and_open_drops() {
    // Moved on one path only: a flag says whether to drop it. Moved out in part: the rest
    // is dropped.
    assert_eq!(
        drops_mir(
            "fn f(c: bool) { let r = make(); if c { take(r); } }\nfn f2(t: Two) { take(t.a); }"
        ),
        "\
fn f(c@_1: bool) {
    let r@_2: R;
    let _3: ();
    let _4: bool;

    bb0: {
        storage_live(_2);
        _4 = const false;
        _2 = make() -> bb1;
    }

    bb1: {
        _4 = const true;
        switch(copy _1) -> [0: bb4, otherwise: bb2];
    }

    bb2: {
        _4 = const false;
        _3 = take(move _2) -> bb3;
    }

    bb3: {
        _0 = const ();
        goto -> bb5;
    }

    bb4: {
        _0 = const ();
        goto -> bb5;
    }

    bb5: {
        switch(copy _4) -> [0: bb7, otherwise: bb6];
    }

    bb6: {
        drop(_2) -> bb7;
    }

    bb7: {
        storage_dead(_2);
        _4 = const false;
        return;
    }
}

fn f2(t@_1: Two) {
    let _2: ();

    bb0: {
        _2 = take(move _1.a) -> bb1;
    }

    bb1: {
        _0 = const ();
        drop(_1.b) -> bb2;
    }

    bb2: {
        storage_dead(_1);
        return;
    }
}
"
    );
    // A field that's only been read goes with the whole, whose `drop` runs.
    let out = drops_mir("fn f(c: bool, r: R) { let n = r.n; if c { take(r); } }");
    assert!(out.contains("drop(_2) -> "), "{out}");
    // An enum's open drop drops the fields of the variant it holds: here `.1` of `A`, and
    // `.0` too unless the arm moved it out.
    assert_eq!(
        drops_mir("fn f(e: E) { match e { .A(x, _) => take(x), .B(_) => {} } }"),
        "\
fn f(e@_1: E) {
    let _2: u8;
    let x@_3: R;
    let _4: u8;
    let _5: bool;
    let _6: u8;

    bb0: {
        _5 = const true;
        _2 = discriminant(_1);
        switch(move _2) -> [0: bb4, otherwise: bb1];
    }

    bb1: {
        _4 = discriminant(_1);
        switch(move _4) -> [1: bb3, otherwise: bb2];
    }

    bb2: {
        unreachable;
    }

    bb3: {
        _0 = const ();
        goto -> bb6;
    }

    bb4: {
        storage_live(_3);
        _3 = move (_1 as A).0;
        _5 = const false;
        _0 = take(move _3) -> bb5;
    }

    bb5: {
        storage_dead(_3);
        goto -> bb6;
    }

    bb6: {
        _6 = discriminant(_1);
        switch(move _6) -> [0: bb7, 1: bb10, otherwise: bb11];
    }

    bb7: {
        switch(copy _5) -> [0: bb9, otherwise: bb8];
    }

    bb8: {
        drop((_1 as A).0) -> bb9;
    }

    bb9: {
        drop((_1 as A).1) -> bb10;
    }

    bb10: {
        storage_dead(_1);
        _5 = const false;
        return;
    }

    bb11: {
        unreachable;
    }
}
"
    );
}

#[test]
fn assigning_and_temporaries_drop() {
    // Assigning over a value drops it first; a temporary is dropped at the end of its
    // statement.
    assert_eq!(
        drops_mir("fn f() { let mut r = make(); r = make(); }\nfn f2(): u8 { make().n }"),
        "\
fn f() {
    let mut r@_1: R;
    let _2: R;

    bb0: {
        storage_live(_1);
        _1 = make() -> bb1;
    }

    bb1: {
        _2 = make() -> bb2;
    }

    bb2: {
        drop(_1) -> bb3;
    }

    bb3: {
        _1 = move _2;
        storage_dead(_2);
        _0 = const ();
        drop(_1) -> bb4;
    }

    bb4: {
        storage_dead(_1);
        return;
    }
}

fn f2(): u8 {
    let _1: R;

    bb0: {
        _1 = make() -> bb1;
    }

    bb1: {
        _0 = copy _1.n;
        drop(_1) -> bb2;
    }

    bb2: {
        storage_dead(_1);
        return;
    }
}
"
    );
}

#[test]
fn copy_and_drop_impls_are_checked() {
    let errors = |src: &str| errors(&format!("{MOVES}{src}"));
    assert_eq!(
        errors("struct C { b: B }\nimpl Copy for C {}"),
        ["the trait `Copy` cannot be implemented for `C`"]
    );
    assert_eq!(
        errors("struct C { n: u8 }\nimpl Copy for C {}\nimpl Drop for C { fn drop(&mut self) {} }"),
        ["the trait `Copy` cannot be implemented for `C`"]
    );
    assert_eq!(
        errors("impl Drop for u8 { fn drop(&mut self) {} }"),
        ["the `Drop` trait may only be implemented for structs and enums"]
    );
    assert_eq!(
        errors("impl Copy for (B, B) {}"),
        ["the `Copy` trait may only be implemented for structs and enums"]
    );
}

#[test]
fn conditions_are_jumps() {
    // The body of the `if` is only reached from where the pattern matched, so `n` has a
    // value there.
    assert_eq!(
        mir("enum Opt { None, Some(u32) }\n\
             fn f(o: Opt): u32 { if o is .Some(n) && n > 1 { n } else { 0 } }\n\
             fn g(a: bool, b: bool): bool { !(a || b) && a }"),
        "\
fn f(o@_1: Opt): u32 {
    let _2: u8;
    let n@_3: u32;
    let _4: bool;

    bb0: {
        _2 = discriminant(_1);
        switch(move _2) -> [1: bb1, otherwise: bb3];
    }

    bb1: {
        storage_live(_3);
        _3 = copy (_1 as Some).0;
        _4 = gt(copy _3, const 1_u32);
        switch(move _4) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _0 = copy _3;
        goto -> bb4;
    }

    bb3: {
        _0 = const 0_u32;
        goto -> bb4;
    }

    bb4: {
        storage_dead(_3);
        return;
    }
}

fn g(a@_1: bool, b@_2: bool): bool {
    bb0: {
        switch(copy _1) -> [0: bb1, otherwise: bb4];
    }

    bb1: {
        switch(copy _2) -> [0: bb2, otherwise: bb4];
    }

    bb2: {
        switch(copy _1) -> [0: bb4, otherwise: bb3];
    }

    bb3: {
        _0 = const true;
        goto -> bb5;
    }

    bb4: {
        _0 = const false;
        goto -> bb5;
    }

    bb5: {
        return;
    }
}
"
    );
}

/// Each error for `src`: its message, then its labels and notes, indented.
fn errors_outlined(src: &str) -> Vec<String> {
    let mut out = vec![];
    for diag in check_mir(src)
        .1
        .into_iter()
        .filter(|d| d.level == Level::Error)
    {
        out.push(diag.msg);
        out.extend(
            diag.spans
                .into_iter()
                .filter_map(|s| s.label)
                .map(|l| format!("  label: {l}")),
        );
        out.extend(
            diag.children
                .into_iter()
                .map(|c| format!("  note: {}", c.msg)),
        );
    }
    out
}

#[test]
fn const_fns_can_run_while_compiling() {
    assert_eq!(
        errors(
            "const LIMIT: u32 = 10;\n\
             fn helper(x: u32): u32 { if x > LIMIT { LIMIT } else { x } }\n\
             const fn clamp(x: u32): u32 { helper(x) }\n\
             const fn fact(n: u32): u32 { if n == 0 { 1 } else { n * fact(n - 1) } }\n\
             const fn id<T>(x: T): T { x }\n\
             struct P { x: u8 }\n\
             impl P { const fn get(&self): u8 { self.x } }\n\
             fn main() { let a = id(clamp(3)); let b = P { x: 1 }.get(); }\n\
             const A = const { fact(5) };"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn const_fns_skip_what_only_runs_at_run_time() {
    // While compiling, `@is_constant(x)` is `true`: the other way isn't checked.
    let src = r#"extern "C" { fn abs(x: i32): i32; }
const fn mag(x: i32): i32 { if @is_constant(x) { if x < 0 { -x } else { x } } else { abs(x) } }
const M = mag(-4);"#;
    assert_eq!(errors(src), Vec::<String>::new());
    // The way taken while compiling is still checked.
    assert_eq!(
        errors(
            r#"extern "C" { fn abs(x: i32): i32; } const fn f(x: i32): i32 { if @is_constant(x) { abs(x) } else { x } }"#
        ),
        ["`f` is declared `const`, but can't run while compiling"]
    );
}

#[test]
fn const_fns_are_checked() {
    // Using a `static mut`, directly or through what's called.
    assert_eq!(
        errors_outlined("static mut COUNT: u32 = 0;\nconst fn get(): u32 { COUNT }"),
        [
            "`get` is declared `const`, but can't run while compiling",
            "  label: this uses the `static mut` `COUNT`",
            "  label: declared `const` here",
            "  note: while compiling, a `static mut` only has its first value: it changes at run time",
        ]
    );
    assert_eq!(
        errors_outlined(
            "static mut COUNT: u32 = 0;\n\
             const fn a(): u32 { b() }\n\
             fn b(): u32 { c() + 1 }\n\
             fn c(): u32 { COUNT = COUNT + 1; COUNT }"
        ),
        [
            "`a` is declared `const`, but can't run while compiling",
            "  label: this calls `b`, which can't run while compiling",
            "  label: declared `const` here",
            "  note: `b` calls `c` here",
            "  note: `c` uses the `static mut` `COUNT` here",
            "  note: while compiling, a `static mut` only has its first value: it changes at run time",
        ]
    );
    // Calling what has no body, or through a pointer.
    assert_eq!(
        errors_outlined(r#"extern "C" { fn putchar(c: i32): i32; } const fn f() { putchar(65); }"#),
        [
            "`f` is declared `const`, but can't run while compiling",
            "  label: this calls `putchar`, which has no body",
            "  label: declared `const` here",
            "  note: a function with no body, as one in an `extern` block, can only be called at run time",
        ]
    );
    assert_eq!(
        errors("const fn apply(f: fn(u8): u8, x: u8): u8 { f(x) }"),
        ["`apply` is declared `const`, but can't run while compiling"]
    );
    // A `drop` it runs counts too.
    assert_eq!(
        errors_outlined(
            "static mut DROPS: u32 = 0;\n\
             struct Guard { n: u8 }\n\
             impl core.ops.Drop for Guard { fn drop(&mut self) { DROPS = DROPS + 1; } }\n\
             const fn make(): u8 { let g = Guard { n: 1 }; g.n }"
        ),
        [
            "`make` is declared `const`, but can't run while compiling",
            "  label: this calls `drop`, which can't run while compiling",
            "  label: declared `const` here",
            "  note: `drop` uses the `static mut` `DROPS` here",
            "  note: while compiling, a `static mut` only has its first value: it changes at run time",
        ]
    );
    // A generic one is checked for each instance used.
    assert_eq!(
        errors_outlined(
            "static mut SEEN: u32 = 0;\n\
             trait Count { fn count(): u32; }\n\
             impl Count for u8 { fn count(): u32 { 1 } }\n\
             impl Count for u16 { fn count(): u32 { SEEN } }\n\
             const fn total<T: Count>(x: T): u32 { T.count() }\n\
             fn main() { let a: u8 = 1; let b: u16 = 2; total(a); total(b); }"
        ),
        [
            "`total` is declared `const`, but can't run while compiling",
            "  label: this calls `count`, which can't run while compiling",
            "  label: declared `const` here",
            "  note: `count` uses the `static mut` `SEEN` here",
            "  note: while compiling, a `static mut` only has its first value: it changes at run time",
            "  note: in `total.<u16>`",
        ]
    );
}

#[test]
fn ranges_only_in_for() {
    assert_eq!(
        errors("fn f(n: u32) { let r = 0..n; }"),
        ["a range only exists while compiling, except as what a `for` loop goes over"]
    );
    assert_eq!(
        errors("fn f() { for i in ..4 { } }"),
        ["can't go over a range without a start"]
    );
}
