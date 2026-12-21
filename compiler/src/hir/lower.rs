//! AST → HIR, resolving names on the way.
//!
//! # Scopes
//!
//! Names are looked up through a stack of [`Rib`]s, innermost first, then among the
//! primitive types (so a definition can shadow `u8`). A rib is pushed for each block, for a
//! definition's parameters, for `Self`, for the bindings of a match arm, and for the
//! condition of an `if` or `while` (whose `is` bindings are visible in its body).
//!
//! - A plain `let` binds its names when it is reached, after its initializer, so
//!   `let x = x + 1` uses the outer `x`.
//! - `const`s and `static`s, named definitions (`fn f() {}`, `struct S {}`, .., which are
//!   `const`s) and the functions of an `extern` block are visible throughout their block:
//!   they are registered before the block is lowered. A module's items are `const`s,
//!   `static`s and other definitions, never a `let`, which is only for locals.
//! - Uses of locals from an enclosing function inside a nested definition are allowed here.
//!   Whether the value is known at compile time (a `const` parameter, say) is for the
//!   evaluator to check.
//!
//! # Modules
//!
//! Before any body is lowered, every module's items are registered in its namespace (a
//! [`ModuleData`]), and then every `use` is resolved, repeatedly until no more resolve, since
//! one import can depend on another. So an item can be used from anywhere in the package,
//! whatever order the modules come in.
//!
//! A module's items see each other, and nothing of the module it's in: that takes `@super`
//! or `@root`. A module in a function does see the function's locals, so a function can
//! return a generic one: `fn Ring(const T: type): module { mod { .. T .. } }`. A private
//! item is visible in its module and the modules inside it; `pub` makes it visible
//! everywhere, and `pub(in path)` in the module `path`, which must contain it. A `use`
//! can't make an item more visible than it's declared. `a.b` where `a` names a module is
//! resolved here, to the item; where `a` is a module value, like `Ring(u8)`, it's left to
//! evaluation.
//!
//! # Labels
//!
//! `break` and `continue` are resolved to their loop or labeled block. A definition is a
//! barrier: a label outside a function can't be used inside it.

use std::collections::{HashMap, HashSet};

use crate::{
    ast::{self, Ident, Label, Mutability},
    diagnostics::{Diag, DiagCtxt, similar_name},
    hir::*,
    span::Span,
    symbol::{Symbol, sym},
};

/// Lowers a parsed package, and the packages it depends on, each given with its name.
/// Errors go to `dcx`; the HIR is complete either way, with [`Res::Err`] and
/// [`ExprKind::Err`] where something couldn't be resolved.
///
/// The main package's root is [`Hir::ROOT`]. Each dependency's root is a module named
/// after it, with no parent. `core`'s name is a path head everywhere: `core.ptr`, and the
/// public items of `core.prelude` are in scope everywhere, behind every other name but
/// the primitive types. Any other package is only reached through an `@import("..")`:
/// `imports` gives, by the span of each one's string, the index of its package in `deps`.
pub fn lower(
    stmts: &[ast::Stmt],
    deps: &[(&str, &[ast::Stmt])],
    imports: &HashMap<Span, usize>,
    dcx: &DiagCtxt,
) -> Hir {
    let mut cx = LoweringCtxt {
        hir: Hir::default(),
        dcx,
        ribs: vec![],
        labels: vec![],
        owner: Hir::ROOT,
        in_fn_body: false,
        in_defer: None,
        in_attr: false,
        predefined_exprs: HashMap::new(),
        predefined_fns: HashMap::new(),
        predefined_mods: HashMap::new(),
        locals: vec![],
        used: HashSet::new(),
        modules: HashMap::new(),
        imports: vec![],
        module: Hir::ROOT,
        packages: HashMap::new(),
        import_roots: HashMap::new(),
        prelude: None,
        enum_variants: HashMap::new(),
        statics: HashMap::new(),
        consts: HashSet::new(),
        type_defs: HashSet::new(),
        in_refutable_pat: false,
        pending_vis: vec![],
    };
    cx.lower_root(stmts, deps, imports);
    cx.warn_unused_locals();
    cx.hir.union = Some(cx.hir.defs.push(Def {
        name: Some(Ident {
            symbol: Symbol::new("union"),
            span: Span::DUMMY,
        }),
        parent: None,
        vis: Visibility::Public,
        attrs: vec![],
        span: Span::DUMMY,
        kind: DefKind::Enum(Enum {
            generics: vec![],
            repr: None,
            variants: vec![],
        }),
    }));
    cx.hir
}

struct LoweringCtxt<'a> {
    hir: Hir,
    dcx: &'a DiagCtxt,
    ribs: Vec<Rib>,
    /// Loops and labeled blocks that `break` and `continue` can target, innermost last.
    /// `None` is a definition boundary, which labels can't be used across.
    labels: Vec<Option<LabelScope>>,
    /// The definition being lowered: the parent of any definition found inside it.
    owner: DefId,
    /// Whether `return` is allowed here.
    in_fn_body: bool,
    /// Inside a `defer`: its span, and how many of `labels` are outside it, which `break`
    /// and `continue` can't go to.
    in_defer: Option<(Span, usize)>,
    /// Inside the arguments of an attribute, where bare words like `C` in `#[repr(C)]` are
    /// allowed to not resolve.
    in_attr: bool,
    /// Definitions registered before they're reached (see the module docs), by the address
    /// of their AST node.
    predefined_exprs: HashMap<*const ast::Expr, DefId>,
    predefined_fns: HashMap<*const ast::FnDef, DefId>,
    predefined_mods: HashMap<*const ast::ModDef, DefId>,
    /// Every local binding that should be warned about if it's never used.
    locals: Vec<PatId>,
    used: HashSet<PatId>,
    /// Each module's namespace.
    modules: HashMap<DefId, ModuleData>,
    imports: Vec<Import>,
    /// The module being lowered.
    module: DefId,
    /// The root modules of the packages whose names are path heads everywhere: `core`.
    packages: HashMap<Symbol, DefId>,
    /// The root module each `@import("..")` names, by the span of its string.
    import_roots: HashMap<Span, DefId>,
    /// `core.prelude`, if there is one.
    prelude: Option<DefId>,
    /// The variant names of each named enum, from its definition, for `use Option.Some`
    /// (imports are resolved before the enums are lowered).
    enum_variants: HashMap<DefId, Vec<Symbol>>,
    /// Whether each `static` is `static mut`. Patterns can't match either kind (patterns
    /// may be lowered before the static is).
    statics: HashMap<DefId, Mutability>,
    /// The `const`s that aren't definitions, which a lone name in a pattern matches.
    consts: HashSet<DefId>,
    /// The named structs and enums, which a lone name in a pattern matches too: the member
    /// of a union of that type.
    type_defs: HashSet<DefId>,
    /// Whether the pattern being lowered is a `match` arm's or an `is`'s.
    in_refutable_pat: bool,
    /// `pub(in path)`s not resolved yet: each one's module, path, and what it applies to.
    /// They're resolved once every module is collected, before the imports.
    pending_vis: Vec<(DefId, Vec<Ident>, Vec<VisTarget>)>,
}

/// One scope's names.
#[derive(Default)]
struct Rib {
    names: HashMap<Symbol, Binding>,
    /// For the scope of a module's items: the module, whose names are in its
    /// [`ModuleData`] rather than in `names`.
    module: Option<DefId>,
    /// Modules glob-imported into a block by `use a.*`.
    globs: Vec<DefId>,
}

/// The names a module defines and imports.
struct ModuleData {
    parent: Option<DefId>,
    names: HashMap<Symbol, ModuleName>,
    /// The module's glob imports (`use a.*`), as indices into `imports`.
    globs: Vec<usize>,
}

/// A name in a module's namespace. Its visibility is its definition's, or its import's.
struct ModuleName {
    kind: ModuleNameKind,
    span: Span,
    descr: &'static str,
}

/// What a `pub(in path)` applies to.
#[derive(Clone, Copy)]
enum VisTarget {
    Def(DefId),
    Import(usize),
}

enum ModuleNameKind {
    Item(Res),
    /// Imported by `use`: the index of the import.
    Import(usize),
}

/// One name or glob imported by a `use` among a module's items. `use a.{b, c.*}` is two.
/// (A `use` in a block is resolved on the spot instead: see `predeclare`.)
struct Import {
    /// The module the `use` is in.
    module: DefId,
    /// For a single import, the path to the item; for a glob, the path to the module.
    path: Vec<Ident>,
    kind: ImportKind,
    /// Where the names it brings in are visible.
    vis: Visibility,
    span: Span,
    state: ImportState,
}

#[derive(Clone, Copy)]
enum ImportKind {
    /// Imported under this name.
    Single(Ident),
    Glob,
}

#[derive(Clone, Copy, PartialEq)]
enum ImportState {
    Pending,
    /// What it imports: the item, or for a glob, the module.
    Done(Res),
    /// An error was reported.
    Failed,
}

/// The result of looking a name up in a module.
enum Lookup {
    Found(Res),
    /// It's there, but not visible from where it's looked up from: declared at this span,
    /// and visible only inside this module.
    Private(Span, DefId),
    /// It may be there, through an import that isn't resolved yet.
    Pending,
    NotFound,
    /// Two glob imports bring in different items by this name.
    Ambiguous,
}

#[derive(Clone, Copy)]
struct Binding {
    res: Res,
    /// Where the name was declared.
    span: Span,
    /// What it is, for "a function with a similar name exists".
    descr: &'static str,
}

struct LabelScope {
    label: Option<Label>,
    target: ExprId,
    is_loop: bool,
    used: bool,
}

/// The names bound by one pattern.
#[derive(Default)]
struct PatBindings {
    names: Vec<BoundName>,
}

struct BoundName {
    name: Ident,
    /// The binding uses resolve to.
    canonical: PatId,
    /// Every binding pattern for this name: more than one in an or-pattern.
    pats: Vec<PatId>,
}

impl PatBindings {
    fn get(&self, name: Symbol) -> Option<&BoundName> {
        self.names.iter().find(|b| b.name.symbol == name)
    }
}

fn stmt_expr(stmt: &ast::Stmt) -> &ast::Expr {
    match &stmt.kind {
        ast::StmtKind::Expr(e) | ast::StmtKind::Semi(e) => e,
    }
}

/// Splits `#[attrs] expr` into its attributes and the expression.
fn strip_attrs(e: &ast::Expr) -> (&[ast::Attribute], &ast::Expr) {
    match &e.kind {
        ast::ExprKind::Attributed(attrs, inner) => (attrs, inner),
        _ => (&[], e),
    }
}

/// A module item's `pub` or `pub(in path)`.
#[derive(Clone, Copy)]
struct PubSpec<'a> {
    span: Span,
    restriction: Option<&'a [Ident]>,
}

/// Splits a module item, `#[attrs] pub item`, into its attributes, its `pub` if it has
/// one, and the item.
fn item_parts(e: &ast::Expr) -> (&[ast::Attribute], Option<PubSpec<'_>>, &ast::Expr) {
    let (attrs, e) = strip_attrs(e);
    match &e.kind {
        ast::ExprKind::Pub(restriction, inner) => {
            let spec = PubSpec {
                span: Span::new(e.span.lo(), inner.span.lo()),
                restriction: restriction.as_deref(),
            };
            (attrs, Some(spec), inner)
        }
        _ => (attrs, None, e),
    }
}

/// `a.b.c` written out.
fn path_string(path: &[Ident]) -> String {
    path.iter()
        .map(|i| i.symbol.as_str())
        .collect::<Vec<_>>()
        .join(".")
}

/// How resolving a `use` path went.
enum PathResult {
    Done(Res),
    /// It depends on something not resolved yet.
    Pending,
    /// An error was reported.
    Failed,
}

/// Whether `e` is a definition: a function, struct, enum, trait, or impl.
fn is_def(e: &ast::Expr) -> bool {
    use ast::ExprKind as A;
    matches!(
        e.kind,
        A::Fn(_) | A::Struct(_) | A::Enum(_) | A::Trait(_) | A::Impl(_)
    )
}

fn def_name(e: &ast::Expr) -> Option<Ident> {
    use ast::ExprKind as A;
    match &e.kind {
        A::Fn(def) => def.name,
        A::Struct(def) => def.name,
        A::Enum(def) => def.name,
        A::Trait(def) => def.name,
        _ => None,
    }
}

fn def_descr(e: &ast::Expr) -> &'static str {
    use ast::ExprKind as A;
    match &e.kind {
        A::Fn(_) => "function",
        A::Struct(_) => "struct",
        A::Enum(_) => "enum",
        A::Trait(_) => "trait",
        A::Impl(_) => "impl",
        _ => "value",
    }
}

/// For `const NAME = <definition>`, the definition, which the `const` names rather than
/// holding as a value: as for a named definition (`fn f() {}`, which is sugar for this).
/// Not with a type, which makes it a constant of that type.
fn definition_const(c: &ast::ConstDef) -> Option<&ast::Expr> {
    let value = &*c.value;
    (c.ty.is_none()
        && c.generics.is_empty()
        && is_def(value)
        && !matches!(value.kind, ast::ExprKind::Impl(_)))
    .then_some(value)
}

/// The error for a `let` among a module's items, where only locals' `let`s go.
fn top_level_let(local: &ast::Local) -> Diag {
    let name = match local.pat.kind {
        ast::PatKind::Binding(_, name) => name.symbol.as_str(),
        _ => "NAME",
    };
    let mutable = matches!(local.pat.kind, ast::PatKind::Binding(Mutability::Mut, _));
    let diag = Diag::error("a `let` can't be among a module's items")
        .primary(local.span, "")
        .note("a `let` declares a local variable, which needs a function to be in");
    if mutable {
        diag.help(format!(
            "for a global that can change, write `static mut {name}`"
        ))
    } else {
        diag.help(format!(
            "for a constant, write `const {name}`; for a global with an address, `static {name}`"
        ))
    }
}

/// The span of the string in `@import("..")`, if `e` is one: what the package it names is
/// found by.
fn import_string(e: &ast::Expr) -> Option<Span> {
    let ast::ExprKind::Call(callee, args) = &e.kind else {
        return None;
    };
    match (&callee.kind, args.as_slice()) {
        (ast::ExprKind::Builtin(name), [arg]) if name.symbol.as_str() == "import" => {
            match &arg.kind {
                ast::ExprKind::Literal(lit) if matches!(lit.kind, ast::LiteralKind::Str(_)) => {
                    Some(lit.span)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// "a" or "an", for `descr`.
fn article(descr: &str) -> &'static str {
    if descr.starts_with(['a', 'e', 'i', 'o', 'u']) {
        "an"
    } else {
        "a"
    }
}

impl LoweringCtxt<'_> {
    // -----------------------------------------------------------------------------------------
    // The file
    // -----------------------------------------------------------------------------------------

    fn lower_root(
        &mut self,
        stmts: &[ast::Stmt],
        deps: &[(&str, &[ast::Stmt])],
        imports: &HashMap<Span, usize>,
    ) {
        let package_root = |this: &mut Self, name: Option<Ident>, stmts: &[ast::Stmt]| {
            let span = match (stmts.first(), stmts.last()) {
                (Some(first), Some(last)) => first.span.to(last.span),
                _ => Span::DUMMY,
            };
            this.hir.defs.push(Def {
                name,
                parent: None,
                vis: Visibility::Public,
                attrs: vec![],
                span,
                kind: DefKind::Mod { items: vec![] },
            })
        };
        // Every package's root, before any is collected, so that `@import`s can name them.
        // The main package's is first: it's `Hir::ROOT`.
        let root = package_root(self, None, stmts);
        debug_assert_eq!(root, Hir::ROOT);
        let dep_roots: Vec<DefId> = deps
            .iter()
            .map(|&(name, dep)| {
                package_root(
                    self,
                    Some(Ident {
                        symbol: Symbol::new(name),
                        span: Span::DUMMY,
                    }),
                    dep,
                )
            })
            .collect();
        self.import_roots = imports
            .iter()
            .map(|(&span, &i)| (span, dep_roots[i]))
            .collect();
        self.collect_module(root, None, stmts);
        let mut roots = vec![];
        for (&(name, dep), &id) in deps.iter().zip(&dep_roots) {
            self.collect_module(id, None, dep);
            if name == "core" {
                self.packages.insert(Symbol::new(name), id);
                self.hir.core = Some(id);
                if let Some(ModuleName {
                    kind: ModuleNameKind::Item(Res::Def(prelude)),
                    ..
                }) = self.modules[&id].names.get(&Symbol::new("prelude"))
                {
                    self.prelude = Some(*prelude);
                }
            }
            roots.push((id, dep));
        }

        self.resolve_imports();
        self.lower_module(root, stmts);
        for (id, dep) in roots {
            self.lower_module(id, dep);
        }
    }

    /// The root module of the package `module` is in.
    fn package_root(&self, module: DefId) -> DefId {
        let mut module = module;
        while let Some(parent) = self.modules[&module].parent {
            module = parent;
        }
        module
    }

    /// What `name` means when it's not in scope: a package, or an item of the prelude.
    fn lookup_outer(&self, name: Symbol) -> Lookup {
        if let Some(&root) = self.packages.get(&name) {
            return Lookup::Found(Res::Def(root));
        }
        match self.prelude {
            // Only its public items: it's looked into from outside.
            Some(prelude) => {
                match self.lookup_in_module(prelude, name, Hir::ROOT, None, &mut vec![]) {
                    Lookup::Private(..) => Lookup::NotFound,
                    found => found,
                }
            }
            None => Lookup::NotFound,
        }
    }

    /// Lowers the items of the module `id`, registered by `collect_module`.
    fn lower_module(&mut self, id: DefId, stmts: &[ast::Stmt]) {
        let outer = std::mem::replace(&mut self.module, id);
        self.ribs.push(Rib {
            module: Some(id),
            ..Rib::default()
        });
        let mut items = vec![];
        self.with_def(id, |this| {
            for stmt in stmts {
                this.lower_item(stmt_expr(stmt), &mut items);
            }
        });
        self.ribs.pop();
        self.module = outer;
        self.hir.defs[id].kind = DefKind::Mod { items };
    }

    /// Lowers one statement among a module's items, which must be a definition.
    fn lower_item(&mut self, e: &ast::Expr, items: &mut Vec<DefId>) {
        use ast::ExprKind as A;
        // Its visibility was set by `collect_module`.
        let (attrs, pub_spec, inner) = item_parts(e);
        let start = items.len();
        if let Some(PubSpec { span, .. }) = pub_spec
            && matches!(inner.kind, A::Impl(_) | A::Comptime(_))
        {
            let what = match inner.kind {
                A::Impl(_) => "an `impl`: its items are visible wherever its type is",
                _ => "a `const` block: it has no name",
            };
            self.dcx.emit(
                Diag::error("`pub` isn't allowed here")
                    .code("E0449")
                    .primary(span, "")
                    .note(format!("`pub` can't be applied to {what}")),
            );
        }
        match &inner.kind {
            A::Mod(m) => match self.predefined_mods.remove(&(m as *const _)) {
                Some(id) => {
                    self.lower_module(id, m.body.as_deref().unwrap_or_default());
                    items.push(id);
                }
                None => self.dcx.emit(
                    Diag::error("a module among a module's items needs a name")
                        .primary(m.span, "")
                        .help("give it one, `mod name { .. }`, or for a module value, `const name = mod { .. };`"),
                ),
            },
            // Resolved already, by `resolve_imports`.
            A::Use(_) => {}
            // Imported by `collect_module`.
            A::Const(c) if import_string(&c.value).is_some() => {}
            A::Const(_) | A::Static(_) => items.push(self.lower_named(inner)),
            // Reported by `collect_module`.
            A::Let(_) => {}
            _ if is_def(inner) => items.push(self.lower_def_expr(inner)),
            A::ExternBlock(abi, fns) => {
                for f in fns {
                    items.push(self.lower_extern_fn(f, *abi));
                }
            }
            A::Comptime(block) => {
                let id = self.alloc_def(None, inner.span);
                self.with_def(id, |this| {
                    let block = this.lower_block(block);
                    let body = this.mk(inner.span, ExprKind::Block(block, None));
                    this.hir.defs[id].kind = DefKind::Comptime { body };
                });
                items.push(id);
            }
            _ => self.dcx.emit(
                Diag::error("only definitions can appear at the top level of a module")
                    .primary(inner.span, "not a definition")
                    .help("to run code while compiling, put it in a `const { .. }` block"),
            ),
        }
        for i in start..items.len() {
            let attrs = self.lower_attrs(attrs);
            self.hir.defs[items[i]].attrs.extend(attrs);
        }
    }

    /// Registers `const NAME = ..` or `static NAME = ..`, whose name is visible throughout
    /// its block or module, before any of it is lowered. Gives the name, the definition, and
    /// a noun for it.
    fn predeclare_named(&mut self, e: &ast::Expr) -> (Ident, DefId, &'static str) {
        match &e.kind {
            ast::ExprKind::Const(c) => match definition_const(c) {
                Some(def) => {
                    let id = self.alloc_def(Some(c.name), def.span);
                    self.predefined_exprs.insert(def, id);
                    self.record_variants(id, def);
                    if matches!(def.kind, ast::ExprKind::Struct(_) | ast::ExprKind::Enum(_)) {
                        self.type_defs.insert(id);
                    }
                    (c.name, id, def_descr(def))
                }
                None => {
                    let id = self.alloc_def(Some(c.name), e.span);
                    self.predefined_exprs.insert(e, id);
                    if c.generics.is_empty() {
                        self.consts.insert(id);
                        (c.name, id, "constant")
                    } else {
                        (c.name, id, "alias")
                    }
                }
            },
            ast::ExprKind::Static(s) => {
                let id = self.alloc_def(Some(s.name), e.span);
                self.predefined_exprs.insert(e, id);
                self.statics.insert(id, s.mutability);
                (s.name, id, "static")
            }
            _ => unreachable!("not a `const` or `static`"),
        }
    }

    /// Lowers a `const` or `static`, registered by [`predeclare_named`](Self::predeclare_named)
    /// unless it's somewhere no name is visible from, such as a function's argument.
    fn lower_named(&mut self, e: &ast::Expr) -> DefId {
        if let ast::ExprKind::Const(c) = &e.kind
            && let Some(def) = definition_const(c)
        {
            return self.lower_def_expr(def);
        }
        let id = match self.predefined_exprs.remove(&(e as *const _)) {
            Some(id) => id,
            None => self.predeclare_named(e).1,
        };
        self.predefined_exprs.remove(&(e as *const _));
        self.with_def(id, |this| match &e.kind {
            ast::ExprKind::Const(c) if !c.generics.is_empty() => {
                this.ribs.push(Rib::default());
                let params = this.lower_params(&c.generics, true);
                let value = this.lower_expr(&c.value);
                this.ribs.pop();
                this.hir.defs[id].kind = DefKind::Alias { params, value };
            }
            ast::ExprKind::Const(c) => {
                let ty = c.ty.as_deref().map(|ty| this.lower_expr(ty));
                let value = this.lower_expr(&c.value);
                this.hir.defs[id].kind = DefKind::Const { ty, value };
            }
            ast::ExprKind::Static(s) => {
                let ty = s.ty.as_deref().map(|ty| this.lower_expr(ty));
                let init = this.lower_expr(&s.value);
                this.hir.defs[id].kind = DefKind::Global(Global {
                    mutability: s.mutability,
                    ty,
                    init,
                });
            }
            _ => unreachable!("not a `const` or `static`"),
        });
        id
    }

    /// Registers the items of the module `id`, and of the modules inside it, in their
    /// namespaces, and records their imports to be resolved.
    fn collect_module(&mut self, id: DefId, parent: Option<DefId>, stmts: &[ast::Stmt]) {
        self.modules.insert(
            id,
            ModuleData {
                parent,
                names: HashMap::new(),
                globs: vec![],
            },
        );
        let owner = std::mem::replace(&mut self.owner, id);
        for stmt in stmts {
            let (_, pub_spec, e) = item_parts(stmt_expr(stmt));
            // What the `pub` applies to.
            let mut targets = vec![];
            match &e.kind {
                // `const alloc = @import("alloc");`: the package's root module, imported.
                ast::ExprKind::Const(c) if let Some(string) = import_string(&c.value) => {
                    let index = self.imports.len();
                    let state = match self.import_roots.get(&string) {
                        Some(&root) => ImportState::Done(Res::Def(root)),
                        // Reported when it was loaded.
                        None => ImportState::Failed,
                    };
                    self.imports.push(Import {
                        module: id,
                        path: vec![c.name],
                        kind: ImportKind::Single(c.name),
                        vis: Visibility::Restricted(id),
                        span: c.span,
                        state,
                    });
                    self.declare_in_module(id, c.name, ModuleNameKind::Import(index), "package");
                    targets.push(VisTarget::Import(index));
                }
                ast::ExprKind::Const(_) | ast::ExprKind::Static(_) => {
                    let (name, id_, descr) = self.predeclare_named(e);
                    self.declare_in_module(id, name, ModuleNameKind::Item(Res::Def(id_)), descr);
                    targets.push(VisTarget::Def(id_));
                }
                ast::ExprKind::Let(local) => self.dcx.emit(top_level_let(local)),
                ast::ExprKind::ExternBlock(_, fns) => {
                    for f in fns {
                        if let Some(name) = f.name {
                            let id_ = self.alloc_def(Some(name), f.span);
                            self.predefined_fns.insert(f, id_);
                            self.declare_in_module(
                                id,
                                name,
                                ModuleNameKind::Item(Res::Def(id_)),
                                "function",
                            );
                            targets.push(VisTarget::Def(id_));
                        }
                    }
                }
                ast::ExprKind::Mod(m) => {
                    let Some(name) = m.name else { continue };
                    let child = self.alloc_def(Some(name), m.span);
                    self.hir.defs[child].kind = DefKind::Mod { items: vec![] };
                    self.predefined_mods.insert(m, child);
                    self.declare_in_module(
                        id,
                        name,
                        ModuleNameKind::Item(Res::Def(child)),
                        "module",
                    );
                    targets.push(VisTarget::Def(child));
                    self.collect_module(child, Some(id), m.body.as_deref().unwrap_or_default());
                }
                ast::ExprKind::Use(tree) => {
                    targets.extend(
                        self.collect_use(id, tree)
                            .into_iter()
                            .map(VisTarget::Import),
                    );
                }
                _ => {}
            }
            self.set_vis(id, pub_spec, targets);
        }
        self.owner = owner;
    }

    /// Records the imports of `use tree` in `module`, returning their indices.
    fn collect_use(&mut self, module: DefId, tree: &ast::UseTree) -> Vec<usize> {
        let mut flat = vec![];
        self.flatten_use(tree, &[], &mut flat);
        let mut indices = vec![];
        for (path, kind, span) in flat {
            let index = self.imports.len();
            self.imports.push(Import {
                module,
                path,
                kind,
                vis: Visibility::Restricted(module),
                span,
                state: ImportState::Pending,
            });
            match kind {
                ImportKind::Single(name) => {
                    self.declare_in_module(module, name, ModuleNameKind::Import(index), "import");
                }
                ImportKind::Glob => self
                    .modules
                    .get_mut(&module)
                    .expect("collected")
                    .globs
                    .push(index),
            }
            indices.push(index);
        }
        indices
    }

    /// Sets the visibility of the items or imports `targets` of `module`, from their `pub`.
    /// A `pub(in path)` is resolved later, by `resolve_visibilities`.
    fn set_vis(&mut self, module: DefId, spec: Option<PubSpec<'_>>, targets: Vec<VisTarget>) {
        let vis = match spec {
            None => Visibility::Restricted(module),
            Some(PubSpec {
                restriction: None, ..
            }) => Visibility::Public,
            Some(PubSpec {
                restriction: Some(path),
                ..
            }) => {
                if !targets.is_empty() {
                    self.pending_vis.push((module, path.to_vec(), targets));
                }
                return;
            }
        };
        for target in targets {
            self.apply_vis(target, vis);
        }
    }

    fn apply_vis(&mut self, target: VisTarget, vis: Visibility) {
        match target {
            VisTarget::Def(def) => self.hir.defs[def].vis = vis,
            VisTarget::Import(i) => self.imports[i].vis = vis,
        }
    }

    /// Resolves the paths of `pub(in path)`, which must name the module the item is in or
    /// one it's nested in. Only `@root`, `@super`, and the names of modules can be in it,
    /// not imports, so it needs no imports resolved. If it's wrong, the item is left `pub`,
    /// so uses of it aren't reported too.
    fn resolve_visibilities(&mut self) {
        for (module, path, targets) in std::mem::take(&mut self.pending_vis) {
            let vis = match self.resolve_vis_path(module, &path) {
                Some(scope) => Visibility::Restricted(scope),
                None => Visibility::Public,
            };
            for target in targets {
                self.apply_vis(target, vis);
            }
        }
    }

    /// The module that `pub(in path)` in `module` restricts to, reporting it if there isn't one.
    fn resolve_vis_path(&self, module: DefId, path: &[Ident]) -> Option<DefId> {
        let span = path[0].span.to(path[path.len() - 1].span);
        let fail = |label: String| {
            self.dcx.emit(
                Diag::error(format!(
                    "can't restrict visibility to `{}`",
                    path_string(path)
                ))
                .code("E0742")
                .primary(span, label)
                .help("write a path from `@root` or `@super` to a module this item is in"),
            );
            None
        };
        let mut scope = match path[0].symbol {
            sym::AtRoot => self.package_root(module),
            sym::AtSuper => match self.modules[&module].parent {
                Some(parent) => parent,
                None => return fail("there's no module above the root".to_string()),
            },
            _ => return fail("the path must start with `@root` or `@super`".to_string()),
        };
        for (k, &segment) in path.iter().enumerate().skip(1) {
            let before = path_string(&path[..k]);
            scope = match segment.symbol {
                sym::AtSuper if path[..k].iter().all(|s| s.symbol == sym::AtSuper) => {
                    match self.modules[&scope].parent {
                        Some(parent) => parent,
                        None => return fail("there's no module above the root".to_string()),
                    }
                }
                sym::AtRoot | sym::AtSuper => {
                    return fail(format!(
                        "`{}` can only come at the start of a path",
                        segment.symbol
                    ));
                }
                _ => match self.modules[&scope].names.get(&segment.symbol) {
                    Some(ModuleName {
                        kind: ModuleNameKind::Item(Res::Def(def)),
                        ..
                    }) if self.modules.contains_key(def) => *def,
                    _ => return fail(format!("no module `{}` in `{before}`", segment.symbol)),
                },
            };
        }
        if !self.is_module_within(module, scope) {
            return fail(format!(
                "{} doesn't contain this item",
                self.scope_name(scope)
            ));
        }
        Some(scope)
    }

    /// The visibility of a field or an impl's item, declared `vis` in the module being
    /// lowered. Every module is collected by then, so a `pub(in path)` resolves on the spot.
    fn lower_vis(&self, vis: Option<&ast::Vis>) -> Visibility {
        match vis {
            None => Visibility::Restricted(self.module),
            Some(ast::Vis {
                restriction: None, ..
            }) => Visibility::Public,
            Some(ast::Vis {
                restriction: Some(path),
                ..
            }) => match self.resolve_vis_path(self.module, path) {
                Some(scope) => Visibility::Restricted(scope),
                None => Visibility::Public,
            },
        }
    }

    /// Reports `vis` where nothing can have one, for the reason `why`.
    fn forbid_vis(&self, vis: Option<&ast::Vis>, why: &str) {
        if let Some(vis) = vis {
            self.dcx.emit(
                Diag::error("`pub` isn't allowed here")
                    .code("E0449")
                    .primary(vis.span, "")
                    .note(why.to_string()),
            );
        }
    }

    /// Whether something with the visibility `vis` can be named from the module `from`.
    fn is_visible(&self, vis: Visibility, from: DefId) -> bool {
        match vis {
            Visibility::Public => true,
            Visibility::Restricted(scope) => self.is_module_within(from, scope),
        }
    }

    /// The visibility of a name in a module's namespace.
    fn name_vis(&self, name: &ModuleName) -> Visibility {
        match name.kind {
            ModuleNameKind::Item(Res::Def(def)) => self.hir.defs[def].vis,
            ModuleNameKind::Item(_) => Visibility::Public,
            ModuleNameKind::Import(i) => self.imports[i].vis,
        }
    }

    /// The visibility of what `res` names, where it's declared.
    fn res_vis(&self, res: Res) -> Visibility {
        match res {
            Res::Def(def) | Res::Variant(def, _) => self.hir.defs[def].vis,
            _ => Visibility::Public,
        }
    }

    fn scope_name(&self, scope: DefId) -> String {
        self.hir.module_name(scope)
    }

    /// The imports of `tree`, nested in a tree whose path so far is `prefix`: each one's path,
    /// kind, and span.
    fn flatten_use(
        &self,
        tree: &ast::UseTree,
        prefix: &[Ident],
        out: &mut Vec<(Vec<Ident>, ImportKind, Span)>,
    ) {
        let mut path = prefix.to_vec();
        path.extend(&tree.prefix);
        let kind = match &tree.kind {
            ast::UseTreeKind::Nested(trees) => {
                for t in trees {
                    self.flatten_use(t, &path, out);
                }
                return;
            }
            ast::UseTreeKind::Glob => ImportKind::Glob,
            ast::UseTreeKind::Simple(rename) => {
                let last = *path.last().expect("a simple use tree ends in a name");
                let name = rename.unwrap_or(last);
                if matches!(name.symbol, sym::AtRoot | sym::AtSuper) {
                    self.dcx.emit(
                        Diag::error(format!("`{}` needs a name to be imported as", name.symbol))
                            .primary(name.span, "")
                            .help(format!(
                                "give it one, as in `use {} as parent`, or import an item in it: `use {}.item`",
                                name.symbol, name.symbol
                            )),
                    );
                    return;
                }
                ImportKind::Single(name)
            }
        };
        out.push((path, kind, tree.span));
    }

    /// Adds a name to a module's namespace, which must not have it already.
    fn declare_in_module(
        &mut self,
        module: DefId,
        name: Ident,
        kind: ModuleNameKind,
        descr: &'static str,
    ) {
        let names = &mut self.modules.get_mut(&module).expect("collected").names;
        if let Some(prev) = names.get(&name.symbol) {
            self.dcx.emit(
                Diag::error(format!(
                    "the name `{}` is defined multiple times",
                    name.symbol
                ))
                .code("E0428")
                .primary(name.span, format!("`{}` redefined here", name.symbol))
                .secondary(
                    prev.span,
                    format!("previous definition of `{}` here", name.symbol),
                )
                .note(format!(
                    "`{}` must be defined only once in this module",
                    name.symbol
                )),
            );
            return;
        }
        names.insert(
            name.symbol,
            ModuleName {
                kind,
                span: name.span,
                descr,
            },
        );
    }

    /// Registers the names in a block's `stmts` that are visible before they appear: named
    /// definitions, `extern` functions, modules, and what its `use`s import.
    fn predeclare(&mut self, stmts: &[ast::Stmt]) {
        let mut uses = vec![];
        for stmt in stmts {
            let (_, e) = strip_attrs(stmt_expr(stmt));
            match &e.kind {
                ast::ExprKind::Mod(m) => {
                    let Some(name) = m.name else { continue };
                    let id = self.alloc_def(Some(name), m.span);
                    self.hir.defs[id].kind = DefKind::Mod { items: vec![] };
                    self.predefined_mods.insert(m, id);
                    self.declare_item(name, Res::Def(id), "module");
                    // Its `@super` is the module the block is in.
                    self.collect_module(
                        id,
                        Some(self.module),
                        m.body.as_deref().unwrap_or_default(),
                    );
                }
                ast::ExprKind::Use(tree) => self.flatten_use(tree, &[], &mut uses),
                ast::ExprKind::Const(_) | ast::ExprKind::Static(_) => {
                    let (name, id, descr) = self.predeclare_named(e);
                    self.declare_item(name, Res::Def(id), descr);
                }
                ast::ExprKind::ExternBlock(_, fns) => {
                    for f in fns {
                        if let Some(name) = f.name {
                            let id = self.alloc_def(Some(name), f.span);
                            self.predefined_fns.insert(f, id);
                            self.declare_item(name, Res::Def(id), "function");
                        }
                    }
                }
                _ => {}
            }
        }
        if uses.is_empty() {
            return;
        }
        // The imports of the modules just collected, which the block's `use`s may go through.
        self.resolve_imports();
        // A block's `use`s can name what the others import, so they resolve in rounds too.
        // In the last, a name still not found is an error.
        let mut last_round = false;
        loop {
            let mut progress = false;
            let mut i = 0;
            while i < uses.len() {
                let (path, kind, span) = &uses[i];
                match self.resolve_use_path(
                    path,
                    *kind,
                    self.module,
                    None,
                    Some(!last_round),
                    *span,
                ) {
                    PathResult::Pending => {
                        i += 1;
                        continue;
                    }
                    PathResult::Done(res) => match *kind {
                        ImportKind::Single(name) => self.declare_item(name, res, "import"),
                        ImportKind::Glob => {
                            let module =
                                self.use_target(res).expect("checked by `resolve_use_path`");
                            self.ribs.last_mut().unwrap().globs.push(module);
                        }
                    },
                    PathResult::Failed => {}
                }
                uses.remove(i);
                progress = true;
            }
            if uses.is_empty() || (last_round && !progress) {
                break;
            }
            last_round = !progress;
        }
    }

    /// Declares a definition's name in the innermost scope, which must not have it already.
    fn declare_item(&mut self, name: Ident, res: Res, descr: &'static str) {
        let rib = self.ribs.last_mut().unwrap();
        if let Some(prev) = rib.names.get(&name.symbol) {
            self.dcx.emit(
                Diag::error(format!(
                    "the name `{}` is defined multiple times",
                    name.symbol
                ))
                .code("E0428")
                .primary(name.span, format!("`{}` redefined here", name.symbol))
                .secondary(
                    prev.span,
                    format!("previous definition of `{}` here", name.symbol),
                )
                .note(format!(
                    "`{}` must be defined only once in this block",
                    name.symbol
                )),
            );
            return;
        }
        rib.names.insert(
            name.symbol,
            Binding {
                res,
                span: name.span,
                descr,
            },
        );
    }

    // -----------------------------------------------------------------------------------------
    // Imports and module lookups
    // -----------------------------------------------------------------------------------------

    /// Resolves every import, in rounds, until a round resolves none. What's left then
    /// depends on itself.
    fn resolve_imports(&mut self) {
        self.resolve_visibilities();
        loop {
            let mut progress = false;
            for i in 0..self.imports.len() {
                if self.imports[i].state == ImportState::Pending
                    && let Some(state) = self.try_resolve_import(i)
                {
                    self.imports[i].state = state;
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        for import in &mut self.imports {
            if import.state == ImportState::Pending {
                self.dcx.emit(
                    Diag::error(format!("unresolved import `{}`", path_string(&import.path)))
                        .code("E0432")
                        .primary(import.span, "")
                        .note("it depends on itself, through other imports"),
                );
                import.state = ImportState::Failed;
            }
        }
    }

    /// What import `i` imports, or `None` if that depends on imports not yet resolved.
    /// Errors are reported, as `Failed`.
    fn try_resolve_import(&mut self, i: usize) -> Option<ImportState> {
        let import = &self.imports[i];
        let (module, kind, span, path) =
            (import.module, import.kind, import.span, import.path.clone());
        match self.resolve_use_path(&path, kind, module, Some(i), None, span) {
            PathResult::Done(res) => {
                if let ImportKind::Single(name) = kind {
                    self.check_reexport(i, name, res);
                }
                Some(ImportState::Done(res))
            }
            PathResult::Pending => None,
            PathResult::Failed => Some(ImportState::Failed),
        }
    }

    /// Reports import `i`, of `res` as `name`, if it makes `res` visible where it isn't:
    /// `pub use` of a private item, say. (A glob needs no check: through one, a name is only
    /// found by those who could name it where it's declared.)
    fn check_reexport(&self, i: usize, name: Ident, res: Res) {
        let Visibility::Restricted(scope) = self.res_vis(res) else {
            return;
        };
        let import = &self.imports[i];
        let within = match import.vis {
            Visibility::Public => false,
            Visibility::Restricted(s) => self.is_module_within(s, scope),
        };
        if within {
            return;
        }
        let (what, decl) = match res {
            Res::Def(def) | Res::Variant(def, _) => {
                let d = &self.hir.defs[def];
                (
                    d.name.map_or(name.symbol, |n| n.symbol),
                    d.name.map_or(d.span, |n| n.span),
                )
            }
            _ => (name.symbol, import.span),
        };
        let wider = match import.vis {
            Visibility::Public => "everywhere".to_string(),
            Visibility::Restricted(s) => format!("in {}", self.scope_name(s)),
        };
        self.dcx.emit(
            Diag::error(format!(
                "`{what}` can't be re-exported more widely than it's visible"
            ))
            .code("E0364")
            .primary(import.span, format!("this makes it visible {wider}"))
            .secondary(
                decl,
                format!("`{what}` is only visible in {}", self.scope_name(scope)),
            )
            .help("make it more visible where it's declared, or this `use` less"),
        );
    }

    /// Resolves the path of a `use` in `module`. Its first name is looked up among the
    /// module's names, or for a `use` in a block, in the block's scope: then `in_block` says
    /// whether a name not found there yet may still turn up (`Some(true)`, while the block's
    /// other `use`s are resolving) or not. `exclude` is the import being resolved, which
    /// can't find itself.
    fn resolve_use_path(
        &self,
        path: &[Ident],
        kind: ImportKind,
        module: DefId,
        exclude: Option<usize>,
        in_block: Option<bool>,
        span: Span,
    ) -> PathResult {
        let fail = |label: String| {
            self.dcx.emit(
                Diag::error(format!("unresolved import `{}`", path_string(path)))
                    .code("E0432")
                    .primary(span, label),
            );
            PathResult::Failed
        };
        let parent = |m: DefId| match self.modules[&m].parent {
            Some(parent) => Ok(Res::Def(parent)),
            None => Err(fail("there's no module above the root".to_string())),
        };

        let Some((&head, rest)) = path.split_first() else {
            return fail("a glob needs a module: `use module.*`".to_string());
        };
        let mut res = match head.symbol {
            sym::AtRoot => Res::Def(self.package_root(module)),
            sym::AtSuper => match parent(module) {
                Ok(res) => res,
                Err(failed) => return failed,
            },
            _ => {
                let found = match in_block {
                    Some(_) => self
                        .lookup_scope(head.symbol)
                        .map(|res| res.map(Lookup::Found).unwrap_or(Lookup::NotFound)),
                    None => Ok(self.lookup_in_module(
                        module,
                        head.symbol,
                        module,
                        exclude,
                        &mut vec![],
                    )),
                };
                match found {
                    Ok(Lookup::Found(Res::Local(_))) => {
                        return fail(format!(
                            "`{}` is a local variable, which can't be imported",
                            head.symbol
                        ));
                    }
                    Ok(Lookup::Found(res)) => res,
                    Ok(Lookup::Pending) => return PathResult::Pending,
                    Err(()) | Ok(Lookup::Ambiguous) => {
                        return fail(format!("`{}` is ambiguous", head.symbol));
                    }
                    Ok(Lookup::NotFound | Lookup::Private(..)) => match self
                        .lookup_outer(head.symbol)
                    {
                        Lookup::Found(res) => res,
                        Lookup::Pending => return PathResult::Pending,
                        Lookup::Ambiguous => {
                            return fail(format!("`{}` is ambiguous", head.symbol));
                        }
                        Lookup::NotFound | Lookup::Private(..) => {
                            match PrimTy::from_name(head.symbol.as_str()) {
                                Some(prim) => Res::Prim(prim),
                                None if in_block == Some(true) => return PathResult::Pending,
                                None => return fail(format!("no `{}` in this scope", head.symbol)),
                            }
                        }
                    },
                }
            }
        };
        for (k, &segment) in rest.iter().enumerate() {
            let before = path_string(&path[..=k]);
            let Some(m) = self.use_target(res) else {
                if res == Res::Err {
                    return PathResult::Failed;
                }
                return fail(format!("`{before}` isn't a module or enum"));
            };
            match segment.symbol {
                // `@super.@super`
                sym::AtSuper if path[..=k].iter().all(|s| s.symbol == sym::AtSuper) => {
                    match parent(m) {
                        Ok(r) => res = r,
                        Err(failed) => return failed,
                    }
                    continue;
                }
                sym::AtRoot | sym::AtSuper => {
                    return fail(format!(
                        "`{}` can only come at the start of a path",
                        segment.symbol
                    ));
                }
                _ => {}
            }
            res = match self.lookup_in_module(m, segment.symbol, module, exclude, &mut vec![]) {
                Lookup::Found(res) => res,
                Lookup::Pending => return PathResult::Pending,
                Lookup::NotFound => return fail(format!("no `{}` in `{before}`", segment.symbol)),
                Lookup::Ambiguous => {
                    return fail(format!("`{}` is ambiguous in `{before}`", segment.symbol));
                }
                Lookup::Private(decl, scope) => {
                    self.report_private(segment, decl, scope);
                    return PathResult::Failed;
                }
            };
        }
        if let ImportKind::Glob = kind
            && self.use_target(res).is_none()
        {
            return fail(format!(
                "`{}` isn't a module or enum, so `*` has nothing to import",
                path_string(path)
            ));
        }
        PathResult::Done(res)
    }

    /// Looks `name` up among the items and imports of `module`, as seen from the module
    /// `from`: private ones are visible only from `module` and the modules inside it.
    /// `exclude` is an import to pass over: the one being resolved, which can't name itself.
    fn lookup_in_module(
        &self,
        module: DefId,
        name: Symbol,
        from: DefId,
        exclude: Option<usize>,
        visiting: &mut Vec<DefId>,
    ) -> Lookup {
        if visiting.contains(&module) {
            return Lookup::NotFound;
        }
        // An enum's variants, which are as visible as it is.
        if let Some(variants) = self.enum_variants.get(&module) {
            return match variants.iter().position(|&v| v == name) {
                Some(index) => Lookup::Found(Res::Variant(module, index as u32)),
                None => Lookup::NotFound,
            };
        }
        let data = &self.modules[&module];
        if let Some(entry) = data.names.get(&name) {
            let res = match entry.kind {
                ModuleNameKind::Item(res) => Some(res),
                ModuleNameKind::Import(i) if Some(i) == exclude => None,
                ModuleNameKind::Import(i) => match self.imports[i].state {
                    ImportState::Pending => return Lookup::Pending,
                    ImportState::Failed => Some(Res::Err),
                    ImportState::Done(res) => Some(res),
                },
            };
            if let Some(res) = res {
                return match self.name_vis(entry) {
                    Visibility::Restricted(scope) if !self.is_module_within(from, scope) => {
                        Lookup::Private(entry.span, scope)
                    }
                    _ => Lookup::Found(res),
                };
            }
        }
        // Then the glob imports, which a name of the module's own shadows.
        visiting.push(module);
        let mut found = None;
        let mut pending = false;
        for &g in &data.globs {
            let glob = &self.imports[g];
            if Some(g) == exclude || !self.is_visible(glob.vis, from) {
                continue;
            }
            match glob.state {
                ImportState::Pending => pending = true,
                ImportState::Done(Res::Def(target)) => {
                    match self.lookup_in_module(target, name, from, exclude, visiting) {
                        Lookup::Found(res) => {
                            if found.is_some_and(|f| f != res) {
                                visiting.pop();
                                return Lookup::Ambiguous;
                            }
                            found = Some(res);
                        }
                        Lookup::Pending => pending = true,
                        Lookup::Ambiguous => {
                            visiting.pop();
                            return Lookup::Ambiguous;
                        }
                        // A glob brings in only what it can see.
                        Lookup::Private(..) | Lookup::NotFound => {}
                    }
                }
                _ => {}
            }
        }
        visiting.pop();
        match found {
            Some(res) => Lookup::Found(res),
            None if pending => Lookup::Pending,
            None => Lookup::NotFound,
        }
    }

    /// Whether `inner` is the module `outer` or inside it.
    fn is_module_within(&self, inner: DefId, outer: DefId) -> bool {
        let mut module = Some(inner);
        while let Some(m) = module {
            if m == outer {
                return true;
            }
            module = self.modules[&m].parent;
        }
        false
    }

    fn is_module(&self, res: Res) -> Option<DefId> {
        match res {
            Res::Def(def) if self.modules.contains_key(&def) => Some(def),
            _ => None,
        }
    }

    /// What a `use` path can go through: a module, or an enum, whose variants it can import.
    fn use_target(&self, res: Res) -> Option<DefId> {
        match res {
            Res::Def(def) if self.enum_variants.contains_key(&def) => Some(def),
            _ => self.is_module(res),
        }
    }

    /// Records the variants of `init`, the definition `id`, if it's an enum.
    fn record_variants(&mut self, id: DefId, init: &ast::Expr) {
        if let ast::ExprKind::Enum(def) = &init.kind {
            self.enum_variants
                .insert(id, def.variants.iter().map(|v| v.name.symbol).collect());
        }
    }

    /// `module.name`, from the module being lowered, reporting it if it isn't there or
    /// isn't visible.
    fn resolve_in_module(&mut self, module: DefId, name: Ident) -> Res {
        match self.lookup_in_module(module, name.symbol, self.module, None, &mut vec![]) {
            Lookup::Found(res) => res,
            Lookup::Private(decl, scope) => {
                self.report_private(name, decl, scope);
                Res::Err
            }
            Lookup::Ambiguous => {
                self.report_ambiguous(name);
                Res::Err
            }
            Lookup::NotFound | Lookup::Pending => {
                let module_name = match module {
                    Hir::ROOT => "the root module".to_string(),
                    _ => format!("module `{}`", self.hir.def_path(module)),
                };
                let mut diag =
                    Diag::error(format!("cannot find `{}` in {module_name}", name.symbol))
                        .code("E0425")
                        .primary(name.span, format!("not found in {module_name}"));
                let visible: Vec<(&'static str, &'static str)> = self.modules[&module]
                    .names
                    .iter()
                    .filter(|(_, n)| self.is_visible(self.name_vis(n), self.module))
                    .map(|(sym, n)| (sym.as_str(), n.descr))
                    .collect();
                if let Some(best) =
                    similar_name(name.symbol.as_str(), visible.iter().map(|&(c, _)| c))
                    && let Some(&(candidate, descr)) = visible.iter().find(|&&(c, _)| c == best)
                {
                    diag = diag.help(format!(
                        "{} {descr} with a similar name exists: `{candidate}`",
                        article(descr)
                    ));
                }
                self.dcx.emit(diag);
                Res::Err
            }
        }
    }

    /// Reports `name`, declared at `decl`, as not visible here: only in `scope`.
    fn report_private(&self, name: Ident, decl: Span, scope: DefId) {
        self.dcx.emit(
            Diag::error(format!("`{}` is private", name.symbol))
                .code("E0603")
                .primary(name.span, "private item")
                .secondary(decl, format!("`{}` is declared here", name.symbol))
                .note(format!("it's only visible in {}", self.scope_name(scope)))
                .help("to use it here, declare it `pub`, or `pub(in path)` with a path to a module this is in"),
        );
    }

    fn report_ambiguous(&self, name: Ident) {
        self.dcx.emit(
            Diag::error(format!("`{}` is ambiguous", name.symbol))
                .code("E0659")
                .primary(name.span, "ambiguous name")
                .note(format!(
                    "more than one glob import brings in a different `{}`",
                    name.symbol
                ))
                .help("import the one you mean by name, or write its path"),
        );
    }

    // -----------------------------------------------------------------------------------------
    // Definitions
    // -----------------------------------------------------------------------------------------

    fn alloc_def(&mut self, name: Option<Ident>, span: Span) -> DefId {
        self.hir.defs.push(Def {
            name,
            parent: Some(self.owner),
            // A module item's is set by `collect_module`.
            vis: Visibility::Public,
            attrs: vec![],
            span,
            kind: DefKind::Pending,
        })
    }

    /// Runs `f` to lower the contents of the definition `id`.
    fn with_def<R>(&mut self, id: DefId, f: impl FnOnce(&mut Self) -> R) -> R {
        let owner = std::mem::replace(&mut self.owner, id);
        let in_fn_body = std::mem::replace(&mut self.in_fn_body, false);
        let in_defer = self.in_defer.take();
        self.labels.push(None);
        let result = f(self);
        self.labels.pop();
        self.owner = owner;
        self.in_fn_body = in_fn_body;
        self.in_defer = in_defer;
        result
    }

    /// Lowers a function, struct, enum, trait, or impl expression to its definition.
    fn lower_def_expr(&mut self, e: &ast::Expr) -> DefId {
        use ast::ExprKind as A;
        let id = match self.predefined_exprs.remove(&(e as *const _)) {
            Some(id) => id,
            None => self.alloc_def(def_name(e), e.span),
        };
        match &e.kind {
            A::Fn(def) => self.lower_fn(id, def, None),
            A::Struct(def) => self.lower_struct(id, def),
            A::Enum(def) => self.lower_enum(id, def),
            A::Trait(def) => self.lower_trait(id, def),
            A::Impl(def) => self.lower_impl(id, def),
            _ => unreachable!("not a definition"),
        }
        id
    }

    fn lower_extern_fn(&mut self, f: &ast::FnDef, abi: Option<ast::Abi>) -> DefId {
        let id = match self.predefined_fns.remove(&(f as *const _)) {
            Some(id) => id,
            None => self.alloc_def(f.name, f.span),
        };
        self.lower_fn(id, f, abi);
        id
    }

    fn lower_fn(&mut self, id: DefId, f: &ast::FnDef, outer_abi: Option<ast::Abi>) {
        self.with_def(id, |this| {
            this.ribs.push(Rib::default());
            let generics = this.lower_params(&f.generics, f.body.is_some());
            let params = this.lower_params(&f.params, f.body.is_some());
            let ret = f.ret.as_deref().map(|ret| this.lower_expr(ret));
            let where_clause = this.lower_where(&f.where_clause);
            let body = f.body.as_ref().map(|body| {
                this.in_fn_body = true;
                let block = this.lower_block(body);
                this.in_fn_body = false;
                this.mk(body.span, ExprKind::Block(block, None))
            });
            this.ribs.pop();
            if let Some(constness) = f.constness
                && f.body.is_none()
            {
                this.dcx.emit(
                    Diag::error("a `const fn` needs a body")
                        .primary(constness, "")
                        .note("`const` promises that its code can run while compiling"),
                );
            }
            this.hir.defs[id].kind = DefKind::Fn(Fn {
                abi: f.abi.or(outer_abi),
                constness: f.constness,
                generics,
                params,
                ret,
                where_clause,
                body,
            });
        });
    }

    /// Lowers parameters into the innermost rib, each type seeing the parameters before it.
    /// Unused parameters are warned about only if `warn_unused`: a declaration without a
    /// body can't use them.
    fn lower_params(&mut self, params: &[ast::FnParam], warn_unused: bool) -> Vec<Param> {
        let mut seen: HashMap<Symbol, Span> = HashMap::new();
        params
            .iter()
            .map(|param| {
                let ty = self.lower_expr(&param.ty);
                // Before the parameter is in scope: it can use the ones before it.
                let default = param.default.as_deref().map(|d| self.lower_expr(d));
                let pat = match &param.pat {
                    // A pattern other than a plain name: each name in it is a parameter.
                    Some(pat) if !matches!(pat.kind, ast::PatKind::Binding(..)) => {
                        let mut bindings = PatBindings::default();
                        let id = self.lower_pat(pat, &mut bindings);
                        for bound in bindings.names {
                            let name = bound.name;
                            if let Some(&prev) = seen.get(&name.symbol) {
                                self.dcx.emit(
                                    Diag::error(format!(
                                        "identifier `{}` is bound more than once in this parameter list",
                                        name.symbol
                                    ))
                                    .code("E0415")
                                    .primary(name.span, "used as parameter more than once")
                                    .secondary(prev, "first used here"),
                                );
                                continue;
                            }
                            seen.insert(name.symbol, name.span);
                            self.bind_local(name, bound.canonical, "parameter");
                            if warn_unused {
                                self.locals.push(bound.canonical);
                            }
                        }
                        id
                    }
                    Some(pat) => {
                        let ast::PatKind::Binding(mutability, name) = pat.kind else {
                            unreachable!("matched above");
                        };
                        let pat = self.alloc_binding(mutability, name);
                        if let Some(&prev) = seen.get(&name.symbol) {
                            self.dcx.emit(
                                Diag::error(format!(
                                    "identifier `{}` is bound more than once in this parameter list",
                                    name.symbol
                                ))
                                .code("E0415")
                                .primary(name.span, "used as parameter more than once")
                                .secondary(prev, "first used here"),
                            );
                            // Uses keep going to the first one.
                            return Param {
                                is_const: param.is_const,
                                pat,
                                ty,
                                default,
                                span: param.span,
                            };
                        }
                        seen.insert(name.symbol, name.span);
                        self.bind_local(name, pat, "parameter");
                        if warn_unused {
                            self.locals.push(pat);
                        }
                        pat
                    }
                    None => self.hir.pats.push(Pat {
                        span: param.span,
                        kind: PatKind::Wild,
                    }),
                };
                Param {
                    is_const: param.is_const,
                    pat,
                    ty,
                    default,
                    span: param.span,
                }
            })
            .collect()
    }

    fn lower_where(&mut self, preds: &[ast::WherePredicate]) -> Vec<WherePredicate> {
        preds
            .iter()
            .map(|pred| WherePredicate {
                kind: match &pred.kind {
                    ast::WherePredicateKind::Bound(ty, bounds) => WherePredicateKind::Bound(
                        self.lower_expr(ty),
                        bounds.iter().map(|b| self.lower_expr(b)).collect(),
                    ),
                    ast::WherePredicateKind::Cond(cond) => {
                        WherePredicateKind::Cond(self.lower_expr(cond))
                    }
                },
                span: pred.span,
            })
            .collect()
    }

    /// Pushes a rib where `Self` is `id`.
    fn push_self_rib(&mut self, id: DefId) {
        let mut rib = Rib::default();
        rib.names.insert(
            sym::SelfTy,
            Binding {
                res: Res::SelfTy(id),
                span: self.hir.defs[id].span,
                descr: "self type",
            },
        );
        self.ribs.push(rib);
    }

    fn lower_struct(&mut self, id: DefId, def: &ast::StructDef) {
        self.with_def(id, |this| {
            this.push_self_rib(id);
            this.ribs.push(Rib::default());
            let generics = this.lower_params(&def.generics, true);
            let fields = this.lower_fields(&def.fields, None);
            this.ribs.pop();
            this.ribs.pop();
            this.hir.defs[id].kind = DefKind::Struct(Struct {
                generics,
                fields,
                tuple: def.tuple,
            });
        });
    }

    /// A struct's fields, or with `fixed_vis` an enum variant's, which can't be `pub`: they
    /// have the enum's visibility, which `fixed_vis` says why.
    fn lower_fields(&mut self, fields: &[ast::FieldDef], fixed_vis: Option<&str>) -> Vec<Field> {
        let mut seen: HashMap<Symbol, Span> = HashMap::new();
        fields
            .iter()
            .map(|field| {
                if let Some(&prev) = seen.get(&field.name.symbol) {
                    let name = field.name.symbol;
                    self.dcx.emit(
                        Diag::error(format!("field `{name}` is already declared"))
                            .code("E0124")
                            .primary(field.name.span, "field already declared")
                            .secondary(prev, format!("`{name}` first declared here")),
                    );
                }
                seen.insert(field.name.symbol, field.name.span);
                let vis = match fixed_vis {
                    Some(why) => {
                        self.forbid_vis(field.vis.as_ref(), why);
                        Visibility::Public
                    }
                    None => self.lower_vis(field.vis.as_ref()),
                };
                Field {
                    attrs: self.lower_attrs(&field.attrs),
                    vis,
                    name: field.name,
                    ty: self.lower_expr(&field.ty),
                    span: field.span,
                }
            })
            .collect()
    }

    fn lower_enum(&mut self, id: DefId, def: &ast::EnumDef) {
        self.with_def(id, |this| {
            this.push_self_rib(id);
            this.ribs.push(Rib::default());
            let generics = this.lower_params(&def.generics, true);
            let repr = def.repr.as_deref().map(|repr| this.lower_expr(repr));
            let mut seen = HashMap::new();
            let variants = def
                .variants
                .iter()
                .map(|variant| {
                    this.check_unique(&mut seen, variant.name, "enum");
                    Variant {
                        attrs: this.lower_attrs(&variant.attrs),
                        name: variant.name,
                        data: match &variant.data {
                            ast::VariantData::Unit => VariantData::Unit,
                            ast::VariantData::Tuple(tys) => VariantData::Tuple(
                                tys.iter().map(|ty| this.lower_expr(ty)).collect(),
                            ),
                            ast::VariantData::Struct(fields) => {
                                VariantData::Struct(this.lower_fields(
                                    fields,
                                    Some("an enum variant's fields are as visible as the enum"),
                                ))
                            }
                        },
                        discriminant: variant.discriminant.as_deref().map(|d| this.lower_expr(d)),
                        span: variant.span,
                    }
                })
                .collect();
            this.ribs.pop();
            this.ribs.pop();
            this.hir.defs[id].kind = DefKind::Enum(Enum {
                generics,
                repr,
                variants,
            });
        });
    }

    /// Reports `name` if it's already in `seen`, a set of member names of a `container`.
    fn check_unique(&self, seen: &mut HashMap<Symbol, Span>, name: Ident, container: &str) {
        if let Some(&prev) = seen.get(&name.symbol) {
            let sym = name.symbol;
            self.dcx.emit(
                Diag::error(format!("the name `{sym}` is defined multiple times"))
                    .code("E0428")
                    .primary(name.span, format!("`{sym}` redefined here"))
                    .secondary(prev, format!("previous definition of `{sym}` here"))
                    .note(format!(
                        "`{sym}` must be defined only once in this {container}"
                    )),
            );
            return;
        }
        seen.insert(name.symbol, name.span);
    }

    fn lower_trait(&mut self, id: DefId, def: &ast::TraitDef) {
        self.with_def(id, |this| {
            this.push_self_rib(id);
            // Its `<..>` parameters are in scope in its supertraits and items.
            this.ribs.push(Rib::default());
            let generics = this.lower_params(&def.generics, true);
            let supertraits = def.supertraits.iter().map(|t| this.lower_expr(t)).collect();
            let mut seen = HashMap::new();
            let items = def
                .items
                .iter()
                .map(|item| {
                    let item_id = match &item.kind {
                        ast::TraitItemKind::Fn(f) => {
                            let item_id = this.alloc_def(f.name, f.span);
                            this.lower_fn(item_id, f, None);
                            item_id
                        }
                        ast::TraitItemKind::Const(c) => this.lower_assoc_const(c),
                        ast::TraitItemKind::Field(field) => {
                            let item_id = this.alloc_def(Some(field.name), field.span);
                            this.with_def(item_id, |this| {
                                let ty = this.lower_expr(&field.ty);
                                this.hir.defs[item_id].kind = DefKind::TraitField { ty };
                            });
                            item_id
                        }
                    };
                    this.finish_assoc_item(item_id, &item.attrs, &mut seen, "trait");
                    item_id
                })
                .collect();
            this.ribs.pop();
            this.ribs.pop();
            this.hir.defs[id].kind = DefKind::Trait(Trait {
                generics,
                supertraits,
                items,
            });
        });
    }

    fn lower_impl(&mut self, id: DefId, def: &ast::ImplDef) {
        self.with_def(id, |this| {
            this.ribs.push(Rib::default());
            let params = this.lower_params(&def.params, true);
            let of_trait = def.of_trait.as_deref().map(|t| this.lower_expr(t));
            let self_ty = this.lower_expr(&def.self_ty);
            this.push_self_rib(id);
            let where_clause = this.lower_where(&def.where_clause);
            let mut seen = HashMap::new();
            let items = def
                .items
                .iter()
                .map(|item| {
                    let item_id = match &item.kind {
                        ast::ImplItemKind::Fn(f) => {
                            let item_id = this.alloc_def(f.name, f.span);
                            this.lower_fn(item_id, f, None);
                            item_id
                        }
                        ast::ImplItemKind::Const(c) => {
                            if c.ty.is_none() && def.of_trait.is_none() {
                                this.dcx.emit(
                                    Diag::error(format!("`{}` needs a type", c.name.symbol))
                                        .primary(c.name.span, "")
                                        .note("only an impl of a trait can leave it out, as the trait's item gives it"),
                                );
                            }
                            this.lower_assoc_const(c)
                        }
                        ast::ImplItemKind::FieldMap(map) => {
                            let item_id = this.alloc_def(Some(map.name), map.span);
                            this.with_def(item_id, |this| {
                                // `name = self.field;`: `self` is the implementing object.
                                this.ribs.push(Rib::default());
                                let self_name = Ident {
                                    symbol: Symbol::new("self"),
                                    span: map.span,
                                };
                                let self_pat = this.alloc_binding(Mutability::Const, self_name);
                                this.bind_local(self_name, self_pat, "parameter");
                                let place = this.lower_expr(&map.place);
                                this.ribs.pop();
                                this.hir.defs[item_id].kind = DefKind::FieldMap { self_pat, place };
                            });
                            item_id
                        }
                    };
                    this.finish_assoc_item(item_id, &item.attrs, &mut seen, "impl");
                    this.hir.defs[item_id].vis = if def.of_trait.is_some() {
                        this.forbid_vis(item.vis.as_ref(), "a trait impl's items are as visible as the trait");
                        Visibility::Public
                    } else {
                        this.lower_vis(item.vis.as_ref())
                    };
                    item_id
                })
                .collect();
            this.ribs.pop();
            this.ribs.pop();
            this.hir.defs[id].kind = DefKind::Impl(Impl {
                params,
                of_trait,
                self_ty,
                where_clause,
                items,
            });
        });
    }

    fn lower_assoc_const(&mut self, c: &ast::AssocConst) -> DefId {
        let id = self.alloc_def(Some(c.name), c.span);
        self.with_def(id, |this| {
            let ty = c.ty.as_deref().map(|ty| this.lower_expr(ty));
            // `where Item: Debug`: the item's name is a local, bound to an impl's value.
            let mut name_pat = None;
            let where_clause = if c.where_clause.is_empty() {
                vec![]
            } else {
                this.ribs.push(Rib::default());
                let pat = this.alloc_binding(Mutability::Const, c.name);
                this.bind_local(c.name, pat, "associated constant");
                name_pat = Some(pat);
                let where_clause = this.lower_where(&c.where_clause);
                this.ribs.pop();
                where_clause
            };
            let value = c.value.as_deref().map(|v| this.lower_expr(v));
            this.hir.defs[id].kind = DefKind::AssocConst {
                ty,
                value,
                where_clause,
                name_pat,
            };
        });
        id
    }

    /// Attaches attributes to a trait or impl item and checks its name is unique.
    fn finish_assoc_item(
        &mut self,
        id: DefId,
        attrs: &[ast::Attribute],
        seen: &mut HashMap<Symbol, Span>,
        container: &str,
    ) {
        let attrs = self.lower_attrs(attrs);
        self.hir.defs[id].attrs = attrs;
        if let Some(name) = self.hir.defs[id].name {
            self.check_unique(seen, name, container);
        }
    }

    fn lower_attrs(&mut self, attrs: &[ast::Attribute]) -> Vec<Attr> {
        let in_attr = std::mem::replace(&mut self.in_attr, true);
        let attrs = attrs
            .iter()
            .map(|attr| Attr {
                name: attr.name,
                args: match &attr.args {
                    ast::AttrArgs::None => AttrArgs::None,
                    ast::AttrArgs::List(args) => {
                        AttrArgs::List(args.iter().map(|a| self.lower_expr(a)).collect())
                    }
                    ast::AttrArgs::Value(value) => AttrArgs::Value(self.lower_expr(value)),
                },
                span: attr.span,
            })
            .collect();
        self.in_attr = in_attr;
        attrs
    }

    // -----------------------------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------------------------

    fn mk(&mut self, span: Span, kind: ExprKind) -> ExprId {
        self.hir.exprs.push(Expr {
            span,
            kind,
            attrs: vec![],
        })
    }

    fn lower_block(&mut self, block: &ast::Block) -> Block {
        self.ribs.push(Rib::default());
        self.predeclare(&block.stmts);
        let stmts = block
            .stmts
            .iter()
            .map(|stmt| Stmt {
                kind: match &stmt.kind {
                    ast::StmtKind::Expr(e) => StmtKind::Expr(self.lower_stmt_expr(e)),
                    ast::StmtKind::Semi(e) => StmtKind::Semi(self.lower_stmt_expr(e)),
                },
                span: stmt.span,
            })
            .collect();
        self.ribs.pop();
        Block {
            stmts,
            span: block.span,
        }
    }

    /// A statement's expression: where `defer` is allowed.
    fn lower_stmt_expr(&mut self, e: &ast::Expr) -> ExprId {
        match &e.kind {
            ast::ExprKind::Defer(body) => self.lower_defer(e.span, body),
            _ => self.lower_expr(e),
        }
    }

    /// `defer body`. Code in `body` can't jump out of it, as it runs while its block is
    /// being left.
    fn lower_defer(&mut self, span: Span, body: &ast::Expr) -> ExprId {
        let keyword = Span::new(span.lo(), span.lo() + "defer".len());
        let outer = self.in_defer.replace((keyword, self.labels.len()));
        let body = self.lower_expr(body);
        self.in_defer = outer;
        self.mk(span, ExprKind::Defer(body))
    }

    /// The error for `what` (`break`, `continue`, or `return`) jumping out of a `defer`.
    fn jump_out_of_defer(&self, span: Span, what: &str, defer: Span) {
        self.dcx.emit(
            Diag::error(format!("can't `{what}` out of a `defer`"))
                .primary(span, "")
                .secondary(defer, "deferred here")
                .note("deferred code runs as its block is left, so it can't leave some other way"),
        );
    }

    /// Runs `f` with `target` as a place `break` (and, for a loop, `continue`) can go.
    fn with_label<R>(
        &mut self,
        target: ExprId,
        label: Option<Label>,
        is_loop: bool,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        if !is_loop && label.is_none() {
            return f(self);
        }
        self.labels.push(Some(LabelScope {
            label,
            target,
            is_loop,
            used: false,
        }));
        let result = f(self);
        if let Some(Some(scope)) = self.labels.pop()
            && let Some(label) = scope.label
            && !scope.used
        {
            self.dcx
                .emit(Diag::warning("unused label").primary(label.span, ""));
        }
        result
    }

    fn lower_expr(&mut self, e: &ast::Expr) -> ExprId {
        use ast::ExprKind as A;
        let kind = match &e.kind {
            A::Paren(inner) => return self.lower_expr(inner),
            A::Attributed(attrs, inner) => {
                let id = self.lower_expr(inner);
                let attrs = self.lower_attrs(attrs);
                match self.hir.exprs[id].kind {
                    ExprKind::Def(def) | ExprKind::Item(def) => {
                        self.hir.defs[def].attrs.extend(attrs)
                    }
                    _ => self.hir.exprs[id].attrs.extend(attrs),
                }
                return id;
            }

            A::Block(block, label) => {
                let id = self.mk(e.span, ExprKind::Err);
                let block = self.with_label(id, *label, false, |this| this.lower_block(block));
                self.hir.exprs[id].kind = ExprKind::Block(block, *label);
                return id;
            }
            A::Loop(block, label) => {
                let id = self.mk(e.span, ExprKind::Err);
                let block = self.with_label(id, *label, true, |this| this.lower_block(block));
                self.hir.exprs[id].kind = ExprKind::Loop(block, *label);
                return id;
            }
            A::While(cond, body, els, label) => {
                self.ribs.push(Rib::default());
                let cond = self.lower_cond(cond);
                let id = self.mk(e.span, ExprKind::Err);
                let body = self.with_label(id, *label, true, |this| this.lower_block(body));
                self.ribs.pop();
                let els = els.as_deref().map(|els| self.lower_expr(els));
                self.hir.exprs[id].kind = ExprKind::While(cond, body, els, *label);
                return id;
            }
            A::For(pat, iter, body, els, label) => {
                let iter = self.lower_expr(iter);
                self.ribs.push(Rib::default());
                let pat = self.lower_pat_top(pat);
                let id = self.mk(e.span, ExprKind::Err);
                let body = self.with_label(id, *label, true, |this| this.lower_block(body));
                self.ribs.pop();
                let els = els.as_deref().map(|els| self.lower_expr(els));
                self.hir.exprs[id].kind = ExprKind::For(pat, iter, body, els, *label);
                return id;
            }
            A::If(cond, then, els) => {
                self.ribs.push(Rib::default());
                let cond = self.lower_cond(cond);
                let then = self.lower_block(then);
                self.ribs.pop();
                let els = els.as_deref().map(|els| self.lower_expr(els));
                ExprKind::If(cond, then, els)
            }
            A::Match(scrutinee, arms) => {
                let scrutinee = self.lower_expr(scrutinee);
                let arms = arms
                    .iter()
                    .map(|arm| {
                        self.ribs.push(Rib::default());
                        let pat = self.lower_refutable_pat(&arm.pat);
                        let guard = arm.guard.as_deref().map(|g| self.lower_cond(g));
                        let body = self.lower_expr(&arm.body);
                        self.ribs.pop();
                        Arm {
                            pat,
                            guard,
                            body,
                            span: arm.span,
                        }
                    })
                    .collect();
                ExprKind::Match(scrutinee, arms, MatchSource::Normal)
            }
            // Outside a condition, the names an `is` or `&&` chain binds are visible only
            // within it.
            A::Is(..)
            | A::BinOp(
                ast::BinOp {
                    value: ast::BinOpKind::LAnd,
                    ..
                },
                ..,
            ) => {
                self.ribs.push(Rib::default());
                let id = self.lower_cond(e);
                self.ribs.pop();
                return id;
            }

            // Its name is already declared, by `predeclare`. Like a `let`, it's `()`.
            A::Const(_) | A::Static(_) => ExprKind::Item(self.lower_named(e)),
            A::Let(local) => {
                let ty = local.ty.as_deref().map(|ty| self.lower_expr(ty));
                let init = local.init.as_deref().map(|init| self.lower_expr(init));
                let pat = self.lower_pat_top(&local.pat);
                ExprKind::Let(pat, ty, init)
            }
            _ if is_def(e) => ExprKind::Def(self.lower_def_expr(e)),
            A::ExternBlock(abi, fns) => {
                ExprKind::ExternBlock(fns.iter().map(|f| self.lower_extern_fn(f, *abi)).collect())
            }

            A::Ident(ident) => ExprKind::Name(*ident, self.resolve(*ident)),
            A::InferredMember(ident) => ExprKind::InferredMember(*ident),
            // `@root` and `@super`: the package's root module and the parent of this one, to
            // start a path from.
            A::Builtin(ident) if ident.symbol.as_str() == "root" => {
                ExprKind::Name(*ident, Res::Def(self.package_root(self.module)))
            }
            A::Builtin(ident) if ident.symbol.as_str() == "super" => {
                let res = match self.modules[&self.module].parent {
                    Some(parent) => Res::Def(parent),
                    None => {
                        self.dcx.emit(
                            Diag::error("there's no module above the root")
                                .code("E0433")
                                .primary(ident.span, ""),
                        );
                        Res::Err
                    }
                };
                ExprKind::Name(*ident, res)
            }
            A::Builtin(ident) => ExprKind::Builtin(*ident),
            A::Comptime(block) => ExprKind::Comptime(self.lower_block(block)),
            A::Literal(lit) => ExprKind::Literal(lit.clone()),
            A::Field(base, name) => {
                let base = self.lower_expr(base);
                // An item of a module is found now: `net.tcp.connect` is the function.
                if let ExprKind::Name(_, res) = self.hir.exprs[base].kind
                    && let Some(module) = self.is_module(res)
                {
                    ExprKind::Name(*name, self.resolve_in_module(module, *name))
                } else {
                    ExprKind::Field(base, *name)
                }
            }
            A::Pub(_, inner) => {
                self.dcx.emit(
                    Diag::error("`pub` only applies to the items of a module")
                        .primary(Span::new(e.span.lo(), inner.span.lo()), "")
                        .note("what's declared in a block is only visible inside it"),
                );
                return self.lower_expr(inner);
            }
            // A module in a block, registered by `predeclare`.
            A::Mod(m) => match self.predefined_mods.remove(&(m as *const _)) {
                Some(id) => {
                    self.lower_module(id, m.body.as_deref().unwrap_or_default());
                    ExprKind::Item(id)
                }
                // `mod { .. }`: a module value, as a function returns to make a generic one.
                // Its `@super` is the module it's written in.
                None => {
                    let body = m.body.as_deref().unwrap_or_default();
                    let id = self.alloc_def(None, m.span);
                    self.hir.defs[id].kind = DefKind::Mod { items: vec![] };
                    self.collect_module(id, Some(self.module), body);
                    self.resolve_imports();
                    self.lower_module(id, body);
                    ExprKind::Def(id)
                }
            },
            // Resolved by `predeclare`.
            A::Use(_) => ExprKind::Tuple(vec![]),

            A::Break(label, value) => {
                let target = self.resolve_jump(e.span, *label, false);
                let value = value.as_deref().map(|v| self.lower_expr(v));
                ExprKind::Break(
                    Destination {
                        label: *label,
                        target,
                    },
                    value,
                )
            }
            A::Continue(label) => {
                let target = self.resolve_jump(e.span, *label, true);
                ExprKind::Continue(Destination {
                    label: *label,
                    target,
                })
            }
            A::Return(value) => {
                if !self.in_fn_body {
                    self.dcx.emit(
                        Diag::error("return statement outside of function body")
                            .code("E0572")
                            .primary(e.span, ""),
                    );
                } else if let Some((defer, _)) = self.in_defer {
                    self.jump_out_of_defer(e.span, "return", defer);
                }
                ExprKind::Return(value.as_deref().map(|v| self.lower_expr(v)))
            }
            A::Defer(body) => {
                self.dcx.emit(
                    Diag::error("`defer` is only allowed as a statement of a block")
                        .primary(e.span, "")
                        .note("it runs its code when that block is left"),
                );
                let body = self.lower_defer(e.span, body);
                return body;
            }
            A::Try(inner) => {
                let span = e.span;
                let sub = self.lower_expr(inner);

                // It returns early, so it's only allowed where `return` is.
                if !self.in_fn_body {
                    self.dcx.emit(
                        Diag::error("the `?` operator can only be used in a function")
                            .primary(span, "")
                            .note("on failure, `?` returns from the function it's in"),
                    );
                } else if let Some((defer, _)) = self.in_defer {
                    self.jump_out_of_defer(span, "?", defer);
                }

                // Try.branch(sub)
                let tr = self.mk(span, ExprKind::LangItem(LangItem::Try));
                let branch = self.mk(span, ExprKind::Field(tr, Ident::new(sym::branch, span)));
                let scrutinee = self.mk(span, ExprKind::Call(branch, vec![sub]));

                // .Continue(val) => val
                let val = self.alloc_binding(Mutability::Const, Ident::new(sym::val, span));
                let cont = self.variant_pat(span, sym::Continue, val);
                let val_use = self.mk(
                    span,
                    ExprKind::Name(Ident::new(sym::val, span), Res::Local(val)),
                );

                // .Break(residual) => return FromResidual.from_residual(residual)
                let res = self.alloc_binding(Mutability::Const, Ident::new(sym::residual, span));
                let brk = self.variant_pat(span, sym::Break, res);
                let res_use = self.mk(
                    span,
                    ExprKind::Name(Ident::new(sym::residual, span), Res::Local(res)),
                );
                let fr = self.mk(span, ExprKind::LangItem(LangItem::FromResidual));
                let from = self.mk(
                    span,
                    ExprKind::Field(fr, Ident::new(sym::from_residual, span)),
                );
                let call = self.mk(span, ExprKind::Call(from, vec![res_use]));
                let ret = self.mk(span, ExprKind::Return(Some(call)));

                ExprKind::Match(
                    scrutinee,
                    vec![
                        Arm {
                            pat: cont,
                            guard: None,
                            body: val_use,
                            span,
                        },
                        Arm {
                            pat: brk,
                            guard: None,
                            body: ret,
                            span,
                        },
                    ],
                    MatchSource::Try,
                )
            }

            A::Range(lo, hi, limits) => ExprKind::Range(
                lo.as_deref().map(|lo| self.lower_expr(lo)),
                hi.as_deref().map(|hi| self.lower_expr(hi)),
                *limits,
            ),
            // The root module of the package it names, found when it was loaded.
            A::Call(callee, args) if matches!(&callee.kind, A::Builtin(name) if name.symbol.as_str() == "import") =>
            {
                match import_string(e) {
                    Some(string) => match self.import_roots.get(&string) {
                        Some(&root) => {
                            let name = self.hir.defs[root].name.expect("a package is named");
                            ExprKind::Name(
                                Ident {
                                    symbol: name.symbol,
                                    span: e.span,
                                },
                                Res::Def(root),
                            )
                        }
                        // Reported when it was loaded.
                        None => ExprKind::Err,
                    },
                    None => {
                        let span = args.first().map_or(e.span, |a| a.span);
                        self.dcx.emit(
                            Diag::error("`@import` takes a string written out")
                                .primary(span, "")
                                .note("packages are loaded before anything is worked out")
                                .help("name a package of the sysroot, as `@import(\"alloc\")`, or give a path, as `@import(\"../json\")`"),
                        );
                        ExprKind::Err
                    }
                }
            }
            A::Call(callee, args) => {
                let callee_id = match &callee.kind {
                    A::Paren(inner) if matches!(inner.kind, A::Field(..)) => {
                        let inner = self.lower_expr(inner);
                        self.mk(callee.span, ExprKind::Paren(inner))
                    }
                    _ => self.lower_expr(callee),
                };
                ExprKind::Call(callee_id, args.iter().map(|a| self.lower_expr(a)).collect())
            }
            A::Instantiate(callee, args) => ExprKind::Instantiate(
                self.lower_expr(callee),
                args.iter().map(|a| self.lower_expr(a)).collect(),
            ),
            A::Index(base, index) => ExprKind::Index(self.lower_expr(base), self.lower_expr(index)),
            A::Cast(expr, ty) => ExprKind::Cast(self.lower_expr(expr), self.lower_expr(ty)),
            A::AddrOf(m, expr) => ExprKind::AddrOf(*m, self.lower_expr(expr)),
            A::RawDeref(expr) => ExprKind::RawDeref(self.lower_expr(expr)),
            A::StructLit(ty, fields) => {
                let ty = ty.as_deref().map(|ty| self.lower_expr(ty));
                let mut seen: HashMap<Symbol, Span> = HashMap::new();
                let fields = fields
                    .iter()
                    .map(|field| {
                        let name = field.name;
                        if let Some(&prev) = seen.get(&name.symbol) {
                            self.dcx.emit(
                                Diag::error(format!(
                                    "field `{}` specified more than once",
                                    name.symbol
                                ))
                                .code("E0062")
                                .primary(name.span, "used more than once")
                                .secondary(prev, format!("first use of `{}`", name.symbol)),
                            );
                        }
                        seen.insert(name.symbol, name.span);
                        FieldInit {
                            name,
                            value: self.lower_expr(&field.value),
                            is_shorthand: field.is_shorthand,
                            span: field.span,
                        }
                    })
                    .collect();
                ExprKind::StructLit(ty, fields)
            }
            A::ArrayLit(ty, elems) => {
                let ty = ty.as_deref().map(|ty| self.lower_expr(ty));
                let elems = match elems {
                    ast::ArrayElems::List(items) => {
                        ArrayElems::List(items.iter().map(|i| self.lower_expr(i)).collect())
                    }
                    ast::ArrayElems::Repeat(value, count) => {
                        ArrayElems::Repeat(self.lower_expr(value), self.lower_expr(count))
                    }
                };
                ExprKind::ArrayLit(ty, elems)
            }

            A::Tuple(elems) => ExprKind::Tuple(elems.iter().map(|e| self.lower_expr(e)).collect()),
            A::NeverTy => ExprKind::NeverTy,
            A::PtrTy(m, pointee) => ExprKind::PtrTy(*m, self.lower_expr(pointee)),
            A::SliceTy(elem) => ExprKind::SliceTy(self.lower_expr(elem)),
            A::ArrayTy(len, elem) => ExprKind::ArrayTy(
                len.as_deref().map(|len| self.lower_expr(len)),
                self.lower_expr(elem),
            ),
            A::DynTy(tr) => ExprKind::DynTy(self.lower_expr(tr)),
            A::UnionTy(members) => {
                ExprKind::UnionTy(members.iter().map(|m| self.lower_expr(m)).collect())
            }
            A::AssocBinding(name, value) => ExprKind::AssocBinding(*name, self.lower_expr(value)),
            // Parameter names in a function type are only documentation.
            A::FnTy(abi, params, ret) => ExprKind::FnTy(
                *abi,
                params.iter().map(|p| self.lower_expr(&p.ty)).collect(),
                ret.as_deref().map(|ret| self.lower_expr(ret)),
            ),

            A::Assign(lhs, rhs) => ExprKind::Assign(self.lower_expr(lhs), self.lower_expr(rhs)),
            A::AssignOp(op, lhs, rhs) => {
                ExprKind::AssignOp(*op, self.lower_expr(lhs), self.lower_expr(rhs))
            }
            A::BinOp(op, lhs, rhs) => {
                ExprKind::BinOp(*op, self.lower_expr(lhs), self.lower_expr(rhs))
            }
            A::UnOp(op, expr) => ExprKind::UnOp(*op, self.lower_expr(expr)),

            A::Fn(_) | A::Struct(_) | A::Enum(_) | A::Trait(_) | A::Impl(_) => unreachable!(),
        };
        self.mk(e.span, kind)
    }

    /// Lowers a condition: an `if` or `while` condition, a match guard, or a `&&` chain. The
    /// names bound by `is` in it go into the innermost rib, so they're visible in the rest
    /// of the chain and wherever the condition is known to be true.
    fn lower_cond(&mut self, e: &ast::Expr) -> ExprId {
        use ast::ExprKind as A;
        let kind = match &e.kind {
            A::Paren(inner) => return self.lower_cond(inner),
            A::BinOp(
                op @ ast::BinOp {
                    value: ast::BinOpKind::LAnd,
                    ..
                },
                lhs,
                rhs,
            ) => ExprKind::BinOp(*op, self.lower_cond(lhs), self.lower_cond(rhs)),
            A::Is(scrutinee, pat) => {
                let scrutinee = self.lower_expr(scrutinee);
                ExprKind::Is(scrutinee, self.lower_refutable_pat(pat))
            }
            _ => return self.lower_expr(e),
        };
        self.mk(e.span, kind)
    }

    /// Finds where a `break` or `continue` goes.
    fn resolve_jump(
        &mut self,
        span: Span,
        label: Option<Label>,
        is_continue: bool,
    ) -> Result<ExprId, ()> {
        let dcx = self.dcx;
        let what = if is_continue { "continue" } else { "break" };
        // Whether the scope at `index` in `labels` is outside the `defer` lowering is in.
        let outside_defer = |this: &Self, index: usize| match this.in_defer {
            Some((defer, inside_from)) if index < inside_from => {
                this.jump_out_of_defer(span, what, defer);
                true
            }
            _ => false,
        };
        let Some(label) = label else {
            for (i, scope) in self.labels.iter().enumerate().rev() {
                match scope {
                    None => break,
                    Some(scope) if scope.is_loop => {
                        if outside_defer(self, i) {
                            return Err(());
                        }
                        return Ok(scope.target);
                    }
                    Some(_) => {}
                }
            }
            let (msg, label) = if is_continue {
                (
                    "`continue` outside of a loop",
                    "cannot `continue` outside of a loop",
                )
            } else {
                (
                    "`break` outside of a loop or labeled block",
                    "cannot `break` outside of a loop or labeled block",
                )
            };
            dcx.emit(Diag::error(msg).code("E0268").primary(span, label));
            return Err(());
        };

        let mut crossed_def = false;
        for i in (0..self.labels.len()).rev() {
            let Some(scope) = &mut self.labels[i] else {
                crossed_def = true;
                continue;
            };
            let Some(found) = scope.label.filter(|l| l.symbol == label.symbol) else {
                continue;
            };
            // Even if it's an error, so the label isn't also reported as unused.
            scope.used = true;
            let (target, is_loop) = (scope.target, scope.is_loop);
            if crossed_def {
                dcx.emit(
                    Diag::error(format!("use of unreachable label `{}`", label.symbol))
                        .code("E0767")
                        .primary(label.span, format!("unreachable label `{}`", label.symbol))
                        .secondary(found.span, "unreachable label defined here")
                        .note("labels can't be used across function or type definitions"),
                );
                return Err(());
            }
            if outside_defer(self, i) {
                return Err(());
            }
            if is_continue && !is_loop {
                let block_span = self.hir.exprs[target].span;
                dcx.emit(
                    Diag::error("`continue` pointing to a labeled block")
                        .code("E0696")
                        .primary(span, "labeled blocks cannot be `continue`'d")
                        .secondary(block_span, "labeled block the `continue` points to"),
                );
                return Err(());
            }
            return Ok(target);
        }
        dcx.emit(
            Diag::error(format!("use of undeclared label `{}`", label.symbol))
                .code("E0426")
                .primary(label.span, format!("undeclared label `{}`", label.symbol)),
        );
        Err(())
    }

    // -----------------------------------------------------------------------------------------
    // Names
    // -----------------------------------------------------------------------------------------

    fn bind_local(&mut self, name: Ident, pat: PatId, descr: &'static str) {
        self.ribs.last_mut().unwrap().names.insert(
            name.symbol,
            Binding {
                res: Res::Local(pat),
                span: name.span,
                descr,
            },
        );
    }

    /// What `name` means where lowering is, primitive types aside: `Ok(None)` if nothing
    /// by that name is in scope, `Err` if glob imports make it ambiguous.
    ///
    /// The scopes are searched innermost first, ending at the innermost module: a module
    /// sees its own names, and nothing of the module or function around it.
    fn lookup_scope(&self, name: Symbol) -> Result<Option<Res>, ()> {
        // Past a module's items, only the locals of the functions it's in are visible
        // (`fn Ring(const T: type): module { mod { .. T .. } }`), not the items around it.
        let mut only_locals = false;
        for rib in self.ribs.iter().rev() {
            if let Some(module) = rib.module {
                if only_locals {
                    continue;
                }
                match self.lookup_in_module(module, name, module, None, &mut vec![]) {
                    Lookup::Found(res) => return Ok(Some(res)),
                    Lookup::Ambiguous => return Err(()),
                    _ => {}
                }
                only_locals = true;
                continue;
            }
            if let Some(binding) = rib.names.get(&name) {
                if only_locals && !matches!(binding.res, Res::Local(_)) {
                    continue;
                }
                return Ok(Some(binding.res));
            }
            if only_locals {
                continue;
            }
            // A block's `use a.*`.
            let mut found = None;
            for &m in &rib.globs {
                if let Lookup::Found(res) =
                    self.lookup_in_module(m, name, self.module, None, &mut vec![])
                {
                    if found.is_some_and(|f| f != res) {
                        return Err(());
                    }
                    found = Some(res);
                }
            }
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    fn resolve(&mut self, ident: Ident) -> Res {
        match self.lookup_scope(ident.symbol) {
            Ok(Some(res)) => {
                if let Res::Local(pat) = res {
                    self.used.insert(pat);
                }
                return res;
            }
            Ok(None) => {}
            Err(()) => {
                self.report_ambiguous(ident);
                return Res::Err;
            }
        }
        match self.lookup_outer(ident.symbol) {
            Lookup::Found(res) => return res,
            Lookup::Ambiguous => {
                self.report_ambiguous(ident);
                return Res::Err;
            }
            Lookup::Pending | Lookup::NotFound | Lookup::Private(..) => {}
        }
        if let Some(prim) = PrimTy::from_name(ident.symbol.as_str()) {
            return Res::Prim(prim);
        }
        if !self.in_attr {
            self.report_unresolved(ident);
        }
        Res::Err
    }

    fn report_unresolved(&self, ident: Ident) {
        let name = ident.symbol;
        let mut diag = Diag::error(format!("cannot find `{name}` in this scope"))
            .code("E0425")
            .primary(ident.span, "not found in this scope");
        // In the module around this one, or among the items of a block it's in: a module
        // doesn't see those.
        let in_parent = self.modules[&self.module]
            .parent
            .is_some_and(|parent| self.modules[&parent].names.contains_key(&name));
        let in_outer_block = self
            .ribs
            .iter()
            .rev()
            .skip_while(|rib| rib.module.is_none())
            .any(|rib| {
                rib.names
                    .get(&name)
                    .is_some_and(|b| !matches!(b.res, Res::Local(_)))
            });
        if name == sym::SelfTy {
            diag = diag.note("`Self` is only available in structs, enums, traits, and impls");
        } else if in_parent {
            diag = diag
                .note("it's in the module around this one, whose items a module doesn't see")
                .help(format!("write `@super.{name}`"));
        } else if in_outer_block {
            diag =
                diag.note("it's an item of a block this module is in, which a module doesn't see");
        } else if let Some((candidate, descr)) = self.similar_name(name.as_str()) {
            diag = diag.help(format!(
                "{} {descr} with a similar name exists: `{candidate}`",
                article(descr)
            ));
        }
        self.dcx.emit(diag);
    }

    /// The name in scope closest to `name`, if any is close enough to be a likely typo, and
    /// what it is. Inner scopes win ties.
    fn similar_name(&self, name: &str) -> Option<(&'static str, &'static str)> {
        let in_scope = self
            .ribs
            .iter()
            .rev()
            .flat_map(|rib| rib.names.iter().map(|(sym, b)| (sym.as_str(), b.descr)));
        let module = self.modules[&self.module]
            .names
            .iter()
            .map(|(sym, n)| (sym.as_str(), n.descr));
        let prims = PrimTy::COMMON_NAMES
            .into_iter()
            .map(|name| (name, "builtin type"));
        let candidates: Vec<_> = in_scope.chain(module).chain(prims).collect();
        let best = similar_name(name, candidates.iter().map(|&(c, _)| c))?;
        candidates.into_iter().find(|&(c, _)| c == best)
    }

    fn warn_unused_locals(&mut self) {
        let mut locals = std::mem::take(&mut self.locals);
        locals.sort();
        for pat in locals {
            if self.used.contains(&pat) {
                continue;
            }
            let name = self.hir.local_name(pat);
            // A method's receiver is part of its signature, whether it's used or not.
            if name.symbol.as_str().starts_with('_') || name.symbol == sym::SelfValue {
                continue;
            }
            self.dcx.emit(
                Diag::warning(format!("unused variable: `{}`", name.symbol))
                    .primary(name.span, "")
                    .help(format!(
                        "if this is intentional, prefix it with an underscore: `_{}`",
                        name.symbol
                    )),
            );
        }
    }

    // -----------------------------------------------------------------------------------------
    // Patterns
    // -----------------------------------------------------------------------------------------

    /// What a lone name in a pattern would name, if anything: something in scope, or a
    /// primitive type.
    fn pat_name_res(&self, name: Symbol) -> Option<Res> {
        match self.lookup_scope(name) {
            Ok(Some(res)) => Some(res),
            Ok(None) => PrimTy::from_name(name.as_str()).map(Res::Prim),
            Err(()) => None,
        }
    }

    fn alloc_binding(&mut self, mutability: Mutability, name: Ident) -> PatId {
        let canonical = self.hir.pats.next_index();
        self.hir.pats.push(Pat {
            span: name.span,
            kind: PatKind::Binding {
                mutability,
                name,
                canonical,
            },
        })
    }

    /// Lowers a whole pattern and binds its names in the innermost rib.
    fn lower_pat_top(&mut self, pat: &ast::Pat) -> PatId {
        let mut bindings = PatBindings::default();
        let id = self.lower_pat(pat, &mut bindings);
        for bound in bindings.names {
            self.bind_local(bound.name, bound.canonical, "local variable");
            self.locals.push(bound.canonical);
        }
        id
    }

    /// [`lower_pat_top`](Self::lower_pat_top) for a `match` arm's or `is`'s pattern, where
    /// a name that looks like a constant but binds a variable is likely a mistake.
    fn lower_refutable_pat(&mut self, pat: &ast::Pat) -> PatId {
        let refutable = std::mem::replace(&mut self.in_refutable_pat, true);
        let id = self.lower_pat_top(pat);
        self.in_refutable_pat = refutable;
        id
    }

    fn lower_pat(&mut self, pat: &ast::Pat, bindings: &mut PatBindings) -> PatId {
        use ast::PatKind as A;
        let kind = match &pat.kind {
            A::Wild => PatKind::Wild,
            // A lone name is a binding, unless it names a variant in scope, as `None` does,
            // or a `const`: then it matches that, as in Rust. Or a type, as `u8` or `IoError`,
            // which matches a union's member of that type.
            A::Binding(Mutability::Const, name)
                if let Some(res) = self.pat_name_res(name.symbol)
                    && match res {
                        Res::Variant(..) | Res::Prim(_) => true,
                        Res::Def(def) => {
                            self.consts.contains(&def) || self.type_defs.contains(&def)
                        }
                        _ => false,
                    } =>
            {
                PatKind::Path(PatPath {
                    head: PathHead::Name(*name, res),
                    members: vec![],
                    span: name.span,
                })
            }
            // As in Rust, a `static` can't be matched, nor shadowed by a binding, which would
            // look like it's matched.
            A::Binding(_, name)
                if let Ok(Some(Res::Def(def))) = self.lookup_scope(name.symbol)
                    && let Some(&mutability) = self.statics.get(&def) =>
            {
                self.dcx.emit(self.static_in_pattern(*name, mutability));
                PatKind::Wild
            }
            A::Binding(mutability, name) => {
                // `FOO` matching anything, where a constant was likely meant: misspelled,
                // renamed, or not imported.
                let text = name.symbol.as_str();
                if self.in_refutable_pat
                    && text.chars().any(|c| c.is_ascii_uppercase())
                    && !text.chars().any(|c| c.is_lowercase())
                {
                    self.dcx.emit(
                        Diag::warning(format!("`{text}` binds a new variable, which matches anything"))
                            .primary(name.span, format!("no constant named `{text}` is in scope"))
                            .help("if it's meant to be a constant, check its name or import it; if not, name it in lowercase"),
                    );
                }
                let id = self.alloc_binding(*mutability, *name);
                self.add_binding(
                    bindings,
                    BoundName {
                        name: *name,
                        canonical: id,
                        pats: vec![id],
                    },
                );
                return id;
            }
            A::Literal(lit, negated) => PatKind::Literal(lit.clone(), *negated),
            A::Path(path) => PatKind::Path(self.lower_pat_path(path)),
            A::TupleStruct(path, pats) => PatKind::TupleStruct(
                self.lower_pat_path(path),
                pats.iter().map(|p| self.lower_pat(p, bindings)).collect(),
            ),
            A::Struct(path, fields, has_rest) => {
                let path = self.lower_pat_path(path);
                let mut seen: HashMap<Symbol, Span> = HashMap::new();
                let fields = fields
                    .iter()
                    .map(|field| {
                        if let Some(&prev) = seen.get(&field.name.symbol) {
                            self.dcx.emit(
                                Diag::error(format!(
                                    "field `{}` bound multiple times in the pattern",
                                    field.name.symbol
                                ))
                                .code("E0025")
                                .primary(field.name.span, "multiple uses of field in pattern")
                                .secondary(prev, format!("first use of `{}`", field.name.symbol)),
                            );
                        }
                        seen.insert(field.name.symbol, field.name.span);
                        FieldPat {
                            name: field.name,
                            pat: self.lower_pat(&field.pat, bindings),
                            is_shorthand: field.is_shorthand,
                            span: field.span,
                        }
                    })
                    .collect();
                PatKind::Struct(path, fields, *has_rest)
            }
            A::Or(alts) => PatKind::Or(self.lower_or_pat(alts, bindings)),
            A::Range(lo, hi, limits) => PatKind::Range(
                lo.as_deref().map(|lo| self.lower_pat(lo, bindings)),
                hi.as_deref().map(|hi| self.lower_pat(hi, bindings)),
                *limits,
            ),
            A::Rest => PatKind::Rest,
            A::Paren(inner) => return self.lower_pat(inner, bindings),
            A::Tuple(pats) => {
                PatKind::Tuple(pats.iter().map(|p| self.lower_pat(p, bindings)).collect())
            }
            A::Ref(m, inner) => PatKind::Ref(*m, self.lower_pat(inner, bindings)),
            A::As(inner, mutability, name) => {
                let inner = self.lower_pat(inner, bindings);
                let binding = self.alloc_binding(*mutability, *name);
                self.add_binding(
                    bindings,
                    BoundName {
                        name: *name,
                        canonical: binding,
                        pats: vec![binding],
                    },
                );
                PatKind::As(inner, binding)
            }
        };
        self.hir.pats.push(Pat {
            span: pat.span,
            kind,
        })
    }

    fn variant_pat(&mut self, span: Span, name: Symbol, inner: PatId) -> PatId {
        self.hir.pats.push(Pat {
            span,
            kind: PatKind::TupleStruct(
                PatPath {
                    head: PathHead::Inferred,
                    members: vec![Ident::new(name, span)],
                    span,
                },
                vec![inner],
            ),
        })
    }

    /// Adds a name to a pattern's bindings, reporting it if it's already there.
    fn add_binding(&self, bindings: &mut PatBindings, bound: BoundName) {
        if let Some(prev) = bindings.get(bound.name.symbol) {
            self.dcx.emit(
                Diag::error(format!(
                    "identifier `{}` is bound more than once in the same pattern",
                    bound.name.symbol
                ))
                .code("E0416")
                .primary(bound.name.span, "used in a pattern more than once")
                .secondary(prev.name.span, "first bound here"),
            );
            return;
        }
        bindings.names.push(bound);
    }

    /// `a | b | c`. Every alternative must bind the same names; uses resolve to the
    /// bindings in the first.
    fn lower_or_pat(&mut self, alts: &[ast::Pat], bindings: &mut PatBindings) -> Vec<PatId> {
        let mut first = PatBindings::default();
        let mut ids = vec![self.lower_pat(&alts[0], &mut first)];
        for alt in &alts[1..] {
            let mut this = PatBindings::default();
            ids.push(self.lower_pat(alt, &mut this));

            for missing in first
                .names
                .iter()
                .filter(|b| this.get(b.name.symbol).is_none())
            {
                self.report_not_in_all(missing.name, alt.span);
            }
            for bound in this.names {
                let Some(canon) = first
                    .names
                    .iter_mut()
                    .find(|b| b.name.symbol == bound.name.symbol)
                else {
                    self.report_not_in_all(bound.name, alts[0].span);
                    continue;
                };
                for &pat in &bound.pats {
                    if let PatKind::Binding { canonical, .. } = &mut self.hir.pats[pat].kind {
                        *canonical = canon.canonical;
                    }
                }
                canon.pats.extend(bound.pats);
            }
        }
        for bound in first.names {
            self.add_binding(bindings, bound);
        }
        ids
    }

    /// E0408: `name` is bound in some alternatives of an or-pattern but not in `alt`.
    fn report_not_in_all(&self, name: Ident, alt: Span) {
        let name_str = name.symbol;
        self.dcx.emit(
            Diag::error(format!(
                "variable `{name_str}` is not bound in all patterns"
            ))
            .code("E0408")
            .primary(alt, format!("pattern doesn't bind `{name_str}`"))
            .secondary(name.span, "variable not in all patterns"),
        );
    }

    fn lower_pat_path(&mut self, path: &ast::PatPath) -> PatPath {
        let (head, members) = if path.inferred {
            (PathHead::Inferred, path.segments.clone())
        } else {
            let (first, rest) = path.segments.split_first().expect("a path has a segment");
            // Through modules to the item: `shapes.Color.Red` is `Color` and then `.Red`.
            let (mut head, mut res) = (*first, self.resolve(*first));
            let mut rest = rest;
            while let Some(module) = self.is_module(res)
                && let Some((&next, tail)) = rest.split_first()
            {
                (head, res) = (next, self.resolve_in_module(module, next));
                rest = tail;
            }
            if let Res::Def(def) = res
                && let Some(&mutability) = self.statics.get(&def)
            {
                self.dcx.emit(self.static_in_pattern(head, mutability));
                res = Res::Err;
            }
            (PathHead::Name(head, res), rest.to_vec())
        };
        PatPath {
            head,
            members,
            span: path.span,
        }
    }

    /// The error for a pattern naming the static `name`, which isn't a constant: one place
    /// in memory, which `static mut` code can change as it runs.
    fn static_in_pattern(&self, name: Ident, mutability: Mutability) -> Diag {
        let diag = Diag::error(format!(
            "a pattern can't match the static `{}`",
            name.symbol
        ))
        .code("E0530")
        .primary(name.span, "");
        match mutability {
            Mutability::Mut => diag
                .note("its value can change as the code runs, so it isn't a constant")
                .help("to compare with it, use `==` in a guard; to bind a new variable, give it another name"),
            Mutability::Const => diag
                .note("a `static` is a place in memory, not a constant")
                .help("to match its value, make it a `const`; or compare with `==` in a guard"),
        }
    }
}
