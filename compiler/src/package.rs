//! Loading a package's files: the root file, and for each `mod name;` in it, the file
//! holding that module, recursively.
//!
//! The root file's modules are next to it, and a module's own modules are in a directory
//! named after it. So with `main.oc` as the root, `mod net;` is `net/mod.oc` if there is
//! one, or else `net.oc`, and `mod tcp;` inside it is `net/tcp.oc`. An inline module
//! `mod a { mod b; }` counts as a directory too: `b` is `a/b.oc`.
//!
//! A program is its root package, `core`, and the packages they `@import`, found by
//! [`Loader::load_program`]: there's no manifest. `@import("alloc")` is the sysroot's
//! `alloc/lib.oc`; `@import("../json")` is `../json/lib.oc` from the importing file, and
//! `@import("./util.oc")` that file. A package is known by its root file's path, so two
//! imports of the same one are one package.

use std::{
    collections::HashMap,
    io,
    path::{Component, Path, PathBuf},
};

use crate::{
    ast::{self, ExprKind, Stmt},
    diagnostics::{Diag, DiagCtxt, similar_name},
    lexer::{Lexer, unescape},
    parser::Parser,
    source_map::{SourceMap, SourceMapError},
    span::Span,
    token::{TokenKind, tok},
};

pub struct Loader<'a> {
    pub source_map: &'a mut SourceMap,
    pub dcx: &'a DiagCtxt,
    /// Reads a file: from disk, or in tests, from memory.
    pub read: &'a mut dyn FnMut(&Path) -> io::Result<String>,
    /// The `@import("..")`s in the files parsed so far and not yet loaded: the string's
    /// span, its value, and the directory of the file it's in.
    found: Vec<(Span, String, PathBuf)>,
}

/// A program's packages, as [`Loader::load_program`] finds them.
pub struct Program {
    pub root: Vec<Stmt>,
    /// Each other package, with its name: `core` first.
    pub packages: Vec<(String, Vec<Stmt>)>,
    /// For each `@import("..")`, by its string's span, the index of its package in
    /// `packages`.
    pub imports: HashMap<Span, usize>,
}

impl Program {
    /// The packages, as [`hir::lower`](crate::hir::lower) takes them.
    pub fn deps(&self) -> Vec<(&str, &[Stmt])> {
        self.packages
            .iter()
            .map(|(name, stmts)| (name.as_str(), stmts.as_slice()))
            .collect()
    }
}

impl<'a> Loader<'a> {
    pub fn new(
        source_map: &'a mut SourceMap,
        dcx: &'a DiagCtxt,
        read: &'a mut dyn FnMut(&Path) -> io::Result<String>,
    ) -> Self {
        Loader {
            source_map,
            dcx,
            read,
            found: vec![],
        }
    }

    /// Loads the program whose root file is `root`: its package, `core` from `sysroot`, and
    /// every package they import, and those import, and so on. Errors about imports go to
    /// the `DiagCtxt`; one about `root` or `core` is returned.
    pub fn load_program(&mut self, root: &Path, sysroot: &Path) -> Result<Program, String> {
        let root = self.load_package(root)?;

        let core_path = sysroot.join("core").join("lib.oc");
        let core = self
            .load_package(&core_path)
            .map_err(|e| format!("{e}; the sysroot is `{}`", sysroot.display()))?;

        let mut program = Program {
            root,
            packages: vec![("core".to_string(), core)],
            imports: HashMap::new(),
        };

        let mut known: HashMap<PathBuf, usize> = HashMap::from([(package_key(&core_path), 0)]);
        let mut next = 0;
        while let Some((span, name, dir)) = self.found.get(next).cloned() {
            next += 1;

            let Some(path) = import_path(&name, &dir, sysroot) else {
                self.dcx.emit(
                    Diag::error(format!("`{name}` isn't a package"))
                        .primary(span, "")
                        .help("name a package of the sysroot, as `\"alloc\"`, or give a path starting with `./` or `../`"),
                );
                continue;
            };

            let key = package_key(&path);
            if let Some(&index) = known.get(&key) {
                program.imports.insert(span, index);
                continue;
            }
            match self.load_package(&path) {
                Ok(stmts) => {
                    let index = program.packages.len();
                    program.packages.push((package_name(&name, &path), stmts));
                    known.insert(key, index);
                    program.imports.insert(span, index);
                }
                Err(_) => {
                    let what = if is_path(&name) {
                        "the package at"
                    } else {
                        "the sysroot's package"
                    };
                    let mut diag = Diag::error(format!("can't find {what} `{name}`"))
                        .primary(span, format!("there's no `{}`", path.display()));
                    if !is_path(&name) {
                        let packages: Vec<String> = std::fs::read_dir(sysroot)
                            .into_iter()
                            .flatten()
                            .flatten()
                            .filter(|e| e.path().join("lib.oc").exists())
                            .map(|e| e.file_name().to_string_lossy().into_owned())
                            .collect();
                        if let Some(similar) =
                            similar_name(&name, packages.iter().map(String::as_str))
                        {
                            diag = diag.help(format!(
                                "the sysroot has a package with a similar name: `{similar}`"
                            ));
                        }
                    }
                    self.dcx.emit(diag);
                }
            }
        }
        Ok(program)
    }

    /// Parses the package whose root file is `root`, with every module's file loaded.
    /// Errors about the files of modules go to the `DiagCtxt`; one about the root file is
    /// returned, since there's nothing to point at.
    pub fn load_package(&mut self, root: &Path) -> Result<Vec<Stmt>, String> {
        let src =
            (self.read)(root).map_err(|e| format!("couldn't read `{}`: {e}", root.display()))?;
        let mut stmts = self
            .parse(root, src)
            .map_err(|_| format!("`{}` is too large", root.display()))?;
        let dir = root.parent().unwrap_or(Path::new(""));
        self.load_modules(&mut stmts, dir);
        Ok(stmts)
    }

    fn parse(&mut self, path: &Path, src: String) -> Result<Vec<Stmt>, SourceMapError> {
        let file = self.source_map.add_file(path.display().to_string(), src)?;
        let tokens: Vec<_> = Lexer::new(&file.src, file.start).collect();
        // `@import("name")`: the string has to be written out, so the package can be
        // loaded before anything is worked out.
        let dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
        let code: Vec<_> = tokens
            .iter()
            .filter(|t| t.kind != TokenKind::Comment)
            .collect();
        for w in code.windows(5) {
            if w[0].kind == tok![@]
                && w[1].kind == TokenKind::Ident(crate::symbol::Symbol::new("import"))
                && w[2].kind == tok!['(']
                && let TokenKind::String { prefix, symbol } = w[3].kind
                && prefix.as_str().is_empty()
                && w[4].kind == tok![')']
                && let Ok(name) = unescape(symbol.as_str())
            {
                self.found.push((w[3].span, name, dir.clone()));
            }
        }
        Ok(Parser::new(tokens, file.end(), self.dcx).parse_source_file())
    }

    /// Loads the files of the `mod name;` items in `stmts`, a module whose submodules are in
    /// `dir`.
    fn load_modules(&mut self, stmts: &mut [Stmt], dir: &Path) {
        for stmt in stmts {
            let (ast::StmtKind::Expr(e) | ast::StmtKind::Semi(e)) = &mut stmt.kind;
            let ExprKind::Mod(m) = &mut item_mut(e).kind else {
                continue;
            };

            // Anonymous modules are expressions, not items; lowering reports them.
            let Some(name) = m.name else { continue };

            let sub_dir = dir.join(name.symbol.as_str());

            if m.body.is_none() {
                // `name/mod.oc`, through `read` so that tests can have one, or else `name.oc`.
                let mod_path = sub_dir.join("mod.oc");
                let file_path = dir.join(format!("{}.oc", name.symbol));
                let (path, read) = match (self.read)(&mod_path) {
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        let read = (self.read)(&file_path);
                        (file_path.clone(), read)
                    }
                    read => {
                        // `name.oc` would be ignored without a word.
                        if read.is_ok() && (self.read)(&file_path).is_ok() {
                            self.dcx.emit(
                                Diag::warning(format!("module `{}` has two files", name.symbol))
                                    .primary(name.span, format!("this is `{}`", mod_path.display()))
                                    .note(format!("`{}` is ignored", file_path.display()))
                                    .help("remove or rename one of them"),
                            );
                        }
                        (mod_path.clone(), read)
                    }
                };

                m.body = Some(match read {
                    Ok(src) => match self.parse(&path, src) {
                        Ok(stmts) => stmts,
                        Err(_) => {
                            self.dcx.emit(
                                Diag::error(format!(
                                    "the file of module `{}` is too large",
                                    name.symbol
                                ))
                                .primary(name.span, ""),
                            );
                            vec![]
                        }
                    },
                    Err(error) => {
                        self.dcx.emit(
                            Diag::error(format!(
                                "couldn't read the file of module `{}`",
                                name.symbol
                            ))
                            .code("E0583")
                            .primary(name.span, error.to_string())
                            .help(if path == mod_path {
                                format!("`{}` is there but can't be read", path.display())
                            } else {
                                format!(
                                    "create `{}` or `{}`, or write the module here: `mod {} {{ .. }}`",
                                    file_path.display(),
                                    mod_path.display(),
                                    name.symbol
                                )
                            }),
                        );
                        vec![]
                    }
                });
            }

            let body = m.body.as_mut().expect("loaded above");

            self.load_modules(body, &sub_dir);
        }
    }
}

/// Whether `name`, in `@import(name)`, is a path rather than a sysroot package's name.
fn is_path(name: &str) -> bool {
    name.starts_with("./") || name.starts_with("../") || name.starts_with('/')
}

/// The root file of the package `@import(name)` names, in a file in `dir`: a sysroot
/// package's, a directory's `lib.oc`, or a file. `None` if `name` is neither a path nor a
/// package's name.
fn import_path(name: &str, dir: &Path, sysroot: &Path) -> Option<PathBuf> {
    if is_path(name) {
        let path = normalize(&dir.join(name));
        return Some(if name.ends_with(".oc") {
            path
        } else {
            path.join("lib.oc")
        });
    }
    let simple = !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_');
    simple.then(|| sysroot.join(name).join("lib.oc"))
}

/// What a package is known by: its root file's path, with links followed where it's on
/// disk.
fn package_key(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// `path` without `.`, and without `..` after a directory's name: `a/../b/./c` is `b/c`.
fn normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir
                if matches!(out.components().next_back(), Some(Component::Normal(_))) =>
            {
                out.pop();
            }
            _ => out.push(part),
        }
    }
    out
}

/// The name a package's items are shown under: a sysroot package's own, or for a path,
/// its directory's (or file's) name.
fn package_name(name: &str, path: &Path) -> String {
    if !is_path(name) {
        return name.to_string();
    }
    let named = if name.ends_with(".oc") {
        path.file_stem()
    } else {
        path.parent().and_then(Path::file_name)
    };
    named.map_or_else(|| name.to_string(), |n| n.to_string_lossy().into_owned())
}

/// The item inside `#[attrs]` and `pub`.
fn item_mut(mut e: &mut ast::Expr) -> &mut ast::Expr {
    loop {
        match e.kind {
            ExprKind::Attributed(_, ref mut inner) | ExprKind::Pub(_, ref mut inner) => e = inner,
            _ => return e,
        }
    }
}

/// Reads files from disk.
pub fn read_file(path: &Path) -> io::Result<String> {
    std::fs::read_to_string(path)
}

/// For tests: files held in memory, by path.
#[cfg(test)]
pub fn read_from(files: &[(&str, &str)]) -> impl FnMut(&Path) -> io::Result<String> {
    use std::path::PathBuf;
    let files: Vec<(PathBuf, String)> = files
        .iter()
        .map(|(p, s)| (PathBuf::from(p), s.to_string()))
        .collect();
    move |path| {
        files
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, s)| s.clone())
            .ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))
    }
}
