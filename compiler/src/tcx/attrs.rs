//! The attributes that say where and how a definition goes in the object file:
//! `#[link_section = ".x"]`, `#[align(N)]` and `#[no_mangle]`. Each takes its value written
//! out, so it's known without evaluating anything, as layouts are worked out.

use crate::{
    ast::LiteralKind,
    diagnostics::Diag,
    hir::{Attr, AttrArgs, DefId, DefKind, ExprId, ExprKind},
    symbol::Symbol,
    tcx::TyCtxt,
};

/// The widest alignment `#[align(..)]` can ask for, as LLVM allows.
const MAX_ALIGN: u64 = 1 << 32;

impl TyCtxt<'_> {
    fn attr(&self, def: DefId, name: &str) -> Option<&Attr> {
        self.hir
            .def(def)
            .attrs
            .iter()
            .find(|a| a.name.symbol.as_str() == name)
    }

    /// The section `#[link_section = ".x"]` puts `def` in.
    pub fn link_section(&self, def: DefId) -> Option<Symbol> {
        match self.attr(def, "link_section")?.args {
            AttrArgs::Value(value) => self.str_literal(value),
            _ => None,
        }
    }

    /// The alignment `#[align(N)]` gives `def`, at least: a function's or a `static`'s
    /// address, or every value of a struct or enum.
    pub fn align_attr(&self, def: DefId) -> Option<u64> {
        match &self.attr(def, "align")?.args {
            AttrArgs::List(args) => match args[..] {
                [n] => self
                    .int_literal(n)
                    .filter(|n| n.is_power_of_two() && *n <= MAX_ALIGN),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether `#[no_mangle]` exports `def` under its own name, for a linker script, the
    /// assembly, or C to refer to.
    pub fn is_no_mangle(&self, def: DefId) -> bool {
        self.attr(def, "no_mangle").is_some()
    }

    fn str_literal(&self, expr: ExprId) -> Option<Symbol> {
        match &self.hir.expr(expr).kind {
            ExprKind::Literal(lit) => match lit.kind {
                LiteralKind::Str(s) => Some(s),
                _ => None,
            },
            _ => None,
        }
    }

    fn int_literal(&self, expr: ExprId) -> Option<u64> {
        let ExprKind::Literal(lit) = &self.hir.expr(expr).kind else {
            return None;
        };
        let LiteralKind::Int(digits) = lit.kind else {
            return None;
        };
        let digits = digits.as_str().to_ascii_lowercase().replace('_', "");
        let (radix, rest) = match digits.get(..2) {
            Some("0x") => (16, &digits[2..]),
            Some("0o") => (8, &digits[2..]),
            Some("0b") => (2, &digits[2..]),
            _ => (10, &digits[..]),
        };
        u64::from_str_radix(rest, radix).ok()
    }

    /// Reports these attributes where they're misused: on something they can't apply to,
    /// or with a value that isn't one.
    pub(super) fn check_placement_attrs(&self, def: DefId) {
        let d = self.hir.def(def);
        // A function with a body, and one of its own: not a trait's or a generic one.
        let lone_fn = matches!(&d.kind, DefKind::Fn(f) if f.body.is_some() && f.generics.is_empty())
            && self.captures(def).is_empty();
        let in_trait = d
            .parent
            .is_some_and(|p| matches!(self.hir.def(p).kind, DefKind::Trait(_)));
        let placed = (lone_fn && !in_trait) || matches!(d.kind, DefKind::Global(_));
        for attr in &d.attrs {
            let name = attr.name.symbol.as_str();
            let (fits, wants) = match name {
                "link_section" => (placed, "a function or a `static`"),
                "no_mangle" => (placed, "a function or a `static`"),
                "align" => (
                    placed || matches!(d.kind, DefKind::Struct(_) | DefKind::Enum(_)),
                    "a function, a `static`, a struct or an enum",
                ),
                _ => continue,
            };
            if !fits {
                let mut diag =
                    Diag::error(format!("`#[{name}]` goes on {wants}")).primary(attr.span, "");
                if matches!(d.kind, DefKind::Fn(_)) {
                    diag = diag.note("not a generic function, or a trait's: it has no one place in the object file");
                }
                self.dcx.emit(diag);
                continue;
            }
            let ok = match name {
                "link_section" => self.link_section(def).is_some(),
                "align" => self.align_attr(def).is_some(),
                _ => matches!(attr.args, AttrArgs::None),
            };
            if !ok {
                let (form, note) = match name {
                    "link_section" => (
                        "#[link_section = \".text.init\"]",
                        "the section's name is a string, written out",
                    ),
                    "align" => (
                        "#[align(4096)]",
                        "the alignment is a power of two, written out, up to 2^32",
                    ),
                    _ => ("#[no_mangle]", "it takes nothing"),
                };
                self.dcx.emit(
                    Diag::error(format!("`#[{name}]` written wrong"))
                        .primary(attr.span, "")
                        .note(note)
                        .help(format!("write it as `{form}`")),
                );
            }
        }
    }
}
