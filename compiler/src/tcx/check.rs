//! Evaluating everything a file defines at the top level, and summarizing the results.

use std::{
    collections::{HashSet, VecDeque},
    fmt::Write,
};

use crate::{
    hir::{DefId, DefKind, Hir},
    span::Span,
    tcx::{AdtFields, TyCtxt},
    ty::{Instance, TyKind},
};

impl TyCtxt<'_> {
    /// Evaluates every global and `const` block, works out the layout of every struct and
    /// enum, and type-checks functions. Errors go to the `DiagCtxt`. Returns a summary of
    /// what was computed, one line per definition (plus a line per field).
    pub fn check_file(&self) -> String {
        let mut out = String::new();
        let span = self.hir.def(Hir::ROOT).span;
        if let Ok(impls) = self.impls(span) {
            for header in &impls.concrete {
                self.check_lang_impl(header);
            }
            self.check_impls(&impls);
        }
        self.check_queryable();
        for (def, d) in self.hir.defs.iter_enumerated() {
            if matches!(d.kind, DefKind::Alias { .. }) {
                crate::eval::check_alias(self, def);
            }
            self.check_placement_attrs(def);
        }
        self.check_module(Hir::ROOT, &mut out);
        self.check_bodies();
        out
    }

    /// Type-checks every function that isn't generic and captures nothing, whether it's
    /// called or not, and then each generic instance they call, and so on; and builds the
    /// MIR of each that runs at run time.
    fn check_bodies(&self) {
        let mut queue: VecDeque<(Instance, Span)> = VecDeque::new();
        for (def, d) in self.hir.defs.iter_enumerated() {
            let DefKind::Fn(f) = &d.kind else {
                continue;
            };
            // A trait's methods are checked for each type that implements them.
            let in_trait = d
                .parent
                .is_some_and(|p| matches!(self.hir.def(p).kind, DefKind::Trait(_)));
            if f.body.is_none()
                || in_trait
                || !f.generics.is_empty()
                || f.params.iter().any(|p| p.is_const)
                || !self.captures(def).is_empty()
            {
                continue;
            }
            queue.push_back((Instance::mono(def), d.span));
        }
        // A trait's defaults, for each type whose impl (one without parameters) leaves
        // them out, checked where the impl is.
        if let Ok(impls) = self.impls(self.hir.def(Hir::ROOT).span) {
            for header in &impls.concrete {
                let (Some(tr), DefKind::Impl(imp)) =
                    (&header.of_trait, &self.hir.def(header.def).kind)
                else {
                    continue;
                };
                let span = self.hir.expr(imp.self_ty).span;
                for inst in self.default_items(tr, &imp.items, header.self_ty) {
                    let DefKind::Fn(f) = &self.hir.def(inst.def).kind else {
                        continue;
                    };
                    if f.generics.is_empty() && !f.params.iter().any(|p| p.is_const) {
                        queue.push_back((inst, span));
                    }
                }
            }
        }
        let mut seen = HashSet::new();
        while let Some((inst, span)) = queue.pop_front() {
            if !seen.insert(inst.clone()) {
                continue;
            }
            if let Ok(results) = self.typeck(&inst, span) {
                queue.extend(results.instances.iter().cloned());
                if !results.comptime_only
                    && self.mir(&inst, span).is_ok()
                    && let DefKind::Fn(f) = &self.hir.def(inst.def).kind
                    && let Some(constness) = f.constness
                {
                    crate::mir::constness::check(self, &inst, constness);
                }
            }
        }
    }

    /// The MIR of each function checked, for `--mir`, leaving out `core`'s.
    pub fn mir_summary(&self) -> String {
        let mut out = String::new();
        for inst in self.checked.borrow().iter() {
            let span = self.hir.def(inst.def).span;
            if self.in_core(inst.def) || self.typeck(inst, span).is_ok_and(|r| r.comptime_only) {
                continue;
            }
            if let Ok(body) = self.mir(inst, span) {
                if !out.is_empty() {
                    out.push('\n');
                }
                out.push_str(&crate::mir::pretty::print(self, &body));
            }
        }
        out
    }

    /// The types `typeck` found, for `--types`: each function checked, with its locals.
    pub fn types_summary(&self) -> String {
        let mut out = String::new();
        for inst in self.checked.borrow().iter() {
            if let Ok(results) = self.typeck(inst, self.hir.def(inst.def).span)
                && !results.comptime_only
                && !self.in_core(inst.def)
            {
                self.typeck_summary(inst, &results, &mut out);
            }
        }
        out
    }

    /// Checks a module's items, and its modules' in turn. Items of modules other than the
    /// root are summarized with their paths: `const net.PORT: u16 = 80`.
    fn check_module(&self, module: DefId, out: &mut String) {
        let DefKind::Mod { items } = &self.hir.def(module).kind else {
            unreachable!("not a module");
        };
        for &item in items {
            let def = self.hir.def(item);
            let name_span = def.name.map_or(def.span, |n| n.span);
            match &def.kind {
                DefKind::Mod { .. } => self.check_module(item, out),
                DefKind::Global(_) | DefKind::Const { .. } => {
                    let keyword = match &def.kind {
                        DefKind::Global(g) if g.mutability == crate::ast::Mutability::Mut => {
                            "static mut"
                        }
                        DefKind::Global(_) => "static",
                        _ => "const",
                    };
                    if let Ok(value) = self.eval_def(item, name_span)
                        && let Ok(ty) = self.global_ty(item, name_span)
                    {
                        let _ = writeln!(
                            out,
                            "{keyword} {}: {} = {}",
                            self.hir.def_path(item),
                            self.ty_to_string(ty),
                            self.value_to_string(&value)
                        );
                    }
                }
                DefKind::Comptime { .. } => {
                    let _ = self.eval_def(item, def.span);
                }
                // A generic one has no layout of its own: each instance, as `Option.<u8>`,
                // is worked out where it's used.
                DefKind::Struct(_) | DefKind::Enum(_) if !self.adt_generics(item).is_empty() => {}
                DefKind::Struct(_) | DefKind::Enum(_) => self.summarize_type(item, name_span, out),
                // Functions are type-checked afterwards, by `check_bodies`.
                _ => {}
            }
        }
    }

    fn summarize_type(&self, def: crate::hir::DefId, span: crate::span::Span, out: &mut String) {
        let Ok(crate::eval::Value::Type(ty)) = self.eval_def(def, span) else {
            return;
        };
        let Ok(layout) = self.layout_of(ty, span) else {
            return;
        };
        let Ok(fields) = self.adt_fields(ty, span) else {
            return;
        };
        let keyword = if matches!(self.kind(ty), TyKind::Adt(_)) && self.is_enum(ty) {
            "enum"
        } else {
            "struct"
        };
        let _ = write!(
            out,
            "{keyword} {}: size {}, align {}",
            self.ty_to_string(ty),
            layout.size,
            layout.align
        );
        match &*fields {
            AdtFields::Struct(fields) => {
                out.push('\n');
                for (field, offset) in fields.iter().zip(&layout.field_offsets) {
                    let _ = writeln!(
                        out,
                        "    {}: {} at {offset}",
                        field.name.symbol,
                        self.ty_to_string(field.ty)
                    );
                }
            }
            AdtFields::Enum(info) => {
                let _ = writeln!(out, ", repr {}", info.repr.name());
                for variant in &info.variants {
                    let _ = writeln!(out, "    {} = {}", variant.name.symbol, variant.discr);
                }
            }
        }
    }
}
