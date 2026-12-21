//! Checking each trait impl against its trait, and impls against each other.
//!
//! An impl of a trait must give each item the trait declares without a default, and
//! nothing the trait doesn't declare. A method's parameter and return types must be the
//! trait's, with `Self` as the impl's type, and the type must implement the trait's
//! supertraits. Two impls of one trait for one type conflict, as do two inherent impls
//! giving one type an item of the same name.
//!
//! Signatures and supertraits are checked for impls without parameters only. A generic
//! impl's items are checked by name; its types are worked out when it's matched, so it
//! isn't checked against the trait as a whole yet. Overlap between two generic impls isn't
//! found either.

use std::collections::HashMap;

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{self, Value, plural},
    hir::{DefId, DefKind, ExprKind, Impl, PatId, Res},
    span::Span,
    symbol::Symbol,
    tcx::{ImplHeader, Impls, LangItem, QueryKind, TyCtxt},
    ty::{Instance, Ty, TyKind},
};

impl TyCtxt<'_> {
    pub(super) fn check_impls(&self, impls: &Impls) {
        for &def in &impls.generic {
            eval::check_impl_params(self, def);
        }
        for (def, d) in self.hir.defs.iter_enumerated() {
            let DefKind::Impl(imp) = &d.kind else {
                continue;
            };
            let Some(of_trait) = imp.of_trait else {
                continue;
            };
            let header = impls.concrete.iter().find(|h| h.def == def);
            let trait_def = match header {
                Some(h) => h.of_trait.as_ref().map(|t| t.def),
                // Its header had an error, already reported.
                None if !impls.generic.contains(&def) => continue,
                None => self.trait_named(of_trait),
            };
            let Some(trait_def) = trait_def else { continue };
            self.check_impl_items(def, imp, trait_def, header);
            if self.lang_item(LangItem::Drop) == Some(trait_def) {
                eval::check_drop_impl(self, def, header);
            }
            if let Some(header) = header {
                self.check_supertraits(header);
                // Each associated constant's value, against its trait's `where` clause.
                let span = self.hir.expr(imp.self_ty).span;
                let given = imp.items.iter().copied().map(Instance::mono);
                for inst in given.chain(self.default_items(
                    header.of_trait.as_ref().expect("an impl of a trait"),
                    &imp.items,
                    header.self_ty,
                )) {
                    if matches!(self.hir.def(inst.def).kind, DefKind::AssocConst { .. }) {
                        let _ = self.assoc_const_value(&inst, header.self_ty, span);
                    }
                }
            }
        }
        self.check_overlap(impls);
    }

    /// The value of `inst`, an associated constant of `ty`: an impl's (a generic impl's,
    /// with the impl's parameters), or a trait's default with `Self` as `ty`. If it's of a
    /// trait, it's checked against the `where` clause of the trait's item.
    pub fn assoc_const_value(
        &self,
        inst: &Instance,
        ty: Ty,
        span: Span,
    ) -> Result<Value, ErrorReported> {
        // A trait's own item, for a `dyn` of it.
        if let Some(self_ty) = inst.self_ty
            && let TyKind::Dyn(_) = self.kind(self_ty)
            && self
                .hir
                .def(inst.def)
                .parent
                .is_some_and(|p| matches!(self.hir.def(p).kind, DefKind::Trait(_)))
        {
            return self.dyn_assoc_const(inst, self_ty, span);
        }
        let value = if inst.captures.is_empty() && inst.self_ty.is_none() {
            self.eval_def(inst.def, span)?
        } else {
            self.query(
                &self.eval_const_expr_cache,
                inst.clone(),
                QueryKind::EvalConstExpr(inst.clone()),
                span,
                || eval::eval_const_expr(self, inst, span),
            )?
        };
        self.check_assoc_where(inst, ty, &value, span)?;
        Ok(value)
    }

    /// `value`, of `inst`, an associated constant of `ty`, against the `where` clause of the
    /// trait's item it's the value of.
    fn check_assoc_where(
        &self,
        inst: &Instance,
        ty: Ty,
        value: &Value,
        span: Span,
    ) -> Result<(), ErrorReported> {
        let Some(tr) = self.trait_of_item(inst, ty, span)? else {
            return Ok(());
        };
        let DefKind::Trait(t) = &self.hir.def(tr.def).kind else {
            return Ok(());
        };
        let name = self.item_name(inst.def);
        let Some(trait_item) = t
            .items
            .iter()
            .copied()
            .find(|&item| self.item_name(item) == name)
        else {
            return Ok(());
        };
        let item = self.trait_item_instance(&tr, trait_item, Some(ty));
        let failures = eval::assoc_where_failures(self, &item, value)?;
        if failures.is_empty() {
            return Ok(());
        }
        let name = name.expect("an associated constant has a name");
        let trait_name = self.instance_name(&tr);
        let value_str = self.value_to_string(value);
        // At the impl's item; for a default, where it's used.
        let primary = if self.hir.def(inst.def).parent == Some(tr.def) {
            span
        } else {
            match &self.hir.def(inst.def).kind {
                DefKind::AssocConst { value: Some(v), .. } => self.hir.expr(*v).span,
                _ => self.item_name_span(inst.def),
            }
        };
        let mut diag = Diag::error(format!(
            "`{name}` doesn't meet the `where` clause of `{trait_name}.{name}`"
        ))
        .code("E0277")
        .primary(
            primary,
            format!("`{name}` is `{value_str}` for `{}`", self.ty_to_string(ty)),
        );
        for (span, label) in failures {
            diag = diag.secondary(span, label);
        }
        // A generic impl's: which use made it this type.
        if !inst.captures.is_empty() && primary != span {
            diag = diag.span_note(span, format!("`{}` is used here", self.ty_to_string(ty)));
        }
        self.dcx.emit_once(diag);
        Err(ErrorReported)
    }

    /// The instance of `item`, an item of the trait `tr` (an instance: `From<u8>`), with
    /// `Self` as `self_ty`. What it captures is the trait's `<..>` parameters it uses, and
    /// what the trait captures of functions it's in.
    pub fn trait_item_instance(&self, tr: &Instance, item: DefId, self_ty: Option<Ty>) -> Instance {
        let params = self.adt_generics(tr.def);
        let trait_captures = self.captures(tr.def);
        let captures = self
            .captures(item)
            .iter()
            .map(|pat| {
                let param = params
                    .iter()
                    .position(|p| p.pat == *pat)
                    .and_then(|i| tr.generics.get(i));
                let capture = || {
                    trait_captures
                        .iter()
                        .position(|p| p == pat)
                        .and_then(|i| tr.captures.get(i))
                };
                param.or_else(capture).cloned().unwrap_or(Value::UNIT)
            })
            .collect();
        Instance {
            self_ty,
            ..Instance::new(item, captures)
        }
    }

    /// The trait `item`, an instance of a trait's item, is of, with the trait's `<..>`
    /// parameters and captures: the other way from
    /// [`trait_item_instance`](Self::trait_item_instance).
    pub(super) fn trait_of_trait_item(&self, item: &Instance) -> Option<Instance> {
        let tr = self.hir.def(item.def).parent?;
        let item_captures = self.captures(item.def);
        let value_of = |pat: PatId| {
            item_captures
                .iter()
                .position(|&p| p == pat)
                .map(|i| item.captures[i].clone())
        };
        let generics: Option<Vec<Value>> = self
            .adt_generics(tr)
            .iter()
            .map(|p| value_of(p.pat))
            .collect();
        let captures: Option<Vec<Value>> =
            self.captures(tr).iter().map(|&pat| value_of(pat)).collect();
        Some(Instance {
            generics: generics?.into(),
            ..Instance::new(tr, captures?.into())
        })
    }

    /// The item of the trait that `item`, an item of an impl of the trait, gives: the one
    /// of the same name, as an instance with `Self` as `self_ty`. For an impl without
    /// parameters, with the trait's `<..>` parameters; a generic impl's are only known
    /// when it's matched.
    pub fn trait_item_of(&self, item: DefId, self_ty: Option<Ty>) -> Option<Instance> {
        let imp = self.hir.def(item).parent?;
        let DefKind::Impl(i) = &self.hir.def(imp).kind else {
            return None;
        };
        let header = self.impls(self.hir.def(imp).span).ok().and_then(|impls| {
            impls
                .concrete
                .iter()
                .find(|h| h.def == imp)
                .and_then(|h| h.of_trait.clone())
        });
        let tr = match header {
            Some(tr) => tr,
            None => Instance::mono(self.trait_named(i.of_trait?)?),
        };
        let DefKind::Trait(t) = &self.hir.def(tr.def).kind else {
            return None;
        };
        let name = self.item_name(item)?;
        let trait_item = t
            .items
            .iter()
            .copied()
            .find(|&i| self.item_name(i) == Some(name))?;
        Some(self.trait_item_instance(&tr, trait_item, self_ty))
    }

    /// Whether `item` is an item of an impl of a trait, or of a trait (a default).
    pub(super) fn in_trait_impl(&self, item: DefId) -> bool {
        self.hir
            .def(item)
            .parent
            .is_some_and(|p| match &self.hir.def(p).kind {
                DefKind::Impl(imp) => imp.of_trait.is_some(),
                DefKind::Trait(_) => true,
                _ => false,
            })
    }

    /// The trait whose impl for `ty` the item `item` is in, or whose default it is.
    pub fn trait_of_item(
        &self,
        item: &Instance,
        ty: Ty,
        span: Span,
    ) -> Result<Option<Instance>, ErrorReported> {
        let Some(imp) = self.hir.def(item.def).parent else {
            return Ok(None);
        };
        if let DefKind::Trait(_) = self.hir.def(imp).kind {
            return Ok(self.trait_of_trait_item(item));
        }
        let impls = self.impls(span)?;
        if let Some(header) = impls.concrete.iter().find(|h| h.def == imp) {
            return Ok(header.of_trait.clone());
        }
        Ok(self.match_impl(imp, ty)?.and_then(|m| m.of_trait.clone()))
    }

    /// Of the items named `name` that impls of traits give `ty`, the one, if they're all of
    /// one trait. (Two impls of one trait conflict, which is reported elsewhere.) Items of
    /// two traits are an error: which is meant can be said with `Trait.name`. So is one of
    /// impls of a generic trait for different parameters, `From<u8>` and `From<u16>`, as
    /// which is meant depends on the arguments: a call's are looked at with
    /// [`trait_candidates`](Self::trait_candidates).
    pub(super) fn one_trait_item(
        &self,
        ty: Ty,
        name: Symbol,
        found: Vec<Instance>,
        span: Span,
    ) -> Result<Option<Instance>, ErrorReported> {
        let mut candidates = self.trait_candidates(ty, name, found, span)?;
        if candidates.len() <= 1 {
            return Ok(candidates.pop().map(|(item, _)| item));
        }
        let ty = self.ty_to_string(ty);
        let tr = self.def_name(candidates[0].1.def);
        let names: Vec<String> = candidates
            .iter()
            .map(|(_, tr)| format!("`{}.{name}`", self.instance_name(tr)))
            .collect();
        self.dcx.emit_once(
            Diag::error(format!(
                "can't tell which impl of `{tr}` for `{ty}` this `{name}` is from"
            ))
            .code("E0283")
            .primary(span, "")
            .help(format!("say which: {}", names.join(" or "))),
        );
        Err(ErrorReported)
    }

    /// The items named `name`, from `found`, that impls of traits give `ty`, one for each
    /// trait (an impl's, or a default), with the trait. More than one only if they're of
    /// impls of a generic trait for different parameters; items of two traits are an
    /// error.
    pub fn trait_candidates(
        &self,
        ty: Ty,
        name: Symbol,
        found: Vec<Instance>,
        span: Span,
    ) -> Result<Vec<(Instance, Instance)>, ErrorReported> {
        let mut traits: Vec<(Instance, Instance)> = vec![];
        for item in found {
            if let Some(tr) = self.trait_of_item(&item, ty, span)?
                && !traits.iter().any(|(_, t)| *t == tr)
            {
                traits.push((item, tr));
            }
        }
        let mut defs: Vec<DefId> = traits.iter().map(|(_, tr)| tr.def).collect();
        defs.dedup();
        if defs.len() <= 1 {
            return Ok(traits);
        }
        let traits: Vec<(Instance, &Instance)> =
            traits.iter().map(|(item, tr)| (tr.clone(), item)).collect();
        let ty = self.ty_to_string(ty);
        let mut diag = Diag::error("multiple applicable items in scope")
            .code("E0034")
            .primary(span, format!("multiple `{name}` found"));
        for (i, (tr, item)) in traits.iter().enumerate() {
            diag = diag.secondary(
                self.item_name_span(item.def),
                format!(
                    "candidate #{} is in the impl of `{}` for `{ty}`",
                    i + 1,
                    self.instance_name(tr)
                ),
            );
        }
        let diag = if traits
            .iter()
            .all(|(_, item)| matches!(self.hir.def(item.def).kind, DefKind::Fn(_)))
        {
            let names: Vec<String> = traits
                .iter()
                .map(|(tr, _)| format!("`{}.{name}(..)`", self.instance_name(tr)))
                .collect();
            diag.help(format!(
                "say which with the trait's name: {}",
                names.join(" or ")
            ))
        } else {
            let tr = self.def_name(traits[0].0.def);
            diag.help(format!("in generic code, a `where` bound says which: under `where T: {tr}`, `T.{name}` is `{tr}`'s"))
        };
        self.dcx.emit_once(diag);
        Err(ErrorReported)
    }

    /// The trait an expression names without needing to be evaluated: a generic impl's
    /// trait, which may be written in terms of its parameters, is only evaluated when the
    /// impl is matched.
    /// The generic traits with an item `name` that generic impls give `ty` for `<..>`
    /// arguments only a call's arguments can say, so [`assoc_items`](Self::assoc_items)
    /// doesn't find them: `impl<const M: u16> Conv<@unsigned_int(M)> for u8`, for
    /// `u8.conv(x)`.
    pub fn open_impl_traits(
        &self,
        ty: Ty,
        name: Symbol,
        span: Span,
    ) -> Result<Vec<DefId>, ErrorReported> {
        let mut traits = vec![];
        for &def in &self.impls(span)?.generic {
            let DefKind::Impl(imp) = &self.hir.def(def).kind else {
                unreachable!("not an impl");
            };
            let Some(tr) = imp.of_trait.and_then(|tr| self.trait_named(tr)) else {
                continue;
            };
            let DefKind::Trait(t) = &self.hir.def(tr).kind else {
                continue;
            };
            let has_item = t
                .items
                .iter()
                .any(|&item| self.hir.def(item).name.is_some_and(|n| n.symbol == name));
            if !has_item || traits.contains(&tr) || self.match_impl(def, ty)?.is_some() {
                continue;
            }
            if crate::eval::matches_impl_type(self, def, ty)? {
                traits.push(tr);
            }
        }
        Ok(traits)
    }

    fn trait_named(&self, expr: crate::hir::ExprId) -> Option<DefId> {
        let def = match self.hir.expr(expr).kind {
            ExprKind::Name(_, Res::Def(def)) | ExprKind::Def(def) => def,
            // `From<T>`
            ExprKind::Instantiate(callee, _) => return self.trait_named(callee),
            _ => return None,
        };
        matches!(self.hir.def(def).kind, DefKind::Trait(_)).then_some(def)
    }

    /// `impl Trait for Type`, for pointing at.
    fn impl_header_span(&self, def: DefId) -> Span {
        let DefKind::Impl(imp) = &self.hir.def(def).kind else {
            unreachable!("not an impl");
        };
        Span::new(
            self.hir.def(def).span.lo(),
            self.hir.expr(imp.self_ty).span.hi(),
        )
    }

    fn item_name(&self, def: DefId) -> Option<Symbol> {
        self.hir.def(def).name.map(|n| n.symbol)
    }

    fn item_name_span(&self, def: DefId) -> Span {
        let d = self.hir.def(def);
        d.name.map_or(d.span, |n| n.span)
    }

    /// The items of an impl of `trait_def` against the trait's: none missing, none extra,
    /// each of the same kind, and (with the impl's `header`, for one without parameters)
    /// of the same types.
    fn check_impl_items(
        &self,
        def: DefId,
        imp: &Impl,
        trait_def: DefId,
        header: Option<&ImplHeader>,
    ) {
        let DefKind::Trait(tr) = &self.hir.def(trait_def).kind else {
            return;
        };
        let trait_name = self
            .hir
            .def(trait_def)
            .name
            .map_or_else(|| "trait".to_string(), |n| n.symbol.to_string());
        let trait_items: HashMap<Symbol, DefId> = tr
            .items
            .iter()
            .filter_map(|&item| Some((self.item_name(item)?, item)))
            .collect();

        for &item in &imp.items {
            let Some(name) = self.item_name(item) else {
                continue;
            };
            let impl_kind = &self.hir.def(item).kind;
            let Some(&trait_item) = trait_items.get(&name) else {
                let (code, what) = match impl_kind {
                    DefKind::Fn(_) => (Some("E0407"), "method"),
                    DefKind::AssocConst { .. } => (Some("E0438"), "const"),
                    _ => (None, "field"),
                };
                let mut diag = Diag::error(format!(
                    "{what} `{name}` is not a member of trait `{trait_name}`"
                ))
                .primary(
                    self.item_name_span(item),
                    format!("not a member of trait `{trait_name}`"),
                );
                if let Some(code) = code {
                    diag = diag.code(code);
                }
                self.dcx.emit(diag);
                continue;
            };
            let trait_kind = &self.hir.def(trait_item).kind;
            match (impl_kind, trait_kind) {
                (DefKind::Fn(_), DefKind::Fn(_)) => {
                    if let Some(header) = header
                        && let Some(tr) = &header.of_trait
                    {
                        let trait_item =
                            self.trait_item_instance(tr, trait_item, Some(header.self_ty));
                        self.check_method_sig(item, &trait_item, &trait_name);
                    }
                }
                // Left out, it's the trait's.
                (
                    DefKind::AssocConst { ty: Some(ty), .. },
                    DefKind::AssocConst {
                        ty: Some(trait_ty), ..
                    },
                ) => {
                    if let Some(header) = header
                        && let Some(tr) = &header.of_trait
                        && let Ok(found) = eval::assoc_const_ty(self, &Instance::mono(item))
                        && let Ok(expected) = eval::assoc_const_ty(
                            self,
                            &self.trait_item_instance(tr, trait_item, Some(header.self_ty)),
                        )
                        && found != expected
                    {
                        self.dcx.emit(
                            Diag::error(format!(
                                "implemented const `{name}` has an incompatible type for trait"
                            ))
                            .code("E0326")
                            .primary(
                                self.hir.expr(*ty).span,
                                self.expected_found(expected, found),
                            )
                            .secondary(self.hir.expr(*trait_ty).span, "type in trait"),
                        );
                    }
                }
                (DefKind::FieldMap { .. }, DefKind::TraitField { .. }) => {
                    if let Some(header) = header
                        && let Some(tr) = &header.of_trait
                    {
                        self.check_field_map(item, header.self_ty, tr, trait_item);
                    }
                }
                (DefKind::AssocConst { .. }, DefKind::AssocConst { .. }) => {}
                _ => {
                    let noun = |kind: &DefKind| match kind {
                        DefKind::Fn(_) => "a method",
                        DefKind::AssocConst { .. } => "an associated constant",
                        DefKind::FieldMap { .. } | DefKind::TraitField { .. } => "a field",
                        _ => "an item",
                    };
                    let code = match impl_kind {
                        DefKind::Fn(_) => Some("E0324"),
                        DefKind::AssocConst { .. } => Some("E0323"),
                        _ => None,
                    };
                    let mut diag = Diag::error(format!(
                        "`{name}` is {} here, but {} in trait `{trait_name}`",
                        noun(impl_kind),
                        noun(trait_kind)
                    ))
                    .primary(self.item_name_span(item), "doesn't match the trait")
                    .secondary(self.item_name_span(trait_item), "item in trait");
                    if let Some(code) = code {
                        diag = diag.code(code);
                    }
                    // `Item = u8;`, as associated types were once written.
                    if let (DefKind::FieldMap { .. }, DefKind::AssocConst { .. }) =
                        (impl_kind, trait_kind)
                        && let Some(trait_item) =
                            self.trait_item_of(item, header.map(|h| h.self_ty))
                        && let Ok(ty) = eval::assoc_const_ty(self, &trait_item)
                    {
                        let ty = self.ty_to_string(ty);
                        diag = diag.help(format!("give its value with `const {name}: {ty} = ..;`"));
                    }
                    self.dcx.emit(diag);
                }
            }
        }

        // What the trait declares without a default.
        let given: Vec<Symbol> = imp
            .items
            .iter()
            .filter_map(|&item| self.item_name(item))
            .collect();
        let missing: Vec<DefId> = tr
            .items
            .iter()
            .copied()
            .filter(|&item| {
                let required = match &self.hir.def(item).kind {
                    DefKind::Fn(f) => f.body.is_none(),
                    DefKind::AssocConst { value, .. } => value.is_none(),
                    _ => true,
                };
                required
                    && self
                        .item_name(item)
                        .is_some_and(|name| !given.contains(&name))
            })
            .collect();
        if !missing.is_empty() {
            let names: Vec<String> = missing
                .iter()
                .filter_map(|&item| self.item_name(item))
                .map(|n| format!("`{n}`"))
                .collect();
            let names = names.join(", ");
            let mut diag =
                Diag::error(format!("not all trait items implemented, missing: {names}"))
                    .code("E0046")
                    .primary(
                        self.impl_header_span(def),
                        format!("missing {names} in implementation"),
                    );
            for &item in &missing {
                let name = self.item_name(item).expect("only named items are missing");
                diag = diag.secondary(self.item_name_span(item), format!("`{name}` from trait"));
            }
            self.dcx.emit(diag);
        }
    }

    /// The parameters and return type of the impl's method `item` against the trait's
    /// `trait_item`, in which `Self` is `self_ty`.
    fn check_method_sig(&self, item: DefId, trait_inst: &Instance, trait_name: &str) {
        let trait_item = trait_inst.def;
        let (DefKind::Fn(f), DefKind::Fn(tf)) =
            (&self.hir.def(item).kind, &self.hir.def(trait_item).kind)
        else {
            unreachable!("both are methods");
        };
        let name = self.item_name(item).expect("a method has a name");
        let name_span = self.item_name_span(item);
        let trait_span = self.item_name_span(trait_item);
        if f.generics.len() != tf.generics.len() {
            self.dcx.emit(
                Diag::error(format!(
                    "method `{name}` has {} but its trait declaration has {}",
                    plural(f.generics.len(), "`<..>` parameter"),
                    plural(tf.generics.len(), "`<..>` parameter"),
                ))
                .code("E0049")
                .primary(name_span, "")
                .secondary(trait_span, "declared here"),
            );
            return;
        }
        if f.params.len() != tf.params.len() {
            self.dcx.emit(
                Diag::error(format!(
                    "method `{name}` has {} but the declaration in trait `{trait_name}` has {}",
                    plural(f.params.len(), "parameter"),
                    tf.params.len(),
                ))
                .code("E0050")
                .primary(
                    name_span,
                    format!("expected {}, found {}", tf.params.len(), f.params.len()),
                )
                .secondary(
                    trait_span,
                    format!("trait requires {}", plural(tf.params.len(), "parameter")),
                ),
            );
            return;
        }
        for (p, tp) in f.params.iter().zip(&tf.params) {
            if p.is_const != tp.is_const {
                let (is, isnt) = if tp.is_const {
                    ("is", "isn't")
                } else {
                    ("isn't", "is")
                };
                self.dcx.emit(
                    Diag::error(format!(
                        "a parameter of method `{name}` {isnt} `const`, but in the trait it {is}"
                    ))
                    .primary(p.span, "")
                    .secondary(tp.span, "in the trait"),
                );
                return;
            }
        }
        // A generic method's types depend on its parameters: not compared yet.
        if !f.generics.is_empty() {
            return;
        }
        let (Ok((params, ret)), Ok((trait_params, trait_ret))) = (
            eval::fn_sig_types(self, &Instance::mono(item)),
            eval::fn_sig_types(self, trait_inst),
        ) else {
            return;
        };
        let mismatch = |found: Ty, expected: Ty, span: Span, trait_span: Span| {
            self.dcx.emit(
                Diag::error(format!(
                    "method `{name}` has an incompatible type for trait"
                ))
                .code("E0053")
                .primary(span, self.expected_found(expected, found))
                .secondary(trait_span, "type in trait"),
            );
        };
        for (((p, tp), &found), &expected) in f
            .params
            .iter()
            .zip(&tf.params)
            .zip(&params)
            .zip(&trait_params)
        {
            if found != expected {
                mismatch(
                    found,
                    expected,
                    self.hir.expr(p.ty).span,
                    self.hir.expr(tp.ty).span,
                );
                return;
            }
        }
        if ret != trait_ret {
            let span = f.ret.map_or(name_span, |r| self.hir.expr(r).span);
            let trait_span = tf.ret.map_or(trait_span, |r| self.hir.expr(r).span);
            mismatch(ret, trait_ret, span, trait_span);
        }
    }

    fn expected_found(&self, expected: Ty, found: Ty) -> String {
        format!(
            "expected `{}`, found `{}`",
            self.ty_to_string(expected),
            self.ty_to_string(found)
        )
    }

    /// `impl Sub for A` where `trait Sub: Base` needs `impl Base for A`.
    fn check_supertraits(&self, header: &ImplHeader) {
        let Some(tr) = &header.of_trait else { return };
        let Ok(supers) = eval::supertraits(self, tr, header.self_ty) else {
            return;
        };
        let DefKind::Impl(imp) = &self.hir.def(header.def).kind else {
            unreachable!("not an impl");
        };
        for (sup, bound_span) in supers {
            if self
                .implements(header.self_ty, &sup, bound_span)
                .is_ok_and(|yes| !yes)
            {
                let ty = self.ty_to_string(header.self_ty);
                let sup_name = self.instance_name(&sup);
                self.dcx.emit(
                    Diag::error(format!(
                        "the trait bound `{ty}: {sup_name}` is not satisfied"
                    ))
                    .code("E0277")
                    .primary(
                        self.hir.expr(imp.self_ty).span,
                        format!("`{ty}` doesn't implement `{sup_name}`"),
                    )
                    .secondary(
                        bound_span,
                        format!("required by this bound in `{}`", self.instance_name(tr)),
                    )
                    .help(format!(
                        "`{}` needs `{sup_name}`: add `impl {sup_name} for {ty}`",
                        self.instance_name(tr)
                    )),
                );
            }
        }
    }

    /// Two impls of one trait for one type, and two inherent impls giving one type an item
    /// of the same name. Between two impls without parameters, and a generic impl and one
    /// without parameters whose type it matches.
    fn check_overlap(&self, impls: &Impls) {
        let mut first: HashMap<(Ty, Option<&Instance>), DefId> = HashMap::new();
        let mut inherent_names: HashMap<(Ty, Symbol), DefId> = HashMap::new();
        for header in &impls.concrete {
            match &header.of_trait {
                Some(tr) => match first.get(&(header.self_ty, Some(tr))) {
                    Some(&prev) => self.conflict(tr, header.self_ty, prev, header.def),
                    None => {
                        first.insert((header.self_ty, Some(tr)), header.def);
                    }
                },
                None => self.check_inherent_names(header.self_ty, header.def, &mut inherent_names),
            }
        }
        for &generic in &impls.generic {
            let DefKind::Impl(imp) = &self.hir.def(generic).kind else {
                unreachable!("not an impl");
            };
            let trait_def = imp.of_trait.and_then(|tr| self.trait_named(tr));
            if imp.of_trait.is_some() && trait_def.is_none() {
                continue;
            }
            for header in &impls.concrete {
                // Only worth matching when they'd conflict if it matched.
                if header.of_trait.as_ref().map(|t| t.def) != trait_def {
                    continue;
                }
                let m = match &header.of_trait {
                    Some(tr) => self.match_impl_for(generic, header.self_ty, tr),
                    None => self.match_impl(generic, header.self_ty),
                };
                let Ok(Some(m)) = m else { continue };
                match (&m.of_trait, &header.of_trait) {
                    (Some(a), Some(b)) if a == b => {
                        self.conflict(b, header.self_ty, generic, header.def)
                    }
                    (None, None) => {
                        let mut names = HashMap::new();
                        self.check_inherent_names(header.self_ty, generic, &mut names);
                        self.check_inherent_names(header.self_ty, header.def, &mut names);
                    }
                    _ => {}
                }
            }
        }
    }

    fn conflict(&self, tr: &Instance, ty: Ty, first: DefId, second: DefId) {
        let ty = self.ty_to_string(ty);
        self.dcx.emit(
            Diag::error(format!(
                "conflicting implementations of trait `{}` for type `{ty}`",
                self.instance_name(tr)
            ))
            .code("E0119")
            .primary(
                self.impl_header_span(second),
                format!("conflicting implementation for `{ty}`"),
            )
            .secondary(self.impl_header_span(first), "first implementation here"),
        );
    }

    /// The items of the inherent impl `def` of `ty`, against those of its other inherent
    /// impls seen so far, in `seen`.
    fn check_inherent_names(&self, ty: Ty, def: DefId, seen: &mut HashMap<(Ty, Symbol), DefId>) {
        let DefKind::Impl(imp) = &self.hir.def(def).kind else {
            unreachable!("not an impl");
        };
        for &item in &imp.items {
            let Some(name) = self.item_name(item) else {
                continue;
            };
            match seen.get(&(ty, name)) {
                Some(&prev) => self.dcx.emit(
                    Diag::error(format!("duplicate definitions with name `{name}`"))
                        .code("E0592")
                        .primary(
                            self.item_name_span(item),
                            format!("duplicate definitions for `{name}`"),
                        )
                        .secondary(
                            self.item_name_span(prev),
                            format!("other definition for `{name}`"),
                        ),
                ),
                None => {
                    seen.insert((ty, name), item);
                }
            }
        }
    }
}
