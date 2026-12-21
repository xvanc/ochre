//! Walking everything inside a definition.

use crate::hir::*;

#[derive(Clone, Copy, Debug)]
pub enum Node {
    Expr(ExprId),
    Pat(PatId),
    /// A definition nested in the one being walked. Its contents are walked too.
    Def(DefId),
}

/// Calls `f` on every expression, pattern, and nested definition inside `def`, parents
/// before children, including the contents of nested definitions.
pub fn walk_def(hir: &Hir, def: DefId, f: &mut dyn FnMut(Node)) {
    let d = hir.def(def);
    walk_attrs(hir, &d.attrs, f);
    match &d.kind {
        DefKind::Mod { items } => {
            for &item in items {
                f(Node::Def(item));
                walk_def(hir, item, f);
            }
        }
        DefKind::Global(global) => {
            walk_opt(hir, global.ty, f);
            walk_expr(hir, global.init, f);
        }
        DefKind::Const { ty, value } => {
            walk_opt(hir, *ty, f);
            walk_expr(hir, *value, f);
        }
        DefKind::Alias { params, value } => {
            walk_params(hir, params, f);
            walk_expr(hir, *value, f);
        }
        DefKind::Fn(func) => {
            walk_params(hir, &func.generics, f);
            walk_params(hir, &func.params, f);
            walk_opt(hir, func.ret, f);
            walk_where(hir, &func.where_clause, f);
            walk_opt(hir, func.body, f);
        }
        DefKind::Struct(s) => {
            walk_params(hir, &s.generics, f);
            walk_fields(hir, &s.fields, f);
        }
        DefKind::Enum(e) => {
            walk_params(hir, &e.generics, f);
            walk_opt(hir, e.repr, f);
            for variant in &e.variants {
                walk_attrs(hir, &variant.attrs, f);
                match &variant.data {
                    VariantData::Unit => {}
                    VariantData::Tuple(tys) => tys.iter().for_each(|&ty| walk_expr(hir, ty, f)),
                    VariantData::Struct(fields) => walk_fields(hir, fields, f),
                }
                walk_opt(hir, variant.discriminant, f);
            }
        }
        DefKind::Trait(t) => {
            walk_params(hir, &t.generics, f);
            t.supertraits.iter().for_each(|&s| walk_expr(hir, s, f));
            walk_items(hir, &t.items, f);
        }
        DefKind::Impl(i) => {
            walk_params(hir, &i.params, f);
            walk_opt(hir, i.of_trait, f);
            walk_expr(hir, i.self_ty, f);
            walk_where(hir, &i.where_clause, f);
            walk_items(hir, &i.items, f);
        }
        DefKind::AssocConst {
            ty,
            value,
            where_clause,
            name_pat,
        } => {
            walk_opt(hir, *ty, f);
            if let Some(pat) = name_pat {
                walk_pat(hir, *pat, f);
            }
            walk_where(hir, where_clause, f);
            walk_opt(hir, *value, f);
        }
        DefKind::TraitField { ty } => walk_expr(hir, *ty, f),
        DefKind::FieldMap { self_pat, place } => {
            walk_pat(hir, *self_pat, f);
            walk_expr(hir, *place, f);
        }
        DefKind::Comptime { body } => walk_expr(hir, *body, f),
        DefKind::Pending => {}
    }
}

fn walk_items(hir: &Hir, items: &[DefId], f: &mut dyn FnMut(Node)) {
    for &item in items {
        f(Node::Def(item));
        walk_def(hir, item, f);
    }
}

fn walk_opt(hir: &Hir, expr: Option<ExprId>, f: &mut dyn FnMut(Node)) {
    if let Some(expr) = expr {
        walk_expr(hir, expr, f);
    }
}

fn walk_attrs(hir: &Hir, attrs: &[Attr], f: &mut dyn FnMut(Node)) {
    for attr in attrs {
        match &attr.args {
            AttrArgs::None => {}
            AttrArgs::List(args) => args.iter().for_each(|&a| walk_expr(hir, a, f)),
            AttrArgs::Value(value) => walk_expr(hir, *value, f),
        }
    }
}

fn walk_params(hir: &Hir, params: &[Param], f: &mut dyn FnMut(Node)) {
    for param in params {
        walk_pat(hir, param.pat, f);
        walk_expr(hir, param.ty, f);
        walk_opt(hir, param.default, f);
    }
}

fn walk_where(hir: &Hir, preds: &[WherePredicate], f: &mut dyn FnMut(Node)) {
    for pred in preds {
        match &pred.kind {
            WherePredicateKind::Bound(ty, bounds) => {
                walk_expr(hir, *ty, f);
                bounds.iter().for_each(|&b| walk_expr(hir, b, f));
            }
            WherePredicateKind::Cond(cond) => walk_expr(hir, *cond, f),
        }
    }
}

fn walk_fields(hir: &Hir, fields: &[Field], f: &mut dyn FnMut(Node)) {
    for field in fields {
        walk_attrs(hir, &field.attrs, f);
        walk_expr(hir, field.ty, f);
    }
}

fn walk_block(hir: &Hir, block: &Block, f: &mut dyn FnMut(Node)) {
    for stmt in &block.stmts {
        match stmt.kind {
            StmtKind::Expr(e) | StmtKind::Semi(e) => walk_expr(hir, e, f),
        }
    }
}

pub fn walk_expr(hir: &Hir, id: ExprId, f: &mut dyn FnMut(Node)) {
    f(Node::Expr(id));
    let expr = hir.expr(id);
    walk_attrs(hir, &expr.attrs, f);
    let mut e = |id: ExprId| walk_expr(hir, id, f);
    match &expr.kind {
        ExprKind::Block(block, _) | ExprKind::Comptime(block) | ExprKind::Loop(block, _) => {
            walk_block(hir, block, f)
        }
        ExprKind::Name(..)
        | ExprKind::InferredMember(_)
        | ExprKind::Builtin(_)
        | ExprKind::Literal(_)
        | ExprKind::Continue(_)
        | ExprKind::NeverTy
        | ExprKind::LangItem(_)
        | ExprKind::Err => {}
        ExprKind::Tuple(elems) => elems.iter().for_each(|&e| walk_expr(hir, e, f)),
        ExprKind::Def(def) | ExprKind::Item(def) => {
            f(Node::Def(*def));
            walk_def(hir, *def, f);
        }
        ExprKind::ExternBlock(defs) => walk_items(hir, defs, f),
        ExprKind::Let(pat, ty, init) => {
            walk_opt(hir, *ty, f);
            walk_opt(hir, *init, f);
            walk_pat(hir, *pat, f);
        }
        ExprKind::Field(base, _) | ExprKind::Paren(base) | ExprKind::Defer(base) => e(*base),
        ExprKind::Break(_, value) | ExprKind::Return(value) => walk_opt(hir, *value, f),
        ExprKind::If(cond, then, els) => {
            e(*cond);
            walk_block(hir, then, f);
            walk_opt(hir, *els, f);
        }
        ExprKind::While(cond, body, els, _) => {
            e(*cond);
            walk_block(hir, body, f);
            walk_opt(hir, *els, f);
        }
        ExprKind::For(pat, iter, body, els, _) => {
            walk_expr(hir, *iter, f);
            walk_pat(hir, *pat, f);
            walk_block(hir, body, f);
            walk_opt(hir, *els, f);
        }
        ExprKind::Range(lo, hi, _) => {
            walk_opt(hir, *lo, f);
            walk_opt(hir, *hi, f);
        }
        ExprKind::Match(scrutinee, arms, _) => {
            e(*scrutinee);
            for arm in arms {
                walk_pat(hir, arm.pat, f);
                walk_opt(hir, arm.guard, f);
                walk_expr(hir, arm.body, f);
            }
        }
        ExprKind::Is(expr, pat) => {
            e(*expr);
            walk_pat(hir, *pat, f);
        }
        ExprKind::Call(callee, args) | ExprKind::Instantiate(callee, args) => {
            e(*callee);
            args.iter().for_each(|&a| walk_expr(hir, a, f));
        }
        ExprKind::Index(a, b)
        | ExprKind::Cast(a, b)
        | ExprKind::Assign(a, b)
        | ExprKind::AssignOp(_, a, b)
        | ExprKind::BinOp(_, a, b) => {
            e(*a);
            e(*b);
        }
        ExprKind::AddrOf(_, a)
        | ExprKind::RawDeref(a)
        | ExprKind::PtrTy(_, a)
        | ExprKind::SliceTy(a)
        | ExprKind::DynTy(a)
        | ExprKind::AssocBinding(_, a)
        | ExprKind::UnOp(_, a) => e(*a),
        ExprKind::UnionTy(members) => members.iter().for_each(|&m| e(m)),
        ExprKind::StructLit(ty, fields) => {
            walk_opt(hir, *ty, f);
            fields
                .iter()
                .for_each(|field| walk_expr(hir, field.value, f));
        }
        ExprKind::ArrayLit(ty, elems) => {
            walk_opt(hir, *ty, f);
            match elems {
                ArrayElems::List(items) => items.iter().for_each(|&i| walk_expr(hir, i, f)),
                ArrayElems::Repeat(value, count) => {
                    walk_expr(hir, *value, f);
                    walk_expr(hir, *count, f);
                }
            }
        }
        ExprKind::ArrayTy(len, elem) => {
            walk_opt(hir, *len, f);
            walk_expr(hir, *elem, f);
        }
        ExprKind::FnTy(_, params, ret) => {
            params.iter().for_each(|&p| walk_expr(hir, p, f));
            walk_opt(hir, *ret, f);
        }
    }
}

pub fn walk_pat(hir: &Hir, id: PatId, f: &mut dyn FnMut(Node)) {
    f(Node::Pat(id));
    match &hir.pat(id).kind {
        PatKind::Wild
        | PatKind::Binding { .. }
        | PatKind::Literal(..)
        | PatKind::Path(_)
        | PatKind::Rest => {}
        PatKind::TupleStruct(_, pats) | PatKind::Or(pats) | PatKind::Tuple(pats) => {
            pats.iter().for_each(|&p| walk_pat(hir, p, f));
        }
        PatKind::Struct(_, fields, _) => {
            fields.iter().for_each(|field| walk_pat(hir, field.pat, f))
        }
        PatKind::Ref(_, inner) => walk_pat(hir, *inner, f),
        PatKind::As(inner, binding) => {
            walk_pat(hir, *inner, f);
            walk_pat(hir, *binding, f);
        }
        PatKind::Range(lo, hi, _) => {
            for &p in lo.iter().chain(hi) {
                walk_pat(hir, p, f);
            }
        }
    }
}
