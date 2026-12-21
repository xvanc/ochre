//! Prints the HIR as source code, with each name marked with what it resolved to:
//! `x@p3` is the local bound by pattern `p3`, `Point@d2` the definition `d2`, `y@err` a name
//! that didn't resolve. Primitive types print plainly. Definitions print as `fn add@d1`,
//! loops and labeled blocks as `loop@e4` or `'outer@e4:`, and `break@e4` / `continue@e4` show
//! where they go.

use std::fmt::Write;

use crate::{
    ast::{
        AssignOpKind, BinOpKind, LiteralKind, Mutability, RangeLimits, UnOpKind,
        byte_char_to_string, byte_str_to_string,
    },
    hir::*,
};

/// The whole file.
pub fn print(hir: &Hir) -> String {
    let mut p = Printer {
        hir,
        out: String::new(),
        indent: 0,
    };
    let DefKind::Mod { items } = &hir.defs[Hir::ROOT].kind else {
        unreachable!("the first definition is the root");
    };
    for &item in items {
        p.def(item);
        p.out.push('\n');
    }
    p.out
}

struct Printer<'a> {
    hir: &'a Hir,
    out: String,
    indent: usize,
}

impl Printer<'_> {
    fn s(&mut self, s: &str) {
        self.out.push_str(s);
    }

    fn newline(&mut self) {
        self.out.push('\n');
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
    }

    /// `items` separated by `sep`.
    fn list<T: Copy>(&mut self, items: &[T], sep: &str, mut f: impl FnMut(&mut Self, T)) {
        for (i, &item) in items.iter().enumerate() {
            if i > 0 {
                self.s(sep);
            }
            f(self, item);
        }
    }

    /// `{ line; line; }` with each line indented, or `{}`.
    fn braced<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        if items.is_empty() {
            self.s("{}");
            return;
        }
        self.s("{");
        self.indent += 1;
        for item in items {
            self.newline();
            f(self, item);
        }
        self.indent -= 1;
        self.newline();
        self.s("}");
    }

    fn res(&mut self, name: Ident, res: Res) {
        let _ = match res {
            Res::Local(pat) => write!(self.out, "{}@{pat}", name.symbol),
            Res::Def(def) => write!(self.out, "{}@{def}", name.symbol),
            Res::Variant(def, index) => write!(self.out, "{}@{def}.{index}", name.symbol),
            Res::SelfTy(def) => write!(self.out, "Self@{def}"),
            Res::Prim(prim) => write!(self.out, "{}", prim.name()),
            Res::Err => write!(self.out, "{}@err", name.symbol),
        };
    }

    fn attrs(&mut self, attrs: &[Attr], inline: bool) {
        for attr in attrs {
            let _ = write!(self.out, "#[{}", attr.name.symbol);
            match &attr.args {
                AttrArgs::None => {}
                AttrArgs::List(args) => {
                    self.s("(");
                    self.list(args, ", ", Self::expr);
                    self.s(")");
                }
                AttrArgs::Value(value) => {
                    self.s(" = ");
                    self.expr(*value);
                }
            }
            self.s("]");
            if inline {
                self.s(" ");
            } else {
                self.newline();
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Definitions
    // -----------------------------------------------------------------------------------------

    /// `keyword name@d1`, or `keyword@d1` if unnamed.
    fn def_head(&mut self, keyword: &str, id: DefId) {
        self.s(keyword);
        if let Some(name) = self.hir.defs[id].name {
            let _ = write!(self.out, " {}", name.symbol);
        }
        let _ = write!(self.out, "@{id}");
    }

    /// `name@d1[: ty] = value;`, after `static` or `const`.
    fn named_value(&mut self, id: DefId, ty: Option<ExprId>, value: ExprId) {
        let name = self.hir.defs[id]
            .name
            .expect("statics and constants are named");
        let _ = write!(self.out, "{}@{id}", name.symbol);
        if let Some(ty) = ty {
            self.s(": ");
            self.expr(ty);
        }
        self.s(" = ");
        self.expr(value);
        self.s(";");
    }

    fn def(&mut self, id: DefId) {
        let def = &self.hir.defs[id];
        self.attrs(&def.attrs, false);
        match &def.kind {
            DefKind::Mod { items } => {
                let name = def
                    .name
                    .map_or("<root>".to_string(), |n| n.symbol.to_string());
                let _ = write!(self.out, "mod {name}@{id} ");
                self.braced(items, |this, &item| this.def(item));
            }
            DefKind::Global(global) => {
                self.s("static ");
                if global.mutability == Mutability::Mut {
                    self.s("mut ");
                }
                self.named_value(id, global.ty, global.init);
            }
            DefKind::Const { ty, value } => {
                self.s("const ");
                self.named_value(id, *ty, *value);
            }
            DefKind::Alias { params, value } => {
                self.s("const ");
                let name = self.hir.defs[id].name.expect("an alias is named");
                let _ = write!(self.out, "{}@{id}", name.symbol);
                self.generics(params);
                self.s(" = ");
                self.expr(*value);
                self.s(";");
            }
            DefKind::Fn(f) => self.fn_def(id, f),
            DefKind::Struct(s) if s.tuple => {
                self.def_head("struct", id);
                self.generics(&s.generics);
                self.s("(");
                let fields: Vec<&Field> = s.fields.iter().collect();
                self.list(&fields, ", ", |p, field| {
                    p.attrs(&field.attrs, true);
                    p.expr(field.ty);
                });
                self.s(");");
            }
            DefKind::Struct(s) => {
                self.def_head("struct", id);
                self.generics(&s.generics);
                self.s(" ");
                self.fields(&s.fields);
            }
            DefKind::Enum(e) => {
                self.def_head("enum", id);
                self.generics(&e.generics);
                if let Some(repr) = e.repr {
                    self.s(": ");
                    self.expr(repr);
                }
                self.s(" ");
                self.braced(&e.variants, |p, v| {
                    p.attrs(&v.attrs, true);
                    let _ = write!(p.out, "{}", v.name.symbol);
                    match &v.data {
                        VariantData::Unit => {}
                        VariantData::Tuple(tys) => {
                            p.s("(");
                            p.list(tys, ", ", Self::expr);
                            p.s(")");
                        }
                        VariantData::Struct(fields) => {
                            p.s(" ");
                            p.fields(fields);
                        }
                    }
                    if let Some(d) = v.discriminant {
                        p.s(" = ");
                        p.expr(d);
                    }
                    p.s(",");
                });
            }
            DefKind::Trait(t) => {
                self.def_head("trait", id);
                self.generics(&t.generics);
                if !t.supertraits.is_empty() {
                    self.s(": ");
                    self.list(&t.supertraits, " + ", Self::expr);
                }
                self.s(" ");
                self.braced(&t.items, |p, &item| p.def(item));
            }
            DefKind::Impl(i) => {
                let _ = write!(self.out, "impl@{id}");
                self.generics(&i.params);
                self.s(" ");
                if let Some(tr) = i.of_trait {
                    self.expr(tr);
                    self.s(" for ");
                }
                self.expr(i.self_ty);
                self.where_clause(&i.where_clause);
                self.s(" ");
                self.braced(&i.items, |p, &item| p.def(item));
            }
            DefKind::AssocConst {
                ty,
                value,
                where_clause,
                ..
            } => {
                let name = def.name.expect("associated constants are named");
                let _ = write!(self.out, "const {}@{id}", name.symbol);
                if let Some(ty) = ty {
                    self.s(": ");
                    self.expr(*ty);
                }
                self.where_clause(where_clause);
                if let Some(value) = value {
                    self.s(" = ");
                    self.expr(*value);
                }
                self.s(";");
            }
            DefKind::TraitField { ty } => {
                let name = def.name.expect("trait fields are named");
                let _ = write!(self.out, "{}@{id}: ", name.symbol);
                self.expr(*ty);
                self.s(";");
            }
            DefKind::FieldMap { place, .. } => {
                let name = def.name.expect("field mappings are named");
                let _ = write!(self.out, "{}@{id} = ", name.symbol);
                self.expr(*place);
                self.s(";");
            }
            DefKind::Comptime { body } => {
                let _ = write!(self.out, "const@{id} ");
                self.expr(*body);
            }
            DefKind::Pending => {
                let _ = write!(self.out, "<pending {id}>");
            }
        }
    }

    fn fn_def(&mut self, id: DefId, f: &Fn) {
        if f.constness.is_some() {
            self.s("const ");
        }
        if let Some(abi) = f.abi {
            self.s("extern ");
            if let Some(name) = abi.name {
                let _ = write!(self.out, "{:?} ", name.as_str());
            }
        }
        self.def_head("fn", id);
        self.generics(&f.generics);
        self.params(&f.params);
        if let Some(ret) = f.ret {
            self.s(": ");
            self.expr(ret);
        }
        self.where_clause(&f.where_clause);
        match f.body {
            Some(body) => {
                self.s(" ");
                self.expr(body);
            }
            None => self.s(";"),
        }
    }

    fn params(&mut self, params: &[Param]) {
        self.param_list(params, "(", ")");
    }

    /// `<..>` parameters, printed with their types: `<T@p1: type, N@p2: usize>`.
    fn generics(&mut self, params: &[Param]) {
        if !params.is_empty() {
            self.param_list(params, "<", ">");
        }
    }

    fn param_list(&mut self, params: &[Param], open: &str, close: &str) {
        self.s(open);
        for (i, param) in params.iter().enumerate() {
            if i > 0 {
                self.s(", ");
            }
            if param.is_const {
                self.s("const ");
            }
            self.pat(param.pat);
            self.s(": ");
            self.expr(param.ty);
            if let Some(default) = param.default {
                self.s(" = ");
                self.expr(default);
            }
        }
        self.s(close);
    }

    fn where_clause(&mut self, preds: &[WherePredicate]) {
        if preds.is_empty() {
            return;
        }
        self.s(" where ");
        for (i, pred) in preds.iter().enumerate() {
            if i > 0 {
                self.s(", ");
            }
            match &pred.kind {
                WherePredicateKind::Bound(ty, bounds) => {
                    self.expr(*ty);
                    self.s(": ");
                    self.list(bounds, " + ", Self::expr);
                }
                WherePredicateKind::Cond(cond) => self.expr(*cond),
            }
        }
    }

    fn fields(&mut self, fields: &[Field]) {
        self.braced(fields, |p, field| {
            p.attrs(&field.attrs, true);
            let _ = write!(p.out, "{}: ", field.name.symbol);
            p.expr(field.ty);
            p.s(",");
        });
    }

    // -----------------------------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------------------------

    fn block(&mut self, block: &Block) {
        self.braced(&block.stmts, |p, stmt| match stmt.kind {
            StmtKind::Expr(e) => p.expr(e),
            StmtKind::Semi(e) => {
                p.expr(e);
                p.s(";");
            }
        });
    }

    /// `'label@e1: ` for a labeled loop or block, or `keyword@e1` for an unlabeled loop.
    fn loop_head(&mut self, id: ExprId, label: Option<Label>, keyword: &str) {
        match label {
            Some(label) => {
                let _ = write!(self.out, "{}@{id}: {keyword}", label.symbol);
            }
            None => {
                let _ = write!(self.out, "{keyword}@{id}");
            }
        }
    }

    fn destination(&mut self, keyword: &str, dest: Destination) {
        self.s(keyword);
        if let Some(label) = dest.label {
            let _ = write!(self.out, " {}", label.symbol);
        }
        let _ = match dest.target {
            Ok(target) => write!(self.out, "@{target}"),
            Err(()) => write!(self.out, "@err"),
        };
    }

    fn els(&mut self, els: Option<ExprId>) {
        if let Some(els) = els {
            self.s(" else ");
            self.expr(els);
        }
    }

    fn expr(&mut self, id: ExprId) {
        let expr = &self.hir.exprs[id];
        self.attrs(&expr.attrs, true);
        match &expr.kind {
            ExprKind::LangItem(item) => {
                let _ = write!(self.out, "@lang({})", item.name());
            }
            ExprKind::Block(block, label) => {
                if let Some(label) = label {
                    let _ = write!(self.out, "{}@{id}: ", label.symbol);
                }
                self.block(block);
            }
            ExprKind::Name(name, res) => self.res(*name, *res),
            ExprKind::InferredMember(name) => {
                let _ = write!(self.out, ".{}", name.symbol);
            }
            ExprKind::Builtin(name) => {
                let _ = write!(self.out, "@{}", name.symbol);
            }
            ExprKind::Comptime(block) => {
                self.s("const ");
                self.block(block);
            }
            ExprKind::Literal(lit) => self.literal(&lit.kind),
            ExprKind::Def(def) | ExprKind::Item(def) => self.def(*def),
            ExprKind::ExternBlock(fns) => {
                self.s("extern ");
                self.braced(fns, |p, &f| p.def(f));
            }
            ExprKind::Let(pat, ty, init) => {
                self.s("let ");
                self.pat(*pat);
                if let Some(ty) = ty {
                    self.s(": ");
                    self.expr(*ty);
                }
                if let Some(init) = init {
                    self.s(" = ");
                    self.expr(*init);
                }
            }
            ExprKind::Paren(inner) => {
                self.s("(");
                self.expr(*inner);
                self.s(")");
            }
            ExprKind::Field(base, name) => {
                self.expr(*base);
                let _ = write!(self.out, ".{}", name.symbol);
            }

            ExprKind::Break(dest, value) => {
                self.destination("break", *dest);
                if let Some(value) = value {
                    self.s(" ");
                    self.expr(*value);
                }
            }
            ExprKind::Continue(dest) => self.destination("continue", *dest),
            ExprKind::Return(value) => {
                self.s("return");
                if let Some(value) = value {
                    self.s(" ");
                    self.expr(*value);
                }
            }
            ExprKind::Defer(body) => {
                self.s("defer ");
                self.expr(*body);
            }
            ExprKind::If(cond, then, els) => {
                self.s("if ");
                self.expr(*cond);
                self.s(" ");
                self.block(then);
                self.els(*els);
            }
            ExprKind::While(cond, body, els, label) => {
                self.loop_head(id, *label, "while");
                self.s(" ");
                self.expr(*cond);
                self.s(" ");
                self.block(body);
                self.els(*els);
            }
            ExprKind::Loop(body, label) => {
                self.loop_head(id, *label, "loop");
                self.s(" ");
                self.block(body);
            }
            ExprKind::For(pat, iter, body, els, label) => {
                self.loop_head(id, *label, "for");
                self.s(" ");
                self.pat(*pat);
                self.s(" in ");
                self.expr(*iter);
                self.s(" ");
                self.block(body);
                self.els(*els);
            }
            ExprKind::Range(lo, hi, limits) => {
                self.s("(");
                if let Some(lo) = lo {
                    self.expr(*lo);
                }
                self.s(range_limits(*limits));
                if let Some(hi) = hi {
                    self.expr(*hi);
                }
                self.s(")");
            }
            ExprKind::Match(scrutinee, arms, source) => {
                match source {
                    MatchSource::Normal => self.s("match "),
                    MatchSource::Try => self.s("match /* ? */ "),
                }
                self.expr(*scrutinee);
                self.s(" ");
                self.braced(arms, |p, arm| {
                    p.pat(arm.pat);
                    if let Some(guard) = arm.guard {
                        p.s(" if ");
                        p.expr(guard);
                    }
                    p.s(" => ");
                    p.expr(arm.body);
                    p.s(",");
                });
            }
            ExprKind::Is(expr, pat) => {
                self.s("(");
                self.expr(*expr);
                self.s(" is ");
                self.pat(*pat);
                self.s(")");
            }

            ExprKind::Call(callee, args) => {
                self.expr(*callee);
                self.s("(");
                self.list(args, ", ", Self::expr);
                self.s(")");
            }
            ExprKind::Instantiate(callee, args) => {
                self.expr(*callee);
                self.s(".<");
                self.list(args, ", ", Self::expr);
                self.s(">");
            }
            ExprKind::Index(base, index) => {
                self.expr(*base);
                self.s("[");
                self.expr(*index);
                self.s("]");
            }
            ExprKind::Cast(expr, ty) => {
                self.s("(");
                self.expr(*expr);
                self.s(" as ");
                self.expr(*ty);
                self.s(")");
            }
            ExprKind::AddrOf(m, expr) => {
                self.s(if *m == Mutability::Mut { "&mut " } else { "&" });
                self.expr(*expr);
            }
            ExprKind::RawDeref(expr) => {
                self.expr(*expr);
                self.s("->*");
            }
            ExprKind::StructLit(ty, fields) => {
                match ty {
                    Some(ty) => self.expr(*ty),
                    None => self.s("."),
                }
                self.s("{ ");
                for (i, field) in fields.iter().enumerate() {
                    if i > 0 {
                        self.s(", ");
                    }
                    if !field.is_shorthand {
                        let _ = write!(self.out, "{}: ", field.name.symbol);
                    }
                    self.expr(field.value);
                }
                self.s(" }");
            }
            ExprKind::ArrayLit(ty, elems) => {
                match ty {
                    Some(ty) => self.expr(*ty),
                    None => self.s("."),
                }
                self.s("{ ");
                match elems {
                    ArrayElems::List(items) => self.list(items, ", ", Self::expr),
                    ArrayElems::Repeat(value, count) => {
                        self.expr(*value);
                        self.s("; ");
                        self.expr(*count);
                    }
                }
                self.s(" }");
            }
            ExprKind::Tuple(elems) => {
                self.s("(");
                self.list(elems, ", ", Self::expr);
                if elems.len() == 1 {
                    self.s(",");
                }
                self.s(")");
            }

            ExprKind::NeverTy => self.s("!"),
            ExprKind::PtrTy(m, pointee) => {
                self.s(if *m == Mutability::Mut { "*mut " } else { "*" });
                self.expr(*pointee);
            }
            ExprKind::SliceTy(elem) => {
                self.s("[]");
                self.expr(*elem);
            }
            ExprKind::ArrayTy(len, elem) => {
                self.s("[");
                match len {
                    Some(len) => self.expr(*len),
                    None => self.s("_"),
                }
                self.s("]");
                self.expr(*elem);
            }
            ExprKind::DynTy(tr) => {
                self.s("dyn ");
                self.expr(*tr);
            }
            ExprKind::UnionTy(members) => {
                for (i, &member) in members.iter().enumerate() {
                    if i > 0 {
                        self.s(" | ");
                    }
                    self.expr(member);
                }
            }
            ExprKind::AssocBinding(name, value) => {
                self.s(&format!("{} = ", name.symbol));
                self.expr(*value);
            }
            ExprKind::FnTy(abi, params, ret) => {
                if let Some(abi) = abi {
                    self.s("extern ");
                    if let Some(name) = abi.name {
                        let _ = write!(self.out, "{:?} ", name.as_str());
                    }
                }
                self.s("fn(");
                self.list(params, ", ", Self::expr);
                self.s(")");
                if let Some(ret) = ret {
                    self.s(": ");
                    self.expr(*ret);
                }
            }

            ExprKind::Assign(lhs, rhs) => {
                self.expr(*lhs);
                self.s(" = ");
                self.expr(*rhs);
            }
            ExprKind::AssignOp(op, lhs, rhs) => {
                self.expr(*lhs);
                let _ = write!(self.out, " {}= ", assign_op(op.value));
                self.expr(*rhs);
            }
            ExprKind::BinOp(op, lhs, rhs) => {
                self.s("(");
                self.expr(*lhs);
                let _ = write!(self.out, " {} ", bin_op(op.value));
                self.expr(*rhs);
                self.s(")");
            }
            ExprKind::UnOp(op, expr) => {
                self.s(match op.value {
                    UnOpKind::Not => "!",
                    UnOpKind::Neg => "-",
                    UnOpKind::Deref => "*",
                });
                self.expr(*expr);
            }
            ExprKind::Err => self.s("<err>"),
        }
    }

    fn literal(&mut self, lit: &LiteralKind) {
        let _ = match lit {
            LiteralKind::Bool(b) => write!(self.out, "{b}"),
            LiteralKind::Char(c) => write!(self.out, "{c:?}"),
            LiteralKind::ByteChar(b) => write!(self.out, "{}", byte_char_to_string(*b)),
            LiteralKind::Str(s) => write!(self.out, "{:?}", s.as_str()),
            LiteralKind::ByteStr(s) => write!(self.out, "{}", byte_str_to_string(*s, false)),
            LiteralKind::CStr(s) => write!(self.out, "{}", byte_str_to_string(*s, true)),
            LiteralKind::Int(digits) | LiteralKind::Float(digits) => {
                write!(self.out, "{digits}")
            }
        };
    }

    // -----------------------------------------------------------------------------------------
    // Patterns
    // -----------------------------------------------------------------------------------------

    fn pat_path(&mut self, path: &PatPath) {
        match path.head {
            PathHead::Inferred => {}
            PathHead::Name(name, res) => self.res(name, res),
        }
        for member in &path.members {
            let _ = write!(self.out, ".{}", member.symbol);
        }
    }

    fn pat(&mut self, id: PatId) {
        match &self.hir.pats[id].kind {
            PatKind::Wild => self.s("_"),
            PatKind::Binding {
                mutability,
                name,
                canonical,
            } => {
                if *mutability == Mutability::Mut {
                    self.s("mut ");
                }
                let _ = write!(self.out, "{}@{canonical}", name.symbol);
            }
            PatKind::Literal(lit, negated) => {
                if *negated {
                    self.s("-");
                }
                self.literal(&lit.kind);
            }
            PatKind::Path(path) => self.pat_path(path),
            PatKind::TupleStruct(path, pats) => {
                self.pat_path(path);
                self.s("(");
                self.list(pats, ", ", Self::pat);
                self.s(")");
            }
            PatKind::Tuple(pats) => {
                self.s("(");
                self.list(pats, ", ", Self::pat);
                if pats.len() == 1 {
                    self.s(",");
                }
                self.s(")");
            }
            PatKind::Struct(path, fields, has_rest) => {
                self.pat_path(path);
                self.s(" { ");
                for (i, field) in fields.iter().enumerate() {
                    if i > 0 {
                        self.s(", ");
                    }
                    if !field.is_shorthand {
                        let _ = write!(self.out, "{}: ", field.name.symbol);
                    }
                    self.pat(field.pat);
                }
                if *has_rest {
                    self.s(if fields.is_empty() { ".." } else { ", .." });
                }
                self.s(" }");
            }
            PatKind::Or(alts) => self.list(alts, " | ", Self::pat),
            PatKind::Range(lo, hi, limits) => {
                if let Some(lo) = lo {
                    self.pat(*lo);
                }
                self.s(range_limits(*limits));
                if let Some(hi) = hi {
                    self.pat(*hi);
                }
            }
            PatKind::Rest => self.s(".."),
            PatKind::Ref(m, inner) => {
                self.s(if *m == Mutability::Mut { "&mut " } else { "&" });
                self.pat(*inner);
            }
            PatKind::As(inner, binding) => {
                self.pat(*inner);
                self.s(" as ");
                self.pat(*binding);
            }
        }
    }
}

fn range_limits(limits: RangeLimits) -> &'static str {
    match limits {
        RangeLimits::HalfOpen => "..",
        RangeLimits::Closed => "..=",
    }
}

fn bin_op(op: BinOpKind) -> &'static str {
    match op {
        BinOpKind::Add => "+",
        BinOpKind::Sub => "-",
        BinOpKind::Mul => "*",
        BinOpKind::Div => "/",
        BinOpKind::Rem => "%",
        BinOpKind::And => "&",
        BinOpKind::Or => "|",
        BinOpKind::Xor => "^",
        BinOpKind::Shl => "<<",
        BinOpKind::Shr => ">>",
        BinOpKind::Eq => "==",
        BinOpKind::Ne => "!=",
        BinOpKind::Lt => "<",
        BinOpKind::Le => "<=",
        BinOpKind::Gt => ">",
        BinOpKind::Ge => ">=",
        BinOpKind::LAnd => "&&",
        BinOpKind::LOr => "||",
    }
}

fn assign_op(op: AssignOpKind) -> &'static str {
    match op {
        AssignOpKind::Add => "+",
        AssignOpKind::Sub => "-",
        AssignOpKind::Mul => "*",
        AssignOpKind::Div => "/",
        AssignOpKind::Rem => "%",
        AssignOpKind::And => "&",
        AssignOpKind::Or => "|",
        AssignOpKind::Xor => "^",
        AssignOpKind::Shl => "<<",
        AssignOpKind::Shr => ">>",
    }
}
