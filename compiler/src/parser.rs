use crate::{
    ast::{
        Abi, Arm, ArrayElems, AssignOpKind, AssocConst, AttrArgs, Attribute, BinOpKind, Block,
        ConstDef, EnumDef, Expr,
        ExprKind::{self, *},
        FieldDef, FieldInit, FieldMap, FieldPat, FnDef, FnParam, Ident, ImplDef, ImplItem,
        ImplItemKind, Label, Literal, LiteralKind, Local, ModDef, Mutability, P, Pat, PatKind,
        PatPath, RangeLimits, StaticDef, Stmt, StmtKind, StructDef, TraitDef, TraitField,
        TraitItem, TraitItemKind, Ty, UnOpKind, UseTree, UseTreeKind, Variant, VariantData, Vis,
        WherePredicate, WherePredicateKind, bytes_to_symbol,
    },
    diagnostics::{Diag, DiagCtxt},
    lexer::{unescape, unescape_bytes},
    span::{BytePos, Span, Spanned},
    symbol::{Symbol, kw, sym},
    token::{Delim, Token, TokenFlags, TokenKind, tok},
};

pub type PResult<T> = Result<T, Diag>;

/// A function's signature, `fn [name][<generics>](params)[: ret]`, before it's known to
/// be a definition or a function type.
struct FnSig {
    name: Option<Ident>,
    generics: Generics,
    params: Vec<FnParam>,
    ret: Option<P<Ty>>,
}

/// A `<..>` parameter list, and the bounds written in it.
#[derive(Default)]
struct Generics {
    params: Vec<FnParam>,
    bounds: Vec<WherePredicate>,
}

/// How a token is described in "found .." messages: `` `;` ``, `` `foo` ``,
/// `` keyword `fn` ``, `end of file`.
fn describe(token: Token) -> String {
    match token.kind {
        TokenKind::Ident(sym) if sym.is_keyword() => format!("keyword `{sym}`"),
        TokenKind::Ident(sym) | TokenKind::Integer { symbol: sym, .. } | TokenKind::Float(sym) => {
            format!("`{sym}`")
        }
        TokenKind::Label(sym) => format!("label `{sym}`"),
        TokenKind::String { .. } => "string literal".to_string(),
        TokenKind::Char { .. } => "character literal".to_string(),
        TokenKind::Eof => "end of file".to_string(),
        TokenKind::Comment | TokenKind::UnterminatedComment => token.kind.as_str().to_string(),
        kind => format!("`{kind}`"),
    }
}

struct TokenCursor {
    tokens: Vec<Token>,
    position: usize,
}

impl TokenCursor {
    fn new(tokens: Vec<Token>) -> TokenCursor {
        Self {
            tokens,
            position: 0,
        }
    }

    fn next(&mut self) -> Option<Token> {
        let mut newline = TokenFlags::empty();
        loop {
            let mut token = *self.tokens.get(self.position)?;
            self.position += 1;

            match token.kind {
                // A line break before a skipped comment is a line break before what follows.
                TokenKind::Comment => newline |= token.flags & TokenFlags::NEWLINE_BEFORE,

                _ => {
                    token.flags |= newline;
                    break Some(token);
                }
            }
        }
    }

    /// The `n`th token that `next` would return, counting from 0, without consuming it.
    fn peek(&self, n: usize) -> Token {
        self.tokens[self.position..]
            .iter()
            .filter(|token| token.kind != TokenKind::Comment)
            .nth(n)
            .copied()
            .unwrap_or(Token::EOF)
    }
}

pub struct Parser<'a> {
    cursor: TokenCursor,
    token: Token,
    prev: Token,
    /// Where the end-of-file token sits, so errors at the end of the file point somewhere.
    eof: Token,
    /// Set while parsing an `if` or `while` condition, where `x {` starts the body rather
    /// than a struct literal. Cleared again inside any brackets, as in Rust, so
    /// `if (Foo { a: 1 }).a {}` works.
    no_struct_literal: bool,
    /// Set while parsing a type position, where `Vec<u8>` is sugar for `Vec.<u8>`: no
    /// infix operators are allowed there, so `<` can't be less-than. Cleared again inside
    /// any brackets and in nested expressions, where `<` compares.
    in_ty: bool,
    /// Errors are reported here. A statement with an error is skipped and parsing resumes
    /// after it, so one mistake doesn't hide the rest.
    dcx: &'a DiagCtxt,
    /// How many brackets (`(`, `[`, `{`) are open before the current token. Recovery uses
    /// this to find the end of the statement an error occurred in.
    depth: usize,
}

impl<'a> Parser<'a> {
    /// A parser for `tokens`, from a file that ends at `end`.
    pub fn new(tokens: Vec<Token>, end: BytePos, dcx: &'a DiagCtxt) -> Parser<'a> {
        let eof = Token::new(TokenKind::Eof, Span::new(end, end));
        let mut parser = Parser {
            cursor: TokenCursor::new(tokens),
            token: eof,
            prev: eof,
            eof,
            no_struct_literal: false,
            in_ty: false,
            dcx,
            depth: 0,
        };
        parser.bump();
        parser
    }

    fn bump(&mut self) {
        match self.token.kind {
            TokenKind::OpenDelim(_) => self.depth += 1,
            TokenKind::CloseDelim(_) => self.depth = self.depth.saturating_sub(1),
            _ => {}
        }
        self.prev = self.token;
        self.token = self.cursor.next().unwrap_or(self.eof);
    }

    fn check(&self, tk: TokenKind) -> bool {
        self.token.kind == tk
    }

    /// The token `n` places after the current one: `look_ahead(1)` is the next token.
    fn look_ahead(&self, n: usize) -> Token {
        if n == 0 {
            self.token
        } else {
            self.cursor.peek(n - 1)
        }
    }

    fn eat(&mut self, tk: TokenKind) -> bool {
        if self.check(tk) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expected(&self, tk: TokenKind) -> PResult<!> {
        let msg = format!("expected `{tk}`, found {}", describe(self.token));
        // A missing `;` or `,` belongs at the end of the previous token, as in rustc:
        //
        //     1 | a
        //       |  ^ expected `;`
        //     2 | b
        //       | - unexpected token
        let missing_separator = matches!(tk, tok![;] | tok![,])
            && self.prev.span != self.token.span
            && self.token.kind != TokenKind::UnterminatedComment;
        if missing_separator {
            return Err(Diag::error(msg)
                .primary(self.prev.span.shrink_to_hi(), format!("expected `{tk}`"))
                .secondary(self.token.span, "unexpected token"));
        }
        Err(self.token_error(msg, format!("expected `{tk}`")))
    }

    fn expect(&mut self, tk: TokenKind) -> PResult<()> {
        if !self.eat(tk) {
            self.expected(tk)?;
        }
        Ok(())
    }

    fn check_kw(&self, kw: Symbol) -> bool {
        self.token.ident() == Some(kw)
    }

    fn eat_kw(&mut self, kw: Symbol) -> bool {
        if self.check_kw(kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expected_kw(&mut self, kw: Symbol) -> PResult<!> {
        let msg = format!("expected keyword `{kw}`, found {}", describe(self.token));
        Err(self.token_error(msg, format!("expected `{kw}`")))
    }

    fn expect_kw(&mut self, kw: Symbol) -> PResult<()> {
        if !self.eat_kw(kw) {
            self.expected_kw(kw)?;
        }
        Ok(())
    }

    fn span_from(&self, start: Token) -> Span {
        start.span.to(self.prev.span)
    }

    /// An error at the current token, underlined without a label.
    /// "expected {what}, found {the current token}", labeled "expected {what}".
    fn expected_thing(&self, what: &str) -> PResult<!> {
        let msg = format!("expected {what}, found {}", describe(self.token));
        Err(self.token_error(msg, format!("expected {what}")))
    }

    fn span_error(&self, msg: impl Into<String>) -> PResult<!> {
        Err(self.token_error(msg, ""))
    }

    /// An error at the current token, underlined with `label`.
    ///
    /// An unterminated `/*` runs to the end of the file, so if that's the current token, it's
    /// the real problem whatever the parser expected, and the error says so instead.
    fn token_error(&self, msg: impl Into<String>, label: impl Into<String>) -> Diag {
        match self.token.kind {
            TokenKind::UnterminatedComment => Diag::error("unterminated block comment")
                .primary(self.token.span, "")
                .note("block comments nest, so every `/*` needs its own `*/`"),
            _ => Diag::error(msg).primary(self.token.span, label),
        }
    }
}

impl Parser<'_> {
    /// Runs `f` with struct literals allowed or forbidden, restoring the previous setting.
    /// Allowing them means a bracket has opened, which also ends a type position.
    fn with_struct_literals<T>(&mut self, allowed: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.no_struct_literal;
        let prev_ty = self.in_ty;
        self.no_struct_literal = !allowed;
        if allowed {
            self.in_ty = false;
        }
        let result = f(self);
        self.no_struct_literal = prev;
        self.in_ty = prev_ty;
        result
    }

    /// Runs `f` inside or outside a type position, restoring the previous setting.
    fn with_ty_position<T>(&mut self, in_ty: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = std::mem::replace(&mut self.in_ty, in_ty);
        let result = f(self);
        self.in_ty = prev;
        result
    }

    /// Parses an `if` or `while` condition.
    fn parse_cond(&mut self) -> PResult<P<Expr>> {
        self.with_struct_literals(false, Self::parse_expr)
    }

    fn parse_if<T>(
        &mut self,
        tk: TokenKind,
        mut f: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Option<T>> {
        if self.eat(tk) {
            Ok(Some(f(self)?))
        } else {
            Ok(None)
        }
    }

    fn parse_if_kw<T>(
        &mut self,
        kw: Symbol,
        mut f: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Option<T>> {
        if self.eat_kw(kw) {
            Ok(Some(f(self)?))
        } else {
            Ok(None)
        }
    }

    fn parse_if_not<T>(
        &mut self,
        tk: TokenKind,
        mut f: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Option<T>> {
        if !self.eat(tk) {
            Ok(Some(f(self)?))
        } else {
            Ok(None)
        }
    }

    fn parse_terminated<T>(
        &mut self,
        delim: Delim,
        sep: Option<TokenKind>,
        mut parse: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<T>> {
        self.expect(TokenKind::OpenDelim(delim))?;
        self.with_struct_literals(true, |this| {
            let mut items = vec![];
            let mut allow_more = true;

            while !this.eat(TokenKind::CloseDelim(delim)) {
                if !allow_more {
                    this.expected(sep.unwrap())?;
                }

                items.push(parse(this)?);
                if let Some(sep) = sep {
                    allow_more = this.eat(sep);
                }
            }

            Ok(items)
        })
    }

    fn parse_ident(&mut self) -> PResult<Ident> {
        match self.token.ident() {
            Some(ident) if ident.is_keyword() => Err(self.token_error(
                format!("expected identifier, found keyword `{ident}`"),
                "expected identifier, found keyword",
            ))?,
            Some(ident) => {
                self.bump();
                Ok(Ident {
                    span: self.prev.span,
                    symbol: ident,
                })
            }
            None => self.expected_thing("identifier")?,
        }
    }

    /// `mut` or nothing, as after `&` or `let`.
    fn parse_opt_mut(&mut self) -> Mutability {
        if self.eat_kw(kw::Mut) {
            Mutability::Mut
        } else {
            Mutability::Const
        }
    }
}

impl Parser<'_> {
    /// Parses a whole file. Errors go to the `DiagCtxt`; the statements that parsed are
    /// returned either way.
    pub fn parse_source_file(&mut self) -> Vec<Stmt> {
        let mut stmts = vec![];
        while !self.check(tok![EOF]) {
            if let TokenKind::CloseDelim(_) = self.token.kind {
                self.dcx.emit(
                    Diag::error(format!(
                        "unexpected closing delimiter: {}",
                        describe(self.token)
                    ))
                    .primary(self.token.span, "unexpected closing delimiter"),
                );
                self.bump();
                continue;
            }
            self.parse_stmt_recovering(&mut stmts);
        }
        stmts
    }

    /// Parses a statement into `stmts`. On an error, reports it and skips to the end of the
    /// statement instead.
    fn parse_stmt_recovering(&mut self, stmts: &mut Vec<Stmt>) {
        let depth = self.depth;
        match self.parse_stmt() {
            Ok(stmt) => stmts.push(stmt),
            Err(diag) => {
                self.dcx.emit(diag);
                self.recover_to_stmt_end(depth);
            }
        }
    }

    /// Skips to the end of a statement that began with `depth` brackets open: past a `;` at
    /// that depth, past a `}` that returns to it (the end of a block-like statement such as a
    /// function), or up to a closing bracket at it (the end of the enclosing block).
    fn recover_to_stmt_end(&mut self, depth: usize) {
        loop {
            match self.token.kind {
                TokenKind::Eof => return,
                tok![;] if self.depth == depth => {
                    self.bump();
                    return;
                }
                TokenKind::CloseDelim(_) if self.depth <= depth => return,
                tok!['}'] if self.depth == depth + 1 => {
                    self.bump();
                    // `let s = S { .. };` or `if a { .. } else { .. }` go on after the `}`.
                    if self.eat(tok![;]) || !self.check_kw(kw::Else) {
                        return;
                    }
                    continue;
                }
                _ => {}
            }
            self.bump();
        }
    }

    /// The error for reaching the end of the file inside the bracket `open`.
    fn unclosed(&self, open: Token) -> Diag {
        Diag::error("this file contains an unclosed delimiter")
            .primary(self.eof.span, "")
            .secondary(open.span, "unclosed delimiter")
    }

    fn parse_stmt(&mut self) -> PResult<Stmt> {
        let start = self.token;
        // Attributes come first, so that whether the statement is block-like depends on what
        // follows them: `#[no_mangle] fn f() {}` needs no `;`.
        let attrs = self.parse_outer_attrs()?;

        // As in Rust, a block-like expression (`{}`, `if`, `while`, `loop`, `fn`, or a labeled
        // one) at the start of a statement ends the statement at its closing `}`. So
        // `if a { 1 } - 1` is two statements, not a subtraction. So is `defer { .. }`. A
        // `const` is only block-like as `const { .. }` or `const fn`: `const N = 5;`, like a
        // `let`, ends with a `;`.
        let const_item = self.token.kind == TokenKind::Ident(kw::Const)
            && self.look_ahead(1).ident().is_some_and(|i| !i.is_keyword());
        let block_like = (self.token.begins_block_like_expr() && !const_item)
            || (self.token.kind == TokenKind::Ident(kw::Defer)
                && self.look_ahead(1).kind == tok!['{']);
        let mut expr = if block_like {
            self.parse_expr_prefix()?
        } else {
            self.parse_expr()?
        };
        if !attrs.is_empty() {
            expr = P(Expr {
                span: start.span.to(expr.span),
                kind: ExprKind::Attributed(attrs, expr),
            });
        }

        let kind = if self.eat(tok![;]) {
            StmtKind::Semi(expr)
        } else if block_like || self.check(tok!['}']) || self.check(tok![EOF]) {
            StmtKind::Expr(expr)
        } else if self.token.flags.contains(TokenFlags::NEWLINE_BEFORE)
            && (self.token.can_begin_expr() || self.check(TokenKind::Hash))
        {
            // Most likely a `;` forgotten at the end of the line. Report it and carry on as
            // if it were there, so the next line is still checked.
            let Err(diag) = self.expected(tok![;]);
            self.dcx.emit(diag);
            StmtKind::Semi(expr)
        } else {
            self.expected(tok![;])?
        };

        Ok(Stmt {
            span: self.span_from(start),
            kind,
        })
    }

    /// Any number of `#[name]`, `#[name(args, ..)]`, or `#[name = value]`.
    fn parse_outer_attrs(&mut self) -> PResult<Vec<Attribute>> {
        let mut attrs = vec![];
        while self.check(tok![#]) && self.look_ahead(1).kind == tok!['['] {
            let start = self.token;
            self.bump();
            self.bump();
            let name = self.parse_ident()?;
            let args = if self.check(tok!['(']) {
                AttrArgs::List(self.parse_terminated(
                    Delim::Paren,
                    Some(tok![,]),
                    Self::parse_expr,
                )?)
            } else if self.eat(tok![=]) {
                AttrArgs::Value(self.with_struct_literals(true, Self::parse_expr)?)
            } else {
                AttrArgs::None
            };
            self.expect(tok![']'])?;
            attrs.push(Attribute {
                name,
                args,
                span: self.span_from(start),
            });
        }
        Ok(attrs)
    }

    /// `{ stmts }`. Errors in the statements are reported and recovered from, so only an
    /// unclosed block is an error here.
    fn parse_block(&mut self) -> PResult<Block> {
        let start = self.token;
        self.expect(tok!['{'])?;
        let stmts = self.with_struct_literals(true, |this| {
            let mut stmts = vec![];
            while !this.eat(tok!['}']) {
                if this.check(tok![EOF]) {
                    return Err(this.unclosed(start));
                }
                this.parse_stmt_recovering(&mut stmts);
            }
            Ok(stmts)
        })?;
        Ok(Block {
            span: self.span_from(start),
            stmts,
        })
    }
}

impl Parser<'_> {
    /// A function definition, or a function type: `fn` with neither a name nor a body,
    /// as in `fn(u8): u8`. `constness` is the `const` of `const fn`, if it began so.
    fn parse_expr_fn(
        &mut self,
        start: Token,
        abi: Option<Abi>,
        constness: Option<Span>,
    ) -> PResult<ExprKind> {
        let sig = self.parse_fn_sig()?;
        if sig.name.is_none() && !self.check(tok!['{']) && !self.check_kw(kw::Where) {
            if let Some(first) = sig.generics.params.first() {
                Err(Diag::error("a function type can't have `<..>` parameters")
                    .primary(first.span, "")
                    .help("only a function definition can be generic"))?;
            }
            if let Some(constness) = constness {
                Err(Diag::error("a function type can't be `const`")
                    .primary(constness, "")
                    .note("`const` promises that a function's code can run while compiling, and a function type has no code"))?;
            }
            return Ok(ExprKind::FnTy(abi, sig.params, sig.ret));
        }
        let def = self.finish_fn_def(start, abi, constness, sig)?;
        Ok(Self::named_definition(
            def.name,
            def.span,
            ExprKind::Fn(def),
        ))
    }

    /// `[const] fn [name][<generics>](params)[: ret] { body }`, or `;` in place of the body.
    fn parse_fn_def(&mut self) -> PResult<FnDef> {
        let start = self.token;
        let constness = self.check_kw(kw::Const).then(|| {
            let span = self.token.span;
            self.bump();
            span
        });
        let sig = self.parse_fn_sig()?;
        self.finish_fn_def(start, None, constness, sig)
    }

    /// `extern ["abi"] fn ..`, `extern ["abi"] fn(..)` (a type), or
    /// `extern ["abi"] { fn decl(); .. }`.
    fn parse_expr_extern(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Extern)?;
        let name = match self.token.kind {
            TokenKind::String { .. } => match self.parse_literal()?.kind {
                LiteralKind::Str(symbol) => Some(symbol),
                _ => unreachable!(),
            },
            _ => None,
        };
        let abi = Abi {
            name,
            span: self.span_from(start),
        };

        if self.check_kw(kw::Fn) {
            self.parse_expr_fn(start, Some(abi), None)
        } else if self.check(tok!['{']) {
            let decls = self.parse_terminated(Delim::Brace, None, |this| {
                let decl = this.parse_assoc_fn()?;
                if let Some(body) = &decl.body {
                    Err(Diag::error("function in an `extern` block has a body")
                        .primary(body.span, "a body isn't allowed here")
                        .note("functions in an `extern` block are declarations of functions defined elsewhere")
                        .help("to define this function here, write `extern fn ..` outside the block"))?;
                }
                Ok(decl)
            })?;
            Ok(ExprKind::ExternBlock(Some(abi), decls))
        } else {
            self.expected_thing("`fn` or `{` after `extern`")?
        }
    }

    /// `fn [name][<generics>](params)[: ret]`
    fn parse_fn_sig(&mut self) -> PResult<FnSig> {
        self.expect_kw(kw::Fn)?;
        let name = match self.token.ident() {
            Some(_) => Some(self.parse_ident()?),
            None => None,
        };
        let generics = self.parse_generics()?;
        Self::no_defaults(&generics, "a function's")?;
        let params = self.parse_terminated(Delim::Paren, Some(tok![,]), Self::parse_fn_param)?;
        let ret = self.parse_if(tok![:], Self::parse_ty)?;
        Ok(FnSig {
            name,
            generics,
            params,
            ret,
        })
    }

    /// The `where` clause and body (`{ .. }` or `;`) of a function definition whose
    /// signature began at `start`.
    fn finish_fn_def(
        &mut self,
        start: Token,
        abi: Option<Abi>,
        constness: Option<Span>,
        sig: FnSig,
    ) -> PResult<FnDef> {
        Self::require_named_params(&sig.params, "a function definition")?;
        let mut where_clause = sig.generics.bounds;
        where_clause.extend(self.parse_where_clause()?);
        let body = self.parse_if_not(tok![;], Self::parse_block)?;

        Ok(FnDef {
            abi,
            constness,
            name: sig.name,
            generics: sig.generics.params,
            params: sig.params,
            ret: sig.ret,
            where_clause,
            body,
            span: self.span_from(start),
        })
    }

    /// `<T, U: Trait + Trait, const N: usize>`, or nothing, after a function's name or
    /// `impl`. A bare name is a type; a value needs `const`. The bounds become `where`
    /// predicates, so `<T: Ord>` is `<T> .. where T: Ord`.
    fn parse_generics(&mut self) -> PResult<Generics> {
        let mut generics = Generics::default();
        if !self.eat(tok![<]) {
            return Ok(generics);
        }
        while !self.eat_gt() {
            let start = self.token;
            let is_const = self.eat_kw(kw::Const);
            let name = self.parse_ident()?;
            let name_expr = || {
                P(Expr {
                    span: name.span,
                    kind: ExprKind::Ident(name),
                })
            };
            let ty = if is_const {
                self.expect(tok![:])?;
                self.parse_ty()?
            } else {
                if self.eat(tok![:]) {
                    let bound_start = self.token;
                    let mut bounds = vec![self.parse_ty()?];
                    while self.eat(tok![+]) {
                        bounds.push(self.parse_ty()?);
                    }
                    generics.bounds.push(WherePredicate {
                        kind: WherePredicateKind::Bound(name_expr(), bounds),
                        span: name.span.to(self.span_from(bound_start)),
                    });
                }
                P(Expr {
                    span: name.span,
                    kind: ExprKind::Ident(Ident {
                        span: name.span,
                        symbol: Symbol::new("type"),
                    }),
                })
            };
            // `<Rhs = Self>`, read as a type so a `>` ends the list.
            let default = self.parse_if(tok![=], Self::parse_ty)?;
            generics.params.push(FnParam {
                default,
                is_const: true,
                pat: Some(Pat {
                    span: name.span,
                    kind: PatKind::Binding(Mutability::Const, name),
                }),
                ty,
                span: self.span_from(start),
            });
            if !self.eat(tok![,]) {
                if !self.eat_gt() {
                    self.expected(tok![>])?;
                }
                break;
            }
        }
        Ok(generics)
    }

    /// An error for a default on a function's or impl's `<..>` parameter: they're worked
    /// out from where they're used, so a default wouldn't be used.
    fn no_defaults(generics: &Generics, whose: &str) -> PResult<()> {
        match generics.params.iter().find_map(|p| p.default.as_ref()) {
            Some(default) => Err(Diag::error(format!(
                "{whose} `<..>` parameters can't have defaults"
            ))
            .primary(default.span, "")
            .note("only a struct's, enum's, or trait's can")),
            None => Ok(()),
        }
    }

    /// Eats a `>`, splitting it off a `>>`, as in `Vec.<Box.<u8>>`.
    fn eat_gt(&mut self) -> bool {
        match self.token.kind {
            tok![>] => {
                self.bump();
                true
            }
            tok![>>] => {
                let span = self.token.span;
                let mid = span.lo() + 1usize;
                self.prev = Token::new(tok![>], Span::new(span.lo(), mid));
                self.token = Token::new(tok![>], Span::new(mid, span.hi()));
                true
            }
            _ => false,
        }
    }

    /// An item in a `trait` body: a method, `const NAME: Ty [= default];`, or a field
    /// `name: Ty;`.
    fn parse_trait_item(&mut self) -> PResult<TraitItem> {
        let attrs = self.parse_outer_attrs()?;
        if let Some(vis) = self.parse_vis()? {
            return Err(Diag::error("`pub` isn't allowed here")
                .code("E0449")
                .primary(vis.span, "")
                .note("a trait's items are as visible as the trait"));
        }
        if self.check_kw(kw::Const) && self.look_ahead(1).ident() == Some(kw::Fn) {
            Err(Diag::error("a trait's method can't be `const`")
                .primary(self.token.span, "")
                .note("whether a method can run while compiling is up to each impl: an impl's method can be a `const fn`"))?;
        }
        let kind = if self.check_kw(kw::Fn) {
            TraitItemKind::Fn(self.parse_assoc_fn()?)
        } else if self.check_kw(kw::Const) {
            TraitItemKind::Const(self.parse_assoc_const(false)?)
        } else if self.token.ident().is_some_and(|i| !i.is_keyword()) {
            let start = self.token;
            let name = self.parse_ident()?;
            self.expect(tok![:])?;
            let ty = self.parse_ty()?;
            self.expect(tok![;])?;
            TraitItemKind::Field(TraitField {
                name,
                ty,
                span: self.span_from(start),
            })
        } else {
            self.expected_thing("`fn`, `const`, or field in trait")?
        };
        Ok(TraitItem { attrs, kind })
    }

    /// An item in an `impl` body: a method, `const NAME: Ty = value;`, or a field mapping
    /// `name = self.field;`.
    fn parse_impl_item(&mut self) -> PResult<ImplItem> {
        let attrs = self.parse_outer_attrs()?;
        let vis = self.parse_vis()?;
        let const_fn = self.check_kw(kw::Const) && self.look_ahead(1).ident() == Some(kw::Fn);
        let kind = if self.check_kw(kw::Fn) || const_fn {
            ImplItemKind::Fn(self.parse_assoc_fn()?)
        } else if self.check_kw(kw::Const) {
            ImplItemKind::Const(self.parse_assoc_const(true)?)
        } else if self.token.ident().is_some_and(|i| !i.is_keyword()) {
            let start = self.token;
            let name = self.parse_ident()?;
            self.expect(tok![=])?;
            let place = self.parse_expr()?;
            self.expect(tok![;])?;
            ImplItemKind::FieldMap(FieldMap {
                name,
                place,
                span: self.span_from(start),
            })
        } else {
            self.expected_thing("`fn`, `const`, or field mapping in impl")?
        };
        Ok(ImplItem { attrs, vis, kind })
    }

    /// `const NAME: Ty [where ..] [= value];`. In an impl (`value_required`), no `where`
    /// (the trait's applies), and the type may be left out (the trait's is used).
    fn parse_assoc_const(&mut self, value_required: bool) -> PResult<AssocConst> {
        let start = self.token;
        self.expect_kw(kw::Const)?;
        let name = self.parse_ident()?;
        let ty = if value_required && self.check(tok![=]) {
            None
        } else {
            self.expect(tok![:])?;
            Some(self.parse_ty()?)
        };
        if value_required && self.check_kw(kw::Where) {
            self.span_error(format!(
                "`{}`'s `where` clause goes on the trait's item, not the impl's",
                name.symbol
            ))?;
        }
        let mut where_clause = self.parse_where_clause()?;
        // `where N > 0 = 5` parses as an assignment: its right side is the default.
        let mut value = None;
        if let Some(WherePredicate {
            kind: WherePredicateKind::Cond(cond),
            ..
        }) = where_clause.last_mut()
            && let ExprKind::Assign(..) = cond.kind
            && !self.check(tok![=])
        {
            let Some(WherePredicate {
                kind: WherePredicateKind::Cond(cond),
                span,
            }) = where_clause.pop()
            else {
                unreachable!("matched above");
            };
            let Expr {
                kind: ExprKind::Assign(lhs, rhs),
                ..
            } = *cond
            else {
                unreachable!("matched above");
            };
            where_clause.push(WherePredicate {
                span: Span::new(span.lo(), lhs.span.hi()),
                kind: WherePredicateKind::Cond(lhs),
            });
            value = Some(rhs);
        }
        let value = match value {
            Some(value) => Some(value),
            None => self.parse_if(tok![=], Self::parse_expr)?,
        };
        if value_required && value.is_none() {
            self.span_error(format!("expected `=` and a value for `{}`", name.symbol))?;
        }
        self.expect(tok![;])?;
        Ok(AssocConst {
            name,
            ty,
            where_clause,
            value,
            span: self.span_from(start),
        })
    }

    /// A method in a `trait` or `impl` body, which must be named.
    fn parse_assoc_fn(&mut self) -> PResult<FnDef> {
        let def = self.parse_fn_def()?;
        if def.name.is_none() {
            Err(
                Diag::error("missing name for method").primary(def.span, "this method has no name")
            )?;
        }
        Ok(def)
    }

    /// `trait [Name][<params>][: Super + ...] { methods }`. A named trait is sugar for
    /// `const Name = trait { ... }`.
    fn parse_expr_trait(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Trait)?;
        let name = match self.token.ident() {
            Some(_) => Some(self.parse_ident()?),
            None => None,
        };
        let generics = self.parse_adt_generics("trait")?;
        let mut supertraits = vec![];
        if self.eat(tok![:]) {
            loop {
                supertraits.push(self.parse_ty()?);
                if !self.eat(tok![+]) {
                    break;
                }
            }
        }
        let items = self.parse_terminated(Delim::Brace, None, Self::parse_trait_item)?;

        let span = self.span_from(start);
        let def = TraitDef {
            name,
            generics,
            supertraits,
            items,
            span,
        };
        Ok(Self::named_definition(name, span, ExprKind::Trait(def)))
    }

    /// `impl[<params>] [Trait for] Ty [where ..] { items }`
    fn parse_expr_impl(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Impl)?;
        let generics = self.parse_generics()?;
        Self::no_defaults(&generics, "an impl's")?;
        let first = self.parse_ty()?;
        let (of_trait, self_ty) = if self.eat_kw(kw::For) {
            (Some(first), self.parse_ty()?)
        } else {
            (None, first)
        };
        let mut where_clause = generics.bounds;
        where_clause.extend(self.parse_where_clause()?);
        let items = self.parse_terminated(Delim::Brace, None, Self::parse_impl_item)?;

        Ok(ExprKind::Impl(ImplDef {
            params: generics.params,
            of_trait,
            self_ty,
            where_clause,
            items,
            span: self.span_from(start),
        }))
    }

    /// `[const] name: Ty`, or just `Ty` (only valid in a function type), or a `self`
    /// shorthand.
    fn parse_fn_param(&mut self) -> PResult<FnParam> {
        if let Some(param) = self.parse_self_param() {
            return Ok(param);
        }
        let start = self.token;
        // Not `const { .. }`, a block standing for a type.
        let is_const = self.check_kw(kw::Const) && self.look_ahead(1).kind != tok!['{'];
        if is_const {
            self.bump();
        }
        let pat = if self.param_has_pattern() {
            let pat = self.parse_pat()?;
            self.expect(tok![:])?;
            Some(pat)
        } else {
            None
        };
        let ty = self.parse_ty()?;
        Ok(FnParam {
            is_const,
            pat,
            ty,
            default: None,
            span: self.span_from(start),
        })
    }

    /// `self`, `mut self`, `&self`, or `&mut self`, short for `self: Self`, `mut self: Self`,
    /// `self: &Self`, and `self: &mut Self`. With a `:` after `self`, it's an ordinary
    /// parameter, as in `self: *Self`.
    fn parse_self_param(&mut self) -> Option<FnParam> {
        let ends_param = |t: Token| matches!(t.kind, tok![,] | TokenKind::CloseDelim(Delim::Paren));
        let (by_ref, mutability, len) = match (self.token.kind, self.look_ahead(1).ident()) {
            (tok![&], Some(kw::Mut)) => (true, Mutability::Mut, 3),
            (tok![&], _) => (true, Mutability::Const, 2),
            (_, _) if self.check_kw(kw::Mut) => (false, Mutability::Mut, 2),
            _ => (false, Mutability::Const, 1),
        };
        if self.look_ahead(len - 1).ident() != Some(sym::SelfValue)
            || !ends_param(self.look_ahead(len))
        {
            return None;
        }
        let start = self.token;
        for _ in 0..len {
            self.bump();
        }
        let span = self.span_from(start);
        let name = self.prev.span;
        let self_ty = Expr {
            span,
            kind: ExprKind::Ident(Ident {
                span,
                symbol: sym::SelfTy,
            }),
        };
        let (binding, ty) = if by_ref {
            (
                Mutability::Const,
                Expr {
                    span,
                    kind: ExprKind::AddrOf(mutability, P::new(self_ty)),
                },
            )
        } else {
            (mutability, self_ty)
        };
        Some(FnParam {
            is_const: false,
            pat: Some(Pat {
                span: name,
                kind: PatKind::Binding(
                    binding,
                    Ident {
                        span: name,
                        symbol: sym::SelfValue,
                    },
                ),
            }),
            ty: P::new(ty),
            default: None,
            span,
        })
    }

    /// Whether the parameter starting here is `pattern: Type` rather than just a type, as
    /// a function type's may be. It is if a `:` comes before the parameter ends, outside
    /// any brackets, unless `fn` comes first: `fn(u8): u8` is a type.
    fn param_has_pattern(&self) -> bool {
        let mut depth = 0usize;
        for i in 0.. {
            match self.look_ahead(i).kind {
                tok![:] if depth == 0 => return true,
                tok![,] if depth == 0 => return false,
                TokenKind::Ident(kw::Fn) if depth == 0 => return false,
                TokenKind::OpenDelim(_) => depth += 1,
                TokenKind::CloseDelim(_) if depth == 0 => return false,
                TokenKind::CloseDelim(_) => depth -= 1,
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        unreachable!()
    }

    /// Parameters of a function definition or a generic impl must all be named.
    fn require_named_params(params: &[FnParam], what: &str) -> PResult<()> {
        match params.iter().find(|p| p.pat.is_none()) {
            Some(param) => Err(Diag::error(format!("parameters of {what} must be named"))
                .primary(param.span, "this parameter has no name")
                .help("write it as `name: Type`")
                .note("only a function type, such as `fn(u8): u8`, can leave parameters unnamed")),
            None => Ok(()),
        }
    }

    /// `where Ty: Trait + Trait, cond, ..`, or nothing. Ends before the `{` or `;` that follows.
    fn parse_where_clause(&mut self) -> PResult<Vec<WherePredicate>> {
        if !self.eat_kw(kw::Where) {
            return Ok(vec![]);
        }
        self.with_struct_literals(false, |this| {
            let mut predicates = vec![];
            loop {
                let start = this.token;
                // Parse an expression; a following `:` makes it the type of a trait bound.
                let expr = this.parse_expr()?;
                let kind = if this.eat(tok![:]) {
                    let mut bounds = vec![this.parse_ty()?];
                    while this.eat(tok![+]) {
                        bounds.push(this.parse_ty()?);
                    }
                    WherePredicateKind::Bound(expr, bounds)
                } else {
                    WherePredicateKind::Cond(expr)
                };
                predicates.push(WherePredicate {
                    kind,
                    span: this.span_from(start),
                });

                if !this.eat(tok![,]) || this.check(tok!['{']) || this.check(tok![;]) {
                    break;
                }
            }
            Ok(predicates)
        })
    }
}

impl Parser<'_> {
    /// A type, in a type position: after `:` or `as`, in a parameter or field, and so on.
    ///
    /// Types are ordinary expressions, but a type position only takes prefix and postfix
    /// operators: `*mut`, `&`, `[]`, `dyn`, calls, `.paths`. No infix operators but `|`,
    /// which makes a union, `A | B`; so `let x: T = 5` stops before `=`, and
    /// `trait A: B + C` stops before `+`. (A pattern type's pattern takes the `|`s after
    /// it, so a pattern type in a union needs parentheses: `(u8 is 1..) | bool`.) No struct
    /// literals, so `fn f(): T { .. }` stops before the body. Use parentheses for anything
    /// else: `x: (a + b)`.
    ///
    /// Since `<` can't be less-than here, `Vec<u8>` is sugar for `Vec.<u8>`. Inside
    /// brackets, `(..)` and `[..]`, it's an expression again: `Vec(Box.<u8>)`, `[N]Box<u8>`.
    ///
    /// `!`, the never type, is only a type here: elsewhere `!` is logical not.
    fn parse_ty(&mut self) -> PResult<P<Ty>> {
        self.parse_ty_in(true)
    }

    /// The type after `as`. `x as u8 < y` compares, so this is the one type position
    /// without the `Vec<u8>` sugar: write `x as Vec.<u8>`.
    fn parse_cast_ty(&mut self) -> PResult<P<Ty>> {
        self.parse_ty_in(false)
    }

    fn parse_ty_in(&mut self, angle_args: bool) -> PResult<P<Ty>> {
        let start = self.token;
        let first = self.parse_ty_operand(angle_args)?;
        // `A | B`, a union; not after `as`, where `x as u8 | y` is bitwise or.
        if !angle_args || !self.check(tok![|]) {
            return Ok(first);
        }
        let mut members = vec![first];
        while self.eat(tok![|]) {
            members.push(self.parse_ty_operand(true)?);
        }
        Ok(P(Expr {
            span: self.span_from(start),
            kind: ExprKind::UnionTy(members),
        }))
    }

    /// One type, without a union's `|`: a union's member, or what `*`, `[]` or `dyn`
    /// apply to, so `*A | B` is `(*A) | B`.
    fn parse_ty_operand(&mut self, angle_args: bool) -> PResult<P<Ty>> {
        if self.eat(tok![!]) {
            return Ok(P(Expr {
                span: self.prev.span,
                kind: ExprKind::NeverTy,
            }));
        }
        let start = self.token;
        let ty = self.with_struct_literals(false, |this| {
            this.with_ty_position(angle_args, |this| this.parse_expr_inner(PREFIX_BP))
        })?;
        // `u32 is 1..`, a pattern type; not after `as`, where `x as u8 is 1..` tests the
        // cast value.
        if angle_args && self.eat_kw(kw::Is) {
            let pat = self.parse_pat()?;
            return Ok(P(Expr {
                span: self.span_from(start),
                kind: ExprKind::Is(ty, P(pat)),
            }));
        }
        Ok(ty)
    }

    /// Generic arguments up to the closing `>`, after the `<` of `f.<T, 4>` or `Vec<T>`.
    /// Each is parsed as a type, so `>` ends it; an expression with operators needs
    /// parentheses: `f.<(N + 1)>`.
    fn parse_generic_args(&mut self) -> PResult<Vec<P<Ty>>> {
        let mut args = vec![];
        while !self.eat_gt() {
            // `Item = u8`, saying what an associated constant of a trait is.
            if let TokenKind::Ident(sym) = self.token.kind
                && !sym.is_keyword()
                && self.look_ahead(1).kind == tok![=]
            {
                let start = self.token;
                let name = self.parse_ident()?;
                self.bump();
                let value = self.parse_ty()?;
                args.push(P(Expr {
                    span: self.span_from(start),
                    kind: ExprKind::AssocBinding(name, value),
                }));
            } else {
                args.push(self.parse_ty()?);
            }
            if !self.eat(tok![,]) {
                if !self.eat_gt() {
                    self.expected(tok![>])?;
                }
                break;
            }
        }
        Ok(args)
    }

    /// The name after `.` or `->`: an identifier, or a tuple field's index like `0`.
    fn parse_field_name(&mut self) -> PResult<Ident> {
        let TokenKind::Integer { symbol, .. } = self.token.kind else {
            return self.parse_ident();
        };
        let digits = symbol.as_str();
        let span = self.token.span;
        self.bump();
        if !digits.bytes().all(|b| b.is_ascii_digit())
            || (digits.len() > 1 && digits.starts_with('0'))
        {
            return Err(Diag::error(format!("invalid tuple field `{digits}`"))
                .primary(span, "")
                .help("tuple fields are numbered in decimal from 0: `t.0`, `t.1`"));
        }
        Ok(Ident { symbol, span })
    }
}

impl Parser<'_> {
    fn parse_literal(&mut self) -> PResult<Literal> {
        let flags = self.token.flags;
        let kind = match self.token.kind {
            TokenKind::Integer { symbol, .. } => LiteralKind::Int(symbol),
            TokenKind::Float(symbol) => LiteralKind::Float(symbol),
            TokenKind::String { prefix, symbol } => {
                if !flags.contains(TokenFlags::TERMINATED) {
                    self.span_error("unterminated string literal")?;
                }
                if flags.contains(TokenFlags::PREFIXED) {
                    let c_str = match prefix.as_str() {
                        "b" => false,
                        "c" => true,
                        other => self.span_error(format!(
                            "unknown prefix `{other}`: a string can have `b` (bytes) or `c` (a C string)"
                        ))?,
                    };
                    let bytes = match unescape_bytes(symbol.as_str(), c_str) {
                        Ok(bytes) => bytes,
                        Err(msg) => self.span_error(msg)?,
                    };
                    if !c_str {
                        LiteralKind::ByteStr(bytes_to_symbol(&bytes))
                    } else if bytes.contains(&0) {
                        self.span_error("a C string can't hold a NUL: it ends at the first one")?
                    } else {
                        LiteralKind::CStr(bytes_to_symbol(&bytes))
                    }
                } else {
                    match unescape(symbol.as_str()) {
                        Ok(value) => LiteralKind::Str(Symbol::new(&value)),
                        Err(msg) => self.span_error(msg)?,
                    }
                }
            }
            TokenKind::Char { prefix, symbol } if flags.contains(TokenFlags::PREFIXED) => {
                if !flags.contains(TokenFlags::TERMINATED) {
                    self.span_error("unterminated byte literal")?;
                }
                if prefix.as_str() != "b" {
                    self.span_error(format!(
                        "unknown prefix `{}`: a char can only have `b` (a byte)",
                        prefix
                    ))?;
                }
                match unescape_bytes(symbol.as_str(), false) {
                    Ok(bytes) if bytes.len() == 1 => LiteralKind::ByteChar(char::from(bytes[0])),
                    Ok(_) => self.span_error("a byte literal must contain exactly one byte")?,
                    Err(msg) => self.span_error(msg)?,
                }
            }
            TokenKind::Char { prefix: _, symbol } => {
                if !flags.contains(TokenFlags::TERMINATED) {
                    self.span_error("unterminated char literal")?;
                }

                let value = match unescape(symbol.as_str()) {
                    Ok(value) => value,
                    Err(msg) => self.span_error(msg)?,
                };
                let mut chars = value.chars();
                match (chars.next(), chars.next()) {
                    (Some(c), None) => LiteralKind::Char(c),
                    _ => self.span_error("a char literal must contain exactly one character")?,
                }
            }
            _ => self.expected_thing("literal")?,
        };

        let span = self.token.span;
        self.bump();
        Ok(Literal { span, kind })
    }
}

impl Parser<'_> {
    fn parse_expr(&mut self) -> PResult<P<Expr>> {
        self.with_ty_position(false, |this| this.parse_expr_inner(0))
    }

    fn parse_expr_inner(&mut self, bp: u32) -> PResult<P<Expr>> {
        let start = self.token;
        let lhs = self.parse_expr_prefix()?;
        self.parse_expr_operators(start, lhs, bp)
    }

    /// Parses an expression up to, but not including, any postfix or infix operators.
    fn parse_expr_prefix(&mut self) -> PResult<P<Expr>> {
        let start = self.token;
        let lhs = {
            let kind = match self.token.kind {
                TokenKind::Ident(ident) => match ident {
                    kw::Break => self.parse_expr_break()?,
                    kw::Continue => self.parse_expr_continue()?,
                    kw::Return => self.parse_expr_return()?,
                    kw::Defer => self.parse_expr_defer()?,
                    kw::Fn => self.parse_expr_fn(start, None, None)?,
                    kw::Extern => self.parse_expr_extern()?,
                    kw::For => self.parse_expr_for(None)?,
                    kw::If => self.parse_expr_if()?,
                    kw::Let => self.parse_expr_let()?,
                    kw::Static => self.parse_expr_static()?,
                    kw::While => self.parse_expr_while(None)?,
                    kw::Loop => self.parse_expr_loop(None)?,
                    kw::Struct => self.parse_expr_struct()?,
                    kw::Trait => self.parse_expr_trait()?,
                    kw::Impl => self.parse_expr_impl()?,
                    kw::True | kw::False => {
                        let span = self.token.span;
                        self.bump();
                        ExprKind::Literal(Literal {
                            span,
                            kind: LiteralKind::Bool(ident == kw::True),
                        })
                    }
                    kw::Enum => self.parse_expr_enum()?,
                    kw::Match => self.parse_expr_match()?,
                    kw::Dyn => {
                        self.bump();
                        ExprKind::DynTy(self.parse_ty_operand(true)?)
                    }
                    // `const fn ..`, a function that can run while compiling.
                    kw::Const if self.look_ahead(1).ident() == Some(kw::Fn) => {
                        let constness = self.token.span;
                        self.bump();
                        self.parse_expr_fn(start, None, Some(constness))?
                    }
                    // `const NAME = value`
                    kw::Const if self.look_ahead(1).ident().is_some_and(|i| !i.is_keyword()) => {
                        self.parse_expr_const()?
                    }
                    kw::Const => {
                        self.bump();
                        ExprKind::Comptime(self.parse_block()?)
                    }
                    kw::Pub => {
                        self.bump();
                        let restriction = self.parse_vis_restriction()?;
                        ExprKind::Pub(restriction, self.parse_expr_prefix()?)
                    }
                    kw::Mod => self.parse_expr_mod()?,
                    kw::Use => self.parse_expr_use()?,
                    _ => ExprKind::Ident(self.parse_ident()?),
                },

                // `#[attr] expr`
                tok![#] => {
                    let attrs = self.parse_outer_attrs()?;
                    if attrs.is_empty() {
                        self.span_error("expected `[` after `#`")?;
                    }
                    ExprKind::Attributed(attrs, self.parse_expr_prefix()?)
                }

                // `..b`, `..=b`, `..`
                tk @ (tok![..] | tok![..=]) => {
                    self.bump();
                    let limits = if tk == tok![..] {
                        RangeLimits::HalfOpen
                    } else {
                        RangeLimits::Closed
                    };
                    let end = if self.range_has_end() {
                        Some(self.parse_expr_inner(RANGE_BP.1)?)
                    } else {
                        None
                    };
                    ExprKind::Range(None, end, limits)
                }

                // `@sizeof`: a compiler built-in.
                tok![@] => {
                    self.bump();
                    ExprKind::Builtin(self.parse_ident()?)
                }

                // `.{ .. }`: a struct or array literal whose type is inferred from context.
                tok![.] if self.look_ahead(1).kind == tok!['{'] => {
                    self.bump();
                    self.parse_brace_literal(None)?
                }

                // `.Red`: a member of a type inferred from context.
                tok![.] => {
                    self.bump();
                    ExprKind::InferredMember(self.parse_ident()?)
                }

                // `[]T`, `[N]T`, `[_]T`. Array literals don't use brackets, so a `[` that
                // starts an expression always starts a type.
                tok!['['] => {
                    self.bump();
                    let len = if self.eat(tok![']']) {
                        None
                    } else if self.check_kw(kw::Underscore) && self.look_ahead(1).kind == tok![']']
                    {
                        self.bump();
                        self.bump();
                        Some(None)
                    } else {
                        let len = self.with_struct_literals(true, Self::parse_expr)?;
                        self.expect(tok![']'])?;
                        Some(Some(len))
                    };
                    // `parse_ty` so that in `[3]u8 { .. }` the `{` belongs to the array type,
                    // not to `u8`.
                    let elem = self.parse_ty_operand(true)?;
                    match len {
                        None => ExprKind::SliceTy(elem),
                        Some(len) => ExprKind::ArrayTy(len, elem),
                    }
                }

                // `*mut T`, a pointer type, as `mut` can't start the operand of a
                // dereference. (`*T` is parsed as one, like `&T` is as taking an address.)
                tok![*] if self.look_ahead(1).ident() == Some(kw::Mut) => {
                    self.bump();
                    self.bump();
                    ExprKind::PtrTy(Mutability::Mut, self.parse_ty_operand(true)?)
                }
                // `*const T`, from Rust: pointers are read-only unless they're `*mut`.
                tok![*]
                    if self.look_ahead(1).ident() == Some(kw::Const)
                        && self.look_ahead(2).kind != tok!['{'] =>
                {
                    let star = self.token.span;
                    self.bump();
                    self.dcx.emit(
                        Diag::error("`*const T` is written `*T`")
                            .primary(star.to(self.token.span), "")
                            .help("a pointer is read-only unless it's `*mut T`"),
                    );
                    self.bump();
                    let op = Spanned::new(star, UnOpKind::Deref);
                    ExprKind::UnOp(op, self.parse_ty_operand(true)?)
                }

                TokenKind::Label(_) => self.parse_expr_labeled()?,

                tk if tk.is_literal() => ExprKind::Literal(self.parse_literal()?),

                // `(e)`, or a tuple: `()`, `(e,)`, `(a, b)`.
                tok!['('] => {
                    self.bump();
                    if self.eat(tok![')']) {
                        ExprKind::Tuple(vec![])
                    } else {
                        let first = self.with_struct_literals(true, Self::parse_expr)?;
                        if self.check(tok![,]) {
                            let mut elems = vec![first];
                            while self.eat(tok![,]) && !self.check(tok![')']) {
                                elems.push(self.with_struct_literals(true, Self::parse_expr)?);
                            }
                            self.expect(tok![')'])?;
                            ExprKind::Tuple(elems)
                        } else {
                            self.expect(tok![')'])?;
                            ExprKind::Paren(first)
                        }
                    }
                }

                tok!['{'] => ExprKind::Block(self.parse_block()?, None),

                tk @ (tok![&] | tok![&&]) => {
                    self.bump();
                    let mutability = self.parse_opt_mut();
                    let expr = self.parse_expr_inner(PREFIX_BP)?;
                    let kind = ExprKind::AddrOf(mutability, expr);
                    if tk == tok![&&] {
                        // `&&x` is lexed as one token; it's `&(&x)`.
                        let inner = P(Expr {
                            span: self.span_from(start),
                            kind,
                        });
                        ExprKind::AddrOf(Mutability::Const, inner)
                    } else {
                        kind
                    }
                }

                // `!` with nothing after it to apply to: the never type, as in
                // `const Error: type = !;` or `Result.<T, !>`.
                tok![!] if !self.look_ahead(1).kind.can_begin_expr() => {
                    self.bump();
                    ExprKind::NeverTy
                }

                tk @ (tok![!] | tok![-] | tok![*]) => {
                    let op = match tk {
                        tok![-] => Spanned::new(self.token.span, UnOpKind::Neg),
                        tok![!] => Spanned::new(self.token.span, UnOpKind::Not),
                        tok![*] => Spanned::new(self.token.span, UnOpKind::Deref),
                        _ => unreachable!(),
                    };
                    self.bump();
                    let expr = self.parse_expr_inner(PREFIX_BP)?;
                    ExprKind::UnOp(op, expr)
                }

                _ => self.expected_thing("expression")?,
            };

            P(Expr {
                span: self.span_from(start),
                kind,
            })
        };

        Ok(lhs)
    }

    /// Parses any postfix and infix operators following `lhs`, which began at `start`.
    fn parse_expr_operators(
        &mut self,
        start: Token,
        mut lhs: P<Expr>,
        bp: u32,
    ) -> PResult<P<Expr>> {
        loop {
            // `Name { .. }`, `mm.Page { .. }`, `.Point { .. }`, `Vec(u8) { .. }`: a struct
            // literal. `[3]u8 { .. }`: an array literal.
            let names_literal = lhs.can_name_struct() || matches!(lhs.kind, ArrayTy(..));
            if self.check(tok!['{']) && !self.no_struct_literal && names_literal {
                let kind = self.parse_brace_literal(Some(lhs))?;
                lhs = P(Expr {
                    span: self.span_from(start),
                    kind,
                });
                continue;
            }

            // `Vec<u8>` in a type position: sugar for `Vec.<u8>`.
            if self.in_ty && self.eat(tok![<]) {
                let args = self.parse_generic_args()?;
                lhs = P(Expr {
                    span: self.span_from(start),
                    kind: ExprKind::Instantiate(lhs, args),
                });
                continue;
            }

            if let Some(_rbp) = self.token.postfix_binding_power() {
                let kind = match self.token.kind {
                    tok![?] => {
                        self.bump();
                        ExprKind::Try(lhs)
                    }
                    tok![.] => {
                        self.bump();
                        if self.check(tok![*]) {
                            // `e.*`, the postfix form of `*e`.
                            let op =
                                Spanned::new(self.prev.span.to(self.token.span), UnOpKind::Deref);
                            self.bump();
                            ExprKind::UnOp(op, lhs)
                        } else if self.eat(tok![<]) {
                            // `f.<T, 4>`.
                            ExprKind::Instantiate(lhs, self.parse_generic_args()?)
                        } else {
                            ExprKind::Field(lhs, self.parse_field_name()?)
                        }
                    }
                    tok![->] => {
                        self.bump();
                        if self.eat(tok![*]) {
                            ExprKind::RawDeref(lhs)
                        } else {
                            // `p->field` is `p->*.field`.
                            let deref = P(Expr {
                                span: self.span_from(start),
                                kind: ExprKind::RawDeref(lhs),
                            });
                            ExprKind::Field(deref, self.parse_field_name()?)
                        }
                    }
                    tok!['('] => {
                        let args =
                            self.parse_terminated(Delim::Paren, Some(tok![,]), Self::parse_expr)?;
                        ExprKind::Call(lhs, args)
                    }
                    tok!['['] => {
                        self.bump();
                        let index = self.with_struct_literals(true, Self::parse_expr)?;
                        self.expect(tok![']'])?;
                        ExprKind::Index(lhs, index)
                    }
                    _ => unreachable!(),
                };

                lhs = P(Expr {
                    span: self.span_from(start),
                    kind,
                });
                continue;
            }

            let Some((lbp, rbp)) = self.token.infix_binding_power() else {
                return Ok(lhs);
            };

            if lbp < bp {
                break;
            }

            // The right-hand side of `as` is a type, not an expression.
            if self.eat_kw(kw::As) {
                let ty = self.parse_cast_ty()?;
                lhs = P(Expr {
                    span: self.span_from(start),
                    kind: ExprKind::Cast(lhs, ty),
                });
                continue;
            }

            // The right-hand side of `is` is a pattern.
            if self.eat_kw(kw::Is) {
                let pat = self.parse_pat()?;
                lhs = P(Expr {
                    span: self.span_from(start),
                    kind: ExprKind::Is(lhs, P(pat)),
                });
                continue;
            }

            // `a..b`, `a..=b`, `a..`: the end is optional.
            if let tk @ (tok![..] | tok![..=]) = self.token.kind {
                self.bump();
                let limits = if tk == tok![..] {
                    RangeLimits::HalfOpen
                } else {
                    RangeLimits::Closed
                };
                let end = if self.range_has_end() {
                    Some(self.parse_expr_inner(rbp)?)
                } else {
                    None
                };
                lhs = P(Expr {
                    span: self.span_from(start),
                    kind: ExprKind::Range(Some(lhs), end, limits),
                });
                continue;
            }

            let op_token = self.token;
            self.bump();
            let rhs = self.parse_expr_inner(rbp)?;
            let kind = match op_token.kind {
                tok![=] => ExprKind::Assign(lhs, rhs),
                tok![*=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Mul), lhs, rhs),
                tok![/=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Div), lhs, rhs),
                tok![%=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Rem), lhs, rhs),
                tok![+=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Add), lhs, rhs),
                tok![-=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Sub), lhs, rhs),
                tok![&=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::And), lhs, rhs),
                tok![|=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Or), lhs, rhs),
                tok![^=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Xor), lhs, rhs),
                tok![<<=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Shl), lhs, rhs),
                tok![>>=] => AssignOp(Spanned::new(op_token.span, AssignOpKind::Shr), lhs, rhs),
                tok![*] => BinOp(Spanned::new(op_token.span, BinOpKind::Mul), lhs, rhs),
                tok![/] => BinOp(Spanned::new(op_token.span, BinOpKind::Div), lhs, rhs),
                tok![%] => BinOp(Spanned::new(op_token.span, BinOpKind::Rem), lhs, rhs),
                tok![+] => BinOp(Spanned::new(op_token.span, BinOpKind::Add), lhs, rhs),
                tok![-] => BinOp(Spanned::new(op_token.span, BinOpKind::Sub), lhs, rhs),
                tok![&] => BinOp(Spanned::new(op_token.span, BinOpKind::And), lhs, rhs),
                tok![|] => BinOp(Spanned::new(op_token.span, BinOpKind::Or), lhs, rhs),
                tok![^] => BinOp(Spanned::new(op_token.span, BinOpKind::Xor), lhs, rhs),
                tok![<<] => BinOp(Spanned::new(op_token.span, BinOpKind::Shl), lhs, rhs),
                tok![>>] => BinOp(Spanned::new(op_token.span, BinOpKind::Shr), lhs, rhs),
                tok![==] => BinOp(Spanned::new(op_token.span, BinOpKind::Eq), lhs, rhs),
                tok![!=] => BinOp(Spanned::new(op_token.span, BinOpKind::Ne), lhs, rhs),
                tok![<] => BinOp(Spanned::new(op_token.span, BinOpKind::Lt), lhs, rhs),
                tok![<=] => BinOp(Spanned::new(op_token.span, BinOpKind::Le), lhs, rhs),
                tok![>] => BinOp(Spanned::new(op_token.span, BinOpKind::Gt), lhs, rhs),
                tok![>=] => BinOp(Spanned::new(op_token.span, BinOpKind::Ge), lhs, rhs),
                tok![&&] => BinOp(Spanned::new(op_token.span, BinOpKind::LAnd), lhs, rhs),
                tok![||] => BinOp(Spanned::new(op_token.span, BinOpKind::LOr), lhs, rhs),
                tk => unimplemented!("unexpected token for rhs: `{tk}`"),
            };

            lhs = P(Expr {
                span: self.span_from(start),
                kind,
            });
        }

        Ok(lhs)
    }

    fn parse_expr_if(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::If)?;
        let pred = self.parse_cond()?;
        let block = self.parse_block()?;
        let else_expr = self.parse_if_kw(kw::Else, Self::parse_else)?;
        Ok(If(pred, block, else_expr))
    }

    /// The branch after `else`: either another `if` or a block. Anything else would let
    /// `if a {} else {} - 1` swallow the `- 1`.
    fn parse_else(&mut self) -> PResult<P<Expr>> {
        let start = self.token;
        let kind = if self.check_kw(kw::If) {
            self.parse_expr_if()?
        } else {
            ExprKind::Block(self.parse_block()?, None)
        };
        Ok(P(Expr {
            span: self.span_from(start),
            kind,
        }))
    }

    fn parse_expr_while(&mut self, label: Option<Label>) -> PResult<ExprKind> {
        self.expect_kw(kw::While)?;
        let pred = self.parse_cond()?;
        let block = self.parse_block()?;
        let else_expr = self.parse_if_kw(kw::Else, Self::parse_else)?;
        Ok(ExprKind::While(pred, block, else_expr, label))
    }

    fn parse_expr_loop(&mut self, label: Option<Label>) -> PResult<ExprKind> {
        self.expect_kw(kw::Loop)?;
        Ok(ExprKind::Loop(self.parse_block()?, label))
    }

    /// `for pat in iter { .. } [else ..]`
    fn parse_expr_for(&mut self, label: Option<Label>) -> PResult<ExprKind> {
        self.expect_kw(kw::For)?;
        // The pattern comes before `in`, so a `{` in it can't be the body.
        let pat = P(self.with_struct_literals(true, Self::parse_pat)?);
        self.expect_kw(kw::In)?;
        let iter = self.parse_cond()?;
        let body = self.parse_block()?;
        let else_expr = self.parse_if_kw(kw::Else, Self::parse_else)?;
        Ok(ExprKind::For(pat, iter, body, else_expr, label))
    }

    /// Whether a range that has just seen `..` or `..=` has an end. `{` doesn't start one
    /// in a condition, so `for i in 0.. {` is an open range followed by the body.
    fn range_has_end(&self) -> bool {
        self.token.can_begin_expr() && !(self.check(tok!['{']) && self.no_struct_literal)
    }

    /// `'label: loop {}`, `'label: while ... {}`, or `'label: {}`
    fn parse_expr_labeled(&mut self) -> PResult<ExprKind> {
        let label = self.parse_label()?;
        self.expect(tok![:])?;
        match self.token.kind {
            tok!['{'] => Ok(ExprKind::Block(self.parse_block()?, Some(label))),
            TokenKind::Ident(kw::Loop) => self.parse_expr_loop(Some(label)),
            TokenKind::Ident(kw::While) => self.parse_expr_while(Some(label)),
            TokenKind::Ident(kw::For) => self.parse_expr_for(Some(label)),
            _ => self.expected_thing("`loop`, `while`, `for`, or block after label")?,
        }
    }

    fn parse_label(&mut self) -> PResult<Label> {
        match self.token.kind {
            TokenKind::Label(symbol) => {
                self.bump();
                Ok(Label {
                    span: self.prev.span,
                    symbol,
                })
            }
            _ => self.expected_thing("label")?,
        }
    }

    fn parse_opt_label(&mut self) -> PResult<Option<Label>> {
        match self.token.kind {
            TokenKind::Label(_) => Ok(Some(self.parse_label()?)),
            _ => Ok(None),
        }
    }

    /// Parses a value for `break` or `return`, if the next token can start one.
    fn parse_opt_value(&mut self) -> PResult<Option<P<Expr>>> {
        if self.token.can_begin_expr() {
            Ok(Some(self.parse_expr()?))
        } else {
            Ok(None)
        }
    }

    fn parse_expr_break(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::Break)?;
        let label = self.parse_opt_label()?;
        let value = self.parse_opt_value()?;
        Ok(ExprKind::Break(label, value))
    }

    fn parse_expr_continue(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::Continue)?;
        Ok(ExprKind::Continue(self.parse_opt_label()?))
    }

    fn parse_expr_return(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::Return)?;
        Ok(ExprKind::Return(self.parse_opt_value()?))
    }

    /// `defer expr`, or `defer { .. }`, which like a block ends its statement at the `}`.
    fn parse_expr_defer(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::Defer)?;
        let body = if self.check(tok!['{']) {
            self.parse_expr_prefix()?
        } else {
            self.parse_expr()?
        };
        Ok(ExprKind::Defer(body))
    }

    /// `let [mut] name [: ty] [= init]`
    fn parse_expr_let(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Let)?;
        let pat = P(self.parse_pat()?);
        let ty = self.parse_if(tok![:], Self::parse_ty)?;
        let init = self.parse_if(tok![=], Self::parse_expr)?;
        Ok(ExprKind::Let(P(Local {
            pat,
            ty,
            init,
            span: self.span_from(start),
        })))
    }

    /// `const NAME [<params>] [: ty] = value`
    fn parse_expr_const(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Const)?;
        let (name, generics, ty, value) = self.parse_named_value("const")?;
        Ok(ExprKind::Const(P(ConstDef {
            name,
            generics,
            ty,
            value,
            span: self.span_from(start),
        })))
    }

    /// `static [mut] NAME [: ty] = value`
    fn parse_expr_static(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Static)?;
        let mutability = if self.eat_kw(kw::Mut) {
            Mutability::Mut
        } else {
            Mutability::Const
        };
        let (name, _, ty, value) = self.parse_named_value("static")?;
        Ok(ExprKind::Static(P(StaticDef {
            mutability,
            name,
            ty,
            value,
            span: self.span_from(start),
        })))
    }

    /// `NAME [: ty] = value`, after `const` or `static`. A `const` may have `<..>`
    /// parameters, which make it an alias.
    #[expect(clippy::type_complexity)]
    fn parse_named_value(
        &mut self,
        what: &str,
    ) -> PResult<(Ident, Vec<FnParam>, Option<P<Ty>>, P<Expr>)> {
        let name = self.parse_ident()?;
        let generics = if what == "const" {
            self.parse_adt_generics("constant")?
        } else {
            vec![]
        };
        let ty_start = self.token;
        let ty = self.parse_if(tok![:], Self::parse_ty)?;
        if !generics.is_empty() && ty.is_some() {
            return Err(Diag::error("an alias has no `: type`")
                .primary(self.span_from(ty_start), "")
                .note(format!(
                    "with `<..>` parameters, `{}` is an alias, and its value is a type",
                    name.symbol
                ))
                .help("remove the `: type`"));
        }
        if !self.eat(tok![=]) {
            Err(self.token_error(format!("`{what} {}` has no value", name.symbol), "expected `=`")
                .help(format!("a `{what}`'s value is worked out while compiling, so it needs one: add `= value`")))?;
        }
        // An alias's value is a type: `Result<T, E>`, not `Result < T`.
        let value = if generics.is_empty() {
            self.parse_expr()?
        } else {
            self.parse_ty()?
        };
        Ok((name, generics, ty, value))
    }

    /// `struct { fields }`, or `struct Name { fields }`, which is sugar for
    /// `const Name = struct { fields }`. A tuple struct is `struct(Ty, ..)` or
    /// `struct Name(Ty, ..)`, and `struct Name;` has no fields.
    fn parse_expr_struct(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Struct)?;
        let name = match self.token.ident() {
            Some(_) => Some(self.parse_ident()?),
            None => None,
        };
        let generics = self.parse_adt_generics("struct")?;
        let tuple = self.check(tok!['(']);
        let fields = if tuple {
            let mut i = 0;
            self.parse_terminated(Delim::Paren, Some(tok![,]), |this| {
                let field = this.parse_tuple_field(i);
                i += 1;
                field
            })?
        } else if self.check(tok!['{']) || name.is_none() {
            self.parse_terminated(Delim::Brace, Some(tok![,]), Self::parse_field_def)?
        } else {
            // `struct U;`: no fields. `U` is still the type; where a `U` is wanted, it's
            // the value too.
            vec![]
        };
        let span = self.span_from(start);
        let def = StructDef {
            name,
            generics,
            fields,
            tuple,
            span,
        };
        Ok(Self::named_definition(name, span, ExprKind::Struct(def)))
    }

    /// A struct's or enum's `<..>` parameters. They can't have bounds: those go on the
    /// functions and impls that need them.
    fn parse_adt_generics(&mut self, what: &str) -> PResult<Vec<FnParam>> {
        let generics = self.parse_generics()?;
        // Left out, the last are the defaults: `<T, U = T>`, not `<T = u8, U>`.
        if let Some(i) = generics.params.iter().position(|p| p.default.is_some())
            && let Some(after) = generics.params[i..].iter().find(|p| p.default.is_none())
        {
            return Err(
                Diag::error("`<..>` parameters with defaults must come last")
                    .primary(after.span, "this one has none")
                    .secondary(generics.params[i].span, "but this one before it has"),
            );
        }
        if let Some(bound) = generics.bounds.first() {
            return Err(Diag::error(format!(
                "the `<..>` parameters of a {what} can't have bounds"
            ))
            .primary(bound.span, "")
            .help("put the bound on the impls and functions that need it: `impl<T: Trait> ..`"));
        }
        Ok(generics.params)
    }

    /// Field `index` of a tuple struct: a type, with attributes.
    fn parse_tuple_field(&mut self, index: usize) -> PResult<FieldDef> {
        let start = self.token;
        let attrs = self.parse_outer_attrs()?;
        let vis = self.parse_vis()?;
        let ty = self.parse_ty()?;
        Ok(FieldDef {
            attrs,
            vis,
            name: Ident {
                symbol: Symbol::new(&index.to_string()),
                span: ty.span,
            },
            ty,
            span: self.span_from(start),
        })
    }

    /// `mod name;` (a module in its own file), `mod name { .. }`, or `mod { .. }`.
    fn parse_expr_mod(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Mod)?;
        let name = if self.check(tok!['{']) {
            None
        } else {
            Some(self.parse_ident()?)
        };
        let body = if name.is_none() || self.check(tok!['{']) {
            Some(self.parse_block()?.stmts)
        } else {
            None
        };
        Ok(ExprKind::Mod(ModDef {
            name,
            body,
            span: self.span_from(start),
        }))
    }

    /// `use tree`.
    fn parse_expr_use(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::Use)?;
        let start = self.token;
        Ok(ExprKind::Use(self.parse_use_tree(start)?))
    }

    /// `a.b`, `a.b as c`, `a.*`, or `a.{ tree, .. }`. Lowering checks that `@root` and
    /// `@super` come only at the start.
    fn parse_use_tree(&mut self, start: Token) -> PResult<UseTree> {
        let mut prefix = vec![];
        let kind = loop {
            if self.eat(tok![*]) {
                break UseTreeKind::Glob;
            }
            if self.check(tok!['{']) {
                let trees = self.parse_terminated(Delim::Brace, Some(tok![,]), |this| {
                    let start = this.token;
                    this.parse_use_tree(start)
                })?;
                break UseTreeKind::Nested(trees);
            }
            prefix.push(self.parse_path_segment()?);
            if !self.eat(tok![.]) {
                let rename = if self.eat_kw(kw::As) {
                    Some(self.parse_ident()?)
                } else {
                    None
                };
                break UseTreeKind::Simple(rename);
            }
        };
        Ok(UseTree {
            prefix,
            kind,
            span: self.span_from(start),
        })
    }

    /// One name of a `use` or `pub(in ..)` path: a name, `@root`, or `@super`.
    fn parse_path_segment(&mut self) -> PResult<Ident> {
        if !self.eat(tok![@]) {
            return self.parse_ident();
        }
        let at = self.prev.span;
        let name = self.parse_ident()?;
        let span = at.to(name.span);
        let symbol = match name.symbol.as_str() {
            "root" => sym::AtRoot,
            "super" => sym::AtSuper,
            other => {
                return Err(Diag::error(format!("`@{other}` can't be part of a path"))
                    .primary(span, "")
                    .help("a path is made of names, and can start with `@root` or `@super`"));
            }
        };
        Ok(Ident { span, symbol })
    }

    /// `pub` or `pub(in path)` before a field or an impl's item, if there is one.
    fn parse_vis(&mut self) -> PResult<Option<Vis>> {
        let start = self.token;
        if !self.eat_kw(kw::Pub) {
            return Ok(None);
        }
        let restriction = self.parse_vis_restriction()?;
        Ok(Some(Vis {
            restriction,
            span: self.span_from(start),
        }))
    }

    /// After `pub`: `(in path)`, or the shorthands `(@root)` and `(@super)`, which restrict
    /// what follows to that module. Anything else in parentheses isn't a restriction: it's
    /// the item, or a tuple field's type, `(u8, u16)`.
    fn parse_vis_restriction(&mut self) -> PResult<Option<Vec<Ident>>> {
        if !self.check(tok!['(']) {
            return Ok(None);
        }
        let shorthand = self.look_ahead(1).kind == tok![@]
            && matches!(
                self.look_ahead(2).ident().map(|s| s.as_str()),
                Some("root" | "super")
            )
            && self.look_ahead(3).kind == tok![')'];
        if !shorthand && self.look_ahead(1).ident() != Some(kw::In) {
            return Ok(None);
        }
        self.bump();
        if !shorthand {
            self.bump();
        }
        let mut path = vec![self.parse_path_segment()?];
        while self.eat(tok![.]) {
            path.push(self.parse_path_segment()?);
        }
        self.expect(tok![')'])?;
        Ok(Some(path))
    }

    /// For a definition that may be named, such as `struct Foo {}` or `fn foo() {}`: wraps
    /// it as `const Foo = <definition>` if it has a name, or returns it unchanged if not.
    fn named_definition(name: Option<Ident>, span: Span, kind: ExprKind) -> ExprKind {
        match name {
            Some(name) => ExprKind::Const(P(ConstDef {
                name,
                generics: vec![],
                ty: None,
                value: P(Expr { span, kind }),
                span,
            })),
            None => kind,
        }
    }

    /// A struct or array literal's `{ .. }`, after its type (if any) has been parsed.
    ///
    /// - After an array type: `[3]u8 { 1, 2, 3 }` or `[512]u8 { 0; 512 }`.
    /// - After a path or call: `Point { x: 1, y }`.
    /// - With no type (`.{ .. }`): a struct literal if it starts with `name:` or is empty,
    ///   otherwise an array literal. So `.{ x: 1, y }` is a struct, `.{ x, y }` an array.
    fn parse_brace_literal(&mut self, ty: Option<P<Expr>>) -> PResult<ExprKind> {
        let is_array = match &ty {
            Some(ty) => matches!(ty.kind, ArrayTy(..)),
            None => {
                let first = self.look_ahead(1);
                let named_field = first.ident().is_some_and(|i| !i.is_keyword())
                    && self.look_ahead(2).kind == tok![:];
                !named_field && first.kind != tok!['}']
            }
        };

        if is_array {
            Ok(ExprKind::ArrayLit(ty, self.parse_array_elems()?))
        } else {
            let fields =
                self.parse_terminated(Delim::Brace, Some(tok![,]), Self::parse_field_init)?;
            Ok(ExprKind::StructLit(ty, fields))
        }
    }

    /// `{ a, b, c }` or `{ value; count }`
    fn parse_array_elems(&mut self) -> PResult<ArrayElems> {
        self.expect(tok!['{'])?;
        self.with_struct_literals(true, |this| {
            if this.eat(tok!['}']) {
                return Ok(ArrayElems::List(vec![]));
            }
            let first = this.parse_expr()?;
            if this.eat(tok![;]) {
                let count = this.parse_expr()?;
                this.expect(tok!['}'])?;
                return Ok(ArrayElems::Repeat(first, count));
            }
            let mut elems = vec![first];
            while this.eat(tok![,]) && !this.check(tok!['}']) {
                elems.push(this.parse_expr()?);
            }
            this.expect(tok!['}'])?;
            Ok(ArrayElems::List(elems))
        })
    }

    fn parse_field_init(&mut self) -> PResult<FieldInit> {
        let start = self.token;
        let name = self.parse_ident()?;
        let (value, is_shorthand) = match self.parse_if(tok![:], Self::parse_expr)? {
            Some(value) => (value, false),
            None => {
                let value = P(Expr {
                    span: name.span,
                    kind: ExprKind::Ident(name),
                });
                (value, true)
            }
        };
        Ok(FieldInit {
            name,
            value,
            is_shorthand,
            span: self.span_from(start),
        })
    }

    fn parse_field_def(&mut self) -> PResult<FieldDef> {
        let start = self.token;
        let attrs = self.parse_outer_attrs()?;
        let vis = self.parse_vis()?;
        let name = self.parse_ident()?;
        self.expect(tok![:])?;
        let ty = self.parse_ty()?;
        Ok(FieldDef {
            attrs,
            vis,
            name,
            ty,
            span: self.span_from(start),
        })
    }

    /// `enum [Name][: Repr] { variants }`. A named enum is sugar for `const Name = enum { .. }`.
    fn parse_expr_enum(&mut self) -> PResult<ExprKind> {
        let start = self.token;
        self.expect_kw(kw::Enum)?;
        let name = match self.token.ident() {
            Some(_) => Some(self.parse_ident()?),
            None => None,
        };
        let generics = self.parse_adt_generics("enum")?;
        let repr = self.parse_if(tok![:], Self::parse_ty)?;
        let variants = self.parse_terminated(Delim::Brace, Some(tok![,]), Self::parse_variant)?;

        let span = self.span_from(start);
        let def = EnumDef {
            name,
            generics,
            repr,
            variants,
            span,
        };
        Ok(Self::named_definition(name, span, ExprKind::Enum(def)))
    }

    /// `Name`, `Name(T, U)`, or `Name { a: T }`, then optionally `= discriminant`.
    fn parse_variant(&mut self) -> PResult<Variant> {
        let start = self.token;
        let attrs = self.parse_outer_attrs()?;
        let name = self.parse_ident()?;
        let data = match self.token.kind {
            tok!['('] => VariantData::Tuple(self.parse_terminated(
                Delim::Paren,
                Some(tok![,]),
                Self::parse_ty,
            )?),
            tok!['{'] => VariantData::Struct(self.parse_terminated(
                Delim::Brace,
                Some(tok![,]),
                Self::parse_field_def,
            )?),
            _ => VariantData::Unit,
        };
        let discriminant = self.parse_if(tok![=], Self::parse_expr)?;
        Ok(Variant {
            attrs,
            name,
            data,
            discriminant,
            span: self.span_from(start),
        })
    }

    /// `match scrutinee { pat [if guard] => body, ... }`
    fn parse_expr_match(&mut self) -> PResult<ExprKind> {
        self.expect_kw(kw::Match)?;
        let scrutinee = self.parse_cond()?;
        self.expect(tok!['{'])?;
        let arms = self.with_struct_literals(true, |this| {
            let mut arms = vec![];
            while !this.eat(tok!['}']) {
                let start = this.token;
                let pat = P(this.parse_pat()?);
                let guard = this.parse_if_kw(kw::If, Self::parse_expr)?;
                this.expect(tok![=>])?;

                // As with statements, a block-like body ends at its `}`, and then the `,`
                // is optional.
                let block_like = this.token.begins_block_like_expr();
                let body = if block_like {
                    this.parse_expr_prefix()?
                } else {
                    this.parse_expr()?
                };
                if !this.eat(tok![,]) && !block_like && !this.check(tok!['}']) {
                    this.expected(tok![,])?;
                }

                arms.push(Arm {
                    pat,
                    guard,
                    body,
                    span: this.span_from(start),
                });
            }
            Ok(arms)
        })?;
        Ok(ExprKind::Match(scrutinee, arms))
    }
}

/// Patterns
impl Parser<'_> {
    /// A pattern, including `a | b`.
    /// A pattern: alternatives separated by `|`, then optionally `as name`, which binds
    /// what all of them matched (`.A | .B as x` is `(.A | .B) as x`).
    fn parse_pat(&mut self) -> PResult<Pat> {
        let start = self.token;
        let first = self.parse_pat_single()?;
        let pat = if self.check(tok![|]) {
            let mut pats = vec![first];
            while self.eat(tok![|]) {
                pats.push(self.parse_pat_single()?);
            }
            Pat {
                span: self.span_from(start),
                kind: PatKind::Or(pats),
            }
        } else {
            first
        };
        if !self.eat_kw(kw::As) {
            return Ok(pat);
        }
        let mutability = if self.eat_kw(kw::Mut) {
            Mutability::Mut
        } else {
            Mutability::Const
        };
        let name = self.parse_ident()?;
        Ok(Pat {
            span: self.span_from(start),
            kind: PatKind::As(Box::new(pat), mutability, name),
        })
    }

    fn parse_pat_single(&mut self) -> PResult<Pat> {
        let start = self.token;
        let kind = match self.token.kind {
            TokenKind::Ident(kw::Underscore) => {
                self.bump();
                PatKind::Wild
            }
            TokenKind::Ident(kw::Mut) => {
                self.bump();
                PatKind::Binding(Mutability::Mut, self.parse_ident()?)
            }
            TokenKind::Ident(kw @ (kw::True | kw::False)) => {
                self.bump();
                let literal = Literal {
                    span: self.prev.span,
                    kind: LiteralKind::Bool(kw == kw::True),
                };
                PatKind::Literal(literal, false)
            }
            TokenKind::Ident(_) => {
                // A lone name is a binding. A name followed by `.`, `(` or `{` is a path.
                let name = self.parse_ident()?;
                let is_path = self.check(tok![.])
                    || self.check(tok!['('])
                    || (self.check(tok!['{']) && !self.no_struct_literal);
                if is_path {
                    self.parse_pat_path(start, false, name)?
                } else {
                    PatKind::Binding(Mutability::Const, name)
                }
            }
            tok![.] => {
                self.bump();
                let name = self.parse_ident()?;
                self.parse_pat_path(start, true, name)?
            }
            tok![..] => {
                self.bump();
                PatKind::Rest
            }
            // `..=9`
            tok![..=] => {
                self.bump();
                let end = self.parse_range_pat_end()?;
                PatKind::Range(None, Some(Box::new(end)), RangeLimits::Closed)
            }
            // `(pat)`, or a tuple: `()`, `(a,)`, `(a, b, ..)`.
            tok!['('] => {
                self.bump();
                if self.eat(tok![')']) {
                    PatKind::Tuple(vec![])
                } else {
                    let first = self.with_struct_literals(true, Self::parse_pat)?;
                    if self.check(tok![,]) {
                        let mut pats = vec![first];
                        while self.eat(tok![,]) && !self.check(tok![')']) {
                            pats.push(self.with_struct_literals(true, Self::parse_pat)?);
                        }
                        self.expect(tok![')'])?;
                        PatKind::Tuple(pats)
                    } else {
                        self.expect(tok![')'])?;
                        PatKind::Paren(Box::new(first))
                    }
                }
            }
            tok![-] => {
                self.bump();
                PatKind::Literal(self.parse_pat_literal()?, true)
            }
            // `&pat` or `&mut pat`: through a reference, binding copies.
            tk @ (tok![&] | tok![&&]) => {
                self.bump();
                let mutability = self.parse_opt_mut();
                let inner = self.parse_pat_single()?;
                let kind = PatKind::Ref(mutability, Box::new(inner));
                if tk == tok![&&] {
                    // `&&x` is lexed as one token; it's `&(&x)`.
                    let inner = Pat {
                        span: self.span_from(start),
                        kind,
                    };
                    PatKind::Ref(Mutability::Const, Box::new(inner))
                } else {
                    kind
                }
            }
            tk if tk.is_literal() => PatKind::Literal(self.parse_pat_literal()?, false),
            _ => self.expected_thing("pattern")?,
        };

        // `lo..hi`, `lo..=hi`, `lo..`: a literal or path followed by a range operator.
        let can_start_range = matches!(kind, PatKind::Literal(..) | PatKind::Path(_));
        if let tk @ (tok![..] | tok![..=]) = self.token.kind
            && can_start_range
        {
            self.bump();
            let lo = Pat {
                span: self.span_from(start),
                kind,
            };
            let limits = if tk == tok![..] {
                RangeLimits::HalfOpen
            } else {
                RangeLimits::Closed
            };
            let has_end = self.token.is_literal()
                || matches!(self.token.kind, tok![-] | tok![.] | TokenKind::Ident(_));
            let hi = if has_end || limits == RangeLimits::Closed {
                Some(Box::new(self.parse_range_pat_end()?))
            } else {
                None
            };
            return Ok(Pat {
                span: self.span_from(start),
                kind: PatKind::Range(Some(Box::new(lo)), hi, limits),
            });
        }

        Ok(Pat {
            span: self.span_from(start),
            kind,
        })
    }

    /// The end of a range pattern, which must be a literal or a path such as `limits.MAX`.
    /// (A lone name is a binding, so it can't be an end.)
    /// A literal in a pattern. Floats aren't allowed: `==` on floats isn't an equivalence
    /// (`NaN != NaN`, `0.0 == -0.0`), so what a float pattern matches would be a surprise.
    fn parse_pat_literal(&mut self) -> PResult<Literal> {
        let lit = self.parse_literal()?;
        if let LiteralKind::Float(_) = lit.kind {
            return Err(Diag::error("float literals can't be used in patterns")
                .primary(lit.span, "")
                .help("compare in a guard instead: `x if x == 1.5 =>`"));
        }
        if let LiteralKind::ByteStr(_) | LiteralKind::CStr(_) = lit.kind {
            return Err(
                Diag::error("byte and C string literals can't be used in patterns yet")
                    .primary(lit.span, ""),
            );
        }
        Ok(lit)
    }

    fn parse_range_pat_end(&mut self) -> PResult<Pat> {
        let pat = self.parse_pat_single()?;
        match pat.kind {
            PatKind::Literal(..) | PatKind::Path(_) => Ok(pat),
            PatKind::Binding(_, name) => Err(Diag::error(
                "the end of a range pattern must be a literal or a path",
            )
            .primary(pat.span, "this is a new binding, not a constant")
            .help(format!(
                "a lone name in a pattern always binds; to use a constant, write it as a path, \
                 such as `limits.{}`",
                name.symbol
            ))),
            _ => Err(
                Diag::error("the end of a range pattern must be a literal or a path")
                    .primary(pat.span, "expected a literal or a path"),
            ),
        }
    }

    /// The rest of a path pattern after its first segment, then any `(..)` or `{..}`.
    fn parse_pat_path(&mut self, start: Token, inferred: bool, first: Ident) -> PResult<PatKind> {
        let mut segments = vec![first];
        while self.eat(tok![.]) {
            segments.push(self.parse_ident()?);
        }
        let path = PatPath {
            inferred,
            segments,
            span: self.span_from(start),
        };

        if self.check(tok!['(']) {
            let pats = self.parse_terminated(Delim::Paren, Some(tok![,]), Self::parse_pat)?;
            Ok(PatKind::TupleStruct(path, pats))
        } else if self.check(tok!['{']) && !self.no_struct_literal {
            let (fields, has_rest) = self.parse_pat_fields()?;
            Ok(PatKind::Struct(path, fields, has_rest))
        } else {
            Ok(PatKind::Path(path))
        }
    }

    /// `{ a, b: pat, mut c, .. }`
    fn parse_pat_fields(&mut self) -> PResult<(Vec<FieldPat>, bool)> {
        self.expect(tok!['{'])?;
        self.with_struct_literals(true, |this| {
            let mut fields = vec![];
            let mut has_rest = false;
            while !this.eat(tok!['}']) {
                if this.eat(tok![..]) {
                    has_rest = true;
                    this.expect(tok!['}'])?;
                    break;
                }

                let start = this.token;
                let mutability = this.parse_opt_mut();
                let name = this.parse_ident()?;
                let (pat, is_shorthand) = if mutability == Mutability::Const && this.eat(tok![:]) {
                    (this.parse_pat()?, false)
                } else {
                    let pat = Pat {
                        span: this.span_from(start),
                        kind: PatKind::Binding(mutability, name),
                    };
                    (pat, true)
                };
                fields.push(FieldPat {
                    name,
                    pat,
                    is_shorthand,
                    span: this.span_from(start),
                });

                if !this.eat(tok![,]) {
                    this.expect(tok!['}'])?;
                    break;
                }
            }
            Ok((fields, has_rest))
        })
    }
}

pub trait TokenClass {
    /// Whether this token starts an expression that ends at a `}`, which ends the
    /// statement when it appears at the start of one.
    fn begins_block_like_expr(&self) -> bool;
    /// Whether this token can start an expression. Used for the optional values of
    /// `break` and `return`.
    fn can_begin_expr(&self) -> bool;
}

impl TokenClass for TokenKind {
    fn begins_block_like_expr(&self) -> bool {
        match *self {
            tok!['{'] | TokenKind::Label(_) => true,
            TokenKind::Ident(ident) => {
                matches!(
                    ident,
                    kw::If
                        | kw::While
                        | kw::Loop
                        | kw::Match
                        | kw::For
                        | kw::Extern
                        | kw::Const
                        | kw::Fn
                        | kw::Struct
                        | kw::Enum
                        | kw::Trait
                        | kw::Impl
                        | kw::Mod
                        | kw::Pub
                )
            }
            _ => false,
        }
    }

    fn can_begin_expr(&self) -> bool {
        match *self {
            TokenKind::Ident(ident) => ident != kw::Else,
            tok!['('] | tok!['{'] | tok![!] | tok![-] | tok![*] | tok![&] | tok![&&] => true,
            tok![.] | tok!['['] | tok![@] | tok![#] | tok![..] | tok![..=] => true,
            TokenKind::Label(_) => true,
            tk => tk.is_literal(),
        }
    }
}

/// Binding power of the prefix operators `-`, `!`, `*`, `&`. Tighter than every infix
/// operator, so `!a == b` is `(!a) == b` and `-x as u8` is `(-x) as u8`. Postfix operators
/// bind tighter still, so `*a.b` is `*(a.b)`.
const PREFIX_BP: u32 = 120;

/// Binding power of `..` and `..=`: looser than `||`, tighter than assignment, as in Rust.
/// So `a + 1..b * 2` is `(a + 1)..(b * 2)`, and `x = 0..n` assigns a range.
const RANGE_BP: (u32, u32) = (15, 16);

pub trait BindingPower {
    fn postfix_binding_power(&self) -> Option<u32>;
    fn infix_binding_power(&self) -> Option<(u32, u32)>;
}

impl BindingPower for TokenKind {
    fn postfix_binding_power(&self) -> Option<u32> {
        match *self {
            tok![?] | tok![.] | tok![->] | tok!['('] | tok!['['] => Some(130),
            _ => None,
        }
    }

    fn infix_binding_power(&self) -> Option<(u32, u32)> {
        match *self {
            TokenKind::Ident(kw::As) => Some((110, 111)),
            // Between comparisons and `&&`, so `a is .Some(x) && x > 3` chains.
            TokenKind::Ident(kw::Is) => Some((35, 36)),
            tok![*] | tok![/] | tok![%] => Some((100, 101)),
            tok![+] | tok![-] => Some((90, 91)),
            tok![<<] | tok![>>] => Some((80, 81)),
            tok![&] => Some((70, 71)),
            tok![^] => Some((60, 61)),
            tok![|] => Some((50, 51)),
            tok![==] | tok![!=] | tok![<] | tok![>] | tok![<=] | tok![>=] => Some((40, 41)),
            tok![&&] => Some((30, 31)),
            tok![||] => Some((20, 21)),
            tok![..] | tok![..=] => Some(RANGE_BP),
            tok![=] | TokenKind::BinOpAssign(_) => Some((11, 10)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lexer::Lexer, span::BytePos};

    fn parse(src: &str) -> Result<Vec<Stmt>, Vec<Diag>> {
        let (stmts, diags) = parse_recovering(src);
        if diags.is_empty() {
            Ok(stmts)
        } else {
            Err(diags)
        }
    }

    /// Parses `src`, returning what parsed along with the errors.
    fn parse_recovering(src: &str) -> (Vec<Stmt>, Vec<Diag>) {
        let tokens = Lexer::new(src, BytePos::new(1)).collect();
        let dcx = DiagCtxt::new();
        let stmts =
            Parser::new(tokens, BytePos::new(1 + src.len() as u32), &dcx).parse_source_file();
        (stmts, dcx.take())
    }

    fn parse_ok(src: &str) -> Vec<Stmt> {
        parse(src).unwrap_or_else(|e| panic!("failed to parse {src:?}: {e:?}"))
    }

    fn label_is(label: &Option<Label>, name: &str) -> bool {
        label.is_some_and(|l| l.symbol.as_str() == name)
    }

    /// The mutability and name of a `let` whose pattern is a single binding.
    /// The value given by `let x = value`, or `const X = value`, as a named definition
    /// parses: `fn f() {}` is `const f = fn f() {}`.
    fn init_of(e: &Expr) -> Option<&Expr> {
        match &e.kind {
            Let(l) => l.init.as_deref(),
            Const(c) => Some(&c.value),
            _ => panic!("expected a `let` or `const`, found {e:#?}"),
        }
    }

    /// The name bound by `let x = ..` or `const X = ..`.
    fn name_of(e: &Expr) -> &'static str {
        match &e.kind {
            Let(l) => let_binding(l).1,
            Const(c) => c.name.symbol.as_str(),
            _ => panic!("expected a `let` or `const`, found {e:#?}"),
        }
    }

    fn let_binding(l: &Local) -> (Mutability, &'static str) {
        match l.pat.kind {
            PatKind::Binding(m, name) => (m, name.symbol.as_str()),
            ref kind => panic!("expected a binding, found {kind:#?}"),
        }
    }

    #[test]
    fn never_type_in_value_position() {
        // `!` with nothing to apply to is the never type; with an operand, it's `not`.
        let stmts = parse_ok("const E = !; const R = Result.<u8, !>; let y = !x; let z = !(x);");
        let inits: Vec<&ExprKind> = stmts
            .iter()
            .map(|s| match &s.kind {
                StmtKind::Semi(e) => &init_of(e).expect("a value").kind,
                kind => panic!("{kind:#?}"),
            })
            .collect();
        assert!(matches!(inits[0], NeverTy), "{:#?}", inits[0]);
        let Instantiate(_, args) = inits[1] else {
            panic!("{:#?}", inits[1])
        };
        assert!(matches!(args[1].kind, NeverTy), "{args:#?}");
        assert!(matches!(inits[2], UnOp(op, _) if op.value == UnOpKind::Not));
        assert!(matches!(inits[3], UnOp(op, _) if op.value == UnOpKind::Not));
    }

    #[test]
    fn nested_let() {
        let stmts = parse_ok("let x = let y = 5;");
        let [
            Stmt {
                kind: StmtKind::Semi(e),
                ..
            },
        ] = &stmts[..]
        else {
            panic!("{stmts:#?}")
        };
        let Let(outer) = &e.kind else {
            panic!("{e:#?}")
        };
        assert_eq!(let_binding(outer).1, "x");
        let Some(inner) = &outer.init else { panic!() };
        assert!(matches!(&inner.kind, Let(l) if let_binding(l).1 == "y"));
    }

    #[test]
    fn let_mut_with_type_and_no_init() {
        let stmts = parse_ok("let mut x: u32; let y: *mut u8 = z;");
        let StmtKind::Semi(e) = &stmts[0].kind else {
            panic!()
        };
        let Let(l) = &e.kind else { panic!() };
        assert_eq!(let_binding(l).0, Mutability::Mut);
        assert!(l.ty.is_some() && l.init.is_none());
        let StmtKind::Semi(e) = &stmts[1].kind else {
            panic!()
        };
        let Let(l) = &e.kind else { panic!() };
        assert_eq!(let_binding(l).0, Mutability::Const);
        assert!(l.ty.is_some() && l.init.is_some());
    }

    #[test]
    fn let_patterns() {
        let stmts = parse_ok("let _ = f(); let .Point { x, y } = p; let (a) = b;");
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(matches!(l.pat.kind, PatKind::Wild));
        let Let(l) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(l.pat.kind, PatKind::Struct(..)));
        let Let(l) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(matches!(l.pat.kind, PatKind::Paren(_)));
    }

    #[test]
    fn tuples_and_never() {
        let stmts =
            parse_ok("(); (a); (a,); (a, b,); t.0.1; let (x, ..) = t; let () = u; fn f(): ! {}");
        assert!(matches!(&semi_expr(&stmts, 0).kind, Tuple(elems) if elems.is_empty()));
        assert!(matches!(&semi_expr(&stmts, 1).kind, Paren(_)));
        assert!(matches!(&semi_expr(&stmts, 2).kind, Tuple(elems) if elems.len() == 1));
        assert!(matches!(&semi_expr(&stmts, 3).kind, Tuple(elems) if elems.len() == 2));
        // `t.0.1` is two field accesses, not `t` and the number `0.1`.
        let Field(inner, one) = &semi_expr(&stmts, 4).kind else {
            panic!()
        };
        assert_eq!(one.symbol.as_str(), "1");
        assert!(matches!(&inner.kind, Field(_, zero) if zero.symbol.as_str() == "0"));
        let Let(l) = &semi_expr(&stmts, 5).kind else {
            panic!()
        };
        assert!(matches!(&l.pat.kind, PatKind::Tuple(pats) if pats.len() == 2));
        let Let(l) = &semi_expr(&stmts, 6).kind else {
            panic!()
        };
        assert!(matches!(&l.pat.kind, PatKind::Tuple(pats) if pats.is_empty()));
        let (_, errs) = parse_recovering("t.01;");
        assert_eq!(errs[0].msg, "invalid tuple field `01`");
    }

    #[test]
    fn restricted_pub() {
        let stmts = parse_ok(
            "pub(in @root.a.b) fn f() {}
             pub(@super) struct S {}
             pub(@root) use x;
             pub (fn() {});",
        );
        let path = |i: usize| match &semi_expr(&stmts, i).kind {
            Pub(Some(path), _) => path.iter().map(|s| s.symbol.as_str()).collect::<Vec<_>>(),
            _ => panic!(),
        };
        assert_eq!(path(0), ["@root", "a", "b"]);
        assert_eq!(path(1), ["@super"]);
        assert_eq!(path(2), ["@root"]);
        // Not `in`, `@root`, or `@super` alone: the parentheses are part of the item.
        assert!(
            matches!(&semi_expr(&stmts, 3).kind, Pub(None, inner) if matches!(inner.kind, Paren(..)))
        );

        assert!(parse("pub(in) fn f() {}").is_err());
        assert!(parse("pub(in a.) fn f() {}").is_err());

        // On fields and an impl's items. A tuple struct's field type in parentheses isn't a
        // restriction.
        let stmts = parse_ok(
            "struct S { pub a: u8, pub(@super) b: u8, c: u8 }
             struct T(pub (u8, u8), pub(in @root.m) u8, u8);
             impl S { pub fn f() {} pub(@root) const C: u8 = 1; fn g() {} }",
        );
        let vis_of = |fields: &[FieldDef]| {
            fields
                .iter()
                .map(|f| {
                    f.vis
                        .as_ref()
                        .map(|v| v.restriction.as_ref().map_or(0, Vec::len))
                })
                .collect::<Vec<_>>()
        };
        let l = &semi_expr(&stmts, 0);
        let Some(Expr {
            kind: Struct(s), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert_eq!(vis_of(&s.fields), [Some(0), Some(1), None]);
        let l = &semi_expr(&stmts, 1);
        let Some(Expr {
            kind: Struct(s), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert_eq!(vis_of(&s.fields), [Some(0), Some(2), None]);
        assert!(matches!(s.fields[0].ty.kind, Tuple(_)));
        let Impl(i) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert_eq!(
            i.items
                .iter()
                .map(|item| item.vis.is_some())
                .collect::<Vec<_>>(),
            [true, true, false]
        );

        let (_, errs) = parse_recovering("trait T { pub fn f(); }");
        assert_eq!(errs[0].msg, "`pub` isn't allowed here");
    }

    #[test]
    fn modules_and_use() {
        let stmts = parse_ok(
            "mod a;\nmod b { fn f() {} }\npub use @root.a.{x, y as z, c.*};\nuse @super.@super.q;",
        );
        assert!(matches!(&semi_expr(&stmts, 0).kind, Mod(m) if m.body.is_none()));
        let StmtKind::Expr(e) = &stmts[1].kind else {
            panic!()
        };
        assert!(matches!(&e.kind, Mod(m) if m.body.as_ref().is_some_and(|b| b.len() == 1)));
        let Pub(None, inner) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        let Use(tree) = &inner.kind else { panic!() };
        assert_eq!(
            tree.prefix.iter().map(|i| i.symbol).collect::<Vec<_>>(),
            [sym::AtRoot, Symbol::new("a")]
        );
        let UseTreeKind::Nested(trees) = &tree.kind else {
            panic!()
        };
        assert!(
            matches!(trees[1].kind, UseTreeKind::Simple(Some(name)) if name.symbol.as_str() == "z")
        );
        assert!(matches!(trees[2].kind, UseTreeKind::Glob));
        let Use(tree) = &semi_expr(&stmts, 3).kind else {
            panic!()
        };
        let symbols: Vec<_> = tree.prefix.iter().map(|i| i.symbol.as_str()).collect();
        assert_eq!(symbols, ["@super", "@super", "q"]);

        let (_, errs) = parse_recovering("use @sizeof.x;");
        assert_eq!(errs[0].msg, "`@sizeof` can't be part of a path");
    }

    #[test]
    fn float_literals() {
        let lex = |src: &str| -> Vec<String> {
            Lexer::new(src, BytePos::new(1))
                .map(|t| match t.kind {
                    TokenKind::Integer { symbol, .. } => format!("int {symbol}"),
                    TokenKind::Float(symbol) => format!("float {symbol}"),
                    kind => kind.as_str().to_string(),
                })
                .collect()
        };
        assert_eq!(
            lex("1.5 1e10 2.5E-3 1_000.0 0x1.8p3 0x1p-2"),
            [
                "float 1.5",
                "float 1e10",
                "float 2.5E-3",
                "float 1_000.0",
                "float 0x1.8p3",
                "float 0x1p-2"
            ]
        );
        // A float needs a digit after its `.`, and a hex float its `p`.
        assert_eq!(lex("1..2"), ["int 1", "..", "int 2"]);
        assert_eq!(lex("1.max"), ["int 1", ".", "identifier"]);
        assert_eq!(lex("0xff.abs"), ["int 0xff", ".", "identifier"]);
        // `e` is a digit in hex, and without digits after it, not an exponent.
        assert_eq!(lex("0x1e5 1e"), ["int 0x1e5", "int 1", "identifier"]);
        // After `.` or `->`, numbers are tuple fields.
        assert_eq!(lex("t.0.1"), ["identifier", ".", "int 0", ".", "int 1"]);
        assert_eq!(lex("p->0.1"), ["identifier", "->", "int 0", ".", "int 1"]);
        assert_eq!(
            lex("t. /* c */ 0.1"),
            ["identifier", ".", "comment", "int 0", ".", "int 1"]
        );

        let stmts = parse_ok("1.5; -0x1p3;");
        assert!(
            matches!(&semi_expr(&stmts, 0).kind, Literal(l) if matches!(l.kind, LiteralKind::Float(_)))
        );
        let (_, errs) = parse_recovering("match x { 1.5 => 0, _ => 1 };");
        assert_eq!(errs[0].msg, "float literals can't be used in patterns");
    }

    #[test]
    fn reference_patterns() {
        let stmts = parse_ok("let &x = r; let &mut y = m; let &&z = rr;");
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(
            matches!(&l.pat.kind, PatKind::Ref(Mutability::Const, inner) if matches!(inner.kind, PatKind::Binding(..)))
        );
        let Let(l) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(
            matches!(&l.pat.kind, PatKind::Ref(Mutability::Mut, inner) if matches!(inner.kind, PatKind::Binding(Mutability::Const, _)))
        );
        // `&&` is one token, but two reference patterns.
        let Let(l) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(
            matches!(&l.pat.kind, PatKind::Ref(_, inner) if matches!(&inner.kind, PatKind::Ref(_, z) if matches!(z.kind, PatKind::Binding(..))))
        );
    }

    #[test]
    fn block_like_ends_statement() {
        // `- 1` is a separate statement, not a subtraction from the `if`.
        let stmts = parse_ok("if a { 1 } else { 2 } - 1");
        assert_eq!(stmts.len(), 2, "{stmts:#?}");
        assert!(matches!(&stmts[0].kind, StmtKind::Expr(e) if matches!(e.kind, If(..))));
        assert!(matches!(&stmts[1].kind, StmtKind::Expr(e) if matches!(e.kind, UnOp(..))));
    }

    #[test]
    fn block_like_in_expression_position_continues() {
        let stmts = parse_ok("let x = if a { 1 } else { 2 } - 1;");
        let StmtKind::Semi(e) = &stmts[0].kind else {
            panic!()
        };
        let Let(l) = &e.kind else { panic!() };
        assert!(matches!(
            l.init.as_deref(),
            Some(Expr {
                kind: BinOp(..),
                ..
            })
        ));
    }

    #[test]
    fn missing_semicolon_is_an_error() {
        assert!(parse("a b").is_err());
        assert!(parse("{ a b }").is_err());
        assert!(parse("{ a; b }").is_ok());
    }

    #[test]
    fn labeled_loops_and_blocks() {
        let stmts = parse_ok(
            "'outer: loop { 'inner: while x { break 'outer 5; continue 'inner; } }
             let v = 'blk: { break 'blk 3; };",
        );
        let StmtKind::Expr(e) = &stmts[0].kind else {
            panic!()
        };
        let Loop(body, label) = &e.kind else {
            panic!("{e:#?}")
        };
        assert!(label_is(label, "'outer"));
        let StmtKind::Expr(e) = &body.stmts[0].kind else {
            panic!()
        };
        let While(_, body, None, label) = &e.kind else {
            panic!("{e:#?}")
        };
        assert!(label_is(label, "'inner"));
        let StmtKind::Semi(e) = &body.stmts[0].kind else {
            panic!()
        };
        assert!(matches!(&e.kind, Break(l, Some(_)) if label_is(l, "'outer")));
        let StmtKind::Semi(e) = &body.stmts[1].kind else {
            panic!()
        };
        assert!(matches!(&e.kind, Continue(l) if label_is(l, "'inner")));

        let StmtKind::Semi(e) = &stmts[1].kind else {
            panic!()
        };
        let Let(l) = &e.kind else { panic!() };
        assert!(
            matches!(l.init.as_deref(), Some(Expr { kind: Block(_, l), .. }) if label_is(l, "'blk"))
        );
    }

    #[test]
    fn bare_break_and_return() {
        let stmts = parse_ok("loop { break } fn f() { return }");
        let StmtKind::Expr(e) = &stmts[0].kind else {
            panic!()
        };
        let Loop(body, None) = &e.kind else { panic!() };
        assert!(
            matches!(&body.stmts[0].kind, StmtKind::Expr(e) if matches!(e.kind, Break(None, None)))
        );
    }

    #[test]
    fn char_literal_is_not_a_label() {
        let stmts = parse_ok("let c = 'a';");
        let StmtKind::Semi(e) = &stmts[0].kind else {
            panic!()
        };
        let Let(l) = &e.kind else { panic!() };
        assert!(matches!(
            l.init.as_deref(),
            Some(Expr {
                kind: ExprKind::Literal(_),
                ..
            })
        ));
    }

    #[test]
    fn logical_ops_and_comparisons() {
        let stmts = parse_ok("a < b && c || d / e > f;");
        let StmtKind::Semi(e) = &stmts[0].kind else {
            panic!()
        };
        // `||` binds loosest.
        assert!(matches!(&e.kind, BinOp(op, ..) if matches!(op.value, BinOpKind::LOr)));
    }

    #[test]
    fn field_access() {
        let stmts = parse_ok("x.y = 1;");
        let StmtKind::Semi(e) = &stmts[0].kind else {
            panic!()
        };
        let Assign(lhs, _) = &e.kind else {
            panic!("{e:#?}")
        };
        assert!(matches!(lhs.kind, Field(..)));
    }

    fn semi_expr(stmts: &[Stmt], i: usize) -> &Expr {
        match &stmts[i].kind {
            StmtKind::Semi(e) | StmtKind::Expr(e) => e,
        }
    }

    #[test]
    fn calls_methods_and_indexing() {
        let stmts = parse_ok("f(); g(a, b,); dev.read(lba, buf)[0];");
        assert!(matches!(&semi_expr(&stmts, 0).kind, Call(_, args) if args.is_empty()));
        assert!(matches!(&semi_expr(&stmts, 1).kind, Call(_, args) if args.len() == 2));
        let Index(base, _) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        let Call(callee, args) = &base.kind else {
            panic!("{base:#?}")
        };
        assert_eq!(args.len(), 2);
        assert!(matches!(&callee.kind, Field(_, f) if f.symbol.as_str() == "read"));
    }

    #[test]
    fn unary_binds_tighter_than_infix() {
        let stmts = parse_ok("!a == b; -x * y;");
        assert!(matches!(&semi_expr(&stmts, 0).kind, BinOp(op, lhs, _)
            if matches!(op.value, BinOpKind::Eq) && matches!(lhs.kind, UnOp(..))));
        assert!(matches!(&semi_expr(&stmts, 1).kind, BinOp(op, lhs, _)
            if matches!(op.value, BinOpKind::Mul) && matches!(lhs.kind, UnOp(..))));
    }

    #[test]
    fn cast_precedence() {
        // `as` binds tighter than `+` but looser than unary minus.
        let stmts = parse_ok("a + -b as u8;");
        let BinOp(_, _, rhs) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        let Cast(inner, _) = &rhs.kind else {
            panic!("{rhs:#?}")
        };
        assert!(matches!(inner.kind, UnOp(..)));
    }

    #[test]
    fn bool_literals_and_keywords_as_names() {
        let stmts = parse_ok("true || false;");
        let BinOp(_, lhs, _) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(matches!(
            &lhs.kind,
            ExprKind::Literal(Literal {
                kind: LiteralKind::Bool(true),
                ..
            })
        ));
        assert!(parse("let if = 1;").is_err());
        // `true` is a literal pattern: it parses, and the type checker rejects it as
        // refutable, as in Rust.
        let stmts = parse_ok("let true = 1;");
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(matches!(l.pat.kind, PatKind::Literal(..)));
    }

    #[test]
    fn struct_definitions() {
        let stmts = parse_ok(
            "struct Regs { status: u32, data: *mut u8, }
             let Anon = struct { a: &mut u8 };",
        );
        // `struct Regs { .. }` is `const Regs = struct { .. }`, with no `;` needed.
        let StmtKind::Expr(e) = &stmts[0].kind else {
            panic!("{stmts:#?}")
        };
        let l = &e;
        assert_eq!(name_of(l), "Regs");
        let Some(Expr {
            kind: Struct(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.name.is_some_and(|n| n.symbol.as_str() == "Regs"));
        assert_eq!(def.fields.len(), 2);

        let l = &semi_expr(&stmts, 1);
        let Some(Expr {
            kind: Struct(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.name.is_none());
        assert!(matches!(def.fields[0].ty.kind, AddrOf(Mutability::Mut, _)));
    }

    #[test]
    fn reference_types_and_address_of() {
        let stmts = parse_ok("let r: &&mut u8 = &&mut x; let s = &y;");
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        // A reference type is `&` applied to a type, the same node as taking an address.
        let AddrOf(Mutability::Const, inner) = &l.ty.as_ref().unwrap().kind else {
            panic!()
        };
        assert!(matches!(inner.kind, AddrOf(Mutability::Mut, _)));
        let Some(Expr {
            kind: AddrOf(Mutability::Const, inner),
            ..
        }) = l.init.as_deref()
        else {
            panic!()
        };
        assert!(matches!(inner.kind, AddrOf(Mutability::Mut, _)));
    }

    #[test]
    fn deref_forms() {
        let stmts = parse_ok("*r; r.*.len; p->*; p->len += 1; p->read(lba, buf); *a.b;");
        let is_deref =
            |e: &Expr| matches!(&e.kind, UnOp(op, _) if matches!(op.value, UnOpKind::Deref));
        assert!(is_deref(semi_expr(&stmts, 0)));
        let Field(base, _) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(is_deref(base));
        assert!(matches!(semi_expr(&stmts, 2).kind, RawDeref(_)));
        let AssignOp(_, lhs, _) = &semi_expr(&stmts, 3).kind else {
            panic!()
        };
        assert!(
            matches!(&lhs.kind, Field(base, f) if matches!(base.kind, RawDeref(_)) && f.symbol.as_str() == "len")
        );
        let Call(callee, _) = &semi_expr(&stmts, 4).kind else {
            panic!()
        };
        assert!(matches!(&callee.kind, Field(base, _) if matches!(base.kind, RawDeref(_))));
        // Postfix binds tighter: `*a.b` is `*(a.b)`.
        let UnOp(_, inner) = &semi_expr(&stmts, 5).kind else {
            panic!()
        };
        assert!(matches!(inner.kind, Field(..)));
    }

    #[test]
    fn fn_definitions() {
        let stmts = parse_ok(
            "fn add(a: u32, b: u32): u32 { a + b }
             let f = fn(x: u8) { x };",
        );
        // `fn add() {}` is `const add = fn() {}`, with no `;` needed.
        let StmtKind::Expr(e) = &stmts[0].kind else {
            panic!("{stmts:#?}")
        };
        let l = &e;
        assert_eq!(name_of(l), "add");
        let Some(Expr {
            kind: ExprKind::Fn(def),
            ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.name.is_some_and(|n| n.symbol.as_str() == "add"));
        assert_eq!(def.params.len(), 2);

        let l = &semi_expr(&stmts, 1);
        let Some(Expr {
            kind: ExprKind::Fn(def),
            ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.name.is_none());
    }

    #[test]
    fn struct_literals() {
        let stmts = parse_ok("let r = Regs { status: 0, data, };");
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        let Some(Expr {
            kind: StructLit(name, fields),
            ..
        }) = l.init.as_deref()
        else {
            panic!()
        };
        assert!(
            matches!(name.as_deref(), Some(Expr { kind: ExprKind::Ident(n), .. })
            if n.symbol.as_str() == "Regs")
        );
        assert!(!fields[0].is_shorthand);
        assert!(fields[1].is_shorthand && matches!(fields[1].value.kind, ExprKind::Ident(_)));
    }

    #[test]
    fn no_struct_literal_in_conditions() {
        // `x {` here starts the body, not a struct literal.
        let stmts = parse_ok("while x { a; } if y == Z { b }");
        let While(cond, body, ..) = &semi_expr(&stmts, 0).kind else {
            panic!("{stmts:#?}")
        };
        assert!(matches!(cond.kind, ExprKind::Ident(_)));
        assert_eq!(body.stmts.len(), 1);
        let If(cond, ..) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(&cond.kind, BinOp(_, _, rhs) if matches!(rhs.kind, ExprKind::Ident(_))));

        // Brackets lift the restriction again.
        let stmts = parse_ok("if (P { a: 1 }).a { } while f(P { a }) { } if xs[I { i }] { }");
        let If(cond, ..) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        let Field(base, _) = &cond.kind else {
            panic!("{cond:#?}")
        };
        assert!(matches!(&base.kind, Paren(inner) if matches!(inner.kind, StructLit(..))));
        let While(cond, ..) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(&cond.kind, Call(_, args) if matches!(args[0].kind, StructLit(..))));
        let If(cond, ..) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(matches!(&cond.kind, Index(_, i) if matches!(i.kind, StructLit(..))));

        // ...and the body of the `if` is unrestricted.
        parse_ok("if x { P { a: 1 } }");
    }

    #[test]
    fn traits_and_impls() {
        let stmts = parse_ok(
            "trait Device { fn name(self: &Self): str; }
             trait BlockDevice: Device + Other {
                 fn read(self: &mut Self, lba: u64, buf: []u8);
                 fn sectors(self: &Self): u64 { 0 }
             }
             impl Nvme { fn new(): Nvme { Nvme { regs } } }
             impl BlockDevice for Nvme { fn read(self: &mut Self, lba: u64, buf: []u8) { } }
             fn probe(dev: *mut dyn Device) { }",
        );
        assert_eq!(stmts.len(), 5, "{stmts:#?}");

        // `trait Name` is `const Name = trait { .. }`.
        let l = &semi_expr(&stmts, 1);
        let Some(Expr {
            kind: Trait(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.name.is_some_and(|n| n.symbol.as_str() == "BlockDevice"));
        assert_eq!(def.supertraits.len(), 2);
        assert!(matches!(&def.items[0].kind, TraitItemKind::Fn(f) if f.body.is_none()));
        assert!(matches!(&def.items[1].kind, TraitItemKind::Fn(f) if f.body.is_some()));

        let Impl(inherent) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(inherent.of_trait.is_none());
        let Impl(of_trait) = &semi_expr(&stmts, 3).kind else {
            panic!()
        };
        assert!(of_trait.of_trait.is_some());
        assert!(matches!(of_trait.self_ty.kind, ExprKind::Ident(s) if s.symbol.as_str() == "Nvme"));

        let l = &semi_expr(&stmts, 4);
        let Some(Expr {
            kind: ExprKind::Fn(def),
            ..
        }) = init_of(l)
        else {
            panic!()
        };
        let PtrTy(Mutability::Mut, pointee) = &def.params[0].ty.kind else {
            panic!()
        };
        assert!(matches!(pointee.kind, DynTy(_)));
    }

    #[test]
    fn trait_consts_and_fields() {
        let stmts = parse_ok(
            "trait Device {
                 const NAME: str;
                 const SECTOR: usize = 512;
                 irq: u32;
                 fn probe(self: &mut Self);
             }
             impl Device for Nvme {
                 const NAME: str = \"nvme\";
                 irq = self.pci.irq;
                 fn probe(self: &mut Self) { }
             }",
        );
        let l = &semi_expr(&stmts, 0);
        let Some(Expr {
            kind: Trait(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(matches!(&def.items[0].kind, TraitItemKind::Const(c) if c.value.is_none()));
        assert!(matches!(&def.items[1].kind, TraitItemKind::Const(c) if c.value.is_some()));
        assert!(matches!(&def.items[2].kind, TraitItemKind::Field(f)
            if f.name.symbol.as_str() == "irq"));
        assert!(matches!(&def.items[3].kind, TraitItemKind::Fn(_)));

        let Impl(def) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(&def.items[0].kind, ImplItemKind::Const(c) if c.value.is_some()));
        let ImplItemKind::FieldMap(map) = &def.items[1].kind else {
            panic!()
        };
        assert!(matches!(&map.place.kind, Field(base, f)
            if matches!(base.kind, Field(..)) && f.symbol.as_str() == "irq"));
        assert!(matches!(&def.items[2].kind, ImplItemKind::Fn(_)));
    }

    #[test]
    fn const_fns() {
        let stmts =
            parse_ok("const fn f() {}\nimpl P { const fn g(&self) {} }\nlet h = const fn() {};");
        assert!(fn_def(&stmts, 0).constness.is_some());
        let msg = |src| parse(src).unwrap_err()[0].msg.clone();
        assert_eq!(
            msg("trait T { const fn f(); }"),
            "a trait's method can't be `const`"
        );
        assert_eq!(
            msg("let F = const fn(u8): u8;"),
            "a function type can't be `const`"
        );
    }

    #[test]
    fn trait_and_impl_item_errors() {
        assert!(parse("trait T { let x = 1; }").is_err());
        assert!(parse("impl T { fn(); }").is_err());
        assert!(parse("impl for X { }").is_err());
        // An impl must give a const a value; a trait field has a type, not a mapping.
        assert!(parse("impl T for X { const N: usize; }").is_err());
        assert!(parse("trait T { irq = self.irq; }").is_err());
        assert!(parse("impl T for X { irq: u32; }").is_err());
    }

    #[test]
    fn enum_definitions() {
        let stmts = parse_ok(
            "enum Color: u8 { Red = 1, Green, Rgb(u8, u8, u8), Point { x: i32, y: i32 }, }
             let E = enum { A, B };",
        );
        let StmtKind::Expr(e) = &stmts[0].kind else {
            panic!("{stmts:#?}")
        };
        let l = &e;
        let Some(Expr {
            kind: Enum(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.name.is_some() && def.repr.is_some());
        assert_eq!(def.variants.len(), 4);
        assert!(def.variants[0].discriminant.is_some());
        assert!(matches!(def.variants[1].data, VariantData::Unit));
        assert!(matches!(&def.variants[2].data, VariantData::Tuple(tys) if tys.len() == 3));
        assert!(matches!(&def.variants[3].data, VariantData::Struct(fs) if fs.len() == 2));

        let l = &semi_expr(&stmts, 1);
        assert!(matches!(init_of(l), Some(Expr { kind: Enum(d), .. }) if d.name.is_none()));
    }

    #[test]
    fn tuple_struct_definitions() {
        let stmts = parse_ok("struct P(u8, #[a] u16); struct U(); let S = struct(u8);");
        let def = |i: usize| {
            let (StmtKind::Expr(e) | StmtKind::Semi(e)) = &stmts[i].kind;
            let l = &e;
            let Some(Expr {
                kind: Struct(def), ..
            }) = init_of(l)
            else {
                panic!()
            };
            def
        };
        let p = def(0);
        assert!(p.tuple);
        let names: Vec<_> = p.fields.iter().map(|f| f.name.symbol.as_str()).collect();
        assert_eq!(names, ["0", "1"]);
        assert_eq!(p.fields[1].attrs.len(), 1);
        assert!(def(1).tuple && def(1).fields.is_empty());
        assert!(def(2).tuple && def(2).name.is_none());
        // `struct U;` has no fields either.
        let unit = parse_ok("struct U;");
        let (StmtKind::Expr(e) | StmtKind::Semi(e)) = &unit[0].kind;
        let Some(Expr {
            kind: Struct(u), ..
        }) = init_of(e)
        else {
            panic!()
        };
        assert!(!u.tuple && u.fields.is_empty());
    }

    #[test]
    fn generic_struct_and_enum_definitions() {
        let stmts = parse_ok(
            "struct Pair<A, B> { a: A, b: B }
             struct Wrapper<T>(T);
             enum Option<T> { Some(T), None }
             enum Tagged<T>: u8 { A(T) }
             let E = enum<T> { V(T) };
             let B = Buf.<u8, 4> { data: .{ 0; 4 } };",
        );
        let init = |i: usize| {
            let (StmtKind::Expr(e) | StmtKind::Semi(e)) = &stmts[i].kind;
            let l = &e;
            init_of(l).unwrap()
        };
        let Struct(pair) = &init(0).kind else {
            panic!()
        };
        assert!(pair.generics.len() == 2 && pair.generics.iter().all(|g| g.is_const));
        let Struct(wrapper) = &init(1).kind else {
            panic!()
        };
        assert!(wrapper.tuple && wrapper.generics.len() == 1);
        let Enum(option) = &init(2).kind else {
            panic!()
        };
        assert_eq!(option.generics.len(), 1);
        let Enum(tagged) = &init(3).kind else {
            panic!()
        };
        assert!(tagged.generics.len() == 1 && tagged.repr.is_some());
        let Enum(anon) = &init(4).kind else { panic!() };
        assert!(anon.name.is_none() && anon.generics.len() == 1);
        // A struct literal can follow `.<..>`.
        assert!(
            matches!(&init(5).kind, StructLit(Some(t), _) if matches!(t.kind, Instantiate(..)))
        );
        // Bounds go on the impls and functions that need them.
        assert!(parse("struct S<T: Copy> { t: T }").is_err());
    }

    #[test]
    fn paths_and_inferred_members() {
        let stmts = parse_ok(
            "let c: Color = .Red; let d = Color.Rgb(1, 2, 3);
             let p = mm.Page { addr }; let q = .Point { x: 1, y: 2 };",
        );
        let init = |i| {
            let Let(l) = &semi_expr(&stmts, i).kind else {
                panic!()
            };
            l.init.as_deref().unwrap()
        };
        assert!(matches!(init(0).kind, InferredMember(_)));
        assert!(matches!(&init(1).kind, Call(callee, _) if matches!(callee.kind, Field(..))));
        assert!(
            matches!(&init(2).kind, StructLit(Some(path), _) if matches!(path.kind, Field(..)))
        );
        assert!(matches!(&init(3).kind, StructLit(Some(path), _)
            if matches!(path.kind, InferredMember(_))));
    }

    #[test]
    fn match_arms_and_patterns() {
        let stmts = parse_ok(
            "match c {
                 .Red | .Green => 1,
                 Color.Rgb(r, _, ..) if r > 3 => { r }
                 .Point { x, y: 0, mut z, .. } => x,
                 Point { x, y } => x,
                 -1 => 2,
                 n => n,
             }",
        );
        let Match(_, arms) = &semi_expr(&stmts, 0).kind else {
            panic!("{stmts:#?}")
        };
        assert_eq!(arms.len(), 6);

        let PatKind::Or(alts) = &arms[0].pat.kind else {
            panic!()
        };
        assert!(matches!(&alts[0].kind, PatKind::Path(p) if p.inferred));

        let PatKind::TupleStruct(path, fields) = &arms[1].pat.kind else {
            panic!()
        };
        assert!(!path.inferred && path.segments.len() == 2);
        assert!(matches!(fields[1].kind, PatKind::Wild) && matches!(fields[2].kind, PatKind::Rest));
        assert!(arms[1].guard.is_some());

        let PatKind::Struct(_, fields, true) = &arms[2].pat.kind else {
            panic!()
        };
        assert!(fields[0].is_shorthand && !fields[1].is_shorthand);
        assert!(matches!(
            fields[2].pat.kind,
            PatKind::Binding(Mutability::Mut, _)
        ));

        // A name followed by `{` is a path, even without a dot.
        assert!(matches!(&arms[3].pat.kind, PatKind::Struct(p, _, false) if p.segments.len() == 1));
        assert!(matches!(arms[4].pat.kind, PatKind::Literal(_, true)));
        // A lone name is always a binding.
        assert!(matches!(
            arms[5].pat.kind,
            PatKind::Binding(Mutability::Const, _)
        ));
    }

    #[test]
    fn match_needs_commas_between_plain_arms() {
        assert!(parse("match x { a => 1 b => 2 }").is_err());
        assert!(parse("match x { a => { 1 } b => 2 }").is_ok());
    }

    #[test]
    fn is_operator() {
        let stmts = parse_ok("if opt is .Some(v) && v > 3 { } let b = x is .A | .B;");
        let If(cond, ..) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        // `is` binds tighter than `&&`.
        let BinOp(op, lhs, _) = &cond.kind else {
            panic!("{cond:#?}")
        };
        assert!(matches!(op.value, BinOpKind::LAnd));
        assert!(matches!(&lhs.kind, Is(_, pat) if matches!(pat.kind, PatKind::TupleStruct(..))));

        let Let(l) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        let Some(Expr {
            kind: Is(_, pat), ..
        }) = l.init.as_deref()
        else {
            panic!()
        };
        assert!(matches!(pat.kind, PatKind::Or(_)));
    }

    #[test]
    fn as_binds_the_whole_pattern() {
        // `as` takes every alternative before it; parentheses limit it to one.
        let stmts = parse_ok("x is .A | .B as y; x is (.A as y) | .B; x is IoError as mut e;");
        let pat = |i| {
            let Is(_, pat) = &semi_expr(&stmts, i).kind else {
                panic!()
            };
            &pat.kind
        };
        assert!(
            matches!(pat(0), PatKind::As(inner, Mutability::Const, _) if matches!(inner.kind, PatKind::Or(_)))
        );
        let PatKind::Or(alts) = pat(1) else {
            panic!("{:#?}", pat(1))
        };
        assert!(
            matches!(&alts[0].kind, PatKind::Paren(inner) if matches!(inner.kind, PatKind::As(..)))
        );
        assert!(
            matches!(pat(2), PatKind::As(_, Mutability::Mut, name) if name.symbol.as_str() == "e")
        );
    }

    #[test]
    fn struct_patterns_in_conditions_need_parens() {
        // Without parens, `{` starts the `if` body.
        let stmts = parse_ok("if p is .Point { a }");
        let If(cond, body, _) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(matches!(&cond.kind, Is(_, pat) if matches!(pat.kind, PatKind::Path(_))));
        assert_eq!(body.stmts.len(), 1);

        let stmts = parse_ok("if p is (.Point { x, .. }) { x }");
        let If(cond, ..) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        let Is(_, pat) = &cond.kind else { panic!() };
        assert!(
            matches!(&pat.kind, PatKind::Paren(inner) if matches!(inner.kind, PatKind::Struct(..)))
        );
    }

    #[test]
    fn types_are_expressions() {
        let stmts = parse_ok(
            "let V = Vec(u8); let W = Vec(&u8); let P = *mut Regs; let S = []u8;
             let A = [4]u8; let F = fn(u8, len: usize): u8; let D = &dyn Device;",
        );
        let init = |i| {
            let Let(l) = &semi_expr(&stmts, i).kind else {
                panic!()
            };
            &l.init.as_deref().unwrap().kind
        };
        assert!(matches!(init(0), Call(..)));
        assert!(matches!(init(1), Call(_, args) if matches!(args[0].kind, AddrOf(..))));
        assert!(matches!(init(2), PtrTy(Mutability::Mut, _)));
        assert!(matches!(init(3), SliceTy(_)));
        assert!(matches!(init(4), ArrayTy(Some(_), _)));
        let FnTy(None, params, Some(_)) = init(5) else {
            panic!("{:#?}", init(5))
        };
        assert!(params[0].pat.is_none() && params[1].pat.is_some());
        assert!(matches!(init(6), AddrOf(_, inner) if matches!(inner.kind, DynTy(_))));
    }

    #[test]
    fn unions_in_type_positions() {
        let stmts =
            parse_ok("let x: *mut A | []B | C = v; let y = a as u8 | b; let z: fn(): A | B = f;");
        let ty = |i| {
            let Let(l) = &semi_expr(&stmts, i).kind else {
                panic!()
            };
            &l.ty.as_deref().unwrap().kind
        };
        // `*mut` and `[]` take one member, not the union.
        let UnionTy(members) = ty(0) else {
            panic!("{:#?}", ty(0))
        };
        assert!(matches!(members[0].kind, PtrTy(..)));
        assert!(matches!(members[1].kind, SliceTy(_)));
        assert!(matches!(members[2].kind, Ident(_)));
        // After `as`, `|` is bitwise or.
        let Let(l) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(l.init.as_deref().unwrap().kind, BinOp(..)));
        // A function type's return type takes the union.
        assert!(matches!(ty(2), FnTy(_, _, Some(ret)) if matches!(ret.kind, UnionTy(_))));
    }

    #[test]
    fn deref_is_not_a_pointer_type() {
        // `*` is a pointer type only when followed by `mut` or `const`.
        let stmts = parse_ok("*p; *mutable;");
        assert!(matches!(semi_expr(&stmts, 0).kind, UnOp(..)));
        assert!(matches!(semi_expr(&stmts, 1).kind, UnOp(..)));
    }

    #[test]
    fn angle_brackets_in_type_positions() {
        let stmts = parse_ok(
            "let x: Vec<Box<u8>> = v;
             struct S { a: &mut Map<u8, [4]Pair<u8, (N + 1)>> }
             fn f(v: Vec(Box.<u8>)): Option<u8> { 0 }
             impl<T> Into<T> for Wrap<T> { }
             x as u8 < y;
             a < b;",
        );
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        let Some(Expr {
            kind: Instantiate(_, args),
            ..
        }) = l.ty.as_deref()
        else {
            panic!()
        };
        assert!(matches!(&args[0].kind, Instantiate(_, a) if a.len() == 1));
        assert!(l.init.is_some());

        // Outside a type position, and after `as`, `<` compares.
        assert!(matches!(&semi_expr(&stmts, 4).kind, BinOp(_, l, _) if matches!(l.kind, Cast(..))));
        assert!(matches!(&semi_expr(&stmts, 5).kind, BinOp(..)));

        // Inside `(..)` it's an expression again, so `Vec(Box<u8>)` compares.
        assert!(parse("fn f(v: Vec(Box<u8>)) {}").is_err());
    }

    #[test]
    fn consts_and_statics() {
        let stmts = parse_ok(
            "const N: usize = 4;
             const Byte = u8;
             static LIMIT: u32 = 10;
             static mut COUNT: u32 = 0;
             fn f() {}
             const { 1 }",
        );
        let Const(c) = &semi_expr(&stmts, 0).kind else {
            panic!("{stmts:#?}")
        };
        assert!(c.name.symbol.as_str() == "N" && c.ty.is_some());
        let Const(c) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(c.ty.is_none() && matches!(c.value.kind, ExprKind::Ident(_)));
        let Static(s) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert_eq!(s.mutability, Mutability::Const);
        let Static(s) = &semi_expr(&stmts, 3).kind else {
            panic!()
        };
        assert!(s.mutability == Mutability::Mut && s.name.symbol.as_str() == "COUNT");
        // A named definition is a `const`; `const { .. }` and `const fn` stay as they were.
        assert_eq!(name_of(semi_expr(&stmts, 4)), "f");
        assert!(matches!(semi_expr(&stmts, 5).kind, Comptime(_)));

        // Like a `let`, it ends with `;`, and needs a value.
        assert!(parse("fn f() { const N = 4 let x = 1; }").is_err());
        // With `<..>` parameters, an alias, whose value is a type.
        let stmts = parse("const R<T, E = u8> = Result<T, E>;").unwrap();
        let Const(c) = &semi_expr(&stmts, 0).kind else {
            panic!("{stmts:#?}")
        };
        assert!(c.generics.len() == 2 && matches!(c.value.kind, ExprKind::Instantiate(..)));
        let err = parse("const R<T>: type = *T;").unwrap_err();
        assert_eq!(err[0].msg, "an alias has no `: type`");
        let err = parse("const N: usize;").unwrap_err();
        assert_eq!(err[0].msg, "`const N` has no value");
        let err = parse("static mut X: u8;").unwrap_err();
        assert_eq!(err[0].msg, "`static X` has no value");
    }

    #[test]
    fn type_positions_stop_at_infix_operators_and_braces() {
        let stmts = parse_ok(
            "let x: Vec(u8) = v;
             fn f(): Vec(u8) { 0 }
             trait A: B + C { }
             y as u8 as u16 + 1;",
        );
        let Let(l) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(matches!(l.ty.as_deref(), Some(Expr { kind: Call(..), .. })));
        assert!(l.init.is_some());

        let l = &semi_expr(&stmts, 1);
        let Some(Expr {
            kind: ExprKind::Fn(def),
            ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(
            def.body.is_some() && matches!(def.ret.as_deref(), Some(Expr { kind: Call(..), .. }))
        );

        let l = &semi_expr(&stmts, 2);
        let Some(Expr {
            kind: Trait(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert_eq!(def.supertraits.len(), 2);

        // `(y as u8 as u16) + 1`
        let BinOp(_, lhs, _) = &semi_expr(&stmts, 3).kind else {
            panic!()
        };
        assert!(matches!(&lhs.kind, Cast(inner, _) if matches!(inner.kind, Cast(..))));
    }

    #[test]
    fn array_and_struct_literals() {
        let stmts = parse_ok(
            "[3]u8 { 1, 2, 3 }; [_]u8 { 1, 2, }; .{ 1, 2, 3 }; .{ 0; 512 };
             .{ x: 1, y }; .{ x, y }; .{}; Vec(u8) { ptr, len }; .{ u8, u16, u32 };",
        );
        let kind = |i| &semi_expr(&stmts, i).kind;
        assert!(matches!(kind(0), ArrayLit(Some(_), ArrayElems::List(e)) if e.len() == 3));
        assert!(matches!(kind(1), ArrayLit(Some(t), ArrayElems::List(e))
            if matches!(t.kind, ArrayTy(None, _)) && e.len() == 2));
        assert!(matches!(kind(2), ArrayLit(None, ArrayElems::List(e)) if e.len() == 3));
        assert!(matches!(kind(3), ArrayLit(None, ArrayElems::Repeat(..))));
        // `name:` first makes it a struct; otherwise it's an array.
        assert!(matches!(kind(4), StructLit(None, f) if f.len() == 2 && f[1].is_shorthand));
        assert!(matches!(kind(5), ArrayLit(None, ArrayElems::List(e)) if e.len() == 2));
        assert!(matches!(kind(6), StructLit(None, f) if f.is_empty()));
        assert!(matches!(kind(7), StructLit(Some(t), _) if matches!(t.kind, Call(..))));
        assert!(matches!(kind(8), ArrayLit(None, ArrayElems::List(e)) if e.len() == 3));
    }

    #[test]
    fn fn_definitions_need_named_params() {
        assert!(parse("fn f(u8) { }").is_err());
        assert!(parse("let f = fn(u8) { };").is_err());
        // Without a body, an unnamed `fn` is a type, so unnamed params are fine.
        parse_ok("let F = fn(u8);");
    }

    fn fn_def(stmts: &[Stmt], i: usize) -> &FnDef {
        let l = &semi_expr(stmts, i);
        let Some(Expr {
            kind: ExprKind::Fn(def),
            ..
        }) = init_of(l)
        else {
            panic!()
        };
        def
    }

    #[test]
    fn const_params_and_where_clauses() {
        let stmts = parse_ok(
            "fn Vec(const T: type): type { struct { ptr: *mut T, len: usize } }
             fn Ring(const T: type, const N: usize): type
             where
                 T: Copy + Debug,
                 Vec(T): Clone,
                 N > 0,
                 N & (N - 1) == 0,
                 @sizeof(T) <= 64,
             { }
             fn max<T: Ord>(a: T, b: T): T where T: Copy { a }",
        );

        let def = fn_def(&stmts, 0);
        assert!(def.params[0].is_const && def.where_clause.is_empty());

        let def = fn_def(&stmts, 1);
        assert!(def.params.iter().all(|p| p.is_const));
        let kinds: Vec<_> = def.where_clause.iter().map(|p| &p.kind).collect();
        assert!(matches!(kinds[0], WherePredicateKind::Bound(t, b)
            if matches!(t.kind, ExprKind::Ident(_)) && b.len() == 2));
        assert!(matches!(kinds[1], WherePredicateKind::Bound(t, _) if matches!(t.kind, Call(..))));
        assert!(matches!(kinds[2], WherePredicateKind::Cond(_)));
        // `&` binds tighter than `==` (unlike C), so this is `(N & (N - 1)) == 0`.
        assert!(matches!(kinds[3], WherePredicateKind::Cond(e)
            if matches!(&e.kind, BinOp(op, ..) if matches!(op.value, BinOpKind::Eq))));
        assert!(matches!(kinds[4], WherePredicateKind::Cond(e)
            if matches!(&e.kind, BinOp(_, lhs, _) if matches!(&lhs.kind, Call(f, _) if matches!(f.kind, Builtin(_))))));
        assert!(def.body.is_some());

        // `<T: Ord>` is `<T: type>` with `T: Ord` first in the `where` clause.
        let def = fn_def(&stmts, 2);
        assert!(def.generics.len() == 1 && def.generics[0].is_const);
        assert!(
            matches!(&def.generics[0].ty.kind, ExprKind::Ident(t) if t.symbol.as_str() == "type")
        );
        assert!(def.params.iter().all(|p| !p.is_const));
        assert_eq!(def.where_clause.len(), 2);
        assert!(
            matches!(&def.where_clause[0].kind, WherePredicateKind::Bound(_, b)
            if matches!(&b[0].kind, ExprKind::Ident(t) if t.symbol.as_str() == "Ord"))
        );
        assert!(def.body.is_some());
    }

    #[test]
    fn generic_lists() {
        let stmts = parse_ok(
            "fn f<T, U: A + B, const N: usize,>(x: [N]T): U { }\nfn g<>() { }\nlet h = fn<T>(x: T) { };",
        );
        let def = fn_def(&stmts, 0);
        let consts: Vec<_> = def.generics.iter().map(|g| g.is_const).collect();
        assert_eq!(consts, [true, true, true]);
        assert!(
            matches!(&def.generics[2].ty.kind, ExprKind::Ident(t) if t.symbol.as_str() == "usize")
        );
        assert!(
            matches!(&def.where_clause[..], [p] if matches!(&p.kind, WherePredicateKind::Bound(_, b) if b.len() == 2))
        );
        assert!(fn_def(&stmts, 1).generics.is_empty());

        assert!(parse("fn f<T U>() {}").is_err());
        assert!(parse("fn f<const N>() {}").is_err());
        assert!(parse("let t = fn<T>(T): T;").is_err());
    }

    #[test]
    fn explicit_generic_args() {
        let stmts =
            parse_ok("max.<u8>(a, b); size_of.<Vec.<Box.<u8>>>(); a.cast.<*mut u8, (N + 1)>();");
        let Call(callee, args) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(
            matches!(&callee.kind, Instantiate(f, g) if matches!(f.kind, ExprKind::Ident(_)) && g.len() == 1)
        );
        assert_eq!(args.len(), 2);
        // `>>>` is split into three `>`s.
        let Call(callee, _) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        let Instantiate(_, g) = &callee.kind else {
            panic!()
        };
        let Instantiate(_, g) = &g[0].kind else {
            panic!()
        };
        assert!(matches!(&g[0].kind, Instantiate(_, g) if g.len() == 1));
        let Call(callee, _) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(matches!(&callee.kind, Instantiate(f, g)
            if matches!(f.kind, Field(..)) && matches!(g[0].kind, PtrTy(..)) && matches!(g[1].kind, Paren(_))));

        assert!(parse("f.<u8(a);").is_err());
    }

    #[test]
    fn generic_impls() {
        let stmts = parse_ok(
            "impl<T: Debug> Debug for Vec(T) { fn fmt(self: &Self) { } }
             impl<const N: usize> Ring(u8, N) { }
             impl (u8, u8) { }",
        );
        let Impl(def) = &semi_expr(&stmts, 0).kind else {
            panic!("{stmts:#?}")
        };
        assert!(def.params.len() == 1 && def.params[0].is_const);
        assert!(def.of_trait.is_some() && matches!(def.self_ty.kind, Call(..)));
        assert_eq!(def.where_clause.len(), 1);
        let Impl(def) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(def.of_trait.is_none() && def.params.len() == 1);
        // `(` after `impl` is a tuple type now.
        let Impl(def) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(def.params.is_empty() && matches!(def.self_ty.kind, Tuple(_)));

        assert!(parse("impl<const type> Foo { }").is_err());
    }

    #[test]
    fn pointer_types() {
        let stmts = parse_ok("let a: *u8; let b: *mut *u8; *p = *q; let c: *const { T };");
        let ty = |i: usize| {
            let Let(l) = &semi_expr(&stmts, i).kind else {
                panic!()
            };
            &l.ty.as_ref().unwrap().kind
        };
        // `*u8` is a dereference until it's evaluated, as `&u8` is taking an address.
        assert!(matches!(ty(0), UnOp(op, _) if matches!(op.value, UnOpKind::Deref)));
        assert!(matches!(ty(1), PtrTy(Mutability::Mut, inner)
            if matches!(&inner.kind, UnOp(op, _) if matches!(op.value, UnOpKind::Deref))));
        assert!(matches!(ty(3), UnOp(_, inner) if matches!(inner.kind, Comptime(_))));

        let (stmts, err) = parse_recovering("let p: *const u8;");
        assert_eq!(err.len(), 1);
        assert_eq!(err[0].msg, "`*const T` is written `*T`");
        // Parsed as `*u8`, so nothing more is reported.
        assert_eq!(stmts.len(), 1);
    }

    #[test]
    fn const_blocks_and_builtins() {
        let stmts = parse_ok("const { assert(@sizeof(Regs) == 16); } let n = @alignof(u64);");
        assert!(matches!(&semi_expr(&stmts, 0).kind, Comptime(b) if b.stmts.len() == 1));
        let Let(l) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(
            matches!(l.init.as_deref(), Some(Expr { kind: Call(f, _), .. })
            if matches!(f.kind, Builtin(_)))
        );
    }

    #[test]
    fn for_loops() {
        let stmts = parse_ok(
            "for i in 0..n { }
             'outer: for .Some(x) in xs { continue 'outer; } else { 0 }
             for p in 0.. { break p }",
        );
        let For(pat, iter, _, None, None) = &semi_expr(&stmts, 0).kind else {
            panic!("{stmts:#?}")
        };
        assert!(matches!(pat.kind, PatKind::Binding(..)));
        assert!(matches!(
            iter.kind,
            Range(Some(_), Some(_), RangeLimits::HalfOpen)
        ));

        let For(pat, _, _, Some(_), label) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(pat.kind, PatKind::TupleStruct(..)) && label_is(label, "'outer"));

        // In a condition, `0.. {` is an open range followed by the body.
        let For(_, iter, body, ..) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(matches!(iter.kind, Range(Some(_), None, _)));
        assert_eq!(body.stmts.len(), 1);
    }

    #[test]
    fn range_expressions() {
        let stmts = parse_ok("a + 1..b * 2; ..=n; ..; x[1..]; x[..4]; r = 0..=9;");
        let Range(Some(lo), Some(hi), RangeLimits::HalfOpen) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        // `..` binds looser than arithmetic.
        assert!(matches!(lo.kind, BinOp(..)) && matches!(hi.kind, BinOp(..)));
        assert!(matches!(
            semi_expr(&stmts, 1).kind,
            Range(None, Some(_), RangeLimits::Closed)
        ));
        assert!(matches!(semi_expr(&stmts, 2).kind, Range(None, None, _)));
        assert!(
            matches!(&semi_expr(&stmts, 3).kind, Index(_, i) if matches!(i.kind, Range(Some(_), None, _)))
        );
        assert!(
            matches!(&semi_expr(&stmts, 4).kind, Index(_, i) if matches!(i.kind, Range(None, Some(_), _)))
        );
        // ...but tighter than assignment.
        assert!(matches!(&semi_expr(&stmts, 5).kind, Assign(_, r) if matches!(r.kind, Range(..))));
    }

    #[test]
    fn range_patterns() {
        let stmts = parse_ok(
            "match c { 'a'..='z' => 1, 0..10 => 2, 100.. => 3, ..=-1 => 4, lim.MIN..=0 => 5, .Rgb(1.., ..) => 6, _ => 7 }",
        );
        let Match(_, arms) = &semi_expr(&stmts, 0).kind else {
            panic!()
        };
        assert!(matches!(
            arms[0].pat.kind,
            PatKind::Range(Some(_), Some(_), RangeLimits::Closed)
        ));
        assert!(matches!(
            arms[1].pat.kind,
            PatKind::Range(Some(_), Some(_), RangeLimits::HalfOpen)
        ));
        assert!(matches!(arms[2].pat.kind, PatKind::Range(Some(_), None, _)));
        assert!(
            matches!(&arms[3].pat.kind, PatKind::Range(None, Some(hi), _)
            if matches!(hi.kind, PatKind::Literal(_, true)))
        );
        assert!(matches!(&arms[4].pat.kind, PatKind::Range(Some(lo), _, _)
            if matches!(lo.kind, PatKind::Path(_))));
        let PatKind::TupleStruct(_, fields) = &arms[5].pat.kind else {
            panic!()
        };
        assert!(
            matches!(fields[0].kind, PatKind::Range(..)) && matches!(fields[1].kind, PatKind::Rest)
        );

        // A lone name is a binding, so it can't end a range.
        assert!(parse("match c { 0..max => 1 }").is_err());
        assert!(parse("match c { 0..= => 1 }").is_err());
    }

    #[test]
    fn attributes() {
        let stmts = parse_ok(
            "#[no_mangle] #[link_section = \".text.boot\"] fn start() { }
             #[repr(C, packed)] struct Gdt { #[align(8)] base: u64, }
             enum E { #[default] A, B }
             trait T { #[inline] fn f(self: &Self); }
             let g = #[inline] fn() { };",
        );
        // On a definition, no `;` is needed after the attributes either.
        assert_eq!(stmts.len(), 5);
        let StmtKind::Expr(e) = &stmts[0].kind else {
            panic!()
        };
        let Attributed(attrs, inner) = &e.kind else {
            panic!("{e:#?}")
        };
        assert!(matches!(attrs[0].args, AttrArgs::None));
        assert!(matches!(attrs[1].args, AttrArgs::Value(_)));
        assert!(matches!(inner.kind, Const(_)));

        let Attributed(attrs, inner) = &semi_expr(&stmts, 1).kind else {
            panic!()
        };
        assert!(matches!(&attrs[0].args, AttrArgs::List(args) if args.len() == 2));
        let l = &inner;
        let Some(Expr {
            kind: Struct(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert_eq!(def.fields[0].attrs.len(), 1);

        let l = &semi_expr(&stmts, 2);
        let Some(Expr {
            kind: Enum(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert!(def.variants[0].attrs.len() == 1 && def.variants[1].attrs.is_empty());

        let l = &semi_expr(&stmts, 3);
        let Some(Expr {
            kind: Trait(def), ..
        }) = init_of(l)
        else {
            panic!()
        };
        assert_eq!(def.items[0].attrs.len(), 1);

        let l = &semi_expr(&stmts, 4);
        assert!(matches!(
            init_of(l),
            Some(Expr {
                kind: Attributed(..),
                ..
            })
        ));
    }

    #[test]
    fn extern_functions_and_blocks() {
        let stmts = parse_ok(
            "extern \"x86-interrupt\" fn on_page_fault(frame: &Frame) { }
             extern fn memcpy(dst: *mut u8, src: *u8, n: usize): *mut u8;
             extern \"C\" { fn outb(port: u16, v: u8); fn inb(port: u16): u8; }
             let Handler = extern \"C\" fn(u32);",
        );
        let def = fn_def(&stmts, 0);
        assert!(
            def.abi
                .as_ref()
                .is_some_and(|a| a.name.is_some_and(|n| n.as_str() == "x86-interrupt"))
        );
        assert!(def.body.is_some());

        let def = fn_def(&stmts, 1);
        assert!(def.abi.as_ref().is_some_and(|a| a.name.is_none()) && def.body.is_none());

        let ExternBlock(Some(abi), decls) = &semi_expr(&stmts, 2).kind else {
            panic!()
        };
        assert!(abi.name.is_some() && decls.len() == 2);

        let l = &semi_expr(&stmts, 3);
        assert!(matches!(
            init_of(l),
            Some(Expr {
                kind: FnTy(Some(_), _, None),
                ..
            })
        ));

        assert!(parse("extern { fn f() { } }").is_err());
        assert!(parse("extern \"C\" struct S { }").is_err());
    }

    fn literal_kind(stmts: &[Stmt], i: usize) -> &LiteralKind {
        match &semi_expr(stmts, i).kind {
            ExprKind::Literal(lit) => &lit.kind,
            kind => panic!("expected a literal, found {kind:#?}"),
        }
    }

    #[test]
    fn escapes() {
        let stmts = parse_ok(
            r#""a\"b\n\t\\ /* not a comment */"; '\''; '\n'; '\x41'; '\u{1F600}'; "\u{48}\x69";"#,
        );
        assert!(matches!(literal_kind(&stmts, 0), LiteralKind::Str(s)
            if s.as_str() == "a\"b\n\t\\ /* not a comment */"));
        assert!(matches!(literal_kind(&stmts, 1), LiteralKind::Char('\'')));
        assert!(matches!(literal_kind(&stmts, 2), LiteralKind::Char('\n')));
        assert!(matches!(literal_kind(&stmts, 3), LiteralKind::Char('A')));
        assert!(matches!(literal_kind(&stmts, 4), LiteralKind::Char('😀')));
        assert!(matches!(literal_kind(&stmts, 5), LiteralKind::Str(s) if s.as_str() == "Hi"));

        // Chars that could start a label, and one that's a space.
        let stmts = parse_ok("' '; 'a'; b'a'; 'outer: loop { break 'outer; }");
        assert!(matches!(literal_kind(&stmts, 0), LiteralKind::Char(' ')));
        assert!(matches!(literal_kind(&stmts, 1), LiteralKind::Char('a')));
        assert!(matches!(
            literal_kind(&stmts, 2),
            LiteralKind::ByteChar('a')
        ));
    }

    #[test]
    fn bad_literals() {
        for src in [
            r#""\q";"#,
            r#"'\xFF';"#,
            r#"'\u{110000}';"#,
            "'ab';",
            "'';",
            r#""abc"#,
        ] {
            assert!(parse(src).is_err(), "{src:?} should not parse");
        }
    }

    #[test]
    fn byte_and_c_strings() {
        let stmts = parse_ok(r#"b'a'; b'\xFF'; b"hi\x00\xFF\n"; c"héllo\x7F"; c"";"#);
        let bytes = |i| match literal_kind(&stmts, i) {
            LiteralKind::ByteStr(s) | LiteralKind::CStr(s) => crate::ast::symbol_bytes(*s),
            other => panic!("{other:?}"),
        };
        assert!(matches!(
            literal_kind(&stmts, 0),
            LiteralKind::ByteChar('a')
        ));
        assert!(matches!(
            literal_kind(&stmts, 1),
            LiteralKind::ByteChar('\u{FF}')
        ));
        assert!(matches!(literal_kind(&stmts, 2), LiteralKind::ByteStr(_)));
        assert_eq!(bytes(2), b"hi\x00\xFF\n");
        // UTF-8 in a C string.
        assert!(matches!(literal_kind(&stmts, 3), LiteralKind::CStr(_)));
        assert_eq!(bytes(3), "héllo\x7F".as_bytes());
        assert_eq!(bytes(4), b"");

        let error = |src: &str| match parse(src) {
            Err(diags) => diags[0].msg.clone(),
            Ok(_) => panic!("{src:?} should not parse"),
        };
        assert_eq!(
            error(r#"x"a";"#),
            "unknown prefix `x`: a string can have `b` (bytes) or `c` (a C string)"
        );
        assert_eq!(
            error("c'a';"),
            "unknown prefix `c`: a char can only have `b` (a byte)"
        );
        assert_eq!(
            error(r#"c"a\0b";"#),
            "a C string can't hold a NUL: it ends at the first one"
        );
        assert_eq!(
            error(r#"b"é";"#),
            "`é` isn't ASCII, so it can't be in a byte literal: write its bytes with `\\x`"
        );
        assert_eq!(
            error("b'ab';"),
            "a byte literal must contain exactly one byte"
        );
        assert_eq!(
            error(r#""\xFF";"#),
            "invalid escape `\\xFF`: expected two hex digits, at most 7F"
        );
        assert_eq!(
            error(r#"match x { b"a" => 1 }"#),
            "byte and C string literals can't be used in patterns yet"
        );
        // A byte is fine in a pattern.
        parse_ok("match x { b'a'..=b'z' => 1, _ => 2 };");
    }

    #[test]
    fn block_comments() {
        let stmts = parse_ok("a /* one /* nested */ still comment */ + b; /**/ c;");
        assert!(matches!(semi_expr(&stmts, 0).kind, BinOp(..)));
        assert_eq!(stmts.len(), 2);

        let err = parse("a; /* never closed").unwrap_err();
        assert_eq!(err[0].msg, "unterminated block comment");
        let err = parse("a + /* never closed */").unwrap_err();
        assert_ne!(err[0].msg, "unterminated block comment");
    }

    #[test]
    fn comment_at_end_of_file() {
        parse_ok("a // no trailing newline");
    }

    #[test]
    fn recovers_after_bad_statement() {
        let (stmts, diags) = parse_recovering("let = 1; b; c + ; d;");
        assert_eq!(diags.len(), 2, "{diags:#?}");
        // `b;` and `d;` survive.
        assert_eq!(stmts.len(), 2);
    }

    #[test]
    fn missing_semicolon_at_end_of_line() {
        // The `;` is assumed, so the error on the next line is found too.
        let (stmts, diags) = parse_recovering("a\nlet = 1;\nb /* two\nlines */ c;\nd e;");
        let msgs: Vec<_> = diags.iter().map(|d| d.msg.as_str()).collect();
        assert_eq!(
            msgs,
            [
                "expected `;`, found keyword `let`",
                "expected pattern, found `=`",
                "expected `;`, found `c`",
                "expected `;`, found `e`",
            ]
        );
        // `a`, `b` and `c` survive; `d e;` on one line is skipped whole.
        assert_eq!(stmts.len(), 3);
    }

    #[test]
    fn recovers_inside_blocks() {
        let src = "fn f() { let = 1; a; }\nfn g() { b +; }\nc;";
        let (stmts, diags) = parse_recovering(src);
        assert_eq!(diags.len(), 2, "{diags:#?}");
        // Both functions keep their good statements, and `c;` after them still parses.
        assert_eq!(stmts.len(), 3);
    }

    #[test]
    fn recovers_from_error_inside_parens() {
        let (stmts, diags) = parse_recovering("f(a, +); g;");
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(stmts.len(), 1);
    }

    #[test]
    fn stray_closing_delimiter() {
        let (stmts, diags) = parse_recovering("a; } b;");
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].msg, "unexpected closing delimiter: `}`");
        assert_eq!(stmts.len(), 2);
    }

    #[test]
    fn unclosed_block() {
        let (_, diags) = parse_recovering("fn f() { a;");
        assert_eq!(diags.len(), 1, "{diags:#?}");
        assert_eq!(diags[0].msg, "this file contains an unclosed delimiter");
    }

    #[test]
    fn only_types_and_traits_have_default_parameters() {
        parse_ok("struct P<A, B = A> {}\nenum E<T = u8> { X }\ntrait Add<Rhs = Self> {}");
        let (_, diags) =
            parse_recovering("struct P<A = u8, B> {}\nfn f<T = u8>() {}\nimpl<T = u8> X for T {}");
        let msgs: Vec<&str> = diags.iter().map(|d| d.msg.as_str()).collect();
        assert_eq!(
            msgs,
            [
                "`<..>` parameters with defaults must come last",
                "a function's `<..>` parameters can't have defaults",
                "an impl's `<..>` parameters can't have defaults",
            ]
        );
    }
}
