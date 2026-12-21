use std::str::Chars;

use crate::{
    span::{BytePos, Span},
    symbol::{Symbol, kw},
    token::{BinOpToken, Delim, Token, TokenFlags, TokenKind, tok},
};

const EOF_CHAR: char = '\0';

pub struct Lexer<'a> {
    input: &'a str,
    chars: Chars<'a>,
    lookahead: [char; 2],
    start: BytePos,
    position: BytePos,
    /// A block comment just lexed spanned a line break, so the next token starts a line.
    newline_in_comment: bool,
    /// The last token (comments aside) was `.` or `->`, so a number here is a tuple field:
    /// `t.0.1` is `t . 0 . 1`, not `t . 0.1`.
    after_dot: bool,
}

impl<'a> Lexer<'a> {
    pub fn new(input: &'a str, start: BytePos) -> Lexer<'a> {
        let mut chars = input.chars();
        let lookahead = [
            chars.next().unwrap_or(EOF_CHAR),
            chars.next().unwrap_or(EOF_CHAR),
        ];
        Self {
            input,
            chars,
            lookahead,
            start,
            position: start,
            newline_in_comment: false,
            after_dot: false,
        }
    }

    fn bump(&mut self) -> char {
        let c = self.lookahead[0];
        self.lookahead[0] = self.lookahead[1];
        self.lookahead[1] = self.chars.next().unwrap_or(EOF_CHAR);
        self.position += c.len_utf8();
        c
    }

    fn peek1(&self) -> char {
        self.lookahead[0]
    }

    fn peek2(&self) -> char {
        self.lookahead[1]
    }

    /// The characters not yet lexed, for looking further ahead than `peek2`.
    fn rest(&self) -> impl Iterator<Item = char> + '_ {
        self.lookahead.into_iter().chain(self.chars.clone())
    }

    fn bump_while(&mut self, pred: impl Fn(char) -> bool) {
        while pred(self.peek1()) {
            self.bump();
        }
    }

    fn string_from(&self, start: BytePos) -> &'a str {
        let start = start.as_usize() - self.start.as_usize();
        let end = self.position.as_usize() - self.start.as_usize();
        &self.input[start..end]
    }

    fn symbol_from(&self, start: BytePos) -> Symbol {
        Symbol::new(self.string_from(start))
    }

    fn token(&mut self) -> Option<Token> {
        use {BinOpToken::*, TokenKind::*};

        let mut flags = TokenFlags::empty();
        if std::mem::take(&mut self.newline_in_comment) {
            flags |= TokenFlags::NEWLINE_BEFORE;
        }
        while self.peek1().is_whitespace() {
            if self.bump() == '\n' {
                flags |= TokenFlags::NEWLINE_BEFORE;
            }
        }

        let start = self.position;

        let kind = match self.bump() {
            '<' if self.peek1() == '<' && self.peek2() == '=' => {
                self.bump();
                self.bump();
                BinOpAssign(Shl)
            }
            '>' if self.peek1() == '>' && self.peek2() == '=' => {
                self.bump();
                self.bump();
                BinOpAssign(Shr)
            }
            '<' if self.peek1() == '<' => {
                self.bump();
                BinOp(Shl)
            }
            '>' if self.peek1() == '>' => {
                self.bump();
                BinOp(Shr)
            }
            '<' if self.peek1() == '=' => {
                self.bump();
                Le
            }
            '>' if self.peek1() == '=' => {
                self.bump();
                Ge
            }
            '=' if self.peek1() == '=' => {
                self.bump();
                Eq
            }
            '=' if self.peek1() == '>' => {
                self.bump();
                FatArrow
            }
            '.' if self.peek1() == '.' && self.peek2() == '=' => {
                self.bump();
                self.bump();
                DotDotEq
            }
            '.' if self.peek1() == '.' => {
                self.bump();
                DotDot
            }
            '!' if self.peek1() == '=' => {
                self.bump();
                Ne
            }
            '&' if self.peek1() == '&' => {
                self.bump();
                LAnd
            }
            '|' if self.peek1() == '|' => {
                self.bump();
                LOr
            }
            '%' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::Percent)
            }
            '^' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::Caret)
            }
            '&' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::And)
            }
            '|' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::Or)
            }
            '*' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::Star)
            }
            '-' if self.peek1() == '>' => {
                self.bump();
                RArrow
            }
            '-' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::Minus)
            }
            '+' if self.peek1() == '=' => {
                self.bump();
                BinOpAssign(BinOpToken::Plus)
            }
            '`' => TokenKind::Backtick,
            '~' => TokenKind::Tilde,
            '!' => TokenKind::Exclm,
            '@' => TokenKind::At,
            '#' => TokenKind::Hash,
            '$' => TokenKind::Dollar,
            '%' => TokenKind::BinOp(BinOpToken::Percent),
            '^' => TokenKind::BinOp(BinOpToken::Caret),
            '&' => TokenKind::BinOp(BinOpToken::And),
            '*' => TokenKind::BinOp(BinOpToken::Star),
            '-' => TokenKind::BinOp(BinOpToken::Minus),
            '+' => TokenKind::BinOp(BinOpToken::Plus),
            '|' => TokenKind::BinOp(BinOpToken::Or),
            '=' => TokenKind::Equals,
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semi,
            '<' => TokenKind::Lt,
            '>' => TokenKind::Gt,
            ',' => TokenKind::Comma,
            '.' => TokenKind::Dot,
            '?' => TokenKind::Question,
            '(' => TokenKind::OpenDelim(Delim::Paren),
            ')' => TokenKind::CloseDelim(Delim::Paren),
            '{' => TokenKind::OpenDelim(Delim::Brace),
            '}' => TokenKind::CloseDelim(Delim::Brace),
            '[' => TokenKind::OpenDelim(Delim::Bracket),
            ']' => TokenKind::CloseDelim(Delim::Bracket),
            '/' => match self.peek1() {
                '/' => self.line_comment(),
                '*' => self.block_comment(),
                '=' => {
                    self.bump();
                    tok![/=]
                }
                _ => tok![/],
            },

            // Integer and Float Literals
            first @ '0'..='9' => self.number(first, start),

            // Identifiers
            first if is_ident_start(first) => {
                while is_ident_continue(self.peek1()) {
                    self.bump();
                }
                let ident = self.symbol_from(start);

                // Could be followed by a string or char.

                match self.peek1() {
                    delim @ ('"' | '\'') => {
                        self.bump();
                        flags |= TokenFlags::PREFIXED;
                        self.string_or_char(&mut flags, delim, ident)
                    }
                    _ => TokenKind::Ident(ident),
                }
            }

            // Strings, Characters, Labels
            delim @ ('"' | '\'') => {
                let kind = self.string_or_char(&mut flags, delim, kw::Empty);
                // An unterminated character is a label: `'foo:`. Its name keeps the `'`.
                if let TokenKind::Char { .. } = kind
                    && !flags.contains(TokenFlags::TERMINATED)
                {
                    TokenKind::Label(self.symbol_from(start))
                } else {
                    kind
                }
            }

            EOF_CHAR => return None,

            unknown => todo!("{unknown:#?}"),
        };

        Some(Token::with_flags(
            kind,
            Span::new(start, self.position),
            flags,
        ))
    }

    fn string_or_char(&mut self, flags: &mut TokenFlags, delim: char, prefix: Symbol) -> TokenKind {
        let start = self.position;
        // After a `'`, whether what's been read could be a label's name, which ends at the
        // first character that can't continue it: `'outer` in `'outer: loop`.
        let mut label = delim == '\'';
        let mut empty = true;

        loop {
            match self.peek1() {
                // Skip the escaped character, so `"\""` doesn't end at the second
                // quote. The parser decodes escapes; see `unescape`.
                '\\' => {
                    label = false;
                    empty = false;
                    self.bump();
                    if self.peek1() != EOF_CHAR {
                        self.bump();
                    }
                }
                c if c == delim => {
                    *flags |= TokenFlags::TERMINATED;
                    break;
                }
                c if label && !empty && !is_ident_continue(c) => break,
                // An unterminated char. (Not at the start, as `' '` is a char.)
                c if delim == '\'' && !empty && c.is_whitespace() => break,
                EOF_CHAR => break,
                c => {
                    let starts = if empty {
                        is_ident_start(c)
                    } else {
                        is_ident_continue(c)
                    };
                    label &= starts;
                    empty = false;
                    self.bump();
                }
            }
        }

        let symbol = self.symbol_from(start);
        if flags.contains(TokenFlags::TERMINATED) {
            self.bump();
        }

        match delim {
            '\'' => TokenKind::Char { prefix, symbol },
            '"' => TokenKind::String { prefix, symbol },
            _ => unreachable!(),
        }
    }

    /// An integer (`42`, `0xFF`, `0b1010`) or a float (`1.5`, `1e10`, `2.5e-3`, `0x1.8p3`).
    /// `_` separates digits anywhere after the first: `0xFFFF_8000_0000_0000`.
    ///
    /// A float needs a digit after its `.`, so `1..2` is a range and `1.max(2)` a method call.
    /// A hex float needs its `p` exponent, so `0xff.abs()` is a method call too.
    fn number(&mut self, first: char, start: BytePos) -> TokenKind {
        let mut base = 10;
        if first == '0' {
            match self.peek1() {
                'x' | 'X' => base = 16,
                'o' | 'O' => base = 8,
                'b' | 'B' => base = 2,
                _ => (),
            }
            if base != 10 {
                self.bump();
            }
        }

        // Octal and binary take every decimal digit, so the parser can point out `0b102`.
        let hex = base == 16;
        let is_digit = move |c: char| {
            c == '_'
                || if hex {
                    c.is_ascii_hexdigit()
                } else {
                    c.is_ascii_digit()
                }
        };
        self.bump_while(is_digit);

        let mut float = false;
        if !self.after_dot && matches!(base, 10 | 16) {
            let exponent = if hex { ['p', 'P'] } else { ['e', 'E'] };
            let fraction = if hex {
                let mut rest = self.rest();
                rest.next() == Some('.')
                    && rest.next().is_some_and(|c| c.is_ascii_hexdigit())
                    && exponent_at(rest.skip_while(|&c| is_digit(c)), exponent)
            } else {
                self.peek1() == '.' && self.peek2().is_ascii_digit()
            };
            if fraction {
                self.bump();
                self.bump_while(is_digit);
                float = true;
            }
            if exponent_at(self.rest(), exponent) {
                self.bump();
                if matches!(self.peek1(), '+' | '-') {
                    self.bump();
                }
                self.bump_while(|c| c == '_' || c.is_ascii_digit());
                float = true;
            }
        }

        let symbol = self.symbol_from(start);
        if float {
            TokenKind::Float(symbol)
        } else {
            TokenKind::Integer { base, symbol }
        }
    }

    fn line_comment(&mut self) -> TokenKind {
        self.bump();
        while !matches!(self.peek1(), '\n' | EOF_CHAR) {
            self.bump();
        }
        TokenKind::Comment
    }

    /// `/* .. */`, which nests: `/* a /* b */ c */` is one comment.
    fn block_comment(&mut self) -> TokenKind {
        self.bump();
        let mut depth = 1;
        while depth > 0 {
            match (self.peek1(), self.peek2()) {
                // Unterminated. The parser reports it: see `TokenCursor`.
                (EOF_CHAR, _) => return TokenKind::UnterminatedComment,
                ('/', '*') => {
                    self.bump();
                    self.bump();
                    depth += 1;
                }
                ('*', '/') => {
                    self.bump();
                    self.bump();
                    depth -= 1;
                }
                _ => {
                    if self.bump() == '\n' {
                        self.newline_in_comment = true;
                    }
                }
            }
        }
        TokenKind::Comment
    }
}

/// Decodes the escapes in the raw text of a string or char literal:
/// `\n \r \t \0 \\ \' \"`, `\xHH` (up to `\x7F`), and `\u{HHHHHH}`.
pub fn unescape(raw: &str) -> Result<String, String> {
    let mut out = String::with_capacity(raw.len());
    unescape_each(raw, 0x7F, |unit| match unit {
        Unescaped::Char(c) => out.push(c),
        Unescaped::Byte(b) => out.push(char::from(b)),
    })?;
    Ok(out)
}

/// Decodes the raw text of a byte or C string literal (`b"..."`, `b'.'`, `c"..."`) into its
/// bytes. The escapes are a string's, but `\xHH` goes up to `\xFF`. Other characters must be
/// ASCII, unless `utf8`, as in a C string, where they're encoded as UTF-8.
pub fn unescape_bytes(raw: &str, utf8: bool) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(raw.len());
    let mut non_ascii = None;
    unescape_each(raw, 0xFF, |unit| match unit {
        Unescaped::Byte(b) => out.push(b),
        Unescaped::Char(c) if c.is_ascii() => out.push(c as u8),
        Unescaped::Char(c) if utf8 => out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes()),
        Unescaped::Char(c) => {
            non_ascii.get_or_insert(c);
        }
    })?;
    match non_ascii {
        Some(c) => Err(format!(
            "`{c}` isn't ASCII, so it can't be in a byte literal: write its bytes with `\\x`"
        )),
        None => Ok(out),
    }
}

/// A character of a literal, its escape decoded.
enum Unescaped {
    Char(char),
    /// From `\xHH`.
    Byte(u8),
}

/// Calls `push` with each character of a literal's raw text, its escapes decoded. A `\xHH`
/// escape may be at most `max_byte`.
fn unescape_each(raw: &str, max_byte: u8, mut push: impl FnMut(Unescaped)) -> Result<(), String> {
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            push(Unescaped::Char(c));
            continue;
        }
        let escaped = match chars.next() {
            Some('n') => '\n',
            Some('r') => '\r',
            Some('t') => '\t',
            Some('0') => '\0',
            Some('\\') => '\\',
            Some('\'') => '\'',
            Some('"') => '"',
            Some('x') => {
                let hex: String = chars.by_ref().take(2).collect();
                match u8::from_str_radix(&hex, 16) {
                    Ok(byte) if hex.len() == 2 && byte <= max_byte => {
                        push(Unescaped::Byte(byte));
                        continue;
                    }
                    _ => {
                        return Err(format!(
                            "invalid escape `\\x{hex}`: expected two hex digits, at most {max_byte:X}"
                        ));
                    }
                }
            }
            Some('u') => {
                if chars.next() != Some('{') {
                    return Err("expected `{` after `\\u`".to_string());
                }
                let hex: String = chars.by_ref().take_while(|&c| c != '}').collect();
                u32::from_str_radix(&hex, 16)
                    .ok()
                    .filter(|_| (1..=6).contains(&hex.len()))
                    .and_then(char::from_u32)
                    .ok_or_else(|| format!("invalid unicode escape `\\u{{{hex}}}`"))?
            }
            Some(other) => return Err(format!("unknown escape `\\{other}`")),
            None => return Err("expected a character after `\\`".to_string()),
        };
        push(Unescaped::Char(escaped));
    }
    Ok(())
}

/// Whether `chars` starts with an exponent: one of `marks`, an optional sign, and a digit.
fn exponent_at(mut chars: impl Iterator<Item = char>, marks: [char; 2]) -> bool {
    if !chars.next().is_some_and(|c| marks.contains(&c)) {
        return false;
    }
    let mut next = chars.next();
    if matches!(next, Some('+' | '-')) {
        next = chars.next();
    }
    next.is_some_and(|c| c.is_ascii_digit())
}

fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_ascii_alphabetic()
}

fn is_ident_continue(c: char) -> bool {
    c == '_' || c.is_ascii_alphanumeric()
}

impl Iterator for Lexer<'_> {
    type Item = Token;

    fn next(&mut self) -> Option<Self::Item> {
        let token = self.token()?;
        if token.kind != TokenKind::Comment {
            self.after_dot = matches!(token.kind, TokenKind::Dot | TokenKind::RArrow);
        }
        Some(token)
    }
}
