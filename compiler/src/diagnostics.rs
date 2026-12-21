//! Errors and warnings, with labeled source snippets rendered the way rustc renders them:
//!
//! ```text
//! error: expected `;`, found `b`
//!  --> test.oc:1:2
//!   |
//! 1 | a
//!   |  ^ expected `;`
//! 2 | b
//!   | - unexpected token
//! ```

use std::{cell::RefCell, collections::BTreeSet, io::IsTerminal, rc::Rc};

use crate::{
    source_map::{SourceFile, SourceMap},
    span::{BytePos, Span},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Level {
    Error,
    Warning,
    Note,
    Help,
}

impl Level {
    pub fn as_str(self) -> &'static str {
        match self {
            Level::Error => "error",
            Level::Warning => "warning",
            Level::Note => "note",
            Level::Help => "help",
        }
    }
}

/// A span to underline, with an optional label. Primary spans are underlined with `^` and say
/// where the problem is; secondary spans use `-` and give context.
#[derive(Clone, Debug)]
pub struct SpanLabel {
    pub span: Span,
    pub label: Option<String>,
    pub primary: bool,
}

/// A `note:` or `help:` attached to a diagnostic. Without spans it renders as `= note: ..`
/// under the main snippet; with spans it gets its own snippet.
#[derive(Clone, Debug)]
pub struct SubDiag {
    pub level: Level,
    pub msg: String,
    pub spans: Vec<SpanLabel>,
}

#[derive(Clone, Debug)]
pub struct Diag {
    pub level: Level,
    pub code: Option<&'static str>,
    pub msg: String,
    pub spans: Vec<SpanLabel>,
    pub children: Vec<SubDiag>,
}

fn label_text(label: impl Into<String>) -> Option<String> {
    let label = label.into();
    (!label.is_empty()).then_some(label)
}

impl Diag {
    pub fn new(level: Level, msg: impl Into<String>) -> Diag {
        Diag {
            level,
            code: None,
            msg: msg.into(),
            spans: vec![],
            children: vec![],
        }
    }

    pub fn error(msg: impl Into<String>) -> Diag {
        Self::new(Level::Error, msg)
    }

    pub fn warning(msg: impl Into<String>) -> Diag {
        Self::new(Level::Warning, msg)
    }

    /// An error code, shown as `error[E0425]`.
    pub fn code(mut self, code: &'static str) -> Self {
        self.code = Some(code);
        self
    }

    /// Underlines `span` with `^`. An empty `label` means no label.
    pub fn primary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.spans.push(SpanLabel {
            span,
            label: label_text(label),
            primary: true,
        });
        self
    }

    /// Underlines `span` with `-`, for context. An empty `label` means no label.
    pub fn secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.spans.push(SpanLabel {
            span,
            label: label_text(label),
            primary: false,
        });
        self
    }

    fn child(mut self, level: Level, span: Option<Span>, msg: impl Into<String>) -> Self {
        let spans = span
            .into_iter()
            .map(|span| SpanLabel {
                span,
                label: None,
                primary: true,
            })
            .collect();
        self.children.push(SubDiag {
            level,
            msg: msg.into(),
            spans,
        });
        self
    }

    pub fn note(self, msg: impl Into<String>) -> Self {
        self.child(Level::Note, None, msg)
    }

    pub fn help(self, msg: impl Into<String>) -> Self {
        self.child(Level::Help, None, msg)
    }

    /// A note with its own snippet, such as "note: `x` defined here".
    pub fn span_note(self, span: Span, msg: impl Into<String>) -> Self {
        self.child(Level::Note, Some(span), msg)
    }

    pub fn primary_span(&self) -> Option<Span> {
        self.spans.iter().find(|s| s.primary).map(|s| s.span)
    }
}

/// Proof that an error has been reported, so whoever gets it back needn't report another.
/// Returned instead of a value that couldn't be computed.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ErrorReported;

/// The edit distance between `a` and `b`, counting an insertion, deletion, substitution, or
/// swap of two adjacent characters as one edit (the optimal string alignment distance, as
/// rustc uses), so `cuont` is one edit from `count`.
pub fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    // d[i][j]: the distance between a[..i] and b[..j].
    let mut d = vec![vec![0; b.len() + 1]; a.len() + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in d[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=a.len() {
        for j in 1..=b.len() {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            d[i][j] = (d[i - 1][j - 1] + cost)
                .min(d[i - 1][j] + 1)
                .min(d[i][j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                d[i][j] = d[i][j].min(d[i - 2][j - 2] + 1);
            }
        }
    }
    d[a.len()][b.len()]
}

/// The candidate closest to `name`, if any is close enough to be a likely typo. Of equally
/// close candidates, the first wins.
pub fn similar_name<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> Option<&'a str> {
    let max = (name.chars().count() / 3).max(1);
    let mut best: Option<(usize, &str)> = None;
    for candidate in candidates {
        let dist = edit_distance(name, candidate);
        if dist <= max && best.is_none_or(|(d, _)| dist < d) {
            best = Some((dist, candidate));
        }
    }
    best.map(|(_, candidate)| candidate)
}

/// Collects the diagnostics of a compilation.
#[derive(Default)]
pub struct DiagCtxt {
    diags: RefCell<Vec<Diag>>,
}

impl DiagCtxt {
    pub fn new() -> DiagCtxt {
        Self::default()
    }

    pub fn emit(&self, diag: Diag) {
        self.diags.borrow_mut().push(diag);
    }

    /// Emits `diag` unless one with the same message at the same place was already: for
    /// warnings about code checked more than once, like a generic function's body.
    pub fn emit_once(&self, diag: Diag) {
        let primary = diag.primary_span();
        let seen = self
            .diags
            .borrow()
            .iter()
            .any(|d| d.msg == diag.msg && d.primary_span() == primary);
        if !seen {
            self.emit(diag);
        }
    }

    /// How many diagnostics have been emitted: where those emitted from now on start, for
    /// [`note_errors_since`](Self::note_errors_since).
    pub fn emitted(&self) -> usize {
        self.diags.borrow().len()
    }

    /// Adds the note `msg` to each error emitted since `start` that doesn't have it yet.
    pub fn note_errors_since(&self, start: usize, msg: &str) {
        for diag in self.diags.borrow_mut().iter_mut().skip(start) {
            if diag.level == Level::Error && !diag.children.iter().any(|c| c.msg == msg) {
                *diag = std::mem::replace(diag, Diag::error("")).note(msg.to_string());
            }
        }
    }

    pub fn count(&self, level: Level) -> usize {
        self.diags
            .borrow()
            .iter()
            .filter(|d| d.level == level)
            .count()
    }

    pub fn has_errors(&self) -> bool {
        self.count(Level::Error) > 0
    }

    pub fn take(&self) -> Vec<Diag> {
        std::mem::take(&mut self.diags.borrow_mut())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Style {
    Plain,
    Bold,
    /// Line numbers, `|`, `-->`, and secondary labels.
    Gutter,
    Level(Level),
}

impl Style {
    fn ansi(self) -> &'static str {
        match self {
            Style::Plain => "",
            Style::Bold => "\x1b[1m",
            Style::Gutter => "\x1b[1;94m",
            Style::Level(Level::Error) => "\x1b[1;91m",
            Style::Level(Level::Warning) => "\x1b[1;93m",
            Style::Level(Level::Note) => "\x1b[1;92m",
            Style::Level(Level::Help) => "\x1b[1;96m",
        }
    }
}

/// Styled text being assembled.
struct Out {
    buf: String,
    color: bool,
}

impl Out {
    fn push(&mut self, text: &str, style: Style) {
        if self.color && style != Style::Plain && !text.is_empty() {
            self.buf.push_str(style.ansi());
            self.buf.push_str(text);
            self.buf.push_str("\x1b[0m");
        } else {
            self.buf.push_str(text);
        }
    }

    /// Writes a row of styled characters, without trailing spaces, and a newline.
    fn push_row(&mut self, row: &[(char, Style)]) {
        let len = row
            .iter()
            .rposition(|&(c, _)| c != ' ')
            .map_or(0, |i| i + 1);
        let mut i = 0;
        while i < len {
            let style = row[i].1;
            let run: String = row[i..len]
                .iter()
                .take_while(|&&(_, s)| s == style)
                .map(|&(c, _)| c)
                .collect();
            i += run.chars().count();
            self.push(&run, style);
        }
        self.buf.push('\n');
    }
}

/// A grid of styled characters, for the annotation rows under a source line.
#[derive(Default)]
struct Canvas {
    rows: Vec<Vec<(char, Style)>>,
}

impl Canvas {
    fn put(&mut self, row: usize, col: usize, c: char, style: Style) {
        if self.rows.len() <= row {
            self.rows.resize_with(row + 1, Vec::new);
        }
        let row = &mut self.rows[row];
        if row.len() <= col {
            row.resize(col + 1, (' ', Style::Plain));
        }
        row[col] = (c, style);
    }

    fn put_str(&mut self, row: usize, col: usize, text: &str, style: Style) {
        for (i, c) in text.chars().enumerate() {
            self.put(row, col + i, c, style);
        }
    }

    fn row_len(&self, row: usize) -> usize {
        self.rows.get(row).map_or(0, |r| {
            r.iter().rposition(|&(c, _)| c != ' ').map_or(0, |i| i + 1)
        })
    }
}

/// A label resolved to lines and display columns in one file. Columns count characters,
/// with a tab as 4. `end_col` is inclusive.
struct Ann {
    start_line: usize,
    /// The byte offset of the start within its line, for the `file:line:col` header.
    start_byte: usize,
    start_col: usize,
    end_line: usize,
    end_col: usize,
    label: Option<String>,
    primary: bool,
}

impl Ann {
    fn is_multiline(&self) -> bool {
        self.start_line != self.end_line
    }
}

/// The display column of byte `byte_col` in `line`. Positions past the end of the line (where
/// an end-of-file or end-of-line span points) continue one column per byte.
fn display_col(line: &str, byte_col: usize) -> usize {
    let mut col = 0;
    let mut end = 0;
    for (i, c) in line.char_indices() {
        if i >= byte_col {
            return col;
        }
        col += if c == '\t' { 4 } else { 1 };
        end = i + c.len_utf8();
    }
    col + byte_col.saturating_sub(end)
}

/// The 1-based character column, as shown in `file:line:col`. Past the end of the line, one
/// column per byte.
fn char_col(line: &str, byte_col: usize) -> usize {
    let within = line
        .char_indices()
        .take_while(|&(i, _)| i < byte_col)
        .count();
    within + byte_col.saturating_sub(line.len()) + 1
}

fn expand_tabs(line: &str) -> String {
    line.replace('\t', "    ")
}

/// Rows of a snippet, before rendering.
enum SnippetLine {
    Source(usize),
    Elided,
}

pub struct Emitter<'a> {
    sm: &'a SourceMap,
    color: bool,
}

impl<'a> Emitter<'a> {
    pub fn new(sm: &'a SourceMap, color: bool) -> Emitter<'a> {
        Emitter { sm, color }
    }

    /// An emitter for stderr, with colors if it's a terminal and `NO_COLOR` isn't set.
    pub fn stderr(sm: &'a SourceMap) -> Emitter<'a> {
        let color = std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none();
        Self::new(sm, color)
    }

    pub fn render(&self, diag: &Diag) -> String {
        let mut out = Out {
            buf: String::new(),
            color: self.color,
        };

        // Resolve every label up front, to size the line-number gutter for the whole
        // diagnostic, children included.
        let main = self.resolve(&diag.spans);
        let children: Vec<_> = diag
            .children
            .iter()
            .map(|c| self.resolve(&c.spans))
            .collect();
        let max_line = main
            .iter()
            .chain(children.iter().flatten())
            .flat_map(|(_, anns)| anns.iter().map(|a| a.end_line + 1))
            .max()
            .unwrap_or(1);
        let width = max_line.to_string().len();
        let pad = " ".repeat(width);

        // error[E0425]: message
        let level = Style::Level(diag.level);
        out.push(diag.level.as_str(), level);
        if let Some(code) = diag.code {
            out.push(&format!("[{code}]"), level);
        }
        out.push(": ", Style::Bold);
        out.push(&diag.msg, Style::Bold);
        out.buf.push('\n');

        for (i, (file, anns)) in main.iter().enumerate() {
            self.render_snippet(&mut out, width, diag.level, file, anns, i == 0);
        }

        // `= note: ..` lines go right under the main snippet.
        let plain_children: Vec<_> = diag
            .children
            .iter()
            .filter(|c| c.spans.is_empty())
            .collect();
        if !plain_children.is_empty() {
            if !main.is_empty() {
                out.push(&format!("{pad} |"), Style::Gutter);
                out.buf.push('\n');
            }
            for child in plain_children {
                out.push(&format!("{pad} = "), Style::Gutter);
                out.push(child.level.as_str(), Style::Bold);
                out.push(": ", Style::Plain);
                // Align continuation lines with the start of the message.
                let indent = " ".repeat(width + 5 + child.level.as_str().len());
                out.push(
                    &child.msg.replace('\n', &format!("\n{indent}")),
                    Style::Plain,
                );
                out.buf.push('\n');
            }
        }

        // Children with spans get their own snippets.
        for (child, files) in diag.children.iter().zip(&children) {
            if child.spans.is_empty() {
                continue;
            }
            out.push(child.level.as_str(), Style::Level(child.level));
            out.push(": ", Style::Plain);
            out.push(&child.msg, Style::Plain);
            out.buf.push('\n');
            for (i, (file, anns)) in files.iter().enumerate() {
                self.render_snippet(&mut out, width, child.level, file, anns, i == 0);
            }
        }

        out.buf.push('\n');
        out.buf
    }

    /// `error: aborting due to 2 previous errors; 1 warning emitted`, or `None` if there's
    /// nothing to report.
    pub fn render_summary(&self, errors: usize, warnings: usize) -> Option<String> {
        let plural = |n: usize, word: &str| format!("{n} {word}{}", if n == 1 { "" } else { "s" });
        let (level, msg) = match (errors, warnings) {
            (0, 0) => return None,
            (0, w) => (Level::Warning, format!("{} emitted", plural(w, "warning"))),
            (e, 0) => (
                Level::Error,
                format!("aborting due to {}", plural(e, "previous error")),
            ),
            (e, w) => (
                Level::Error,
                format!(
                    "aborting due to {}; {} emitted",
                    plural(e, "previous error"),
                    plural(w, "warning")
                ),
            ),
        };
        let mut out = Out {
            buf: String::new(),
            color: self.color,
        };
        out.push(level.as_str(), Style::Level(level));
        out.push(": ", Style::Bold);
        out.push(&msg, Style::Bold);
        out.buf.push('\n');
        Some(out.buf)
    }

    /// Groups labels by file, primary file first, resolving each to lines and columns.
    /// Labels on dummy spans or outside every file are dropped.
    fn resolve(&self, labels: &[SpanLabel]) -> Vec<(Rc<SourceFile>, Vec<Ann>)> {
        let mut groups: Vec<(Rc<SourceFile>, Vec<Ann>)> = vec![];
        let mut sorted: Vec<&SpanLabel> = labels.iter().collect();
        sorted.sort_by_key(|l| !l.primary);

        for label in sorted {
            if label.span.is_dummy() {
                continue;
            }
            let (Some(lo), Some(file)) = (
                self.sm.lookup(label.span.lo()),
                self.sm.file_at(label.span.lo()),
            ) else {
                continue;
            };
            // The last byte of the span, to find the line it ends on.
            let last = if label.span.hi() > label.span.lo() {
                BytePos::new(label.span.hi().as_usize() as u32 - 1)
            } else {
                label.span.lo()
            };
            let Some(hi) = self.sm.lookup(last) else {
                continue;
            };

            let start_col = display_col(file.line(lo.line), lo.col);
            let end_col = if label.span.hi() > label.span.lo() {
                display_col(file.line(hi.line), hi.col + 1)
                    .saturating_sub(1)
                    .max(if hi.line == lo.line { start_col } else { 0 })
            } else {
                start_col
            };
            let ann = Ann {
                start_line: lo.line,
                start_byte: lo.col,
                start_col,
                end_line: hi.line,
                end_col,
                label: label.label.clone(),
                primary: label.primary,
            };

            match groups.iter_mut().find(|(f, _)| Rc::ptr_eq(f, file)) {
                Some((_, anns)) => anns.push(ann),
                None => groups.push((file.clone(), vec![ann])),
            }
        }
        groups
    }

    fn render_snippet(
        &self,
        out: &mut Out,
        width: usize,
        level: Level,
        file: &SourceFile,
        anns: &[Ann],
        first: bool,
    ) {
        let pad = " ".repeat(width);

        //  --> file:line:col
        let loc = anns.iter().find(|a| a.primary).unwrap_or(&anns[0]);
        let col = char_col(file.line(loc.start_line), loc.start_byte);
        out.push(
            &format!("{pad}{} ", if first { "-->" } else { ":::" }),
            Style::Gutter,
        );
        out.push(
            &format!("{}:{}:{}", file.name, loc.start_line + 1, col),
            Style::Plain,
        );
        out.buf.push('\n');
        out.push(&format!("{pad} |"), Style::Gutter);
        out.buf.push('\n');

        let multis: Vec<&Ann> = {
            let mut m: Vec<&Ann> = anns.iter().filter(|a| a.is_multiline()).collect();
            m.sort_by_key(|a| (a.start_line, a.end_line));
            m
        };
        let off = 2 * multis.len();
        let slash = |m: &Ann| {
            let text = file.line(m.start_line);
            let indent = text.len() - text.trim_start().len();
            m.start_col <= display_col(text, indent)
        };

        // Which lines to show: every line an annotation starts or ends on, plus the lines
        // inside multi-line spans (eliding the middle of long ones).
        let mut shown = BTreeSet::new();
        for a in anns {
            shown.insert(a.start_line);
            shown.insert(a.end_line);
            if a.is_multiline() {
                let interior: Vec<usize> = (a.start_line + 1..a.end_line).collect();
                if interior.len() <= 4 {
                    shown.extend(interior);
                } else {
                    shown.extend(&interior[..2]);
                    shown.insert(a.end_line - 1);
                }
            }
        }
        let mut lines = vec![];
        let mut prev: Option<usize> = None;
        for &line in &shown {
            match prev {
                // A one-line gap is shown rather than elided.
                Some(p) if line == p + 2 => lines.push(SnippetLine::Source(p + 1)),
                Some(p) if line > p + 2 => lines.push(SnippetLine::Elided),
                _ => {}
            }
            lines.push(SnippetLine::Source(line));
            prev = Some(line);
        }

        let mark_style = |a: &Ann| {
            if a.primary {
                Style::Level(level)
            } else {
                Style::Gutter
            }
        };
        let mark_char = |a: &Ann| if a.primary { '^' } else { '-' };

        for snippet_line in lines {
            let line = match snippet_line {
                SnippetLine::Elided => {
                    out.push("...", Style::Gutter);
                    out.buf.push('\n');
                    continue;
                }
                SnippetLine::Source(line) => line,
            };

            // `12 | / source`
            let mut row: Vec<(char, Style)> = vec![];
            for c in format!("{:<width$} | ", line + 1).chars() {
                row.push((c, Style::Gutter));
            }
            for m in &multis {
                let c = if line == m.start_line && slash(m) {
                    '/'
                } else if m.start_line < line && line <= m.end_line {
                    '|'
                } else {
                    ' '
                };
                row.push((c, mark_style(m)));
                row.push((' ', Style::Plain));
            }
            for c in expand_tabs(file.line(line)).chars() {
                row.push((c, Style::Plain));
            }
            out.push_row(&row);

            // Annotation rows.
            let mut canvas = Canvas::default();
            let mut texts: Vec<(usize, &str, Style)> = vec![];
            let mut any = false;

            for (i, m) in multis.iter().enumerate() {
                let style = mark_style(m);
                if line == m.start_line && !slash(m) {
                    //  _____^
                    any = true;
                    for col in 2 * i + 1..off + m.start_col {
                        canvas.put(0, col, '_', style);
                    }
                    canvas.put(0, off + m.start_col, mark_char(m), style);
                }
                if line == m.end_line {
                    // |_____^ label
                    any = true;
                    canvas.put(0, 2 * i, '|', style);
                    for col in 2 * i + 1..off + m.end_col {
                        canvas.put(0, col, '_', style);
                    }
                    canvas.put(0, off + m.end_col, mark_char(m), style);
                    if let Some(label) = &m.label {
                        texts.push((off + m.end_col, label, style));
                    }
                }
            }

            let mut singles: Vec<&Ann> = anns
                .iter()
                .filter(|a| !a.is_multiline() && a.start_line == line)
                .collect();
            singles.sort_by_key(|a| (a.start_col, !a.primary));
            for a in &singles {
                any = true;
                let style = mark_style(a);
                for col in a.start_col..=a.end_col {
                    canvas.put(0, off + col, mark_char(a), style);
                }
                if let Some(label) = &a.label {
                    texts.push((off + a.start_col, label, style));
                }
            }

            if !any {
                continue;
            }

            // The rightmost label goes on the underline row; the others hang below on `|`s.
            texts.sort_by_key(|&(col, ..)| col);
            if let Some((_, text, style)) = texts.pop() {
                let col = canvas.row_len(0) + 1;
                canvas.put_str(0, col, text, style);
            }
            if !texts.is_empty() {
                for &(col, _, style) in &texts {
                    canvas.put(1, col, '|', style);
                }
                for (j, &(col, text, style)) in texts.iter().enumerate().rev() {
                    let row = 2 + (texts.len() - 1 - j);
                    for &(left, _, s) in &texts[..j] {
                        canvas.put(row, left, '|', s);
                    }
                    canvas.put_str(row, col, text, style);
                }
            }

            // Continue the `|` of any multi-line span that's still open below this line.
            for (i, m) in multis.iter().enumerate() {
                for r in 0..canvas.rows.len() {
                    let open = if r == 0 {
                        (m.start_line < line || (m.start_line == line && slash(m)))
                            && line < m.end_line
                    } else {
                        m.start_line <= line && line < m.end_line
                    };
                    if open {
                        canvas.put(r, 2 * i, '|', mark_style(m));
                    }
                }
            }

            for canvas_row in &canvas.rows {
                let mut row: Vec<(char, Style)> = format!("{pad} | ")
                    .chars()
                    .map(|c| (c, Style::Gutter))
                    .collect();
                row.extend_from_slice(canvas_row);
                out.push_row(&row);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Renders `diag` against a file `test.oc` holding `src`. Spans are given as byte ranges
    /// of `src`, through `at`.
    fn render(src: &str, diag: impl FnOnce(&dyn Fn(usize, usize) -> Span) -> Diag) -> String {
        let mut sm = SourceMap::new();
        let file = sm.add_file("test.oc".to_string(), src.to_string()).unwrap();
        let start = file.start;
        let at = move |lo: usize, hi: usize| Span::new(start + lo, start + hi);
        Emitter::new(&sm, false).render(&diag(&at))
    }

    #[test]
    fn single_label() {
        let out = render("let x = y + 1;\n", |at| {
            Diag::error("cannot find value `y` in this scope")
                .code("E0425")
                .primary(at(8, 9), "not found in this scope")
        });
        assert_eq!(
            out,
            "error[E0425]: cannot find value `y` in this scope
 --> test.oc:1:9
  |
1 | let x = y + 1;
  |         ^ not found in this scope

"
        );
    }

    #[test]
    fn labels_on_separate_lines_and_notes() {
        let out = render("fn f() {}\nlet a = 1;\nf(a, b);\n", |at| {
            Diag::error("this function takes 0 arguments but 2 were supplied")
                .primary(at(21, 22), "")
                .secondary(at(0, 9), "defined here")
                .note("calls must match the function's signature")
                .help("remove the arguments")
        });
        assert_eq!(
            out,
            "error: this function takes 0 arguments but 2 were supplied
 --> test.oc:3:1
  |
1 | fn f() {}
  | --------- defined here
2 | let a = 1;
3 | f(a, b);
  | ^
  |
  = note: calls must match the function's signature
  = help: remove the arguments

"
        );
    }

    #[test]
    fn several_labels_on_one_line() {
        let out = render("foo(alpha, beta)\n", |at| {
            Diag::error("mismatched types")
                .primary(at(0, 3), "first")
                .secondary(at(4, 9), "second")
                .secondary(at(11, 15), "third")
        });
        assert_eq!(
            out,
            "error: mismatched types
 --> test.oc:1:1
  |
1 | foo(alpha, beta)
  | ^^^ -----  ---- third
  | |   |
  | |   second
  | first

"
        );
    }

    #[test]
    fn multiline_span_from_line_start() {
        let out = render("fn f() {\n    a;\n    b;\n}\n", |at| {
            Diag::error("bad function").primary(at(0, 24), "this function")
        });
        assert_eq!(
            out,
            "error: bad function
 --> test.oc:1:1
  |
1 | / fn f() {
2 | |     a;
3 | |     b;
4 | | }
  | |_^ this function

"
        );
    }

    #[test]
    fn multiline_span_from_mid_line() {
        let out = render("let x = foo(\n    a,\n);\n", |at| {
            Diag::error("bad call").primary(at(8, 21), "this call")
        });
        assert_eq!(
            out,
            "error: bad call
 --> test.oc:1:9
  |
1 |   let x = foo(
  |  _________^
2 | |     a,
3 | | );
  | |_^ this call

"
        );
    }

    #[test]
    fn elided_lines_and_wide_gutter() {
        let src: String = (1..=12).map(|i| format!("line{i}\n")).collect();
        let line_start = |n: usize| src.match_indices('\n').nth(n - 2).map_or(0, |(i, _)| i + 1);
        let (l2, l11) = (line_start(2), line_start(11));
        let out = render(&src, |at| {
            Diag::error("far apart")
                .primary(at(l11, l11 + 6), "here")
                .secondary(at(l2, l2 + 5), "and here")
        });
        assert_eq!(
            out,
            "error: far apart
  --> test.oc:11:1
   |
2  | line2
   | ----- and here
...
11 | line11
   | ^^^^^^ here

"
        );
    }

    #[test]
    fn span_note_and_tabs() {
        let out = render("\tlet x = 1;\nx = 2;\n", |at| {
            Diag::error("cannot assign twice to immutable variable `x`")
                .primary(at(12, 17), "cannot assign twice")
                .span_note(at(5, 6), "`x` is defined here")
        });
        assert_eq!(
            out,
            "error: cannot assign twice to immutable variable `x`
 --> test.oc:2:1
  |
2 | x = 2;
  | ^^^^^ cannot assign twice
note: `x` is defined here
 --> test.oc:1:6
  |
1 |     let x = 1;
  |         ^

"
        );
    }

    #[test]
    fn summary() {
        let sm = SourceMap::new();
        let emitter = Emitter::new(&sm, false);
        assert_eq!(emitter.render_summary(0, 0), None);
        assert_eq!(
            emitter.render_summary(1, 0).unwrap(),
            "error: aborting due to 1 previous error\n"
        );
        assert_eq!(
            emitter.render_summary(2, 1).unwrap(),
            "error: aborting due to 2 previous errors; 1 warning emitted\n"
        );
        assert_eq!(
            emitter.render_summary(0, 3).unwrap(),
            "warning: 3 warnings emitted\n"
        );
    }
}
