use std::rc::Rc;

use crate::span::BytePos;

/// One source file. Its bytes occupy `start..start + src.len()` in the global position space
/// shared by every file, so a single `BytePos` identifies both the file and the offset in it.
pub struct SourceFile {
    pub name: String,
    pub src: String,
    pub start: BytePos,
    /// The byte offset (within `src`) at which each line begins.
    line_starts: Vec<usize>,
}

impl SourceFile {
    fn new(name: String, src: String, start: BytePos) -> SourceFile {
        let line_starts = std::iter::once(0)
            .chain(src.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        SourceFile {
            name,
            src,
            start,
            line_starts,
        }
    }

    /// The position just past the last byte, where an end-of-file token sits.
    pub fn end(&self) -> BytePos {
        self.start + self.src.len()
    }

    /// The text of a line (0-based), without its line ending.
    pub fn line(&self, line: usize) -> &str {
        let start = self.line_starts[line];
        let end = self
            .line_starts
            .get(line + 1)
            .map_or(self.src.len(), |&next| next - 1);
        self.src[start..end].trim_end_matches('\r')
    }

    /// The 0-based line containing byte `offset`, and the byte offset within that line.
    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        let line = self.line_starts.partition_point(|&start| start <= offset) - 1;
        (line, offset - self.line_starts[line])
    }
}

/// A position resolved to a 0-based line and a 0-based byte offset within the line.
pub struct Loc {
    pub line: usize,
    pub col: usize,
}

pub struct SourceMap {
    files: Vec<Rc<SourceFile>>,
    next_start: BytePos,
}

#[derive(Debug)]
pub enum SourceMapError {
    OutOfSpace,
}

impl SourceMap {
    pub const fn new() -> SourceMap {
        Self {
            files: Vec::new(),
            // Position 0 is left unused, so `Span::DUMMY` never points into a file.
            next_start: BytePos::new(1),
        }
    }

    pub fn add_file(
        &mut self,
        name: String,
        src: String,
    ) -> Result<Rc<SourceFile>, SourceMapError> {
        let start = self.next_start;
        // Leave one position after each file for its end-of-file token.
        let next_start = u32::try_from(start.as_usize() + src.len() + 1)
            .map_err(|_| SourceMapError::OutOfSpace)?;

        let file = Rc::new(SourceFile::new(name, src, start));
        self.files.push(file.clone());
        self.next_start = BytePos::new(next_start);
        Ok(file)
    }

    /// The file containing `pos`, if any.
    pub fn file_at(&self, pos: BytePos) -> Option<&Rc<SourceFile>> {
        let index = self
            .files
            .partition_point(|file| file.start <= pos)
            .checked_sub(1)?;
        let file = &self.files[index];
        (pos <= file.end()).then_some(file)
    }

    pub fn lookup(&self, pos: BytePos) -> Option<Loc> {
        let file = self.file_at(pos)?;
        let (line, col) = file.line_col(pos.as_usize() - file.start.as_usize());
        Some(Loc { line, col })
    }
}
