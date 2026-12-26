use std::ops::Range;
use std::path::{Path, PathBuf};

use unicode_width::UnicodeWidthChar;

// The four severities of the Language Server Protocol.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Level {
    Error,
    Warning,
    // Explains another diagnostic at a different place.
    Information,
    // Suggests a fix.
    Hint,
}

// One compiler-style message pointing at a span in the shared offset space of a SourceMap.
#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub level: Level,
    pub message: String,
    pub span: Range<usize>,
    pub label: String,
    pub notes: Vec<String>,
}

pub struct Source {
    pub path: PathBuf,
    pub text: String,
    pub base: usize,
    // Where each line starts.
    lines: Vec<usize>,
    // Places a mark apart, each at the start of a character, with the characters and UTF-16 units before it.
    // A column is counted from the nearest one, so a long line costs no more than a short one.
    marks: Vec<(usize, usize, usize)>,
}

// How far apart the marks of a text are, in bytes.
const MARK: usize = 256;

impl Source {
    fn new(path: &Path, text: String, base: usize) -> Self {
        // A line ends at `\n`, at `\r\n` or at a `\r` alone, as the Language Server Protocol has it.
        let bytes = text.as_bytes();
        let breaks = bytes.iter().enumerate().filter(|&(i, &byte)| {
            byte == b'\n' || (byte == b'\r' && bytes.get(i + 1) != Some(&b'\n'))
        });
        let lines = std::iter::once(0)
            .chain(breaks.map(|(i, _)| i + 1))
            .collect();
        let mut marks = Vec::with_capacity(text.len() / MARK + 1);
        let (mut characters, mut units) = (0, 0);
        for (i, c) in text.char_indices() {
            if i >= marks.len() * MARK {
                marks.push((i, characters, units));
            }

            characters += 1;
            units += c.len_utf16();
        }

        Source {
            path: path.to_path_buf(),
            text,
            base,
            lines,
            marks,
        }
    }

    // The zero-based line at a place in the text, and where that line starts.
    pub fn line_at(&self, local: usize) -> (usize, usize) {
        let line = self.lines.partition_point(|&start| start <= local) - 1;
        (line, self.lines[line])
    }

    pub fn line_start(&self, line: usize) -> usize {
        self.lines.get(line).copied().unwrap_or(self.text.len())
    }

    // Where a line ends, before its line break.
    pub fn line_end(&self, line: usize) -> usize {
        let Some(&next) = self.lines.get(line + 1) else {
            return self.text.len();
        };

        if next >= 2 && &self.text.as_bytes()[next - 2..next] == b"\r\n" {
            next - 2
        } else {
            next - 1
        }
    }

    // The characters and the UTF-16 units before a place.
    fn counts(&self, local: usize) -> (usize, usize) {
        let Some(&(at, characters, units)) = self
            .marks
            .partition_point(|&(at, ..)| at <= local)
            .checked_sub(1)
            .and_then(|mark| self.marks.get(mark))
        else {
            return (0, 0);
        };

        let between = &self.text[at..local];
        if between.is_ascii() {
            (characters + between.len(), units + between.len())
        } else {
            (
                characters + between.chars().count(),
                units + between.encode_utf16().count(),
            )
        }
    }

    // The characters and the UTF-16 units between two places.
    pub fn columns(&self, from: usize, to: usize) -> (usize, usize) {
        let (before, after) = (self.counts(from), self.counts(to));
        (after.0 - before.0, after.1 - before.1)
    }
}

// All loaded files; each file owns the offsets [base, base + length].
#[derive(Default)]
pub struct SourceMap {
    pub files: Vec<Source>,
}

impl SourceMap {
    pub fn add(&mut self, path: &Path, text: impl Into<String>) -> usize {
        let base = self
            .files
            .last()
            .map_or(0, |file| file.base + file.text.len() + 1);
        self.files.push(Source::new(path, text.into(), base));
        base
    }

    pub fn file_of(&self, offset: usize) -> Option<usize> {
        self.files
            .partition_point(|file| file.base <= offset)
            .checked_sub(1)
    }

    fn locate(&self, offset: usize) -> Option<&Source> {
        self.file_of(offset).map(|i| &self.files[i])
    }

    // File index, zero-based line and UTF-16 column, as the Language Server Protocol counts them.
    pub fn position(&self, offset: usize) -> Option<(usize, u32, u32)> {
        let index = self.file_of(offset)?;
        let file = &self.files[index];
        let local = offset.saturating_sub(file.base).min(file.text.len());
        let (line, line_start) = file.line_at(local);
        Some((index, line as u32, file.columns(line_start, local).1 as u32))
    }

    // Inverse of `position`; past the end of a line it clamps to the line end.
    pub fn offset(&self, file: usize, line: u32, character: u32) -> usize {
        let source = &self.files[file];
        let (line_start, line_end) = (
            source.line_start(line as usize),
            source.line_end(line as usize),
        );
        // From the last mark inside the line before the place, or from the start of the line.
        let wanted = source.counts(line_start).1 + character as usize;
        let mark = source
            .marks
            .partition_point(|&(_, _, units)| units <= wanted)
            .checked_sub(1)
            .map(|mark| source.marks[mark]);
        let (mut local, mut units) = match mark {
            Some((at, _, units)) if at > line_start && at <= line_end => (at, units),
            _ => (line_start, source.counts(line_start).1),
        };
        for c in source.text[local..line_end].chars() {
            if units >= wanted {
                break;
            }

            units += c.len_utf16();
            local += c.len_utf8();
        }

        source.base + local
    }
}

impl Diagnostic {
    fn new(
        level: Level,
        message: impl Into<String>,
        span: Range<usize>,
        label: impl Into<String>,
    ) -> Self {
        Self {
            level,
            message: message.into(),
            span,
            label: label.into(),
            notes: Vec::new(),
        }
    }

    pub fn error(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self::new(Level::Error, message, span, label)
    }

    pub fn warning(
        message: impl Into<String>,
        span: Range<usize>,
        label: impl Into<String>,
    ) -> Self {
        Self::new(Level::Warning, message, span, label)
    }

    pub fn information(
        message: impl Into<String>,
        span: Range<usize>,
        label: impl Into<String>,
    ) -> Self {
        Self::new(Level::Information, message, span, label)
    }

    pub fn hint(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self::new(Level::Hint, message, span, label)
    }

    pub fn note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    pub fn is_error(&self) -> bool {
        self.level == Level::Error
    }

    pub fn render(&self, map: &SourceMap) -> String {
        let level = match self.level {
            Level::Error => "error",
            Level::Warning => "warning",
            Level::Information => "information",
            Level::Hint => "hint",
        };

        // Nothing was loaded yet, for example when the root file cannot be read.
        let Some(file) = map.locate(self.span.start) else {
            return format!("{level}: {}\n\n", self.message);
        };

        let text = file.text.as_str();
        let start = (self.span.start - file.base).min(text.len());
        let (line_index, line_start) = file.line_at(start);
        let line_end = file.line_end(line_index);
        // A place on the line break of a line is shown at its end.
        let start = start.min(line_end);
        let end = self
            .span
            .end
            .saturating_sub(file.base)
            .min(line_end)
            .max(start);
        let line_number = line_index + 1;
        let column = file.columns(line_start, start).0 + 1;
        // A long line is shown around the span, so a story written on one line does not print all of it for every message.
        let shown_start = chars_before(text, line_start, start, AROUND);
        let end = chars_after(text, start, end, 2 * AROUND);
        let shown_end = chars_after(text, end, line_end, AROUND);
        let (opening, closing) = (
            if shown_start > line_start { "..." } else { "" },
            if shown_end < line_end { "..." } else { "" },
        );
        let padding = opening.len() + display_width(&text[shown_start..start]);
        let carets = display_width(&text[start..end]).max(1);
        let gutter = " ".repeat(line_number.to_string().len());

        let mut out = format!(
            "{level}: {}\n{gutter}--> {}:{line_number}:{column}\n{gutter} |\n",
            self.message,
            file.path.display()
        );
        out += &format!(
            "{line_number} | {opening}{}{closing}\n",
            text[shown_start..shown_end].replace('\t', "    ")
        );
        out += &format!(
            "{gutter} | {}{} {}\n",
            " ".repeat(padding),
            "^".repeat(carets),
            self.label
        );
        for note in &self.notes {
            out += &format!("{gutter} = {note}\n");
        }

        out + "\n"
    }
}

// How many characters of a long line are shown on each side of a span, and of the span itself twice as many.
const AROUND: usize = 80;

// Where the last `count` characters of `text[from..to]` start.
fn chars_before(text: &str, from: usize, to: usize, count: usize) -> usize {
    text[from..to]
        .char_indices()
        .rev()
        .nth(count.saturating_sub(1))
        .map_or(from, |(at, _)| from + at)
}

// Where the first `count` characters of `text[from..to]` end.
fn chars_after(text: &str, from: usize, to: usize, count: usize) -> usize {
    text[from..to]
        .char_indices()
        .nth(count)
        .map_or(to, |(at, _)| from + at)
}

// Terminal columns, so carets line up under wide Hangul characters.
fn display_width(text: &str) -> usize {
    text.chars()
        .map(|c| if c == '\t' { 4 } else { c.width().unwrap_or(0) })
        .sum()
}
