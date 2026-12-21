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
}

// All loaded files; each file owns the offsets [base, base + length].
#[derive(Default)]
pub struct SourceMap {
    pub files: Vec<Source>,
}

impl SourceMap {
    pub fn add(&mut self, path: &Path, text: impl Into<String>) -> usize {
        let base = self.files.last().map_or(0, |file| file.base + file.text.len() + 1);
        self.files.push(Source { path: path.to_path_buf(), text: text.into(), base });
        base
    }

    pub fn file_of(&self, offset: usize) -> Option<usize> {
        self.files.iter().rposition(|file| file.base <= offset).or(if self.files.is_empty() { None } else { Some(0) })
    }

    fn locate(&self, offset: usize) -> Option<&Source> {
        self.file_of(offset).map(|i| &self.files[i])
    }

    // File index, zero-based line and UTF-16 column, as the Language Server Protocol counts them.
    pub fn position(&self, offset: usize) -> Option<(usize, u32, u32)> {
        let index = self.file_of(offset)?;
        let file = &self.files[index];
        let local = offset.saturating_sub(file.base).min(file.text.len());
        let line_start = file.text[..local].rfind('\n').map_or(0, |i| i + 1);
        let line = file.text[..local].matches('\n').count();
        let column = file.text[line_start..local].encode_utf16().count();
        Some((index, line as u32, column as u32))
    }

    // Inverse of `position`; past the end of a line it clamps to the line end.
    pub fn offset(&self, file: usize, line: u32, character: u32) -> usize {
        let source = &self.files[file];
        let text = source.text.as_str();
        let line_start = if line == 0 { 0 } else { text.match_indices('\n').nth(line as usize - 1).map_or(text.len(), |(i, _)| i + 1) };
        let mut units = 0;
        let mut local = line_start;
        for c in text[line_start..].chars() {
            if c == '\n' || units >= character as usize {
                break;
            }

            units += c.len_utf16();
            local += c.len_utf8();
        }

        source.base + local
    }
}

impl Diagnostic {
    fn new(level: Level, message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self { level, message: message.into(), span, label: label.into(), notes: Vec::new() }
    }

    pub fn error(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self::new(Level::Error, message, span, label)
    }

    pub fn warning(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self::new(Level::Warning, message, span, label)
    }

    pub fn information(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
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
        let line_start = text[..start].rfind('\n').map_or(0, |i| i + 1);
        let line_end = text[start..].find('\n').map_or(text.len(), |i| start + i);
        let line = text[line_start..line_end].trim_end_matches('\r');
        let end = self.span.end.saturating_sub(file.base).min(line_start + line.len()).max(start);
        let line_number = text[..start].matches('\n').count() + 1;
        let column = text[line_start..start].chars().count() + 1;
        let padding = display_width(&text[line_start..start]);
        let carets = display_width(&text[start..end]).max(1);
        let gutter = " ".repeat(line_number.to_string().len());

        let mut out = format!("{level}: {}\n{gutter}--> {}:{line_number}:{column}\n{gutter} |\n", self.message, file.path.display());
        out += &format!("{line_number} | {}\n", line.replace('\t', "    "));
        out += &format!("{gutter} | {}{} {}\n", " ".repeat(padding), "^".repeat(carets), self.label);
        for note in &self.notes {
            out += &format!("{gutter} = {note}\n");
        }

        out + "\n"
    }
}

// Terminal columns, so carets line up under wide Hangul characters.
fn display_width(text: &str) -> usize {
    text.chars().map(|c| if c == '\t' { 4 } else { c.width().unwrap_or(0) }).sum()
}
