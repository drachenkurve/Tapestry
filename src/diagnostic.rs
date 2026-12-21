use std::ops::Range;

use unicode_width::UnicodeWidthChar;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Level {
    Error,
    Warning,
}

// One compiler-style message pointing at a span in the shared offset space of a SourceMap.
#[derive(Debug)]
pub struct Diagnostic {
    pub level: Level,
    pub message: String,
    pub span: Range<usize>,
    pub label: String,
    pub notes: Vec<String>,
}

pub struct Source {
    pub path: String,
    pub text: String,
    pub base: usize,
}

// All loaded files; each file owns the offsets [base, base + length].
#[derive(Default)]
pub struct SourceMap {
    pub files: Vec<Source>,
}

impl SourceMap {
    pub fn add(&mut self, path: impl Into<String>, text: impl Into<String>) -> usize {
        let base = self.files.last().map_or(0, |file| file.base + file.text.len() + 1);
        self.files.push(Source { path: path.into(), text: text.into(), base });
        base
    }

    fn locate(&self, position: usize) -> Option<&Source> {
        self.files.iter().rev().find(|file| file.base <= position).or(self.files.first())
    }
}

impl Diagnostic {
    pub fn error(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self { level: Level::Error, message: message.into(), span, label: label.into(), notes: Vec::new() }
    }

    pub fn warning(message: impl Into<String>, span: Range<usize>, label: impl Into<String>) -> Self {
        Self { level: Level::Warning, message: message.into(), span, label: label.into(), notes: Vec::new() }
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

        let mut out = format!("{level}: {}\n{gutter}--> {}:{line_number}:{column}\n{gutter} |\n", self.message, file.path);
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
