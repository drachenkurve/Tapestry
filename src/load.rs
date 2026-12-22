use std::io;
use std::path::{Path, PathBuf};

use crate::diagnostic::{Diagnostic, SourceMap};
use crate::parse::{Item, NESTING, Span};
use crate::{lexer, parse};

// Everything read from one root file and the files it includes.
pub struct Loaded {
    pub items: Vec<Item>,
    pub keywords: Vec<Span>,
    // Files already spliced in, so a file two others include is read once.
    files: Vec<PathBuf>,
}

// `read` returns file text; the language server passes unsaved editor text through it.
pub fn load(root: &Path, map: &mut SourceMap, read: &dyn Fn(&Path) -> io::Result<String>) -> Result<Loaded, Diagnostic> {
    let mut loaded = Loaded { items: Vec::new(), keywords: Vec::new(), files: Vec::new() };
    load_file(root, None, map, read, &mut Vec::new(), &mut loaded)?;
    Ok(loaded)
}

pub fn read_disk(path: &Path) -> io::Result<String> {
    std::fs::read_to_string(path)
}

// Paths named by `import` in one file, resolved against that file; empty if it does not parse.
pub fn includes(path: &Path, text: &str) -> Vec<PathBuf> {
    let Ok(tokens) = lexer::tokenize(text, 0) else {
        return Vec::new();
    };

    let Ok((items, _)) = parse::parse(tokens) else {
        return Vec::new();
    };

    let directory = path.parent().unwrap_or(Path::new("."));
    items
        .into_iter()
        .filter_map(|item| match item {
            Item::Import(relative, _) => Some(directory.join(relative)),
            _ => None,
        })
        .collect()
}

// Reads one file and splices its `import`s in place, so declaration order is kept.
fn load_file(
    path: &Path,
    from: Option<Span>,
    map: &mut SourceMap,
    read: &dyn Fn(&Path) -> io::Result<String>,
    stack: &mut Vec<PathBuf>,
    loaded: &mut Loaded,
) -> Result<(), Diagnostic> {
    let at = from.unwrap_or(0..0);
    let canonical = canonical(path);
    if stack.contains(&canonical) {
        return Err(Diagnostic::error(format!("`{}` includes itself", path.display()), at, "include cycle"));
    }

    if loaded.files.contains(&canonical) {
        return Ok(());
    }

    if stack.len() == NESTING {
        return Err(Diagnostic::error("imports are nested too deep", at, format!("more than {NESTING} files, each imported by the one before")));
    }

    let raw = read(path).map_err(|error| Diagnostic::error(format!("cannot read `{}`: {error}", path.display()), at.clone(), "here"))?;
    loaded.files.push(canonical.clone());

    // Notepad saves UTF-8 with a byte order mark.
    let text = raw.strip_prefix('\u{feff}').unwrap_or(&raw).to_string();
    let base = map.add(path, text.clone());
    let (items, keywords) = parse::parse(lexer::tokenize(&text, base)?)?;
    loaded.keywords.extend(keywords);
    stack.push(canonical);
    for item in items {
        if let Item::Import(relative, span) = &item {
            let next = path.parent().unwrap_or(Path::new(".")).join(relative);
            load_file(&next, Some(span.clone()), map, read, stack, loaded)?;
        }

        loaded.items.push(item);
    }

    stack.pop();
    Ok(())
}

// Canonical form for comparing paths; falls back to the path itself when the file does not exist yet.
pub fn canonical(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}
