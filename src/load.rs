use std::io;
use std::path::{Path, PathBuf};

use crate::diagnostic::{Diagnostic, SourceMap};
use crate::parse::{Item, Span, Tree};
use crate::{lexer, parse};

// Everything read from one root file and the files it includes.
pub struct Loaded {
    pub items: Vec<Item>,
    pub tree: Tree,
    pub keywords: Vec<Span>,
    // Files already spliced in, so a file two others include is read once.
    files: Vec<PathBuf>,
}

// `read` returns file text; the language server passes unsaved editor text through it.
// Each `import` is replaced by the items of its file, so declaration order is kept.
pub fn load(root: &Path, map: &mut SourceMap, read: &dyn Fn(&Path) -> io::Result<String>) -> Result<Loaded, Diagnostic> {
    // A file whose items are being taken over, and the ones left.
    struct Open {
        path: PathBuf,
        canonical: PathBuf,
        items: std::vec::IntoIter<Item>,
    }

    let mut loaded = Loaded { items: Vec::new(), tree: Tree::default(), keywords: Vec::new(), files: Vec::new() };
    let mut open: Vec<Open> = Vec::new();
    let mut next = Some((root.to_path_buf(), 0..0));
    loop {
        if let Some((path, at)) = next.take() {
            let canonical = canonical(&path);
            if open.iter().any(|file| file.canonical == canonical) {
                return Err(Diagnostic::error(format!("`{}` includes itself", path.display()), at, "include cycle"));
            }

            if loaded.files.contains(&canonical) {
                continue;
            }

            let raw = read(&path).map_err(|error| Diagnostic::error(format!("cannot read `{}`: {error}", path.display()), at, "here"))?;
            loaded.files.push(canonical.clone());

            // Notepad saves UTF-8 with a byte order mark.
            let text = raw.strip_prefix('\u{feff}').unwrap_or(&raw).to_string();
            let base = map.add(&path, text.clone());
            let (items, keywords) = parse::parse(lexer::tokenize(&text, base)?, &mut loaded.tree)?;
            loaded.keywords.extend(keywords);
            open.push(Open { path, canonical, items: items.into_iter() });
        }

        let Some(file) = open.last_mut() else {
            return Ok(loaded);
        };

        match file.items.next() {
            Some(Item::Import(relative, span)) => next = Some((directory_of(&file.path).join(relative), span)),
            Some(item) => loaded.items.push(item),
            None => drop(open.pop()),
        }
    }
}

fn directory_of(path: &Path) -> &Path {
    path.parent().unwrap_or(Path::new("."))
}

pub fn read_disk(path: &Path) -> io::Result<String> {
    std::fs::read_to_string(path)
}

// Paths named by `import` in one file, resolved against that file; empty if it does not parse.
pub fn includes(path: &Path, text: &str) -> Vec<PathBuf> {
    let Ok(tokens) = lexer::tokenize(text, 0) else {
        return Vec::new();
    };

    let Ok((items, _)) = parse::parse(tokens, &mut Tree::default()) else {
        return Vec::new();
    };

    let directory = directory_of(path);
    items
        .into_iter()
        .filter_map(|item| match item {
            Item::Import(relative, _) => Some(directory.join(relative)),
            _ => None,
        })
        .collect()
}

// Canonical form for comparing paths; falls back to the path itself when the file does not exist yet.
pub fn canonical(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}
