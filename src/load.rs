use std::collections::HashSet;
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
}

// Where files come from: the language server has unsaved editor text too.
pub trait Files {
    fn read(&self, path: &Path) -> io::Result<String>;
    // The one form of all paths to the same file.
    fn canonical(&self, path: &Path) -> PathBuf;
}

pub struct Disk;

impl Files for Disk {
    fn read(&self, path: &Path) -> io::Result<String> {
        std::fs::read_to_string(path)
    }

    // Falls back to the path itself when the file does not exist yet.
    fn canonical(&self, path: &Path) -> PathBuf {
        path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
    }
}

// Notepad saves UTF-8 with a byte order mark.
pub fn without_mark(text: &str) -> &str {
    text.strip_prefix('\u{feff}').unwrap_or(text)
}

// Each `import` is replaced by the items of its file, so declaration order is kept.
pub fn load(root: &Path, map: &mut SourceMap, files: &dyn Files) -> Result<Loaded, Diagnostic> {
    // A file whose items are being taken over, and the ones left.
    struct Open {
        path: PathBuf,
        canonical: PathBuf,
        items: std::vec::IntoIter<Item>,
    }

    let mut loaded = Loaded { items: Vec::new(), tree: Tree::default(), keywords: Vec::new() };
    // Files already spliced in, so a file two others include is read once, and those that are still open.
    let (mut done, mut around) = (HashSet::new(), HashSet::new());
    let mut open: Vec<Open> = Vec::new();
    let mut next = Some((root.to_path_buf(), 0..0));
    loop {
        if let Some((path, at)) = next.take() {
            let canonical = files.canonical(&path);
            if around.contains(&canonical) {
                return Err(Diagnostic::error(format!("`{}` includes itself", path.display()), at, "include cycle"));
            }

            if !done.insert(canonical.clone()) {
                continue;
            }

            let raw = files.read(&path).map_err(|error| Diagnostic::error(format!("cannot read `{}`: {error}", path.display()), at, "here"))?;
            around.insert(canonical.clone());
            let text = without_mark(&raw).to_string();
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
            None => {
                around.remove(&file.canonical);
                open.pop();
            }
        }
    }
}

fn directory_of(path: &Path) -> &Path {
    path.parent().unwrap_or(Path::new("."))
}

// Paths named by `import` in one file, resolved against that file; empty if it does not parse.
pub fn includes(path: &Path, text: &str) -> Vec<PathBuf> {
    let Ok(tokens) = lexer::tokenize(without_mark(text), 0) else {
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
