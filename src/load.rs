use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};

use crate::diagnostic::{Diagnostic, SourceMap};
use crate::syntax::{self, Item, ItemKind, MATH, Span, Tree};
use crate::{lexer, parse};

// One file: its name is the name of the module.
pub struct Module {
    pub name: String,
    // Where its text starts in the shared offset space.
    pub base: usize,
    pub items: Vec<Item>,
    // Each `import` with the module it names.
    pub uses: Vec<(syntax::Path, usize)>,
}

// Everything read from one root file and the files it uses.
pub struct Loaded {
    // In the order of the files in the source map, so the root is the first.
    pub modules: Vec<Module>,
    // The same with every module after the ones it uses, so the root is the last.
    pub order: Vec<usize>,
    pub tree: Tree,
    pub keywords: Vec<Span>,
}

impl Loaded {
    // The items of used modules come before those of the module that uses them.
    pub fn items(&self) -> impl Iterator<Item = &Item> {
        self.order.iter().flat_map(|&module| &self.modules[module].items)
    }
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

// Reads a root file and every file it uses, directly or through another; files may use each other.
pub fn load(root: &Path, map: &mut SourceMap, files: &dyn Files) -> Result<Loaded, Diagnostic> {
    let mut loaded = Loaded { modules: Vec::new(), order: Vec::new(), tree: Tree::default(), keywords: Vec::new() };
    let mut known: HashMap<PathBuf, usize> = HashMap::new();
    // The files on the way from the root, each with the `import` declarations that are left.
    let mut open: Vec<(usize, std::vec::IntoIter<(syntax::Path, PathBuf)>)> = Vec::new();
    let mut next: Option<(PathBuf, Option<(usize, syntax::Path)>)> = Some((root.to_path_buf(), None));
    let folder = folder_of(root);
    loop {
        if let Some((path, by)) = next.take() {
            let canonical = files.canonical(&path);
            let found = known.get(&canonical).copied();
            let module = found.unwrap_or(loaded.modules.len());
            let mut span = 0..0;
            if let Some((user, import)) = by {
                span = import.span();
                if user == module {
                    return Err(Diagnostic::error(format!("`{}` uses itself", import.name.text), span, "here"));
                }

                let uses = &mut loaded.modules[user].uses;
                if !uses.iter().any(|(_, known)| *known == module) {
                    uses.push((import, module));
                }
            }

            if found.is_none() {
                let raw = files.read(&path).map_err(|error| {
                    let unread = Diagnostic::error(format!("cannot read `{}`: {error}", path.display()), span.clone(), "here");
                    // Only an `import` has a place in a file.
                    if span.is_empty() {
                        return unread;
                    }

                    let start = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
                    unread.note(format!("an `import` starts at the folder of the file that is checked, `{}`", start.display()))
                })?;
                known.insert(canonical, module);
                let text = without_mark(&raw).to_string();
                let base = map.add(&path, text.clone());
                let (items, keywords) = parse::parse(lexer::tokenize(&text, base)?, &mut loaded.tree)?;
                loaded.keywords.extend(keywords);
                if let Some(import) = imports(&items).find(|import| import.name.text == MATH) {
                    return Err(Diagnostic::error("`math` is the built-in module, so no file can have its name", import.span(), "rename the file"));
                }

                let used: Vec<(syntax::Path, PathBuf)> = imports(&items).map(|import| (import.clone(), folder.join(file_of(import)))).collect();
                let name = path.file_stem().map(|name| name.to_string_lossy().to_string()).unwrap_or_default();
                loaded.modules.push(Module { name, base, items, uses: Vec::new() });
                open.push((module, used.into_iter()));
            }
        }

        let Some((module, used)) = open.last_mut() else {
            return Ok(loaded);
        };

        match used.next() {
            Some((import, path)) => next = Some((path, Some((*module, import)))),
            None => {
                loaded.order.push(*module);
                open.pop();
            }
        }
    }
}

// The files it uses, so without the built-in `import math;`.
fn imports(items: &[Item]) -> impl Iterator<Item = &syntax::Path> {
    items.iter().filter_map(|item| if let ItemKind::Import(path) = &item.kind { Some(path) } else { None }).filter(|path| path.alone() != Some(MATH))
}

// Every path in a story starts here, whichever file it is written in.
pub fn folder_of(root: &Path) -> &Path {
    root.parent().unwrap_or(Path::new("."))
}

// `import a.b;` names `a/b.tap` in the folder of the root file.
fn file_of(import: &syntax::Path) -> PathBuf {
    let mut path: PathBuf = import.around.iter().map(|name| &name.text).collect();
    path.push(format!("{}.tap", import.name.text));
    path
}

// What one file alone says about how it belongs to others.
#[derive(Default)]
pub struct Outline {
    // From the folder of the root file.
    pub uses: Vec<PathBuf>,
    // It has a `start`, so a story begins here.
    pub starts: bool,
}

// Empty if the file does not parse.
pub fn outline(text: &str) -> Outline {
    let Ok(tokens) = lexer::tokenize(without_mark(text), 0) else {
        return Outline::default();
    };

    let Ok((items, _)) = parse::parse(tokens, &mut Tree::default()) else {
        return Outline::default();
    };

    Outline { uses: imports(&items).map(file_of).collect(), starts: items.iter().any(|item| matches!(item.kind, ItemKind::Start(_))) }
}
