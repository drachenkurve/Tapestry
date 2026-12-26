use std::collections::{HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};

use crate::diagnostic::{Diagnostic, SourceMap};
use crate::parse;
use crate::syntax::{self, BUILT_IN, Item, ItemKind, Span, Tree};

// One file: its name is the name of the module.
pub struct Module {
    pub name: String,
    // The path an `import` names it by, as `common.state`; for the checked file, its name.
    pub path: String,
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
    // What cannot be read; everything else is there.
    pub errors: Vec<Diagnostic>,
    // Whether a used file could not be read, which can be there later with nothing else changed.
    pub unread: bool,
}

impl Loaded {
    // The items of used modules come before those of the module that uses them.
    pub fn items(&self) -> impl Iterator<Item = &Item> {
        self.order
            .iter()
            .flat_map(|&module| &self.modules[module].items)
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
// Only a root file that is not there is an error at once.
pub fn load(root: &Path, map: &mut SourceMap, files: &dyn Files) -> Result<Loaded, Diagnostic> {
    let mut loaded = Loaded {
        modules: Vec::new(),
        order: Vec::new(),
        tree: Tree::default(),
        keywords: Vec::new(),
        errors: Vec::new(),
        unread: false,
    };
    let mut known: HashMap<PathBuf, usize> = HashMap::new();
    // Each module with each one it uses, once however many times it is imported.
    let mut used_by: HashSet<(usize, usize)> = HashSet::new();
    // The files on the way from the root, each with the `import` declarations that are left.
    let mut open: Vec<(usize, std::vec::IntoIter<(syntax::Path, PathBuf)>)> = Vec::new();
    let mut next: Option<(PathBuf, Option<(usize, syntax::Path)>)> =
        Some((root.to_path_buf(), None));
    let folder = folder_of(root);
    loop {
        if let Some((path, by)) = next.take() {
            let canonical = files.canonical(&path);
            let found = known.get(&canonical).copied();
            let module = found.unwrap_or(loaded.modules.len());
            let (mut span, mut uses) = (0..0, None);
            if let Some((user, import)) = by {
                span = import.span();
                if user == module {
                    loaded.errors.push(Diagnostic::error(
                        format!("`{}` uses itself", import.name.text),
                        span,
                        "here",
                    ));
                    continue;
                }

                uses = Some((user, import));
            }

            // The file of an `import` is read first, because it may not be there.
            let raw = if found.is_none() {
                match files.read(&path) {
                    Ok(raw) => Some(raw),
                    Err(error) => {
                        let unread = Diagnostic::error(
                            format!("cannot read `{}`: {error}", path.display()),
                            span,
                            "here",
                        );
                        // Only an `import` has a place in a file.
                        if uses.is_none() {
                            return Err(unread);
                        }

                        let start = if folder.as_os_str().is_empty() {
                            Path::new(".")
                        } else {
                            folder
                        };
                        loaded.unread = true;
                        loaded.errors.push(unread.note(format!(
                            "an `import` starts at the folder of the file that is checked, `{}`",
                            start.display()
                        )));
                        continue;
                    }
                }
            } else {
                None
            };

            let dotted = uses.as_ref().map(|(_, import)| {
                import
                    .around
                    .iter()
                    .chain([&import.name])
                    .map(|name| name.text.as_str())
                    .collect::<Vec<_>>()
                    .join(".")
            });
            if let Some((user, import)) = uses
                && used_by.insert((user, module))
            {
                loaded.modules[user].uses.push((import, module));
            }

            if let Some(raw) = raw {
                known.insert(canonical, module);
                let text = without_mark(&raw).to_string();
                let base = map.add(&path, text.clone());
                let parse::Parsed {
                    items,
                    keywords,
                    errors,
                } = parse::parse(&text, base, &mut loaded.tree);
                loaded.keywords.extend(keywords);
                loaded.errors.extend(errors);
                let (built_in, own): (Vec<&syntax::Path>, Vec<&syntax::Path>) = imports(&items)
                    .partition(|import| BUILT_IN.contains(&import.name.text.as_str()));
                let named = |import: &&syntax::Path| {
                    Diagnostic::error(
                        format!(
                            "`{}` is a built-in module, so no file can have its name",
                            import.name.text
                        ),
                        import.span(),
                        "rename the file",
                    )
                };
                loaded.errors.extend(built_in.iter().map(named));
                let used: Vec<(syntax::Path, PathBuf)> = own
                    .into_iter()
                    .map(|import| (import.clone(), folder.join(file_of(import))))
                    .collect();
                let name = path
                    .file_stem()
                    .map(|name| name.to_string_lossy().to_string())
                    .unwrap_or_default();
                let path = dotted.unwrap_or_else(|| name.clone());
                loaded.modules.push(Module {
                    name,
                    path,
                    base,
                    items,
                    uses: Vec::new(),
                });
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

// The files it uses, so without the built-in `import math;` and `import fold;`.
fn imports(items: &[Item]) -> impl Iterator<Item = &syntax::Path> {
    items
        .iter()
        .filter_map(|item| {
            if let ItemKind::Import(path) = &item.kind {
                Some(path)
            } else {
                None
            }
        })
        .filter(|path| !path.alone().is_some_and(|name| BUILT_IN.contains(&name)))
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

pub fn outline(text: &str) -> Outline {
    let items = parse::parse(without_mark(text), 0, &mut Tree::default()).items;
    Outline {
        uses: imports(&items).map(file_of).collect(),
        starts: items
            .iter()
            .any(|item| matches!(item.kind, ItemKind::Start(_))),
    }
}
