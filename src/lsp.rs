use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

use crossbeam_channel::{Sender, select, unbounded};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types as lsp;
use serde::de::DeserializeOwned;
use serde_json::Value;

use crate::check;
use crate::diagnostic::{Diagnostic, Level, SourceMap};
use crate::ground;
use crate::index::Index;
use crate::lexer::{self, Token, TokenKind};
use crate::load::{self, Files as _, Loaded, Outline};
use crate::memory;
use crate::model::Model;
use crate::names::{Symbol, SymbolKind};
use crate::search;
use crate::syntax::Span;

mod requests;
#[cfg(test)]
mod tests;

pub(crate) use requests::*;

pub const KEYWORDS: [&str; 32] = [
    "import",
    "export",
    "enum",
    "bool",
    "int",
    "const",
    "start",
    "stage",
    "rule",
    "fallback",
    "optional",
    "limit",
    "total",
    "when",
    "clamp",
    "ending",
    "assert",
    "checkpoint",
    "math",
    "fold",
    "if",
    "else",
    "foreach",
    "print",
    "return",
    "true",
    "false",
    "invariably",
    "possibly",
    "inevitably",
    "ends",
    "fires",
];

const TOKEN_TYPES: [&str; 12] = [
    "keyword",
    "type",
    "enumMember",
    "variable",
    "property",
    "function",
    "namespace",
    "method",
    "event",
    "macro",
    "class",
    "parameter",
];

// Bit 0: declaration, bit 1: read only.
const TOKEN_MODIFIERS: [&str; 2] = ["declaration", "readonly"];

// Token type and extra modifier bits for a symbol kind.
fn token_type(kind: SymbolKind) -> (u32, u32) {
    match kind {
        SymbolKind::Enum => (1, 0),
        SymbolKind::Constant => (2, 0),
        SymbolKind::Bool => (3, 0),
        SymbolKind::Variable => (4, 0),
        SymbolKind::Const | SymbolKind::Local => (4, 2),
        SymbolKind::Function => (5, 0),
        SymbolKind::Stage | SymbolKind::Module => (6, 0),
        SymbolKind::Rule => (7, 0),
        SymbolKind::Ending => (8, 0),
        SymbolKind::Assertion => (9, 0),
        SymbolKind::Checkpoint => (10, 0),
        SymbolKind::Parameter => (11, 0),
    }
}

fn outline_kind(kind: SymbolKind) -> lsp::SymbolKind {
    match kind {
        SymbolKind::Enum => lsp::SymbolKind::ENUM,
        SymbolKind::Constant => lsp::SymbolKind::ENUM_MEMBER,
        SymbolKind::Bool => lsp::SymbolKind::BOOLEAN,
        SymbolKind::Variable => lsp::SymbolKind::NUMBER,
        SymbolKind::Const | SymbolKind::Local => lsp::SymbolKind::CONSTANT,
        SymbolKind::Function => lsp::SymbolKind::FUNCTION,
        SymbolKind::Stage => lsp::SymbolKind::NAMESPACE,
        SymbolKind::Rule => lsp::SymbolKind::METHOD,
        SymbolKind::Ending => lsp::SymbolKind::EVENT,
        SymbolKind::Assertion => lsp::SymbolKind::CONSTANT,
        SymbolKind::Checkpoint => lsp::SymbolKind::OBJECT,
        SymbolKind::Parameter => lsp::SymbolKind::VARIABLE,
        SymbolKind::Module => lsp::SymbolKind::MODULE,
    }
}

fn completion_kind(kind: SymbolKind) -> lsp::CompletionItemKind {
    match kind {
        SymbolKind::Enum => lsp::CompletionItemKind::ENUM,
        SymbolKind::Constant => lsp::CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Bool | SymbolKind::Parameter => lsp::CompletionItemKind::VARIABLE,
        SymbolKind::Variable => lsp::CompletionItemKind::FIELD,
        SymbolKind::Const | SymbolKind::Local => lsp::CompletionItemKind::CONSTANT,
        SymbolKind::Function => lsp::CompletionItemKind::FUNCTION,
        SymbolKind::Stage | SymbolKind::Module => lsp::CompletionItemKind::MODULE,
        SymbolKind::Rule => lsp::CompletionItemKind::METHOD,
        SymbolKind::Ending | SymbolKind::Assertion | SymbolKind::Checkpoint => {
            lsp::CompletionItemKind::EVENT
        }
    }
}

// Work on another thread, which is called off when nobody holds this any more.
struct Work(Arc<AtomicBool>);

impl Drop for Work {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Relaxed);
    }
}

// One root file with every file it uses, as last analyzed.
struct Analysis {
    // Tells it from the analyses before it.
    number: u64,
    root: PathBuf,
    map: SourceMap,
    // None when the root file could not be read.
    index: Option<Arc<Index>>,
    // Whether every file could be read and parsed.
    whole: bool,
    // Whether a file could not be read, so that it may be there by now.
    unread: bool,
    diagnostics: Vec<Diagnostic>,
    // What is left to ground, until a thread takes it.
    loaded: Option<Loaded>,
    grounding: Option<Work>,
    // None until it is grounded, when there are errors or no `start`, and once it was searched.
    model: Option<Arc<Model>>,
    // Whether its search ran short of memory beside others, and gets all of it next.
    alone: bool,
}

// The files a story was read from, with their text.
type Sources = Vec<(PathBuf, String)>;

impl Analysis {
    fn new(number: u64, root: PathBuf, files: &Files) -> Self {
        let mut map = SourceMap::default();
        let (index, diagnostics, loaded, unread) = match load::load(&root, &mut map, files) {
            Err(diagnostic) => (None, vec![diagnostic], None, true),
            Ok(mut loaded) => {
                let (index, errors) = (
                    Some(Arc::new(Index::new(&loaded))),
                    std::mem::take(&mut loaded.errors),
                );
                let (whole, unread) = (errors.is_empty(), loaded.unread);
                (index, errors, whole.then_some(loaded), unread)
            }
        };

        Analysis {
            number,
            root,
            map,
            index,
            whole: loaded.is_some(),
            unread,
            diagnostics,
            loaded,
            grounding: None,
            model: None,
            alone: false,
        }
    }

    // Whether all its mistakes are known.
    fn is_grounded(&self) -> bool {
        self.loaded.is_none() && self.grounding.is_none()
    }

    fn sources(&self) -> Sources {
        self.map
            .files
            .iter()
            .map(|f| (f.path.clone(), f.text.clone()))
            .collect()
    }

    fn is_from(&self, sources: &Sources) -> bool {
        self.map.files.len() == sources.len()
            && self
                .map
                .files
                .iter()
                .zip(sources)
                .all(|(f, (path, text))| f.path == *path && f.text == *text)
    }

    // Whether another analysis would find the same; a file that was missing could be there by now.
    fn is_current(&self, files: &Files) -> bool {
        !self.unread
            && self.map.files.iter().all(|f| {
                files
                    .with(&f.path, |text| load::without_mark(text) == f.text)
                    .unwrap_or(false)
            })
    }
}

// Every file the server read, so that a key press reads none from the disk.
#[derive(Default)]
struct Files {
    // Unsaved editor text wins over the file on disk.
    open: HashMap<PathBuf, String>,
    disk: Mutex<HashMap<PathBuf, String>>,
    names: Mutex<HashMap<PathBuf, PathBuf>>,
}

fn lock<T>(shared: &Mutex<T>) -> MutexGuard<'_, T> {
    shared.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Files {
    fn with<T>(&self, path: &Path, look: impl FnOnce(&str) -> T) -> std::io::Result<T> {
        let name = self.canonical(path);
        if let Some(text) = self.open.get(&name) {
            return Ok(look(text));
        }

        if let Some(text) = lock(&self.disk).get(&name) {
            return Ok(look(text));
        }

        let text = load::Disk.read(path)?;
        let result = look(&text);
        lock(&self.disk).insert(name, text);
        Ok(result)
    }

    // Forgets what is on the disk, to read it again.
    fn forget(&self) {
        lock(&self.disk).clear();
        lock(&self.names).clear();
    }
}

impl load::Files for Files {
    fn read(&self, path: &Path) -> std::io::Result<String> {
        self.with(path, str::to_string)
    }

    fn canonical(&self, path: &Path) -> PathBuf {
        if let Some(name) = lock(&self.names).get(path) {
            return name.clone();
        }

        let name = normalize(path);
        lock(&self.names).insert(path.to_path_buf(), name.clone());
        name
    }
}

// The files as they would read with some of them changed, by their canonical path.
struct Changed<'f> {
    files: &'f Files,
    texts: HashMap<PathBuf, String>,
}

impl load::Files for Changed<'_> {
    fn read(&self, path: &Path) -> std::io::Result<String> {
        match self.texts.get(&self.files.canonical(path)) {
            Some(text) => Ok(text.clone()),
            None => self.files.read(path),
        }
    }

    fn canonical(&self, path: &Path) -> PathBuf {
        self.files.canonical(path)
    }
}

// Searches take turns, a batch each, because each uses every processor: a small story is done soon, however large the others are.
#[derive(Default)]
struct Turns {
    // The next number to give out, and the one whose turn it is.
    numbers: Mutex<(u64, u64)>,
    changed: Condvar,
}

impl Turns {
    fn take(&self) {
        let mut numbers = lock(&self.numbers);
        let mine = numbers.0;
        numbers.0 += 1;
        while numbers.1 != mine {
            numbers = self
                .changed
                .wait(numbers)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn give(&self) {
        lock(&self.numbers).1 += 1;
        self.changed.notify_all();
    }
}

// A search on a thread of its own.
struct Running {
    number: u64,
    root: PathBuf,
    sources: Sources,
    // Whether it had to share the memory with another search.
    beside: bool,
    _work: Work,
}

// What another thread is done with.
enum Event {
    // The number of an analysis, and its story or its mistakes.
    Grounded(u64, Result<Option<Arc<Model>>, Vec<Diagnostic>>),
    // The number of a search, and what it found and whether it saw everything, or None if it was called off.
    Searched(u64, Option<(Vec<Diagnostic>, bool)>),
}

// What has to be done before the next answer.
#[derive(Default)]
struct Pending {
    // Look for new, changed and deleted files.
    files: bool,
    analysis: bool,
    search: bool,
    // Only send what a search found.
    publish: bool,
}

struct Server {
    folders: Vec<PathBuf>,
    files: Files,
    // Every `.tap` file in the folders.
    on_disk: Vec<PathBuf>,
    // What each file uses, with the text that says so.
    outlines: HashMap<PathBuf, (String, Outline)>,
    analyses: Vec<Analysis>,
    // How many analyses there were.
    analyzed: u64,
    // The last full search of each root, with the files it was made from.
    checked: HashMap<PathBuf, (Sources, Vec<Diagnostic>)>,
    // The files of each story as they were saved, until they are searched.
    unsearched: HashMap<PathBuf, Sources>,
    running: Vec<Running>,
    // How many searches there were.
    searched: u64,
    turns: Arc<Turns>,
    events: Sender<Event>,
    pending: Pending,
    // What the editor was told about each file.
    published: HashMap<PathBuf, Vec<lsp::Diagnostic>>,
}

pub fn serve() -> Result<(), Box<dyn Error + Sync + Send>> {
    let (connection, io_threads) = Connection::stdio();
    run(&connection)?;

    // The writer thread ends only when its channel closes, so the connection must go before the join.
    drop(connection);
    io_threads.join()?;
    Ok(())
}

pub fn run(connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
    let legend = lsp::SemanticTokensLegend {
        token_types: TOKEN_TYPES
            .iter()
            .map(|t| lsp::SemanticTokenType::new(t))
            .collect(),
        token_modifiers: TOKEN_MODIFIERS
            .iter()
            .map(|m| lsp::SemanticTokenModifier::new(m))
            .collect(),
    };

    let capabilities = lsp::ServerCapabilities {
        position_encoding: Some(lsp::PositionEncodingKind::UTF16),
        text_document_sync: Some(lsp::TextDocumentSyncCapability::Options(
            lsp::TextDocumentSyncOptions {
                open_close: Some(true),
                change: Some(lsp::TextDocumentSyncKind::FULL),
                save: Some(lsp::TextDocumentSyncSaveOptions::Supported(true)),
                ..Default::default()
            },
        )),
        hover_provider: Some(lsp::HoverProviderCapability::Simple(true)),
        definition_provider: Some(lsp::OneOf::Left(true)),
        references_provider: Some(lsp::OneOf::Left(true)),
        rename_provider: Some(lsp::OneOf::Left(true)),
        document_symbol_provider: Some(lsp::OneOf::Left(true)),
        completion_provider: Some(lsp::CompletionOptions::default()),
        semantic_tokens_provider: Some(
            lsp::SemanticTokensServerCapabilities::SemanticTokensOptions(
                lsp::SemanticTokensOptions {
                    legend,
                    full: Some(lsp::SemanticTokensFullOptions::Bool(true)),
                    ..Default::default()
                },
            ),
        ),
        ..Default::default()
    };

    let parameters: lsp::InitializeParams =
        serde_json::from_value(connection.initialize(serde_json::to_value(capabilities)?)?)?;
    #[allow(deprecated)]
    let folders: Vec<lsp::Uri> = match parameters.workspace_folders {
        Some(folders) => folders.into_iter().map(|f| f.uri).collect(),
        None => parameters.root_uri.into_iter().collect(),
    };

    // The connection hands over one message at a time, so read ahead to know whether another one waits.
    let (ahead, messages) = unbounded();
    let receiver = connection.receiver.clone();
    std::thread::Builder::new().spawn(move || {
        for message in receiver {
            // `handle_shutdown` takes what follows a shutdown from the connection itself.
            let last =
                matches!(&message, Message::Request(request) if request.method == "shutdown");
            if ahead.send(message).is_err() || last {
                break;
            }
        }
    })?;

    let (sender, events) = unbounded();
    let mut server = Server::new(
        folders
            .iter()
            .filter_map(path_of)
            .map(|folder| normalize(&folder))
            .collect(),
        sender,
    );
    server.settle(connection)?;

    loop {
        // Whatever came by now is handled together.
        if server.pending.publish && messages.is_empty() && events.is_empty() {
            server.settle(connection)?;
        }

        select! {
            recv(messages) -> message => match message {
                Ok(Message::Request(request)) => {
                    if request.method == "shutdown" {
                        server.call_off();
                    }

                    if connection.handle_shutdown(&request)? {
                        break;
                    }

                    // An answer has to fit the text the editor has now, but only the story it comes from has to be analyzed for it.
                    server.settle_for(connection, wanted(&request))?;
                    let response = server.respond(request);
                    connection.sender.send(Message::Response(response))?;
                }
                Ok(Message::Notification(notification)) => server.notify(notification),
                Ok(Message::Response(_)) => {}
                Err(_) => break,
            },
            recv(events) -> event => server.finish(event?),
        }
    }

    server.call_off();
    Ok(())
}

// The file a request is about, if it is about one file; references and renames reach into every story.
fn wanted(request: &Request) -> Option<PathBuf> {
    let one_file = [
        "textDocument/hover",
        "textDocument/definition",
        "textDocument/documentSymbol",
        "textDocument/completion",
        "textDocument/semanticTokens/full",
    ];
    if !one_file.contains(&request.method.as_str()) {
        return None;
    }

    let uri = request.params.get("textDocument")?.get("uri")?.as_str()?;
    path_of(&lsp::Uri::from_str(uri).ok()?)
}

// `file:///d%3A/x/y.tap` to `d:/x/y.tap`.
fn path_of(uri: &lsp::Uri) -> Option<PathBuf> {
    let text = uri.as_str().strip_prefix("file://")?;
    let mut bytes = Vec::new();
    let raw = text.as_bytes();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'%'
            && let Some(digits) = text.get(i + 1..i + 3)
            && let Ok(byte) = u8::from_str_radix(digits, 16)
        {
            bytes.push(byte);
            i += 3;
            continue;
        }

        bytes.push(raw[i]);
        i += 1;
    }

    let decoded = String::from_utf8(bytes).ok()?;
    let windows_drive =
        decoded.len() > 2 && decoded.starts_with('/') && decoded.as_bytes()[2] == b':';
    let path = if windows_drive {
        &decoded[1..]
    } else {
        &decoded[..]
    };
    Some(PathBuf::from(path))
}

// The same file always gets the same name.
fn normalize(path: &Path) -> PathBuf {
    let canonical = load::Disk.canonical(path);
    let text = canonical.to_string_lossy();
    PathBuf::from(text.strip_prefix(r"\\?\").unwrap_or(&text).to_string())
}

fn uri_of(path: &Path) -> lsp::Uri {
    let text = path.to_string_lossy().replace('\\', "/");
    let mut out = String::from(if text.starts_with('/') {
        "file://"
    } else {
        "file:///"
    });
    for byte in text.bytes() {
        let keep = byte.is_ascii_alphanumeric() || b"-._~/".contains(&byte);
        if keep {
            out.push(byte as char);
        } else {
            out += &format!("%{byte:02X}");
        }
    }

    lsp::Uri::from_str(&out).expect("percent-encoded file path is a valid uri")
}

fn json(value: impl serde::Serialize) -> Value {
    serde_json::to_value(value).unwrap_or(Value::Null)
}

fn parameters<T: DeserializeOwned>(value: Value) -> Option<T> {
    serde_json::from_value(value).ok()
}

impl Server {
    fn new(folders: Vec<PathBuf>, events: Sender<Event>) -> Self {
        Server {
            folders,
            files: Files::default(),
            on_disk: Vec::new(),
            outlines: HashMap::new(),
            analyses: Vec::new(),
            analyzed: 0,
            checked: HashMap::new(),
            unsearched: HashMap::new(),
            running: Vec::new(),
            searched: 0,
            turns: Arc::default(),
            events,
            pending: Pending {
                files: true,
                analysis: true,
                search: true,
                publish: true,
            },
            published: HashMap::new(),
        }
    }

    fn files(&self) -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = self
            .files
            .open
            .keys()
            .chain(&self.on_disk)
            .cloned()
            .collect();
        out.sort();
        out.dedup();
        out
    }

    // Does everything that was put off.
    fn settle(&mut self, connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
        self.settle_for(connection, None)
    }

    // The same, but if a file is wanted, only the story that answers about it is analyzed now; the rest waits until nothing else does.
    fn settle_for(
        &mut self,
        connection: &Connection,
        wanted: Option<PathBuf>,
    ) -> Result<(), Box<dyn Error + Sync + Send>> {
        let pending = std::mem::take(&mut self.pending);
        if pending.files {
            self.files.forget();
            self.on_disk.clear();
            for folder in &self.folders {
                collect_tap_files(folder, &mut self.on_disk);
            }
        }

        if pending.analysis {
            self.analyze(wanted.as_deref());
            // A story that waits is searched later only if a save asked for it now.
            if self.pending.analysis {
                self.pending.search |= pending.search;
            }

            // Nobody waits for a story that is gone.
            self.running
                .retain(|running| self.analyses.iter().any(|a| a.root == running.root));
            self.ground_changed();
        }

        if pending.search {
            self.plan_searches();
        }

        self.search_next();
        if pending.publish {
            self.publish(connection)?;
        }

        Ok(())
    }

    // Analyzes the stories whose files are not as they were.
    // With a wanted file, only the story `locate` would answer from is analyzed; the others keep what they had and wait.
    fn analyze(&mut self, wanted: Option<&Path>) {
        let files = self.files();
        let mut before = std::mem::take(&mut self.outlines);
        for file in &files {
            let known = before.remove(file);
            let read = self.files.with(file, |text| match known {
                Some((same, outline)) if same == text => (same, outline),
                _ => (text.to_string(), load::outline(text)),
            });
            if let Ok(read) = read {
                self.outlines.insert(file.clone(), read);
            }
        }

        // A story begins in each file with a `start`; the files that no story uses are looked at on their own.
        // Those nearest the top come first, because the ones below may be written to be used from there.
        let starts = |file: &PathBuf| {
            self.outlines
                .get(file)
                .is_some_and(|(_, outline)| outline.starts)
        };
        let (mut roots, mut rest): (Vec<PathBuf>, Vec<PathBuf>) =
            files.into_iter().partition(starts);
        rest.sort_by_key(|file| file.components().count());
        let stories = roots.len();
        let mut reached = HashSet::new();
        // For each folder, the first story from there that holds each file.
        // The files a story before it holds hold all they use from that folder too, so each file is walked once for each folder.
        let mut first_from: HashMap<PathBuf, HashMap<PathBuf, usize>> = HashMap::new();
        for (i, root) in std::mem::take(&mut roots)
            .into_iter()
            .chain(rest)
            .enumerate()
        {
            if i >= stories && reached.contains(&root) {
                continue;
            }

            let folder = load::folder_of(&root);
            let first = first_from.entry(folder.to_path_buf()).or_default();
            let mut left = vec![root.clone()];
            while let Some(file) = left.pop() {
                if let std::collections::hash_map::Entry::Vacant(entry) = first.entry(file.clone())
                {
                    entry.insert(roots.len());
                    left.extend(
                        self.outlines
                            .get(&file)
                            .iter()
                            .flat_map(|(_, outline)| &outline.uses)
                            .map(|path| self.files.canonical(&folder.join(path))),
                    );
                    reached.insert(file);
                }
            }

            roots.push(root);
        }

        // As `locate` picks: the story rooted at the file, otherwise the first one that holds it.
        let wanted = wanted.map(|file| self.files.canonical(file));
        let answering = wanted.and_then(|file| {
            roots.iter().position(|root| *root == file).or_else(|| {
                first_from
                    .values()
                    .filter_map(|first| first.get(&file))
                    .min()
                    .copied()
            })
        });
        let mut waiting = false;

        let mut before: HashMap<PathBuf, Analysis> = std::mem::take(&mut self.analyses)
            .into_iter()
            .map(|a| (a.root.clone(), a))
            .collect();
        let mut stories: Vec<(PathBuf, Option<Analysis>, bool)> = roots
            .into_iter()
            .enumerate()
            .map(|(i, root)| {
                let old = before.remove(&root);
                let current = old
                    .as_ref()
                    .is_some_and(|analysis| analysis.is_current(&self.files));
                let now = current || answering.is_none_or(|answering| answering == i);
                waiting |= !now;
                // A story that waits keeps what it had, and one that had nothing waits with nothing.
                (
                    root,
                    if current || !now { old } else { None },
                    now && !current,
                )
            })
            .collect();
        let mut changed: Vec<&mut (PathBuf, Option<Analysis>, bool)> = stories
            .iter_mut()
            .filter(|(_, _, changed)| *changed)
            .collect();
        let each = changed.len().div_ceil(search::default_threads()).max(1);
        let mut shares: Vec<&mut [&mut (PathBuf, Option<Analysis>, bool)]> =
            changed.chunks_mut(each).collect();
        search::on_threads(&mut shares, |_, share| {
            for (root, analysis, _) in share.iter_mut().map(|story| &mut **story) {
                *analysis = Some(Analysis::new(0, root.clone(), &self.files));
            }
        });
        for analysis in changed
            .into_iter()
            .filter_map(|(_, analysis, _)| analysis.as_mut())
        {
            self.analyzed += 1;
            analysis.number = self.analyzed;
        }

        self.analyses = stories
            .into_iter()
            .filter_map(|(_, analysis, _)| analysis)
            .collect();
        if waiting {
            self.pending.analysis = true;
            self.pending.publish = true;
        }
    }

    // Grounds the changed stories on other threads, because a large one takes longer than an answer may.
    fn ground_changed(&mut self) {
        let mut work = Vec::new();
        for analysis in &mut self.analyses {
            if let (Some(loaded), Some(index)) = (analysis.loaded.take(), &analysis.index) {
                let stop = Arc::new(AtomicBool::new(false));
                analysis.grounding = Some(Work(stop.clone()));
                work.push((analysis.number, loaded, index.clone(), stop));
            }
        }

        if work.is_empty() {
            return;
        }

        let events = self.events.clone();
        let count = work.len().min(search::default_threads());
        let left = Mutex::new(work.into_iter());
        let ground = Arc::new(move || {
            let mut threads = vec![(); count];
            // The search needs the other half of the memory.
            let room = memory::available() / 2 / count;
            let next = || lock(&left).next();
            search::on_threads(&mut threads, |_, _| {
                while let Some((number, loaded, index, stop)) = next() {
                    let grounded = catch_unwind(AssertUnwindSafe(|| {
                        ground::ground(&loaded, &index, room, &stop)
                    }));
                    // Nobody listens any more once the server ends.
                    let _ = events.send(Event::Grounded(
                        number,
                        grounded
                            .unwrap_or_else(|_| Err(vec![crashed("reading the story")]))
                            .map(|model| model.map(Arc::new)),
                    ));
                }
            });
        });

        // Without a thread to spare, the mistakes are still found.
        let elsewhere = ground.clone();
        if std::thread::Builder::new()
            .spawn(move || elsewhere())
            .is_err()
        {
            ground();
        }
    }

    // Marks the stories whose files are not as they were at their last search.
    fn plan_searches(&mut self) {
        self.checked
            .retain(|root, _| self.analyses.iter().any(|a| a.root == *root));
        let is_checked = |a: &Analysis| {
            self.checked
                .get(&a.root)
                .is_some_and(|(sources, _)| a.is_from(sources))
        };
        // Only a story whose every file is as it is on disk was saved; one with an edit not saved yet waits for its own save.
        let is_saved = |a: &Analysis| {
            a.sources()
                .iter()
                .all(|(path, text)| std::fs::read_to_string(path).is_ok_and(|disk| disk == *text))
        };
        self.unsearched = self
            .analyses
            .iter()
            .filter(|a| !is_checked(a) && is_saved(a))
            .map(|a| (a.root.clone(), a.sources()))
            .collect();
        self.running.retain(|running| {
            self.analyses
                .iter()
                .any(|a| a.root == running.root && a.is_from(&running.sources))
        });
    }

    // Starts every search that waits; those that need all the memory go one by one, after the others.
    fn search_next(&mut self) {
        let is_saved = |a: &Analysis| {
            self.unsearched
                .get(&a.root)
                .is_some_and(|sources| a.is_from(sources))
        };
        let waiting = |a: &&Analysis| {
            a.model.is_some()
                && is_saved(a)
                && !self.running.iter().any(|running| running.root == a.root)
        };
        let mut next: Vec<&Analysis> = self
            .analyses
            .iter()
            .filter(waiting)
            .filter(|a| !a.alone)
            .collect();
        if next.is_empty() && self.running.is_empty() {
            next.extend(self.analyses.iter().find(waiting));
        }

        // One that was called off holds its memory until its thread ends, and each thread holds the turns.
        let beside = next.len() > 1 || Arc::strong_count(&self.turns) > 1;

        if !next.is_empty() {
            self.running
                .iter_mut()
                .for_each(|running| running.beside = true);
        }

        for analysis in next {
            let Some(model) = analysis.model.clone() else {
                continue;
            };

            self.searched += 1;
            let number = self.searched;
            let stop = Arc::new(AtomicBool::new(false));
            let work = Work(stop.clone());
            let (events, turns) = (self.events.clone(), self.turns.clone());
            let search = move || {
                let pass = |_| {
                    turns.give();
                    turns.take();
                    stop.load(Ordering::Relaxed)
                };
                turns.take();
                let found = catch_unwind(AssertUnwindSafe(|| {
                    check::check_until(
                        &model,
                        search::default_threads(),
                        search::STATE_LIMIT,
                        false,
                        &pass,
                    )
                }));
                turns.give();
                drop(turns);
                let found = found.map(|found| {
                    found.map(|(diagnostics, summary)| (diagnostics, summary.complete))
                });
                let _ = events.send(Event::Searched(
                    number,
                    found.unwrap_or_else(|_| Some((vec![crashed("the search")], true))),
                ));
            };

            if std::thread::Builder::new().spawn(search).is_ok() {
                self.running.push(Running {
                    number,
                    root: analysis.root.clone(),
                    sources: analysis.sources(),
                    beside,
                    _work: work,
                });
            }
        }
    }

    // Takes over what another thread did.
    fn finish(&mut self, event: Event) {
        match event {
            Event::Grounded(number, grounded) => {
                if let Some(analysis) = self.analyses.iter_mut().find(|a| a.number == number) {
                    analysis.grounding = None;
                    match grounded {
                        Ok(model) => analysis.model = model,
                        Err(diagnostics) => analysis.diagnostics = diagnostics,
                    }
                }
            }
            Event::Searched(number, found) => {
                let running = self
                    .running
                    .iter()
                    .position(|running| running.number == number)
                    .map(|at| self.running.remove(at));
                if let (Some(running), Some((diagnostics, complete))) = (running, found) {
                    let again = !complete && running.beside;
                    if let Some(analysis) = self
                        .analyses
                        .iter_mut()
                        .find(|a| a.root == running.root && a.is_from(&running.sources))
                    {
                        analysis.alone = again;
                        if !again {
                            analysis.model = None;
                        }
                    }

                    if !again {
                        self.unsearched.remove(&running.root);
                        self.checked
                            .insert(running.root.clone(), (running.sources.clone(), diagnostics));
                    }
                }
            }
        }

        self.pending.publish = true;
    }

    fn call_off(&mut self) {
        self.analyses.clear();
        self.running.clear();
    }

    fn publish(&mut self, connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
        let mut by_file: HashMap<PathBuf, Vec<lsp::Diagnostic>> = HashMap::new();
        for file in self.files() {
            by_file.entry(file).or_default();
        }

        let mut seen = HashSet::new();
        for analysis in &self.analyses {
            // Results of an older version would point at the wrong places.
            let checked = self
                .checked
                .get(&analysis.root)
                .filter(|(sources, _)| analysis.is_from(sources));
            for diagnostic in analysis
                .diagnostics
                .iter()
                .chain(checked.iter().flat_map(|(_, found)| found))
            {
                let (path, range) = match analysis.map.file_of(diagnostic.span.start) {
                    Some(file) if !analysis.map.files.is_empty() => (
                        self.files.canonical(&analysis.map.files[file].path),
                        range_of(&analysis.map, &diagnostic.span),
                    ),
                    _ => (analysis.root.clone(), lsp::Range::default()),
                };

                let mut message = diagnostic.message.clone();
                for note in &diagnostic.notes {
                    message += &format!("\n{note}");
                }

                let severity = match diagnostic.level {
                    Level::Error => lsp::DiagnosticSeverity::ERROR,
                    Level::Warning => lsp::DiagnosticSeverity::WARNING,
                    Level::Information => lsp::DiagnosticSeverity::INFORMATION,
                    Level::Hint => lsp::DiagnosticSeverity::HINT,
                };

                let place = [range.start, range.end].map(|p| (p.line, p.character));
                if seen.insert((path.clone(), place, message.clone())) {
                    by_file.entry(path).or_default().push(lsp::Diagnostic {
                        range,
                        severity: Some(severity),
                        source: Some("tapestry".to_string()),
                        message,
                        ..Default::default()
                    });
                }
            }
        }

        // A file that is gone has nothing to report any more.
        let files: HashSet<PathBuf> = self.files().into_iter().collect();
        for path in self.published.keys().filter(|path| !files.contains(*path)) {
            by_file.entry(path.clone()).or_default();
        }

        // Until its story is grounded, a file keeps what was said about it, instead of losing it for a moment.
        for file in self
            .analyses
            .iter()
            .filter(|a| !a.is_grounded())
            .flat_map(|a| &a.map.files)
        {
            by_file.remove(&self.files.canonical(&file.path));
        }

        for (path, diagnostics) in by_file {
            if self.published.get(&path) == Some(&diagnostics) {
                continue;
            }

            self.published.insert(path.clone(), diagnostics.clone());
            let parameters = lsp::PublishDiagnosticsParams {
                uri: uri_of(&path),
                diagnostics,
                version: None,
            };
            connection
                .sender
                .send(Message::Notification(Notification::new(
                    "textDocument/publishDiagnostics".to_string(),
                    parameters,
                )))?;
        }

        Ok(())
    }

    // Notes what changed; the work waits until the editor asks something or no message is left.
    fn notify(&mut self, notification: Notification) {
        let changed = match notification.method.as_str() {
            "textDocument/didOpen" => {
                parameters::<lsp::DidOpenTextDocumentParams>(notification.params)
                    .map(|p| (p.text_document.uri, Some(p.text_document.text)))
            }
            "textDocument/didChange" => {
                parameters::<lsp::DidChangeTextDocumentParams>(notification.params).and_then(|p| {
                    p.content_changes
                        .into_iter()
                        .last()
                        .map(|change| (p.text_document.uri, Some(change.text)))
                })
            }
            // Closing without saving falls back to the text on disk.
            "textDocument/didClose" => {
                parameters::<lsp::DidCloseTextDocumentParams>(notification.params)
                    .map(|p| (p.text_document.uri, None))
            }
            "textDocument/didSave" | "workspace/didChangeWatchedFiles" => {
                self.pending = Pending {
                    files: true,
                    analysis: true,
                    search: self.pending.search || notification.method == "textDocument/didSave",
                    publish: true,
                };
                return;
            }
            _ => return,
        };

        let Some((path, text)) = changed
            .and_then(|(uri, text)| path_of(&uri).map(|path| (self.files.canonical(&path), text)))
        else {
            return;
        };

        match text {
            Some(text) => self.files.open.insert(path, text),
            None => self.files.open.remove(&path),
        };
        self.pending.files |= notification.method != "textDocument/didChange";
        self.pending.analysis = true;
        self.pending.publish = true;
    }

    fn respond(&self, request: Request) -> Response {
        let id = request.id.clone();
        match self.handle(&request.method, request.params) {
            Ok(value) => Response::new_ok(id, value),
            Err((code, message)) => Response::new_err(id, code as i32, message),
        }
    }

    fn handle(&self, method: &str, params: Value) -> Result<Value, (ErrorCode, String)> {
        let invalid = || {
            (
                ErrorCode::InvalidParams,
                format!("invalid parameters for `{method}`"),
            )
        };
        let value = match method {
            "textDocument/hover" => json(
                self.hover(
                    &parameters::<lsp::HoverParams>(params)
                        .ok_or_else(invalid)?
                        .text_document_position_params,
                ),
            ),
            "textDocument/definition" => json(
                self.definition(
                    &parameters::<lsp::GotoDefinitionParams>(params)
                        .ok_or_else(invalid)?
                        .text_document_position_params,
                ),
            ),
            "textDocument/references" => json(
                self.references(&parameters::<lsp::ReferenceParams>(params).ok_or_else(invalid)?),
            ),
            "textDocument/rename" => {
                let request = parameters::<lsp::RenameParams>(params).ok_or_else(invalid)?;
                json(
                    self.rename(&request)
                        .map_err(|message| (ErrorCode::InvalidParams, message))?,
                )
            }
            "textDocument/documentSymbol" => json(
                self.outline(
                    &parameters::<lsp::DocumentSymbolParams>(params)
                        .ok_or_else(invalid)?
                        .text_document
                        .uri,
                ),
            ),
            "textDocument/completion" => json(
                self.completion(
                    &parameters::<lsp::CompletionParams>(params)
                        .ok_or_else(invalid)?
                        .text_document_position,
                ),
            ),
            "textDocument/semanticTokens/full" => json(
                self.semantic_tokens(
                    &parameters::<lsp::SemanticTokensParams>(params)
                        .ok_or_else(invalid)?
                        .text_document
                        .uri,
                ),
            ),
            _ => {
                return Err((
                    ErrorCode::MethodNotFound,
                    format!("unhandled method `{method}`"),
                ));
            }
        };

        Ok(value)
    }
}

// What the editor shows when a panic ended the work: the same story crashes again, so it stands until the story changes.
fn crashed(work: &str) -> Diagnostic {
    Diagnostic::error(
        format!("internal error: {work} crashed; please report this story"),
        0..0,
        "here",
    )
}

// Every `.tap` file under a folder. A link can lead back up, so each folder is read once.
fn collect_tap_files(folder: &Path, out: &mut Vec<PathBuf>) {
    let mut seen = HashSet::new();
    let mut folders = vec![folder.to_path_buf()];
    while let Some(folder) = folders.pop() {
        if !seen.insert(normalize(&folder)) {
            continue;
        }

        let Ok(entries) = std::fs::read_dir(&folder) else {
            continue;
        };

        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                if !name.starts_with('.') && name != "target" && name != "node_modules" {
                    folders.push(path);
                }

                continue;
            }

            if path.extension().is_some_and(|e| e == "tap") {
                out.push(normalize(&path));
            }
        }
    }
}
