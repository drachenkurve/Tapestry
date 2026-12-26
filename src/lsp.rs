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

pub const KEYWORDS: [&str; 32] = [
    "import", "export", "enum", "bool", "int", "const", "start", "stage", "rule", "fallback", "optional", "limit", "total", "when", "clamp", "ending", "assert",
    "checkpoint", "math", "fold", "if", "else", "foreach", "print", "return", "true", "false", "invariably", "possibly", "inevitably",
    "ends", "fires",
];

const TOKEN_TYPES: [&str; 12] = ["keyword", "type", "enumMember", "variable", "property", "function", "namespace", "method", "event", "macro", "class", "parameter"];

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
        SymbolKind::Ending | SymbolKind::Assertion | SymbolKind::Checkpoint => lsp::CompletionItemKind::EVENT,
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
                let (index, errors) = (Some(Arc::new(Index::new(&loaded))), std::mem::take(&mut loaded.errors));
                let (whole, unread) = (errors.is_empty(), loaded.unread);
                (index, errors, whole.then_some(loaded), unread)
            }
        };

        Analysis { number, root, map, index, whole: loaded.is_some(), unread, diagnostics, loaded, grounding: None, model: None, alone: false }
    }

    // Whether all its mistakes are known.
    fn is_grounded(&self) -> bool {
        self.loaded.is_none() && self.grounding.is_none()
    }

    fn sources(&self) -> Sources {
        self.map.files.iter().map(|f| (f.path.clone(), f.text.clone())).collect()
    }

    fn is_from(&self, sources: &Sources) -> bool {
        self.map.files.len() == sources.len() && self.map.files.iter().zip(sources).all(|(f, (path, text))| f.path == *path && f.text == *text)
    }

    // Whether another analysis would find the same; a file that was missing could be there by now.
    fn is_current(&self, files: &Files) -> bool {
        !self.unread && self.map.files.iter().all(|f| files.with(&f.path, |text| load::without_mark(text) == f.text).unwrap_or(false))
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
            numbers = self.changed.wait(numbers).unwrap_or_else(PoisonError::into_inner);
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
        token_types: TOKEN_TYPES.iter().map(|t| lsp::SemanticTokenType::new(t)).collect(),
        token_modifiers: TOKEN_MODIFIERS.iter().map(|m| lsp::SemanticTokenModifier::new(m)).collect(),
    };

    let capabilities = lsp::ServerCapabilities {
        position_encoding: Some(lsp::PositionEncodingKind::UTF16),
        text_document_sync: Some(lsp::TextDocumentSyncCapability::Options(lsp::TextDocumentSyncOptions {
            open_close: Some(true),
            change: Some(lsp::TextDocumentSyncKind::FULL),
            save: Some(lsp::TextDocumentSyncSaveOptions::Supported(true)),
            ..Default::default()
        })),
        hover_provider: Some(lsp::HoverProviderCapability::Simple(true)),
        definition_provider: Some(lsp::OneOf::Left(true)),
        references_provider: Some(lsp::OneOf::Left(true)),
        rename_provider: Some(lsp::OneOf::Left(true)),
        document_symbol_provider: Some(lsp::OneOf::Left(true)),
        completion_provider: Some(lsp::CompletionOptions::default()),
        semantic_tokens_provider: Some(lsp::SemanticTokensServerCapabilities::SemanticTokensOptions(lsp::SemanticTokensOptions {
            legend,
            full: Some(lsp::SemanticTokensFullOptions::Bool(true)),
            ..Default::default()
        })),
        ..Default::default()
    };

    let parameters: lsp::InitializeParams = serde_json::from_value(connection.initialize(serde_json::to_value(capabilities)?)?)?;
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
            let last = matches!(&message, Message::Request(request) if request.method == "shutdown");
            if ahead.send(message).is_err() || last {
                break;
            }
        }
    })?;

    let (sender, events) = unbounded();
    let mut server = Server::new(folders.iter().filter_map(path_of).map(|folder| normalize(&folder)).collect(), sender);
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
    let one_file = ["textDocument/hover", "textDocument/definition", "textDocument/documentSymbol", "textDocument/completion", "textDocument/semanticTokens/full"];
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
    let windows_drive = decoded.len() > 2 && decoded.starts_with('/') && decoded.as_bytes()[2] == b':';
    let path = if windows_drive { &decoded[1..] } else { &decoded[..] };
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
    let mut out = String::from(if text.starts_with('/') { "file://" } else { "file:///" });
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
            pending: Pending { files: true, analysis: true, search: true, publish: true },
            published: HashMap::new(),
        }
    }

    fn files(&self) -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = self.files.open.keys().chain(&self.on_disk).cloned().collect();
        out.sort();
        out.dedup();
        out
    }

    // Does everything that was put off.
    fn settle(&mut self, connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
        self.settle_for(connection, None)
    }

    // The same, but if a file is wanted, only the story that answers about it is analyzed now; the rest waits until nothing else does.
    fn settle_for(&mut self, connection: &Connection, wanted: Option<PathBuf>) -> Result<(), Box<dyn Error + Sync + Send>> {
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
            self.running.retain(|running| self.analyses.iter().any(|a| a.root == running.root));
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
        let starts = |file: &PathBuf| self.outlines.get(file).is_some_and(|(_, outline)| outline.starts);
        let (mut roots, mut rest): (Vec<PathBuf>, Vec<PathBuf>) = files.into_iter().partition(starts);
        rest.sort_by_key(|file| file.components().count());
        let stories = roots.len();
        let mut reached = HashSet::new();
        // For each folder, the first story from there that holds each file.
        // The files a story before it holds hold all they use from that folder too, so each file is walked once for each folder.
        let mut first_from: HashMap<PathBuf, HashMap<PathBuf, usize>> = HashMap::new();
        for (i, root) in std::mem::take(&mut roots).into_iter().chain(rest).enumerate() {
            if i >= stories && reached.contains(&root) {
                continue;
            }

            let folder = load::folder_of(&root);
            let first = first_from.entry(folder.to_path_buf()).or_default();
            let mut left = vec![root.clone()];
            while let Some(file) = left.pop() {
                if let std::collections::hash_map::Entry::Vacant(entry) = first.entry(file.clone()) {
                    entry.insert(roots.len());
                    left.extend(self.outlines.get(&file).iter().flat_map(|(_, outline)| &outline.uses).map(|path| self.files.canonical(&folder.join(path))));
                    reached.insert(file);
                }
            }

            roots.push(root);
        }

        // As `locate` picks: the story rooted at the file, otherwise the first one that holds it.
        let wanted = wanted.map(|file| self.files.canonical(file));
        let answering = wanted.and_then(|file| roots.iter().position(|root| *root == file).or_else(|| first_from.values().filter_map(|first| first.get(&file)).min().copied()));
        let mut waiting = false;

        let mut before: HashMap<PathBuf, Analysis> = std::mem::take(&mut self.analyses).into_iter().map(|a| (a.root.clone(), a)).collect();
        let mut stories: Vec<(PathBuf, Option<Analysis>, bool)> = roots.into_iter().enumerate().map(|(i, root)| {
            let old = before.remove(&root);
            let current = old.as_ref().is_some_and(|analysis| analysis.is_current(&self.files));
            let now = current || answering.is_none_or(|answering| answering == i);
            waiting |= !now;
            // A story that waits keeps what it had, and one that had nothing waits with nothing.
            (root, if current || !now { old } else { None }, now && !current)
        }).collect();
        let mut changed: Vec<&mut (PathBuf, Option<Analysis>, bool)> = stories.iter_mut().filter(|(_, _, changed)| *changed).collect();
        let each = changed.len().div_ceil(search::default_threads()).max(1);
        let mut shares: Vec<&mut [&mut (PathBuf, Option<Analysis>, bool)]> = changed.chunks_mut(each).collect();
        search::on_threads(&mut shares, |_, share| {
            for (root, analysis, _) in share.iter_mut().map(|story| &mut **story) {
                *analysis = Some(Analysis::new(0, root.clone(), &self.files));
            }
        });
        for analysis in changed.into_iter().filter_map(|(_, analysis, _)| analysis.as_mut()) {
            self.analyzed += 1;
            analysis.number = self.analyzed;
        }

        self.analyses = stories.into_iter().filter_map(|(_, analysis, _)| analysis).collect();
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
                    let grounded = catch_unwind(AssertUnwindSafe(|| ground::ground(&loaded, &index, room, &stop)));
                    // Nobody listens any more once the server ends.
                    let _ = events.send(Event::Grounded(number, grounded.unwrap_or_else(|_| Err(vec![crashed("reading the story")])).map(|model| model.map(Arc::new))));
                }
            });
        });

        // Without a thread to spare, the mistakes are still found.
        let elsewhere = ground.clone();
        if std::thread::Builder::new().spawn(move || elsewhere()).is_err() {
            ground();
        }
    }

    // Marks the stories whose files are not as they were at their last search.
    fn plan_searches(&mut self) {
        self.checked.retain(|root, _| self.analyses.iter().any(|a| a.root == *root));
        let is_checked = |a: &Analysis| self.checked.get(&a.root).is_some_and(|(sources, _)| a.is_from(sources));
        // Only a story whose every file is as it is on disk was saved; one with an edit not saved yet waits for its own save.
        let is_saved = |a: &Analysis| a.sources().iter().all(|(path, text)| std::fs::read_to_string(path).is_ok_and(|disk| disk == *text));
        self.unsearched = self.analyses.iter().filter(|a| !is_checked(a) && is_saved(a)).map(|a| (a.root.clone(), a.sources())).collect();
        self.running.retain(|running| self.analyses.iter().any(|a| a.root == running.root && a.is_from(&running.sources)));
    }

    // Starts every search that waits; those that need all the memory go one by one, after the others.
    fn search_next(&mut self) {
        let is_saved = |a: &Analysis| self.unsearched.get(&a.root).is_some_and(|sources| a.is_from(sources));
        let waiting = |a: &&Analysis| a.model.is_some() && is_saved(a) && !self.running.iter().any(|running| running.root == a.root);
        let mut next: Vec<&Analysis> = self.analyses.iter().filter(waiting).filter(|a| !a.alone).collect();
        if next.is_empty() && self.running.is_empty() {
            next.extend(self.analyses.iter().find(waiting));
        }

        // One that was called off holds its memory until its thread ends, and each thread holds the turns.
        let beside = next.len() > 1 || Arc::strong_count(&self.turns) > 1;

        if !next.is_empty() {
            self.running.iter_mut().for_each(|running| running.beside = true);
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
                let found = catch_unwind(AssertUnwindSafe(|| check::check_until(&model, search::default_threads(), search::STATE_LIMIT, false, &pass)));
                turns.give();
                drop(turns);
                let found = found.map(|found| found.map(|(diagnostics, summary)| (diagnostics, summary.complete)));
                let _ = events.send(Event::Searched(number, found.unwrap_or_else(|_| Some((vec![crashed("the search")], true)))));
            };

            if std::thread::Builder::new().spawn(search).is_ok() {
                self.running.push(Running { number, root: analysis.root.clone(), sources: analysis.sources(), beside, _work: work });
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
                let running = self.running.iter().position(|running| running.number == number).map(|at| self.running.remove(at));
                if let (Some(running), Some((diagnostics, complete))) = (running, found) {
                    let again = !complete && running.beside;
                    if let Some(analysis) = self.analyses.iter_mut().find(|a| a.root == running.root && a.is_from(&running.sources)) {
                        analysis.alone = again;
                        if !again {
                            analysis.model = None;
                        }
                    }

                    if !again {
                        self.unsearched.remove(&running.root);
                        self.checked.insert(running.root.clone(), (running.sources.clone(), diagnostics));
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
            let checked = self.checked.get(&analysis.root).filter(|(sources, _)| analysis.is_from(sources));
            for diagnostic in analysis.diagnostics.iter().chain(checked.iter().flat_map(|(_, found)| found)) {
                let (path, range) = match analysis.map.file_of(diagnostic.span.start) {
                    Some(file) if !analysis.map.files.is_empty() => (self.files.canonical(&analysis.map.files[file].path), range_of(&analysis.map, &diagnostic.span)),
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
                    by_file.entry(path).or_default().push(lsp::Diagnostic { range, severity: Some(severity), source: Some("tapestry".to_string()), message, ..Default::default() });
                }
            }
        }

        // A file that is gone has nothing to report any more.
        let files: HashSet<PathBuf> = self.files().into_iter().collect();
        for path in self.published.keys().filter(|path| !files.contains(*path)) {
            by_file.entry(path.clone()).or_default();
        }

        // Until its story is grounded, a file keeps what was said about it, instead of losing it for a moment.
        for file in self.analyses.iter().filter(|a| !a.is_grounded()).flat_map(|a| &a.map.files) {
            by_file.remove(&self.files.canonical(&file.path));
        }

        for (path, diagnostics) in by_file {
            if self.published.get(&path) == Some(&diagnostics) {
                continue;
            }

            self.published.insert(path.clone(), diagnostics.clone());
            let parameters = lsp::PublishDiagnosticsParams { uri: uri_of(&path), diagnostics, version: None };
            connection.sender.send(Message::Notification(Notification::new("textDocument/publishDiagnostics".to_string(), parameters)))?;
        }

        Ok(())
    }

    // Notes what changed; the work waits until the editor asks something or no message is left.
    fn notify(&mut self, notification: Notification) {
        let changed = match notification.method.as_str() {
            "textDocument/didOpen" => parameters::<lsp::DidOpenTextDocumentParams>(notification.params).map(|p| (p.text_document.uri, Some(p.text_document.text))),
            "textDocument/didChange" => parameters::<lsp::DidChangeTextDocumentParams>(notification.params)
                .and_then(|p| p.content_changes.into_iter().last().map(|change| (p.text_document.uri, Some(change.text)))),
            // Closing without saving falls back to the text on disk.
            "textDocument/didClose" => parameters::<lsp::DidCloseTextDocumentParams>(notification.params).map(|p| (p.text_document.uri, None)),
            "textDocument/didSave" | "workspace/didChangeWatchedFiles" => {
                self.pending = Pending { files: true, analysis: true, search: self.pending.search || notification.method == "textDocument/didSave", publish: true };
                return;
            }
            _ => return,
        };

        let Some((path, text)) = changed.and_then(|(uri, text)| path_of(&uri).map(|path| (self.files.canonical(&path), text))) else {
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
        let invalid = || (ErrorCode::InvalidParams, format!("invalid parameters for `{method}`"));
        let value = match method {
            "textDocument/hover" => json(self.hover(&parameters::<lsp::HoverParams>(params).ok_or_else(invalid)?.text_document_position_params)),
            "textDocument/definition" => {
                json(self.definition(&parameters::<lsp::GotoDefinitionParams>(params).ok_or_else(invalid)?.text_document_position_params))
            }
            "textDocument/references" => json(self.references(&parameters::<lsp::ReferenceParams>(params).ok_or_else(invalid)?)),
            "textDocument/rename" => {
                let request = parameters::<lsp::RenameParams>(params).ok_or_else(invalid)?;
                json(self.rename(&request).map_err(|message| (ErrorCode::InvalidParams, message))?)
            }
            "textDocument/documentSymbol" => json(self.outline(&parameters::<lsp::DocumentSymbolParams>(params).ok_or_else(invalid)?.text_document.uri)),
            "textDocument/completion" => {
                json(self.completion(&parameters::<lsp::CompletionParams>(params).ok_or_else(invalid)?.text_document_position))
            }
            "textDocument/semanticTokens/full" => json(self.semantic_tokens(&parameters::<lsp::SemanticTokensParams>(params).ok_or_else(invalid)?.text_document.uri)),
            _ => return Err((ErrorCode::MethodNotFound, format!("unhandled method `{method}`"))),
        };

        Ok(value)
    }

    // The analysis that holds a file, preferring the one rooted at it, and the file's index in its source map.
    fn locate(&self, uri: &lsp::Uri) -> Option<(&Analysis, usize)> {
        let path = self.files.canonical(&path_of(uri)?);
        let find = |analysis: &Analysis| analysis.map.files.iter().position(|f| self.files.canonical(&f.path) == path);
        self.analyses
            .iter()
            .filter(|a| a.root == path)
            .chain(self.analyses.iter())
            .find_map(|a| find(a).map(|file| (a, file)))
    }

    fn occurrence_at(&self, position: &lsp::TextDocumentPositionParams) -> Option<(&Analysis, &Index, usize)> {
        let (analysis, file) = self.locate(&position.text_document.uri)?;
        let index = analysis.index.as_deref()?;
        let offset = analysis.map.offset(file, position.position.line, position.position.character);
        let occurrence = index.at(offset)?;
        Some((analysis, index, occurrence.symbol))
    }

    fn hover(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::Hover> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        let declared = &index.names.symbols[symbol];
        if declared.kind == SymbolKind::Module {
            let value = format!("module `{}`", declared.name);
            return Some(lsp::Hover { contents: lsp::HoverContents::Markup(lsp::MarkupContent { kind: lsp::MarkupKind::Markdown, value }), range: None });
        }

        let file = analysis.map.file_of(declared.span.start)?;
        let source = &analysis.map.files[file];
        let local = declared.span.start - source.base;
        let (line_index, start) = source.line_at(local);
        let line = source.text[start..source.line_end(line_index)].trim();
        // The comment right above it says what it is for; above a parameter it is about the rule.
        let above = if declared.kind == SymbolKind::Parameter { 0 } else { line_index };
        let lines_above = (0..above).rev().map(|line| &source.text[source.line_start(line)..source.line_end(line)]);
        let mut comment: Vec<&str> = lines_above.map_while(|line| line.trim().strip_prefix("//")).map(str::trim).collect();
        comment.reverse();
        let comment = if comment.is_empty() { String::new() } else { format!("\n\n{}", comment.join("\n")) };
        let value = format!("```tapestry\n{line}\n```\n{} `{}`{comment}", declared.kind.word(), declared.name);
        Some(lsp::Hover { contents: lsp::HoverContents::Markup(lsp::MarkupContent { kind: lsp::MarkupKind::Markdown, value }), range: None })
    }

    fn definition(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::GotoDefinitionResponse> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        Some(lsp::GotoDefinitionResponse::Scalar(self.location(&analysis.map, &index.names.symbols[symbol].span)))
    }

    fn references(&self, request: &lsp::ReferenceParams) -> Option<Vec<lsp::Location>> {
        let (analysis, index, symbol) = self.occurrence_at(&request.text_document_position)?;
        let include_declaration = request.context.include_declaration;
        Some(self.everywhere(analysis, index, symbol).into_iter().filter(|(_, declaration)| include_declaration || !declaration).map(|(place, _)| place).collect())
    }

    // Every place a symbol is written in any story that holds its file, and whether it is the declaration.
    fn everywhere(&self, analysis: &Analysis, index: &Index, symbol: usize) -> Vec<(lsp::Location, bool)> {
        let declared = &index.names.symbols[symbol];
        let mut out: Vec<(lsp::Location, bool)> = Vec::new();
        let mut seen = HashSet::new();
        let place = analysis.map.file_of(declared.span.start).map(|file| (&analysis.map.files[file].path, declared.span.start - analysis.map.files[file].base));
        let Some((path, offset)) = place else {
            return out;
        };

        let path = self.files.canonical(path);
        for other in &self.analyses {
            let Some(index) = &other.index else {
                continue;
            };

            let Some(file) = other.map.files.iter().find(|f| self.files.canonical(&f.path) == path) else {
                continue;
            };

            let start = file.base + offset;
            let same = same_symbol(index, start, declared.kind);
            for occurrence in same.into_iter().flat_map(|symbol| index.uses_of(symbol)) {
                let place = self.location(&other.map, &occurrence.span);
                if seen.insert((place.uri.as_str().to_string(), place.range.start.line, place.range.start.character)) {
                    out.push((place, occurrence.declaration));
                }
            }
        }

        out
    }

    // Whether a new name for a symbol leaves every name meaning what it did in each story that holds it.
    // A name another one in scope already has would take its uses, or lose its own to it.
    fn renames_cleanly(&self, analysis: &Analysis, index: &Index, symbol: usize, new_name: &str) -> bool {
        let declared = &index.names.symbols[symbol];
        let Some(file) = analysis.map.file_of(declared.span.start) else {
            return true;
        };

        let (path, offset) = (self.files.canonical(&analysis.map.files[file].path), declared.span.start - analysis.map.files[file].base);
        let grown = new_name.len() as isize - declared.name.len() as isize;
        for other in &self.analyses {
            let Some(index) = other.index.as_deref() else {
                continue;
            };

            let Some(file) = other.map.files.iter().find(|f| self.files.canonical(&f.path) == path) else {
                continue;
            };

            let Some(same) = same_symbol(index, file.base + offset, declared.kind) else {
                continue;
            };

            // Where the name is written, by file and from the start of it.
            let place = |map: &SourceMap, at: usize| map.file_of(at).map(|file| (file, at - map.files[file].base));
            let mut renamed: Vec<Vec<usize>> = vec![Vec::new(); other.map.files.len()];
            for (file, at) in index.uses_of(same).filter_map(|occurrence| place(&other.map, occurrence.span.start)) {
                renamed[file].push(at);
            }

            renamed.iter_mut().for_each(|starts| starts.sort_unstable());
            let mut texts = HashMap::new();
            for (file, starts) in renamed.iter().enumerate().filter(|(_, starts)| !starts.is_empty()) {
                let text = &other.map.files[file].text;
                let mut changed = String::with_capacity(text.len());
                let mut from = 0;
                for &start in starts {
                    changed += &text[from..start];
                    changed += new_name;
                    from = start + declared.name.len();
                }

                changed += &text[from..];
                texts.insert(self.files.canonical(&other.map.files[file].path), changed);
            }

            let mut map = SourceMap::default();
            let Ok(loaded) = load::load(&other.root, &mut map, &Changed { files: &self.files, texts }) else {
                return false;
            };

            let after = Index::new(&loaded);
            if after.names.errors.len() > index.names.errors.len() || after.occurrences.len() != index.occurrences.len() {
                return false;
            }

            // Each place before, where it is after: the names before it in its file moved it.
            let moved = |(file, at): (usize, usize)| (file, (at as isize + grown * renamed[file].partition_point(|&start| start < at) as isize) as usize);
            let files: HashMap<PathBuf, usize> = other.map.files.iter().enumerate().map(|(file, f)| (self.files.canonical(&f.path), file)).collect();
            let before_file: Vec<Option<usize>> = map.files.iter().map(|f| files.get(&self.files.canonical(&f.path)).copied()).collect();
            let place_after = |at: usize| place(&map, at).and_then(|(file, at)| Some((before_file[file]?, at)));
            let mut meant: HashMap<(usize, usize), Option<(usize, usize)>> = HashMap::with_capacity(after.occurrences.len());
            for occurrence in &after.occurrences {
                if let Some(at) = place_after(occurrence.span.start) {
                    meant.insert(at, place_after(after.names.symbols[occurrence.symbol].span.start));
                }
            }

            let same_meaning = index.occurrences.iter().all(|occurrence| {
                let at = place(&other.map, occurrence.span.start).map(moved);
                let declaration = place(&other.map, index.names.symbols[occurrence.symbol].span.start).map(moved);
                at.is_some_and(|at| meant.get(&at) == Some(&declaration))
            });
            if !same_meaning {
                return false;
            }
        }

        true
    }

    // `lsp_types::Uri` hashes only its text, so clippy's mutable-key warning is a false positive; WorkspaceEdit needs this map.
    #[allow(clippy::mutable_key_type)]
    fn rename(&self, request: &lsp::RenameParams) -> Result<lsp::WorkspaceEdit, String> {
        let single_word = matches!(lexer::tokenize(&request.new_name, 0).0.as_slice(), [word, end] if word.kind == TokenKind::Word(request.new_name.clone()) && end.kind == TokenKind::End);
        if !single_word || crate::parse::is_reserved(&request.new_name) {
            return Err(format!("`{}` is not a valid name", request.new_name));
        }

        let Some((analysis, index, symbol)) = self.occurrence_at(&request.text_document_position) else {
            return Err("no name here".to_string());
        };

        let declared = &index.names.symbols[symbol];
        if declared.kind == SymbolKind::Module {
            return Err("a module has the name of its file; rename the file".to_string());
        }

        // A story that does not parse can use the name in places nobody knows.
        if declared.exported && let Some(broken) = self.analyses.iter().find(|other| !other.whole) {
            return Err(format!("`{}` has errors; fix them first, or its uses of the name would be missed", broken.root.display()));
        }

        if !self.renames_cleanly(analysis, index, symbol, &request.new_name) {
            return Err(format!("another name `{}` is in scope there, so some names would mean something else", request.new_name));
        }

        let mut changes: HashMap<lsp::Uri, Vec<lsp::TextEdit>> = HashMap::new();
        for (place, _) in self.everywhere(analysis, index, symbol) {
            changes.entry(place.uri).or_default().push(lsp::TextEdit { range: place.range, new_text: request.new_name.clone() });
        }

        Ok(lsp::WorkspaceEdit { changes: Some(changes), ..Default::default() })
    }

    fn outline(&self, uri: &lsp::Uri) -> Option<lsp::DocumentSymbolResponse> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_deref()?;
        let in_file = |span: &Span| analysis.map.file_of(span.start) == Some(file);
        #[allow(deprecated)]
        let entry = |symbol: usize, children: Option<Vec<lsp::DocumentSymbol>>| {
            let declared = &index.names.symbols[symbol];
            let range = range_of(&analysis.map, &declared.span);
            lsp::DocumentSymbol {
                name: declared.name.clone(),
                detail: Some(declared.kind.word().to_string()),
                kind: outline_kind(declared.kind),
                tags: None,
                deprecated: None,
                range,
                selection_range: range,
                children,
            }
        };

        // Constants follow their enum and rules follow their stage.
        let mut out: Vec<lsp::DocumentSymbol> = Vec::new();
        for (i, declared) in index.names.symbols.iter().enumerate().filter(|(_, declared)| in_file(&declared.span)) {
            match declared.kind {
                SymbolKind::Parameter | SymbolKind::Local | SymbolKind::Module => {}
                SymbolKind::Constant | SymbolKind::Rule => {
                    if let Some(children) = out.last_mut().and_then(|owner| owner.children.as_mut()) {
                        children.push(entry(i, None));
                    }
                }
                SymbolKind::Enum | SymbolKind::Stage => out.push(entry(i, Some(Vec::new()))),
                _ => out.push(entry(i, None)),
            }
        }

        // An enum or a stage reaches over its constants or rules, which come after its name.
        for owner in &mut out {
            if let Some(last) = owner.children.as_ref().and_then(|children| children.last()) {
                owner.range.end = last.range.end;
            }
        }

        Some(lsp::DocumentSymbolResponse::Nested(out))
    }

    fn completion(&self, position: &lsp::TextDocumentPositionParams) -> lsp::CompletionResponse {
        let mut items: Vec<lsp::CompletionItem> = KEYWORDS
            .iter()
            .map(|k| lsp::CompletionItem { label: k.to_string(), kind: Some(lsp::CompletionItemKind::KEYWORD), ..Default::default() })
            .collect();

        if let Some((analysis, file)) = self.locate(&position.text_document.uri)
            && let Some(index) = &analysis.index
        {
            let source = &analysis.map.files[file];
            let offset = analysis.map.offset(file, position.position.line, position.position.character);
            let (tokens, _) = lexer::tokenize(&source.text, source.base);
            let is_inner = |symbol: &Symbol| matches!(symbol.kind, SymbolKind::Parameter | SymbolKind::Local);
            let scope = Scope::new(&tokens, offset);
            let inner = index.names.symbols.iter().filter(|s| s.module == file && is_inner(s) && scope.reaches(s));
            let mut seen = HashSet::new();
            for declared in inner.chain(index.names.visible(file).filter(|s| !is_inner(s))) {
                if seen.insert(declared.name.clone()) {
                    items.push(lsp::CompletionItem {
                        label: declared.name.clone(),
                        kind: Some(completion_kind(declared.kind)),
                        detail: Some(declared.kind.word().to_string()),
                        ..Default::default()
                    });
                }
            }
        }

        lsp::CompletionResponse::Array(items)
    }

    fn semantic_tokens(&self, uri: &lsp::Uri) -> Option<lsp::SemanticTokensResult> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_deref()?;
        // Only the words of this file, which lie together in both lists.
        let source = &analysis.map.files[file];
        let whole = source.base..source.base + source.text.len() + 1;
        let keywords = &index.keywords[index.keywords.partition_point(|span| span.start < whole.start)..index.keywords.partition_point(|span| span.start < whole.end)];
        let mut spans: Vec<(Span, u32, u32)> = keywords.iter().map(|span| (span.clone(), 0, 0)).collect();
        spans.extend(index.within(&whole).iter().map(|o| {
            let (token, modifiers) = token_type(index.names.symbols[o.symbol].kind);
            (o.span.clone(), token, modifiers | u32::from(o.declaration))
        }));
        spans.sort_by_key(|(span, ..)| span.start);
        spans.dedup_by_key(|(span, ..)| span.start);

        let mut data = Vec::new();
        let width = |from: usize, to: usize| source.columns(from, to).1 as u32;
        // The line of the last token, and where the token starts.
        let (mut previous_line, mut previous_start) = (0, 0);
        for (span, token_type, modifiers) in spans {
            let (start, end) = (span.start - source.base, span.end - source.base);
            let (line, line_start) = source.line_at(start);
            let delta_line = (line - previous_line) as u32;
            let delta_start = width(if delta_line == 0 { previous_start } else { line_start }, start);
            data.push(lsp::SemanticToken { delta_line, delta_start, length: width(start, end), token_type, token_modifiers_bitset: modifiers });
            (previous_line, previous_start) = (line, start);
        }

        Some(lsp::SemanticTokensResult::Tokens(lsp::SemanticTokens { result_id: None, data }))
    }

    fn location(&self, map: &SourceMap, span: &Span) -> lsp::Location {
        let path = map.file_of(span.start).map_or_else(PathBuf::new, |file| self.files.canonical(&map.files[file].path));
        lsp::Location { uri: uri_of(&path), range: range_of(map, span) }
    }
}

// Which parameters and local consts are in scope at a place, worked out with one walk over the tokens before it.
// A parameter of `fold.all(T x, ...)` lasts for its brackets, another parameter up to the end of the block behind it, and a local const up to the end of its block.
pub(crate) struct Scope<'t> {
    tokens: &'t [Token],
    offset: usize,
    // The depth of the brackets after each token before the place, and the least of it from each token on.
    depth: Vec<i64>,
    least_depth: Vec<i64>,
    // The same for twice the depth, one less at a `}` or `;`: where a parameter's block or declaration ends.
    least_end: Vec<i64>,
    // The innermost bracket open before each token, by its place.
    opener: Vec<Option<usize>>,
}

impl<'t> Scope<'t> {
    pub(crate) fn new(tokens: &'t [Token], offset: usize) -> Self {
        let before = tokens.partition_point(|token| token.span.start < offset);
        let (mut depth, mut opener, mut open) = (Vec::with_capacity(before), Vec::with_capacity(before), Vec::new());
        let mut level = 0i64;
        for (at, token) in tokens[..before].iter().enumerate() {
            opener.push(open.last().copied());
            match token.kind {
                TokenKind::Symbol("(" | "[" | "{") => {
                    level += 1;
                    open.push(at);
                }
                TokenKind::Symbol(")" | "]" | "}") => {
                    level -= 1;
                    open.pop();
                }
                _ => {}
            }

            depth.push(level);
        }

        let ends = |at: usize| matches!(tokens[at].kind, TokenKind::Symbol("}" | ";"));
        let (mut least_depth, mut least_end) = (vec![i64::MAX; before + 1], vec![i64::MAX; before + 1]);
        for at in (0..before).rev() {
            least_depth[at] = least_depth[at + 1].min(depth[at]);
            least_end[at] = least_end[at + 1].min(2 * depth[at] + i64::from(!ends(at)));
        }

        Scope { tokens, offset, depth, least_depth, least_end, opener }
    }

    pub(crate) fn reaches(&self, declared: &Symbol) -> bool {
        if declared.span.end > self.offset {
            return false;
        }

        let at = self.tokens.partition_point(|token| token.span.start < declared.span.start);
        if at >= self.depth.len() || self.tokens[at].span != declared.span {
            return false;
        }

        let is_word = |token: &Token, words: &[&str]| matches!(&token.kind, TokenKind::Word(word) if words.contains(&word.as_str()));
        // Only `fold.sum(` opens a fold: a function may be named `sum` as well.
        let folds = declared.kind == SymbolKind::Parameter
            && self.opener[at].is_some_and(|open| {
                self.tokens[open].kind == TokenKind::Symbol("(")
                    && open >= 3
                    && is_word(&self.tokens[open - 1], &["all", "any", "count", "sum", "min", "max"])
                    && self.tokens[open - 2].kind == TokenKind::Symbol(".")
                    && is_word(&self.tokens[open - 3], &["fold"])
            });
        if declared.kind != SymbolKind::Parameter || folds {
            // Its block, or the brackets of its fold, stays open.
            return self.least_depth[at + 1] >= self.depth[at];
        }

        // Outside its brackets, its block never closes and no declaration ends.
        let outside = self.depth[at] - 1;
        self.least_end[at + 1] > 2 * outside
    }
}

// The symbol of a kind declared at a place in another analysis of the same file; a module is declared at the start of its file, where no name is written.
fn same_symbol(index: &Index, start: usize, kind: SymbolKind) -> Option<usize> {
    let found = index.declared_at(start).find(|&symbol| index.names.symbols[symbol].kind == kind);
    found.or_else(|| (kind == SymbolKind::Module).then(|| index.names.symbols.iter().position(|s| s.span.start == start && s.kind == kind)).flatten())
}

// What the editor shows when a panic ended the work: the same story crashes again, so it stands until the story changes.
fn crashed(work: &str) -> Diagnostic {
    Diagnostic::error(format!("internal error: {work} crashed; please report this story"), 0..0, "here")
}

fn range_of(map: &SourceMap, span: &Span) -> lsp::Range {
    let position = |offset: usize| map.position(offset).map_or(lsp::Position::default(), |(_, line, character)| lsp::Position { line, character });
    lsp::Range { start: position(span.start), end: position(span.end) }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::Folder;
    use crossbeam_channel::Receiver;
    use lsp_server::RequestId;
    use serde_json::json;
    use std::time::Duration;

    struct Client {
        connection: Connection,
        next_id: i32,
    }

    impl Client {
        // The next message; one that never comes fails the test instead of holding it up.
        fn receive(&self) -> Message {
            self.connection.receiver.recv_timeout(std::time::Duration::from_secs(60)).unwrap()
        }

        fn request(&mut self, method: &str, params: Value) -> Response {
            self.next_id += 1;
            let id = RequestId::from(self.next_id);
            self.connection.sender.send(Message::Request(Request::new(id.clone(), method.to_string(), params))).unwrap();
            loop {
                match self.receive() {
                    Message::Response(response) if response.id == id => return response,
                    _ => {}
                }
            }
        }

        fn notify(&self, method: &str, params: Value) {
            self.connection.sender.send(Message::Notification(Notification::new(method.to_string(), params))).unwrap();
        }

        // Waits until a diagnostic that starts like this is published for a file.
        fn wait_for(&self, uri: &lsp::Uri, message: &str) {
            loop {
                if let Message::Notification(n) = self.receive()
                    && n.method == "textDocument/publishDiagnostics"
                {
                    let p: lsp::PublishDiagnosticsParams = serde_json::from_value(n.params).unwrap();
                    if p.uri == *uri && p.diagnostics.iter().any(|d| d.message.starts_with(message)) {
                        return;
                    }
                }
            }
        }
    }

    fn position(uri: &lsp::Uri, line: u32, character: u32) -> Value {
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": character } })
    }

    fn serve_folder(directory: &Path) -> (std::thread::JoinHandle<()>, Client) {
        let (server_side, client_side) = Connection::memory();
        let server = std::thread::spawn(move || run(&server_side).unwrap());
        let mut client = Client { connection: client_side, next_id: 0 };
        client.request("initialize", json!({ "capabilities": {}, "workspaceFolders": [{ "uri": uri_of(&normalize(directory)), "name": "test" }] }));
        client.notify("initialized", json!({}));
        (server, client)
    }

    fn flags(count: usize, rule: &str) -> String {
        let names: Vec<String> = (0..count).map(|i| format!("황무지_{i}")).collect();
        format!("enum 장소 {{ {} }}\nbool 방문[장소] = false;\nstart 메가톤;\nstage 메가톤 {{ {rule} }}\nending 끝;\n", names.join(", "))
    }

    // A folder with these files, a server that settled once, what reaches it from its threads, and its connection to an editor.
    fn settled(files: &[(&str, &str)]) -> (Folder, Server, Receiver<Event>, (Connection, Connection)) {
        let mut directory = Folder::new();
        for (file, text) in files {
            std::fs::write(directory.join(file), text).unwrap();
        }

        directory.0 = normalize(&directory);
        let (sender, events) = unbounded();
        let mut server = Server::new(vec![directory.to_path_buf()], sender);
        let connections = Connection::memory();
        server.settle(&connections.0).unwrap();
        (directory, server, events, connections)
    }

    fn change(server: &mut Server, path: &Path, text: &str) {
        let parameters = json!({ "textDocument": { "uri": uri_of(path), "version": 2 }, "contentChanges": [{ "text": text }] });
        server.notify(Notification::new("textDocument/didChange".to_string(), parameters));
    }

    // Takes over what the threads did until every story is grounded.
    fn ground_all(server: &mut Server, events: &Receiver<Event>) {
        while !server.analyses.iter().all(Analysis::is_grounded) {
            server.finish(events.recv_timeout(Duration::from_secs(60)).unwrap());
        }
    }

    const VAULT: &str = "bool 문_열림 = false;\nstart 볼트;\nstage 볼트 { rule 열기 when(!문_열림) { 문_열림 = true; } }\nending 탈출 when(!문_열림);\n";

    // A saved story is searched even if it was edited, and the edit undone, before its search could start.
    #[test]
    fn an_undone_edit_keeps_the_search() {
        let (directory, mut server, events, connections) = settled(&[("a.tap", VAULT)]);
        let path = directory.join("a.tap");
        change(&mut server, &path, "start");
        server.settle(&connections.0).unwrap();
        change(&mut server, &path, VAULT);
        server.settle(&connections.0).unwrap();
        ground_all(&mut server, &events);
        server.settle(&connections.0).unwrap();
        assert_eq!(server.running.len(), 1);
    }

    // A request about one file waits only for its own story; a story that only shares a module with it is analyzed once the server is idle.
    #[test]
    fn a_request_waits_only_for_its_own_story() {
        let story = |end: &str| format!("import 공용;\nstart 볼트;\nstage 볼트 {{}}\nending {end} when(문 == 1);\n");
        let (a_story, b_story) = (story("가"), story("나"));
        let (directory, mut server, _events, connections) = settled(&[("공용.tap", "export const int 문 = 1;\n"), ("a.tap", &a_story), ("b.tap", &b_story)]);
        change(&mut server, &directory.join("공용.tap"), "export const int 문 = 2;\n");
        server.settle_for(&connections.0, Some(directory.join("a.tap"))).unwrap();
        let current = |server: &Server| {
            let mut names: Vec<String> = server.analyses.iter().filter(|a| a.is_current(&server.files)).filter_map(|a| Some(a.root.file_name()?.to_string_lossy().into_owned())).collect();
            names.sort();
            names
        };
        assert_eq!(current(&server), ["a.tap"]);
        assert!(server.pending.analysis);
        // Nothing was saved, so the story that waits is not searched.
        assert!(!server.pending.search);
        server.settle(&connections.0).unwrap();
        assert_eq!(current(&server), ["a.tap", "b.tap"]);
    }

    // Saving one story does not search another whose edit is not saved yet.
    #[test]
    fn a_save_searches_only_saved_stories() {
        let (directory, mut server, _events, connections) = settled(&[("a.tap", VAULT), ("b.tap", VAULT)]);
        let (a, b) = (normalize(&directory.join("a.tap")), normalize(&directory.join("b.tap")));
        change(&mut server, &a, &VAULT.replace("탈출", "도망"));
        server.notify(Notification::new("textDocument/didSave".to_string(), json!({ "textDocument": { "uri": uri_of(&b) } })));
        server.settle(&connections.0).unwrap();
        assert!(!server.unsearched.contains_key(&a) && !server.running.iter().any(|running| running.root == a));
    }

    // A search that ran short of memory beside another one is repeated, even if the other one is over by then.
    #[test]
    fn a_search_that_ran_short_beside_another_is_repeated() {
        let (_directory, mut server, events, connections) = settled(&[("a.tap", VAULT), ("b.tap", VAULT)]);
        ground_all(&mut server, &events);
        server.settle(&connections.0).unwrap();
        let numbers: Vec<u64> = server.running.iter().map(|running| running.number).collect();
        assert_eq!(numbers.len(), 2);
        let ended = [(); 2].map(|_| events.recv_timeout(Duration::from_secs(60)).unwrap());
        assert!(ended.iter().all(|event| matches!(event, Event::Searched(..))));

        server.finish(Event::Searched(numbers[0], Some((Vec::new(), true))));
        server.finish(Event::Searched(numbers[1], Some((Vec::new(), false))));
        server.settle(&connections.0).unwrap();
        assert_eq!(server.running.len(), 1);

        // Alone it had all the memory, so nothing better is to be had.
        let number = server.running[0].number;
        server.finish(Event::Searched(number, Some((Vec::new(), false))));
        server.settle(&connections.0).unwrap();
        assert!(server.running.is_empty() && server.checked.len() == 2);
    }

    #[test]
    fn a_deleted_story_is_no_longer_searched() {
        let huge = flags(60, "rule 탐험[장소 x] when(!방문[x]) { 방문[x] = true; }");
        let (directory, mut server, events, connections) = settled(&[("a.tap", &huge)]);
        ground_all(&mut server, &events);
        server.settle(&connections.0).unwrap();
        assert_eq!(server.running.len(), 1);

        std::fs::remove_file(directory.join("a.tap")).unwrap();
        server.notify(Notification::new("workspace/didChangeWatchedFiles".to_string(), json!({ "changes": [] })));
        server.settle(&connections.0).unwrap();
        assert!(server.running.is_empty());
    }

    // A used file outside the folders keeps its mistakes while its story is grounded again.
    #[test]
    fn a_file_outside_the_folders_does_not_flicker() {
        let main = "import flags;\nstart 볼트;\nstage 볼트 { }\nending 탈출;\n";
        let (directory, _, _, connections) = settled(&[("flags.tap", "export const int 하나 = 모름;\n"), ("main.tap", main)]);
        // As if only the one file was opened, without a folder.
        let (sender, events) = unbounded();
        let mut server = Server::new(Vec::new(), sender);
        change(&mut server, &directory.join("main.tap"), main);
        server.settle(&connections.0).unwrap();
        ground_all(&mut server, &events);
        server.settle(&connections.0).unwrap();
        let flags = directory.join("flags.tap");
        assert_eq!(server.published[&flags].len(), 1);

        change(&mut server, &directory.join("main.tap"), &format!("{main}\n"));
        server.settle(&connections.0).unwrap();
        assert_eq!(server.published[&flags].len(), 1);
    }

    // Neither a story with more states than fit nor one that takes long to ground keeps the others waiting.
    #[test]
    fn a_huge_story_gives_way() {
        let directory = Folder::new();
        std::fs::write(directory.join("a.tap"), flags(60, "rule 탐험[장소 x] when(!방문[x]) { 방문[x] = true; }")).unwrap();
        std::fs::write(directory.join("b.tap"), flags(1500, "rule 이동[장소 x, 장소 y] when(!방문[x] && !방문[y]) { 방문[x] = true; }")).unwrap();
        let small = "bool 문_열림 = false;\nstart 볼트;\nstage 볼트 { rule 열기 when(!문_열림) { 문_열림 = true; } }\nending 탈출 when(!문_열림);\n";
        std::fs::write(directory.join("c.tap"), small).unwrap();
        let uri = uri_of(&normalize(&directory.join("c.tap")));

        let (server, mut client) = serve_folder(&directory);
        client.wait_for(&uri, "dead end");

        // The same once the huge one is well on its way.
        std::thread::sleep(Duration::from_millis(500));
        let changed = small.replace("탈출", "탈출_실패");
        std::fs::write(directory.join("c.tap"), &changed).unwrap();
        client.notify("textDocument/didOpen", json!({ "textDocument": { "uri": uri, "languageId": "tapestry", "version": 1, "text": changed } }));
        client.notify("textDocument/didSave", json!({ "textDocument": { "uri": uri } }));
        client.wait_for(&uri, "ending `탈출_실패` is unreachable");

        client.request("shutdown", Value::Null);
        client.notify("exit", Value::Null);
        server.join().unwrap();
    }

    #[test]
    fn server_answers_over_a_connection() {
        let directory = Folder::new();
        std::fs::write(directory.join("flags.tap"), "export bool 텐페니_사망 = false;\nexport bool 타워_완료 = false;\nexport bool 계약_완료 = false;\n").unwrap();
        let main = "import flags;\nstart 텐페니_타워;\nstage 텐페니_타워 {\n    rule 구울_입주_협상 when(!텐페니_사망 && !타워_완료) { 타워_완료 = true; }\n    rule 텐페니_처형 when(!텐페니_사망 && !계약_완료) { 텐페니_사망 = true; 계약_완료 = true; }\n}\nending 둘_다_완료 when(타워_완료 && 계약_완료);\n";
        std::fs::write(directory.join("main.tap"), main).unwrap();
        let main_uri = uri_of(&normalize(&directory.join("main.tap")));

        let (server, mut client) = serve_folder(&directory);

        // The full search runs at startup and finds Holloway's Tenpenny dead end.
        client.wait_for(&main_uri, "dead end");

        // `텐페니_사망` on line 4, column 26, is declared in the used file.
        let hover = client.request("textDocument/hover", position(&main_uri, 3, 26));
        assert!(hover.response_result.unwrap().to_string().contains("bool `텐페니_사망`"));
        let definition: lsp::Location = serde_json::from_value(client.request("textDocument/definition", position(&main_uri, 3, 26)).response_result.unwrap()).unwrap();
        assert!(definition.uri.as_str().ends_with("flags.tap"), "{}", definition.uri.as_str());
        assert_eq!(definition.range.start, lsp::Position { line: 0, character: 12 });

        let references: Vec<lsp::Location> = serde_json::from_value(
            client.request("textDocument/references", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "context": { "includeDeclaration": true } })).response_result.unwrap(),
        )
        .unwrap();
        assert_eq!(references.len(), 4);

        let tokens: lsp::SemanticTokens = serde_json::from_value(client.request("textDocument/semanticTokens/full", json!({ "textDocument": { "uri": main_uri } })).response_result.unwrap()).unwrap();
        let first = &tokens.data[0];
        assert_eq!((first.delta_line, first.delta_start, first.length, first.token_type), (0, 0, 6, 0));

        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "newName": "stage" }));
        assert!(refused.response_result.is_err(), "{refused:?}");
        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "newName": "두 단어" }));
        assert!(refused.response_result.is_err());
        // Another name in scope would take its uses.
        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "newName": "타워_완료" }));
        assert!(refused.response_result.is_err(), "{refused:?}");

        // Typing an unknown name shows up before saving.
        let broken = main.replace("!타워_완료)", "!모름)");
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 2 }, "contentChanges": [{ "text": broken }] }));
        client.wait_for(&main_uri, "unknown name `모름`");

        // A long search neither holds up an answer nor outlives the text it is for.
        let names: Vec<String> = (0..22).map(|i| format!("황무지_{i}")).collect();
        let long = format!("enum 장소 {{ {} }}\nbool 방문[장소] = false;\nstart 메가톤;\nstage 메가톤 {{ rule 탐험[장소 x] when(!방문[x]) {{ 방문[x] = true; }} }}\nending 끝;\n", names.join(", "));
        std::fs::write(directory.join("main.tap"), &long).unwrap();
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 3 }, "contentChanges": [{ "text": long }] }));
        client.notify("textDocument/didSave", json!({ "textDocument": { "uri": main_uri } }));
        let hover = client.request("textDocument/hover", position(&main_uri, 1, 6));
        assert!(hover.response_result.unwrap().to_string().contains("bool `방문`"));
        std::fs::write(directory.join("main.tap"), main).unwrap();
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 4 }, "contentChanges": [{ "text": main }] }));
        client.notify("textDocument/didSave", json!({ "textDocument": { "uri": main_uri } }));
        client.wait_for(&main_uri, "dead end");

        // A name is renamed in every story that uses its file, and completion offers only what a file can see.
        std::fs::create_dir_all(directory.join("공용")).unwrap();
        std::fs::write(directory.join("공용/가.tap"), "import 공용.나;\nconst int 둘 = 하나 + 1;\n").unwrap();
        std::fs::write(directory.join("공용/나.tap"), "export const int 하나 = 1;\n").unwrap();
        std::fs::write(directory.join("second.tap"), "import flags;\nimport 공용.가;\nstart 곳;\nstage 곳 { }\nending 끝 when(!텐페니_사망);\n").unwrap();
        std::fs::write(directory.join("flags.tap"), "export bool 텐페니_사망 = false;\nexport bool 타워_완료 = false;\nexport bool 계약_완료 = false;\nbool 비밀 = false;\n").unwrap();
        client.notify("workspace/didChangeWatchedFiles", json!({ "changes": [] }));
        let renamed = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "newName": "텐페니_없음" })).response_result.unwrap();
        let places: Vec<usize> = renamed["changes"].as_object().unwrap().values().map(|edits| edits.as_array().unwrap().len()).collect();
        assert_eq!((places.len(), places.iter().sum::<usize>()), (3, 5), "{renamed}");
        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 0, "character": 7 }, "newName": "다른_이름" }));
        assert!(refused.response_result.is_err(), "{refused:?}");
        let module: lsp::Location = serde_json::from_value(client.request("textDocument/definition", position(&main_uri, 0, 7)).response_result.unwrap()).unwrap();
        assert!(module.uri.as_str().ends_with("flags.tap"));
        // A file in a folder is read as a part of the story above it, where its paths start.
        let inner_uri = uri_of(&normalize(&directory.join("공용/가.tap")));
        let inner: lsp::Location = serde_json::from_value(client.request("textDocument/definition", position(&inner_uri, 1, 15)).response_result.unwrap()).unwrap();
        assert_eq!(inner.uri, uri_of(&normalize(&directory.join("공용/나.tap"))));
        let offered = client.request("textDocument/completion", position(&main_uri, 3, 26)).response_result.unwrap().to_string();
        assert!(offered.contains("타워_완료") && offered.contains("\"flags\"") && !offered.contains("비밀"), "{offered}");

        client.request("shutdown", Value::Null);
        client.notify("exit", Value::Null);
        server.join().unwrap();
    }

    #[test]
    fn completion_knows_what_is_in_scope() {
        let source = "enum 동료 { 도그미트 }\nbool 떠남[동료] = false;\nstage 메가톤 { rule 이별[동료 누구] when(fold.all(동료 모두, 떠남[모두])) { const int 몫 = 1; foreach (동료 각자) { 떠남[각자] = true; } 떠남[누구] = ; } rule 다음 { } }";
        let (tokens, _) = lexer::tokenize(source, 0);
        let index = Index::new(&load::load(Path::new("main.tap"), &mut SourceMap::default(), &Only(source)).unwrap());
        let offered = |before: &str| -> Vec<&str> {
            let offset = source.find(before).unwrap() + before.len();
            {
                let scope = Scope::new(&tokens, offset);
                index.names.symbols.iter().filter(|s| matches!(s.kind, SymbolKind::Parameter | SymbolKind::Local) && scope.reaches(s)).map(|s| s.name.as_str()).collect()
            }
        };
        assert_eq!(offered(", 떠남["), ["누구", "모두"]);
        assert_eq!(offered("{ const"), ["누구"]);
        assert_eq!(offered("각자) { "), ["누구", "몫", "각자"]);
        // The statement that is being typed is broken, and still sees them.
        assert_eq!(offered("떠남[누구] = "), ["누구", "몫"]);
        assert_eq!(offered("rule 다음 { "), Vec::<&str>::new());
    }

    // One file with this text, whatever is asked for.
    struct Only(&'static str);

    impl load::Files for Only {
        fn read(&self, _: &Path) -> std::io::Result<String> {
            Ok(self.0.to_string())
        }

        fn canonical(&self, path: &Path) -> PathBuf {
            path.to_path_buf()
        }
    }
}
