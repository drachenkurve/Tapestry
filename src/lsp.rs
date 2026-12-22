use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use crossbeam_channel::{Sender, after, never, select, unbounded};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types as lsp;
use serde::de::DeserializeOwned;
use serde_json::Value;

use crate::check;
use crate::diagnostic::{Diagnostic, Level, SourceMap};
use crate::ground;
use crate::index::{Index, SymbolKind};
use crate::lexer::{self, TokenKind};
use crate::load::{self, Files as _};
use crate::model::Model;
use crate::parse::{STAGE, Span};
use crate::search;

pub const KEYWORDS: [&str; 31] = [
    "import", "enum", "bool", "int", "const", "start", "stage", "rule", "default", "offer", "limit", "weight", "requires", "clamp", "ending", "assert",
    "checkpoint", "all", "any", "count", "sum", "times", "if", "else", "for", "true", "false", "always", "sometimes", "reachable", "fires",
];

const TOKEN_TYPES: [&str; 12] = ["keyword", "type", "enumMember", "variable", "property", "function", "namespace", "method", "event", "macro", "class", "parameter"];

// An editor searches on every save, so it gives up on a loose story much earlier than `tapestry check`.
const STATE_LIMIT: usize = 10_000_000;

// Bit 0: declaration, bit 1: read only.
const TOKEN_MODIFIERS: [&str; 2] = ["declaration", "readonly"];

// Token type and extra modifier bits for a symbol kind.
fn token_type(kind: SymbolKind) -> (u32, u32) {
    match kind {
        SymbolKind::Enum => (1, 0),
        SymbolKind::Constant => (2, 0),
        SymbolKind::Bool => (3, 0),
        SymbolKind::Variable => (4, 0),
        SymbolKind::ConstInt => (4, 2),
        SymbolKind::ConstBool => (5, 0),
        SymbolKind::Stage => (6, 0),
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
        SymbolKind::ConstInt => lsp::SymbolKind::CONSTANT,
        SymbolKind::ConstBool => lsp::SymbolKind::FUNCTION,
        SymbolKind::Stage => lsp::SymbolKind::NAMESPACE,
        SymbolKind::Rule => lsp::SymbolKind::METHOD,
        SymbolKind::Ending => lsp::SymbolKind::EVENT,
        SymbolKind::Assertion => lsp::SymbolKind::CONSTANT,
        SymbolKind::Checkpoint => lsp::SymbolKind::OBJECT,
        SymbolKind::Parameter => lsp::SymbolKind::VARIABLE,
    }
}

fn completion_kind(kind: SymbolKind) -> lsp::CompletionItemKind {
    match kind {
        SymbolKind::Enum => lsp::CompletionItemKind::ENUM,
        SymbolKind::Constant => lsp::CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Bool | SymbolKind::Parameter => lsp::CompletionItemKind::VARIABLE,
        SymbolKind::Variable => lsp::CompletionItemKind::FIELD,
        SymbolKind::ConstInt => lsp::CompletionItemKind::CONSTANT,
        SymbolKind::ConstBool => lsp::CompletionItemKind::FUNCTION,
        SymbolKind::Stage => lsp::CompletionItemKind::MODULE,
        SymbolKind::Rule => lsp::CompletionItemKind::METHOD,
        SymbolKind::Ending | SymbolKind::Assertion | SymbolKind::Checkpoint => lsp::CompletionItemKind::EVENT,
    }
}

// Edits that follow each other faster than this are analyzed once, together.
const QUIET: Duration = Duration::from_millis(20);

// One root file with everything it includes, as last analyzed.
struct Analysis {
    root: PathBuf,
    map: SourceMap,
    // None when a file could not be read or parsed.
    index: Option<Index>,
    diagnostics: Vec<Diagnostic>,
    // None when there are errors.
    model: Option<Arc<Model>>,
}

// The files a story was read from, with their text.
type Sources = Vec<(PathBuf, String)>;

impl Analysis {
    fn new(root: PathBuf, files: &Files) -> Self {
        let mut map = SourceMap::default();
        let (index, diagnostics, model) = match load::load(&root, &mut map, files) {
            Err(diagnostic) => (None, vec![diagnostic], None),
            Ok(loaded) => {
                let index = Some(Index::build(&loaded.items, &loaded.tree, loaded.keywords));
                match ground::ground(&loaded.items, &loaded.tree) {
                    Ok(model) => (index, Vec::new(), Some(Arc::new(model))),
                    Err(diagnostics) => (index, diagnostics, None),
                }
            }
        };

        Analysis { root, map, index, diagnostics, model }
    }

    fn sources(&self) -> Sources {
        self.map.files.iter().map(|f| (f.path.clone(), f.text.clone())).collect()
    }

    fn is_from(&self, sources: &Sources) -> bool {
        self.map.files.len() == sources.len() && self.map.files.iter().zip(sources).all(|(f, (path, text))| f.path == *path && f.text == *text)
    }

    // Whether another analysis would find the same; a file that was missing could be there by now.
    fn is_current(&self, files: &Files) -> bool {
        self.index.is_some() && self.map.files.iter().all(|f| files.with(&f.path, |text| load::without_mark(text) == f.text).unwrap_or(false))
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

// A search on its own thread; only one runs at a time, because each uses every processor.
struct Running {
    root: PathBuf,
    sources: Sources,
    stop: Arc<AtomicBool>,
}

// What a search found, or None if it was called off.
type Found = Option<Vec<Diagnostic>>;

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
    // What each file imports, with the text that says so.
    imports: HashMap<PathBuf, (String, Vec<PathBuf>)>,
    analyses: Vec<Analysis>,
    // The last full search of each root, with the files it was made from.
    checked: HashMap<PathBuf, (Sources, Vec<Diagnostic>)>,
    running: Option<Running>,
    // Stories to search next, the last one first.
    waiting: Vec<(PathBuf, Arc<Model>, Sources)>,
    found: Sender<Found>,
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

    let (sender, found) = unbounded();
    let mut server = Server {
        folders: folders.iter().filter_map(path_of).map(|folder| normalize(&folder)).collect(),
        files: Files::default(),
        on_disk: Vec::new(),
        imports: HashMap::new(),
        analyses: Vec::new(),
        checked: HashMap::new(),
        running: None,
        waiting: Vec::new(),
        found: sender,
        pending: Pending { files: true, analysis: true, search: true, publish: true },
        published: HashMap::new(),
    };
    server.settle(connection)?;

    loop {
        let quiet = if server.pending.publish { after(QUIET) } else { never() };
        select! {
            recv(connection.receiver) -> message => match message {
                Ok(Message::Request(request)) => {
                    if request.method == "shutdown" {
                        server.call_off();
                    }

                    if connection.handle_shutdown(&request)? {
                        break;
                    }

                    // An answer has to fit the text the editor has now.
                    server.settle(connection)?;
                    let response = server.respond(request);
                    connection.sender.send(Message::Response(response))?;
                }
                Ok(Message::Notification(notification)) => server.notify(notification),
                Ok(Message::Response(_)) => {}
                Err(_) => break,
            },
            recv(found) -> result => server.finish(result.ok().flatten()),
            recv(quiet) -> _ => server.settle(connection)?,
        }
    }

    server.call_off();
    Ok(())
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
    fn files(&self) -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = self.files.open.keys().chain(&self.on_disk).cloned().collect();
        out.sort();
        out.dedup();
        out
    }

    // Does everything that was put off.
    fn settle(&mut self, connection: &Connection) -> Result<(), Box<dyn Error + Sync + Send>> {
        let pending = std::mem::take(&mut self.pending);
        if pending.files {
            self.files.forget();
            self.on_disk.clear();
            for folder in &self.folders {
                collect_tap_files(folder, &mut self.on_disk);
            }
        }

        if pending.analysis {
            self.analyze();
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
    fn analyze(&mut self) {
        let files = self.files();
        let mut before = std::mem::take(&mut self.imports);
        for file in &files {
            let known = before.remove(file);
            let read = self.files.with(file, |text| match known {
                Some((same, imports)) if same == text => (same, imports),
                _ => (text.to_string(), load::includes(file, text)),
            });
            if let Ok(read) = read {
                self.imports.insert(file.clone(), read);
            }
        }

        let imported: HashSet<PathBuf> = self.imports.values().flat_map(|(_, imports)| imports).map(|path| self.files.canonical(path)).collect();
        let mut roots: Vec<PathBuf> = files.iter().filter(|f| !imported.contains(*f)).cloned().collect();
        if roots.is_empty() {
            roots = files;
        }

        let mut before: HashMap<PathBuf, Analysis> = std::mem::take(&mut self.analyses).into_iter().map(|a| (a.root.clone(), a)).collect();
        let mut stories: Vec<(PathBuf, Option<Analysis>)> = roots.into_iter().map(|root| {
            let same = before.remove(&root).filter(|analysis| analysis.is_current(&self.files));
            (root, same)
        }).collect();
        let mut changed: Vec<&mut (PathBuf, Option<Analysis>)> = stories.iter_mut().filter(|(_, same)| same.is_none()).collect();
        let each = changed.len().div_ceil(search::default_threads()).max(1);
        let mut shares: Vec<&mut [&mut (PathBuf, Option<Analysis>)]> = changed.chunks_mut(each).collect();
        search::on_threads(&mut shares, |_, share| {
            for (root, analysis) in share.iter_mut().map(|story| &mut **story) {
                *analysis = Some(Analysis::new(root.clone(), &self.files));
            }
        });
        self.analyses = stories.into_iter().filter_map(|(_, analysis)| analysis).collect();
    }

    // Queues the stories whose files are not as they were at their last search.
    fn plan_searches(&mut self) {
        self.waiting.clear();
        self.checked.retain(|root, _| self.analyses.iter().any(|a| a.root == *root));
        let mut wanted = false;
        for analysis in self.analyses.iter().rev() {
            let Some(model) = &analysis.model else {
                continue;
            };

            if self.running.as_ref().is_some_and(|running| running.root == analysis.root && analysis.is_from(&running.sources)) {
                wanted = true;
            } else if !self.checked.get(&analysis.root).is_some_and(|(sources, _)| analysis.is_from(sources)) {
                self.waiting.push((analysis.root.clone(), model.clone(), analysis.sources()));
            }
        }

        if !wanted && let Some(running) = &self.running {
            running.stop.store(true, Ordering::Relaxed);
        }
    }

    fn search_next(&mut self) {
        if self.running.is_some() {
            return;
        }

        let Some((root, model, sources)) = self.waiting.pop() else {
            return;
        };

        let stop = Arc::new(AtomicBool::new(false));
        self.running = Some(Running { root, sources, stop: stop.clone() });
        let sender = self.found.clone();
        let search = move || {
            let found = catch_unwind(AssertUnwindSafe(|| check::check_until(&model, search::default_threads(), STATE_LIMIT, &stop)));
            // Nobody listens any more once the server ends.
            let _ = sender.send(found.ok().flatten().map(|(diagnostics, _)| diagnostics));
        };

        if std::thread::Builder::new().spawn(search).is_err() {
            self.running = None;
        }
    }

    fn finish(&mut self, found: Found) {
        if let (Some(running), Some(found)) = (self.running.take(), found) {
            self.checked.insert(running.root, (running.sources, found));
        }

        self.pending.publish = true;
    }

    fn call_off(&mut self) {
        self.waiting.clear();
        if let Some(running) = &self.running {
            running.stop.store(true, Ordering::Relaxed);
        }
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
        for path in self.published.keys() {
            by_file.entry(path.clone()).or_default();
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

    // Notes what changed; the work waits until the editor asks something or is quiet for a moment.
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
                json(self.completion(&parameters::<lsp::CompletionParams>(params).ok_or_else(invalid)?.text_document_position.text_document.uri))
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
        let index = analysis.index.as_ref()?;
        let offset = analysis.map.offset(file, position.position.line, position.position.character);
        let occurrence = index.at(offset)?;
        Some((analysis, index, occurrence.symbol))
    }

    fn hover(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::Hover> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        let declared = &index.symbols[symbol];
        let file = analysis.map.file_of(declared.span.start)?;
        let source = &analysis.map.files[file];
        let local = declared.span.start - source.base;
        let (_, start) = source.line_at(local);
        let end = source.text[local..].find('\n').map_or(source.text.len(), |i| local + i);
        let line = source.text[start..end].trim();
        let value = format!("```tapestry\n{line}\n```\n{} `{}`", declared.kind.word(), declared.name);
        Some(lsp::Hover { contents: lsp::HoverContents::Markup(lsp::MarkupContent { kind: lsp::MarkupKind::Markdown, value }), range: None })
    }

    fn definition(&self, position: &lsp::TextDocumentPositionParams) -> Option<lsp::GotoDefinitionResponse> {
        let (analysis, index, symbol) = self.occurrence_at(position)?;
        Some(lsp::GotoDefinitionResponse::Scalar(self.location(&analysis.map, &index.symbols[symbol].span)))
    }

    fn references(&self, request: &lsp::ReferenceParams) -> Option<Vec<lsp::Location>> {
        let (analysis, index, symbol) = self.occurrence_at(&request.text_document_position)?;
        let include_declaration = request.context.include_declaration;
        Some(index.uses_of(symbol).filter(|o| include_declaration || !o.declaration).map(|o| self.location(&analysis.map, &o.span)).collect())
    }

    // `lsp_types::Uri` hashes only its text, so clippy's mutable-key warning is a false positive; WorkspaceEdit needs this map.
    #[allow(clippy::mutable_key_type)]
    fn rename(&self, request: &lsp::RenameParams) -> Result<lsp::WorkspaceEdit, String> {
        let single_word = matches!(lexer::tokenize(&request.new_name, 0).as_deref(), Ok([word, end]) if word.kind == TokenKind::Word(request.new_name.clone()) && end.kind == TokenKind::End);
        if !single_word || request.new_name == STAGE {
            return Err(format!("`{}` is not a valid name", request.new_name));
        }

        let Some((analysis, index, symbol)) = self.occurrence_at(&request.text_document_position) else {
            return Err("no name here".to_string());
        };

        let mut changes: HashMap<lsp::Uri, Vec<lsp::TextEdit>> = HashMap::new();
        for occurrence in index.uses_of(symbol) {
            let place = self.location(&analysis.map, &occurrence.span);
            changes.entry(place.uri).or_default().push(lsp::TextEdit { range: place.range, new_text: request.new_name.clone() });
        }

        Ok(lsp::WorkspaceEdit { changes: Some(changes), ..Default::default() })
    }

    fn outline(&self, uri: &lsp::Uri) -> Option<lsp::DocumentSymbolResponse> {
        let (analysis, file) = self.locate(uri)?;
        let index = analysis.index.as_ref()?;
        let in_file = |span: &Span| analysis.map.file_of(span.start) == Some(file);
        #[allow(deprecated)]
        let entry = |symbol: usize, children: Option<Vec<lsp::DocumentSymbol>>| {
            let declared = &index.symbols[symbol];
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
        for (i, declared) in index.symbols.iter().enumerate().filter(|(_, declared)| in_file(&declared.span)) {
            match declared.kind {
                SymbolKind::Parameter => {}
                SymbolKind::Constant | SymbolKind::Rule => {
                    if let Some(children) = out.last_mut().and_then(|owner| owner.children.as_mut()) {
                        children.push(entry(i, None));
                    }
                }
                SymbolKind::Enum | SymbolKind::Stage => out.push(entry(i, Some(Vec::new()))),
                _ => out.push(entry(i, None)),
            }
        }

        Some(lsp::DocumentSymbolResponse::Nested(out))
    }

    fn completion(&self, uri: &lsp::Uri) -> lsp::CompletionResponse {
        let mut items: Vec<lsp::CompletionItem> = KEYWORDS
            .iter()
            .map(|k| lsp::CompletionItem { label: k.to_string(), kind: Some(lsp::CompletionItemKind::KEYWORD), ..Default::default() })
            .collect();

        if let Some((analysis, _)) = self.locate(uri)
            && let Some(index) = &analysis.index
        {
            let mut seen = HashSet::new();
            for declared in index.symbols.iter().filter(|s| s.kind != SymbolKind::Parameter) {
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
        let index = analysis.index.as_ref()?;
        let mut spans: Vec<(Span, u32, u32)> = index.keywords.iter().map(|span| (span.clone(), 0, 0)).collect();
        spans.extend(index.occurrences.iter().map(|o| {
            let (token, modifiers) = token_type(index.symbols[o.symbol].kind);
            (o.span.clone(), token, modifiers | u32::from(o.declaration))
        }));
        spans.retain(|(span, ..)| analysis.map.file_of(span.start) == Some(file));
        spans.sort_by_key(|(span, ..)| span.start);
        spans.dedup_by_key(|(span, ..)| span.start);

        let mut data = Vec::new();
        let source = &analysis.map.files[file];
        let width = |from: usize, to: usize| source.text[from..to].encode_utf16().count() as u32;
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
    use lsp_server::RequestId;
    use serde_json::json;

    struct Client {
        connection: Connection,
        next_id: i32,
    }

    impl Client {
        fn request(&mut self, method: &str, params: Value) -> Response {
            self.next_id += 1;
            let id = RequestId::from(self.next_id);
            self.connection.sender.send(Message::Request(Request::new(id.clone(), method.to_string(), params))).unwrap();
            loop {
                match self.connection.receiver.recv().unwrap() {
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
                if let Message::Notification(n) = self.connection.receiver.recv().unwrap()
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

    #[test]
    fn server_answers_over_a_connection() {
        let directory = std::env::temp_dir().join(format!("tapestry-lsp-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("flags.tap"), "bool 텐페니_사망 = false;\nbool 타워_완료 = false;\nbool 계약_완료 = false;\n").unwrap();
        let main = "import \"flags.tap\";\nstart 텐페니_타워;\nstage 텐페니_타워 {\n    rule 구울_입주_협상 requires !텐페니_사망 && !타워_완료 { 타워_완료 = true; }\n    rule 텐페니_처형 requires !텐페니_사망 && !계약_완료 { 텐페니_사망 = true; 계약_완료 = true; }\n}\nending 둘_다_완료 requires 타워_완료 && 계약_완료;\n";
        std::fs::write(directory.join("main.tap"), main).unwrap();
        let folder = uri_of(&normalize(&directory));
        let main_uri = uri_of(&normalize(&directory.join("main.tap")));

        let (server_side, client_side) = Connection::memory();
        let server = std::thread::spawn(move || run(&server_side).unwrap());
        let mut client = Client { connection: client_side, next_id: 0 };
        client.request("initialize", json!({ "capabilities": {}, "workspaceFolders": [{ "uri": folder, "name": "test" }] }));
        client.notify("initialized", json!({}));

        // The full search runs at startup and finds Holloway's Tenpenny dead end.
        client.wait_for(&main_uri, "dead end");

        // `텐페니_사망` on line 4, column 30, is declared in the included file.
        let hover = client.request("textDocument/hover", position(&main_uri, 3, 30));
        assert!(hover.response_result.unwrap().to_string().contains("bool `텐페니_사망`"));
        let definition: lsp::Location = serde_json::from_value(client.request("textDocument/definition", position(&main_uri, 3, 30)).response_result.unwrap()).unwrap();
        assert!(definition.uri.as_str().ends_with("flags.tap"), "{}", definition.uri.as_str());
        assert_eq!(definition.range.start, lsp::Position { line: 0, character: 5 });

        let references: Vec<lsp::Location> = serde_json::from_value(
            client.request("textDocument/references", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 30 }, "context": { "includeDeclaration": true } })).response_result.unwrap(),
        )
        .unwrap();
        assert_eq!(references.len(), 4);

        let tokens: lsp::SemanticTokens = serde_json::from_value(client.request("textDocument/semanticTokens/full", json!({ "textDocument": { "uri": main_uri } })).response_result.unwrap()).unwrap();
        let first = &tokens.data[0];
        assert_eq!((first.delta_line, first.delta_start, first.length, first.token_type), (0, 0, 6, 0));

        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 30 }, "newName": "stage" }));
        assert!(refused.response_result.is_err(), "{refused:?}");
        let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 30 }, "newName": "두 단어" }));
        assert!(refused.response_result.is_err());

        // Typing an unknown name shows up before saving.
        let broken = main.replace("!타워_완료 {", "!모름 {");
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 2 }, "contentChanges": [{ "text": broken }] }));
        client.wait_for(&main_uri, "unknown name `모름`");

        // A long search neither holds up an answer nor outlives the text it is for.
        let names: Vec<String> = (0..22).map(|i| format!("황무지_{i}")).collect();
        let long = format!("enum 장소 {{ {} }}\nbool 방문[장소] = false;\nstart 메가톤;\nstage 메가톤 {{ rule 탐험(장소 x) requires !방문[x] {{ 방문[x] = true; }} }}\nending 끝;\n", names.join(", "));
        std::fs::write(directory.join("main.tap"), &long).unwrap();
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 3 }, "contentChanges": [{ "text": long }] }));
        client.notify("textDocument/didSave", json!({ "textDocument": { "uri": main_uri } }));
        let hover = client.request("textDocument/hover", position(&main_uri, 1, 6));
        assert!(hover.response_result.unwrap().to_string().contains("bool `방문`"));
        std::fs::write(directory.join("main.tap"), main).unwrap();
        client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 4 }, "contentChanges": [{ "text": main }] }));
        client.notify("textDocument/didSave", json!({ "textDocument": { "uri": main_uri } }));
        client.wait_for(&main_uri, "dead end");

        client.request("shutdown", Value::Null);
        client.notify("exit", Value::Null);
        server.join().unwrap();
    }
}