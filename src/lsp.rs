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

mod analysis;
mod files;
mod kinds;
mod rename;
mod requests;
#[cfg(test)]
mod tests;

use analysis::*;
use files::*;
pub use kinds::*;
pub(crate) use requests::*;

// Work on another thread, which is called off when nobody holds this any more.
struct Work(Arc<AtomicBool>);

impl Drop for Work {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Relaxed);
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
