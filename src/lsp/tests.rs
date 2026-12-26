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
        self.connection
            .receiver
            .recv_timeout(std::time::Duration::from_secs(60))
            .unwrap()
    }

    fn request(&mut self, method: &str, params: Value) -> Response {
        self.next_id += 1;
        let id = RequestId::from(self.next_id);
        self.connection
            .sender
            .send(Message::Request(Request::new(
                id.clone(),
                method.to_string(),
                params,
            )))
            .unwrap();
        loop {
            match self.receive() {
                Message::Response(response) if response.id == id => return response,
                _ => {}
            }
        }
    }

    fn notify(&self, method: &str, params: Value) {
        self.connection
            .sender
            .send(Message::Notification(Notification::new(
                method.to_string(),
                params,
            )))
            .unwrap();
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
    let mut client = Client {
        connection: client_side,
        next_id: 0,
    };
    client.request("initialize", json!({ "capabilities": {}, "workspaceFolders": [{ "uri": uri_of(&normalize(directory)), "name": "test" }] }));
    client.notify("initialized", json!({}));
    (server, client)
}

fn flags(count: usize, rule: &str) -> String {
    let names: Vec<String> = (0..count).map(|i| format!("황무지_{i}")).collect();
    format!(
        "enum 장소 {{ {} }}\nbool 방문[장소] = false;\nstart 메가톤;\nstage 메가톤 {{ {rule} }}\nending 끝;\n",
        names.join(", ")
    )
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
    server.notify(Notification::new(
        "textDocument/didChange".to_string(),
        parameters,
    ));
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
    let story = |end: &str| {
        format!("import 공용;\nstart 볼트;\nstage 볼트 {{}}\nending {end} when(문 == 1);\n")
    };
    let (a_story, b_story) = (story("가"), story("나"));
    let (directory, mut server, _events, connections) = settled(&[
        ("공용.tap", "export const int 문 = 1;\n"),
        ("a.tap", &a_story),
        ("b.tap", &b_story),
    ]);
    change(
        &mut server,
        &directory.join("공용.tap"),
        "export const int 문 = 2;\n",
    );
    server
        .settle_for(&connections.0, Some(directory.join("a.tap")))
        .unwrap();
    let current = |server: &Server| {
        let mut names: Vec<String> = server
            .analyses
            .iter()
            .filter(|a| a.is_current(&server.files))
            .filter_map(|a| Some(a.root.file_name()?.to_string_lossy().into_owned()))
            .collect();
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
    let (directory, mut server, _events, connections) =
        settled(&[("a.tap", VAULT), ("b.tap", VAULT)]);
    let (a, b) = (
        normalize(&directory.join("a.tap")),
        normalize(&directory.join("b.tap")),
    );
    change(&mut server, &a, &VAULT.replace("탈출", "도망"));
    server.notify(Notification::new(
        "textDocument/didSave".to_string(),
        json!({ "textDocument": { "uri": uri_of(&b) } }),
    ));
    server.settle(&connections.0).unwrap();
    assert!(
        !server.unsearched.contains_key(&a)
            && !server.running.iter().any(|running| running.root == a)
    );
}

// A search that ran short of memory beside another one is repeated, even if the other one is over by then.
#[test]
fn a_search_that_ran_short_beside_another_is_repeated() {
    let (_directory, mut server, events, connections) =
        settled(&[("a.tap", VAULT), ("b.tap", VAULT)]);
    ground_all(&mut server, &events);
    server.settle(&connections.0).unwrap();
    let numbers: Vec<u64> = server
        .running
        .iter()
        .map(|running| running.number)
        .collect();
    assert_eq!(numbers.len(), 2);
    let ended = [(); 2].map(|_| events.recv_timeout(Duration::from_secs(60)).unwrap());
    assert!(
        ended
            .iter()
            .all(|event| matches!(event, Event::Searched(..)))
    );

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
    server.notify(Notification::new(
        "workspace/didChangeWatchedFiles".to_string(),
        json!({ "changes": [] }),
    ));
    server.settle(&connections.0).unwrap();
    assert!(server.running.is_empty());
}

// A used file outside the folders keeps its mistakes while its story is grounded again.
#[test]
fn a_file_outside_the_folders_does_not_flicker() {
    let main = "import flags;\nstart 볼트;\nstage 볼트 { }\nending 탈출;\n";
    let (directory, _, _, connections) = settled(&[
        ("flags.tap", "export const int 하나 = 모름;\n"),
        ("main.tap", main),
    ]);
    // As if only the one file was opened, without a folder.
    let (sender, events) = unbounded();
    let mut server = Server::new(Vec::new(), sender);
    change(&mut server, &directory.join("main.tap"), main);
    server.settle(&connections.0).unwrap();
    ground_all(&mut server, &events);
    server.settle(&connections.0).unwrap();
    let flags = directory.join("flags.tap");
    assert_eq!(server.published[&flags].len(), 1);

    change(
        &mut server,
        &directory.join("main.tap"),
        &format!("{main}\n"),
    );
    server.settle(&connections.0).unwrap();
    assert_eq!(server.published[&flags].len(), 1);
}

// Neither a story with more states than fit nor one that takes long to ground keeps the others waiting.
#[test]
fn a_huge_story_gives_way() {
    let directory = Folder::new();
    std::fs::write(
        directory.join("a.tap"),
        flags(60, "rule 탐험[장소 x] when(!방문[x]) { 방문[x] = true; }"),
    )
    .unwrap();
    std::fs::write(
        directory.join("b.tap"),
        flags(
            1500,
            "rule 이동[장소 x, 장소 y] when(!방문[x] && !방문[y]) { 방문[x] = true; }",
        ),
    )
    .unwrap();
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
    client.notify(
        "textDocument/didSave",
        json!({ "textDocument": { "uri": uri } }),
    );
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
    assert!(
        hover
            .response_result
            .unwrap()
            .to_string()
            .contains("bool `텐페니_사망`")
    );
    let definition: lsp::Location = serde_json::from_value(
        client
            .request("textDocument/definition", position(&main_uri, 3, 26))
            .response_result
            .unwrap(),
    )
    .unwrap();
    assert!(
        definition.uri.as_str().ends_with("flags.tap"),
        "{}",
        definition.uri.as_str()
    );
    assert_eq!(
        definition.range.start,
        lsp::Position {
            line: 0,
            character: 12
        }
    );

    let references: Vec<lsp::Location> = serde_json::from_value(
        client.request("textDocument/references", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "context": { "includeDeclaration": true } })).response_result.unwrap(),
    )
    .unwrap();
    assert_eq!(references.len(), 4);

    let tokens: lsp::SemanticTokens = serde_json::from_value(
        client
            .request(
                "textDocument/semanticTokens/full",
                json!({ "textDocument": { "uri": main_uri } }),
            )
            .response_result
            .unwrap(),
    )
    .unwrap();
    let first = &tokens.data[0];
    assert_eq!(
        (
            first.delta_line,
            first.delta_start,
            first.length,
            first.token_type
        ),
        (0, 0, 6, 0)
    );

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
    let long = format!(
        "enum 장소 {{ {} }}\nbool 방문[장소] = false;\nstart 메가톤;\nstage 메가톤 {{ rule 탐험[장소 x] when(!방문[x]) {{ 방문[x] = true; }} }}\nending 끝;\n",
        names.join(", ")
    );
    std::fs::write(directory.join("main.tap"), &long).unwrap();
    client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 3 }, "contentChanges": [{ "text": long }] }));
    client.notify(
        "textDocument/didSave",
        json!({ "textDocument": { "uri": main_uri } }),
    );
    let hover = client.request("textDocument/hover", position(&main_uri, 1, 6));
    assert!(
        hover
            .response_result
            .unwrap()
            .to_string()
            .contains("bool `방문`")
    );
    std::fs::write(directory.join("main.tap"), main).unwrap();
    client.notify("textDocument/didChange", json!({ "textDocument": { "uri": main_uri, "version": 4 }, "contentChanges": [{ "text": main }] }));
    client.notify(
        "textDocument/didSave",
        json!({ "textDocument": { "uri": main_uri } }),
    );
    client.wait_for(&main_uri, "dead end");

    // A name is renamed in every story that uses its file, and completion offers only what a file can see.
    std::fs::create_dir_all(directory.join("공용")).unwrap();
    std::fs::write(
        directory.join("공용/가.tap"),
        "import 공용.나;\nconst int 둘 = 하나 + 1;\n",
    )
    .unwrap();
    std::fs::write(
        directory.join("공용/나.tap"),
        "export const int 하나 = 1;\n",
    )
    .unwrap();
    std::fs::write(
        directory.join("second.tap"),
        "import flags;\nimport 공용.가;\nstart 곳;\nstage 곳 { }\nending 끝 when(!텐페니_사망);\n",
    )
    .unwrap();
    std::fs::write(directory.join("flags.tap"), "export bool 텐페니_사망 = false;\nexport bool 타워_완료 = false;\nexport bool 계약_완료 = false;\nbool 비밀 = false;\n").unwrap();
    client.notify("workspace/didChangeWatchedFiles", json!({ "changes": [] }));
    let renamed = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 3, "character": 26 }, "newName": "텐페니_없음" })).response_result.unwrap();
    let places: Vec<usize> = renamed["changes"]
        .as_object()
        .unwrap()
        .values()
        .map(|edits| edits.as_array().unwrap().len())
        .collect();
    assert_eq!(
        (places.len(), places.iter().sum::<usize>()),
        (3, 5),
        "{renamed}"
    );
    let refused = client.request("textDocument/rename", json!({ "textDocument": { "uri": main_uri }, "position": { "line": 0, "character": 7 }, "newName": "다른_이름" }));
    assert!(refused.response_result.is_err(), "{refused:?}");
    let module: lsp::Location = serde_json::from_value(
        client
            .request("textDocument/definition", position(&main_uri, 0, 7))
            .response_result
            .unwrap(),
    )
    .unwrap();
    assert!(module.uri.as_str().ends_with("flags.tap"));
    // A file in a folder is read as a part of the story above it, where its paths start.
    let inner_uri = uri_of(&normalize(&directory.join("공용/가.tap")));
    let inner: lsp::Location = serde_json::from_value(
        client
            .request("textDocument/definition", position(&inner_uri, 1, 15))
            .response_result
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        inner.uri,
        uri_of(&normalize(&directory.join("공용/나.tap")))
    );
    let offered = client
        .request("textDocument/completion", position(&main_uri, 3, 26))
        .response_result
        .unwrap()
        .to_string();
    assert!(
        offered.contains("타워_완료") && offered.contains("\"flags\"") && !offered.contains("비밀"),
        "{offered}"
    );

    client.request("shutdown", Value::Null);
    client.notify("exit", Value::Null);
    server.join().unwrap();
}

#[test]
fn completion_knows_what_is_in_scope() {
    let source = "enum 동료 { 도그미트 }\nbool 떠남[동료] = false;\nstage 메가톤 { rule 이별[동료 누구] when(fold.all(동료 모두, 떠남[모두])) { const int 몫 = 1; foreach (동료 각자) { 떠남[각자] = true; } 떠남[누구] = ; } rule 다음 { } }";
    let (tokens, _) = lexer::tokenize(source, 0);
    let index = Index::new(
        &load::load(
            Path::new("main.tap"),
            &mut SourceMap::default(),
            &Only(source),
        )
        .unwrap(),
    );
    let offered = |before: &str| -> Vec<&str> {
        let offset = source.find(before).unwrap() + before.len();
        {
            let scope = Scope::new(&tokens, offset);
            index
                .names
                .symbols
                .iter()
                .filter(|s| {
                    matches!(s.kind, SymbolKind::Parameter | SymbolKind::Local) && scope.reaches(s)
                })
                .map(|s| s.name.as_str())
                .collect()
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
