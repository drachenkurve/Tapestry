use super::*;

#[test]
fn a_missing_import_says_where_paths_start() {
    let (_, loaded) = load_files(&[(
        "이야기/main.tap",
        "import 상태;\nstart 메가톤;\nstage 메가톤 { }\nending 끝;",
    )]);
    let errors = loaded.unwrap_err();
    assert!(errors[0].message.starts_with("cannot read"), "{errors:?}");
    assert!(
        errors[0].notes[0]
            .starts_with("an `import` starts at the folder of the file that is checked, `"),
        "{errors:?}"
    );
    assert!(errors[0].notes[0].ends_with("이야기`"), "{errors:?}");
}

const LOOT: &str = "start 메가톤;\nstage 메가톤 {\n rule 약탈 when(캡 < 3) { 캡 += 1; }\n}\n\nending 끝 when(캡 == 3);\n";

#[test]
fn a_module_shares_only_what_it_exports() {
    let main = format!("import 상태;\n{LOOT}");
    assert_eq!(
        file_messages(&[
            ("main.tap", &main),
            ("상태.tap", "export int[0, 3] 캡 = 0;")
        ]),
        Vec::<String>::new()
    );
    assert_eq!(
        file_messages(&[("main.tap", &main), ("상태.tap", "int[0, 3] 캡 = 0;")])[0],
        "`캡` is not exported by `상태`"
    );
    assert!(file_messages(&[("main.tap", &main)])[0].starts_with("cannot read `"));
    assert_eq!(
        file_messages(&[("main.tap", "import main;")]),
        ["`main` uses itself"]
    );
    assert_eq!(
        file_messages(&[("main.tap", "import 공용.math;"), ("공용/math.tap", "")]),
        ["`math` is a built-in module, so no file can have its name"]
    );

    // The built-in module needs its `import` like any other, in each file that calls it.
    let main = format!("import 상태;\n{LOOT}");
    let state = "export int[0, 3] 캡 = math.min(0, 1);";
    assert_eq!(
        file_messages(&[
            ("main.tap", &format!("import math;\n{main}")),
            ("상태.tap", state)
        ]),
        ["`math` is not imported in this file"]
    );
    assert_eq!(
        file_messages(&[
            ("main.tap", &main),
            ("상태.tap", &format!("{state}\nimport math;"))
        ]),
        Vec::<String>::new()
    );

    // A folder is a part of the path, and equal private names have nothing to do with each other.
    let main =
        format!("import 공용.상태;\nbool 비밀 = false;\nassert 비밀임 invariably(!비밀);\n{LOOT}");
    let state = "export int[0, 3] 캡 = 0;\nint[0, 9] 비밀 = 5;\nassert 다섯 invariably(비밀 == 5);";
    assert_eq!(
        file_messages(&[("main.tap", &main), ("공용/상태.tap", state)]),
        Vec::<String>::new()
    );

    // What a used module uses is not passed on.
    let files = [
        ("main.tap", format!("import 중간;\n{LOOT}")),
        ("중간.tap", "import 상태;".to_string()),
        ("상태.tap", "export int[0, 3] 캡 = 0;".to_string()),
    ];
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(name, text)| (*name, text.as_str()))
        .collect();
    assert_eq!(file_messages(&files)[0], "unknown name `캡`");
}

#[test]
fn a_name_exported_by_two_modules_needs_its_module() {
    let main = |name: &str| format!("import 가;\nimport 나;\n{}", LOOT.replace("캡", name));
    let used = |main: &str| {
        file_messages(&[
            ("main.tap", main),
            ("가.tap", "export int[0, 3] 캡 = 0;"),
            (
                "나.tap",
                "export int[0, 9] 캡 = 0;\nassert 그대로 invariably(캡 == 0);",
            ),
        ])
    };
    assert_eq!(
        used(&main("캡"))[0],
        "`캡` is exported by both `가` and `나`"
    );
    assert_eq!(used(&main("가.캡")), Vec::<String>::new());
    assert_eq!(used(&main("다.캡"))[0], "unknown module `다`");

    // An own name comes first.
    assert_eq!(
        used(&format!(
            "import 가;\nimport 나;\nint[0, 3] 캡 = 0;\nassert 안_씀 invariably(가.캡 == 0);\n{LOOT}"
        )),
        Vec::<String>::new()
    );
}

// The endings, asserts and checkpoints of every loaded file are in the story, exported or not.
#[test]
fn what_imported_files_hold_joins_the_story() {
    let main = "import 볼트;\nstart 메가톤;\nstage 메가톤 { rule 떠나기 { stage = 볼트_안; } }\nfallback ending 끝;";
    let vault = "bool 쉬었음 = false;\nexport stage 볼트_안 { rule 쉬기 when(!쉬었음) { 쉬었음 = true; } }\nassert 안_쉼 !possibly(fires(볼트_안.쉬기));\ncheckpoint 안에서 { stage = 볼트_안; }";
    let messages = file_messages(&[("main.tap", main), ("볼트.tap", vault)]);
    assert!(
        messages
            .iter()
            .any(|message| message == "assert `안_쉼` failed"),
        "{messages:?}"
    );
    let (_, model) = load_files(&[("main.tap", main), ("볼트.tap", vault)]);
    let model = model.unwrap().unwrap();
    // The checkpoints hold `start` first.
    assert_eq!((model.asserts.len(), model.checkpoints.len()), (1, 2));
    assert_eq!(
        file_messages(&[
            ("main.tap", main),
            (
                "볼트.tap",
                &vault.replace("assert 안_쉼", "export assert 안_쉼")
            )
        ])[0],
        "`assert` cannot be exported"
    );
}

#[test]
fn modules_may_use_each_other_and_are_read_once() {
    let main = format!("import 가;\nimport 나;\nimport 상태;\n{LOOT}");
    let files = [
        ("main.tap", main.as_str()),
        ("가.tap", "import 나;\nexport const int 하나 = 1;"),
        (
            "나.tap",
            "import 가;\nimport 상태;\nexport const int 둘 = 하나 + 1;\nassert 셋 possibly(캡 == 둘 + 하나);",
        ),
        ("상태.tap", "export int[0, 3] 캡 = 0;"),
    ];
    assert_eq!(file_messages(&files), Vec::<String>::new());
    assert_eq!(load_files(&files).0.files.len(), 4);
}

#[test]
fn stages_rules_and_endings_cross_modules() {
    let main = "import 볼트;\nstart 메가톤;\nstage 메가톤 { rule 떠나기 { stage = 볼트_안; } }\nfallback ending 여기;\nassert 쉼 possibly(fires(볼트_안.쉬기)) && possibly(fires(볼트.쉬기)) && possibly(fires(쉬기)) && !possibly(ends(여기));";
    let vault = "bool 쉬었음 = false;\nexport stage 볼트_안 { rule 쉬기 limit(1) { 쉬었음 = true; } }\nexport ending 먼저 when(쉬었음);";
    let (_, model) = load_files(&[("main.tap", main), ("볼트.tap", vault)]);
    let (diagnostics, summary) =
        check::check(&model.unwrap().unwrap(), 4, search::STATE_LIMIT, false);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(
        found,
        [
            "ending `여기` is unreachable",
            "every play from `start` that ends matches another ending"
        ]
    );
    // An ending of another file is in the story, exported or not.
    assert_eq!(summary.reached, ["먼저"]);
    let (_, model) = load_files(&[
        ("main.tap", main),
        ("볼트.tap", &vault.replace("export ending", "ending")),
    ]);
    assert_eq!(
        check::check(&model.unwrap().unwrap(), 4, search::STATE_LIMIT, false)
            .1
            .reached,
        ["먼저"]
    );

    assert_eq!(
        file_messages(&[
            (
                "main.tap",
                &main.replace("import 볼트;", "import 볼트;\nimport 둘째;")
            ),
            ("볼트.tap", vault),
            ("둘째.tap", "start 곳; export stage 곳 { }")
        ])[0],
        "`start` is only allowed in the file that is checked"
    );
    assert_eq!(file_messages(&[("볼트.tap", vault)]), ["no start"]);
    assert_eq!(
        file_messages(&[("볼트.tap", "stage 곳 { rule 가기 { stage = 없음; } }")]),
        ["unknown stage `없음`"]
    );
}

#[test]
fn enum_of_only_duplicate_constants_reports_without_panicking() {
    let source = "
        enum 동료 { 도그미트 }
        enum 개 { 도그미트 }
        개 친구 = 도그미트;
        bool 짖음(개 x) { return true; }
        start 황무지;
        stage 황무지 {
            rule 산책 when(친구) { }
        }
    ";

    let found = messages(source);
    assert!(
        has(&found, "constant `도그미트` is declared twice"),
        "{found:?}"
    );
}

#[test]
fn missing_root_file_reports_without_panicking() {
    let mut map = SourceMap::default();
    let errors = load(Path::new("no-such-file.tap"), &mut map).unwrap_err();
    assert!(
        errors[0]
            .render(&map)
            .starts_with("error: cannot read `no-such-file.tap`")
    );
}

#[test]
fn a_long_chain_of_modules_works() {
    let directory = Folder::new();
    for i in 0..1000 {
        std::fs::write(
            directory.join(format!("m{i}.tap")),
            format!("import m{};", i + 1),
        )
        .unwrap();
    }

    std::fs::write(directory.join("m1000.tap"), "ending 깊은_끝;").unwrap();
    std::fs::write(
        directory.join("m0.tap"),
        "import m1; start 메가톤; stage 메가톤 { } ending 끝;",
    )
    .unwrap();
    let model = load(&directory.join("m0.tap"), &mut SourceMap::default());
    // The ending at the far end of the chain is in the story too.
    assert_eq!(model.unwrap().unwrap().endings.len(), 2);
}

#[test]
fn every_path_starts_at_the_folder_of_the_root() {
    let main = format!("import 공용.상태;\n{LOOT}");
    let files = [
        ("main.tap", main.as_str()),
        (
            "공용/상태.tap",
            "import 공용.돈;\nimport 위;\nexport int[0, 3] 캡 = 처음 + 끝;",
        ),
        ("공용/돈.tap", "export const int 처음 = 0;"),
        ("위.tap", "export const int 끝 = 0;"),
    ];
    assert_eq!(file_messages(&files), Vec::<String>::new());
}

// The folds live in the built-in module `fold`, so their names are free for anything else.
#[test]
fn folds_come_from_their_module() {
    let story = "enum 동료 { 도그미트 } int[0, 3] sum = 1; bool all = true; start 메가톤; stage 메가톤 {} ending 끝 when(all && fold.all(동료 x, sum == 1));";
    assert_eq!(messages(story), Vec::<String>::new());
    let path = Folder::new();
    std::fs::write(path.join("main.tap"), story).unwrap();
    let errors = load(&path.join("main.tap"), &mut SourceMap::default()).unwrap_err();
    assert_eq!(
        errors
            .iter()
            .map(|e| e.message.as_str())
            .collect::<Vec<_>>(),
        ["`fold` is not imported in this file"]
    );
    assert_eq!(
        messages(&story.replace("fold.all", "fold.every")),
        ["expected `all`, `any`, `count`, `sum`, `min` or `max`, found `every`"]
    );
}

// Completion offers a parameter inside its function, a local const up to the end of its block, and the name a fold binds only inside its brackets.
#[test]
fn completion_offers_what_is_in_scope() {
    let source = "import fold; enum 동료 { 가 } int 함수(int 인자) { int 지역 = 인자; return 지역; } int sum(int 값) { return 값; } start 메가톤; stage 메가톤 {} ending 끝 when(fold.all(동료 묶음, true) && true);";
    let directory = Folder::new();
    std::fs::write(directory.join("main.tap"), source).unwrap();
    let mut map = SourceMap::default();
    let loaded = crate::load::load(&directory.join("main.tap"), &mut map, &crate::load::Disk)
        .ok()
        .unwrap();
    let index = crate::index::Index::new(&loaded);
    let base = map.files[0].base;
    let (tokens, _) = crate::lexer::tokenize(source, base);
    let seen = |marker: &str| {
        let offset = base + source.find(marker).unwrap();
        let scope = crate::lsp::Scope::new(&tokens, offset);
        let mut names: Vec<&str> = index
            .names
            .symbols
            .iter()
            .filter(|s| {
                matches!(
                    s.kind,
                    crate::names::SymbolKind::Parameter | crate::names::SymbolKind::Local
                ) && scope.reaches(s)
            })
            .map(|s| s.name.as_str())
            .collect();
        names.sort_unstable();
        names
    };
    assert_eq!(seen("return 지역"), ["인자", "지역"]);
    // A function named like a fold is not one.
    assert_eq!(seen("return 값"), ["값"]);
    assert_eq!(seen("start 메가톤"), Vec::<&str>::new());
    assert_eq!(seen("true) &&"), ["묶음"]);
    assert_eq!(seen("&& true);"), Vec::<&str>::new());
}
