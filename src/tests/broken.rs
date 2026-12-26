use super::*;

#[test]
fn parse_error_points_at_hangul_with_wide_carets() {
    let (map, model) = model("int[0, 3] 캡 = 0;\nstage 메가톤 { 규칙 }");
    let diagnostics = model.unwrap_err();
    assert_eq!(diagnostics.len(), 1);
    let out = diagnostics[0].render(&map);
    assert!(out.contains("main.tap:2:13"), "{out}");
    assert!(
        out.contains(&format!("  | {}^^^^ here", " ".repeat(15))),
        "{out}"
    );
}

// A line ends at `\n`, `\r\n` or a `\r` alone, and a column is counted on any line, however long.
#[test]
fn lines_end_at_any_line_break() {
    let (map, model) = model("int[0, 3] 캡 = 0; // 메모\rstage 메가톤 { 규칙 }");
    let out = model.unwrap_err()[0].render(&map);
    assert!(out.contains("main.tap:2:"), "{out}");

    let long = "가".repeat(1000) + "\r\n" + &"나".repeat(1000) + "\r끝";
    let mut map = SourceMap::default();
    map.add(Path::new("x.tap"), long.clone());
    let middle = long.find('나').unwrap() + 3 * 700;
    assert_eq!(map.position(long.find('끝').unwrap()), Some((0, 2, 0)));
    assert_eq!(map.position(middle), Some((0, 1, 700)));
    assert_eq!(map.offset(0, 1, 700), middle);
    assert_eq!(map.offset(0, 1, 5000), long.find("\r끝").unwrap());
}

#[test]
fn an_error_after_a_carriage_return_at_the_end_is_shown_on_its_line() {
    let (map, model) = model("start 메가톤\r");
    let diagnostics = model.unwrap_err();
    // A `\r` alone ends the line, so the end of the file is on the next one, as after a `\n`.
    assert!(
        diagnostics[0].render(&map).contains("main.tap:2:1\n"),
        "{}",
        diagnostics[0].render(&map)
    );
}

// Run with `cargo test -- --ignored` after changing the lexer, the parser or the grounder: broken sources must give errors, never a crash.
#[test]
#[ignore]
fn broken_sources_never_crash() {
    let mut seed: u64 = std::env::var("TAPESTRY_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0x9E37_79B9_7F4A_7C15);
    let mut random = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };

    let extra = [
        "-",
        "!",
        "(",
        ")",
        "{",
        "}",
        "[",
        "]",
        ";",
        "=",
        "==",
        "<",
        "+",
        "--",
        ".",
        "*",
        "/",
        "%",
        "*=",
        "$\"",
        "{x}",
        "\"{\"",
        ",",
        "math.max(a, b)",
        "math.",
        "fold.min(상점 x, ",
        "fold.max(상점 x, ",
        "export",
        "import",
        "print(\"x\");",
        "const int z = a;",
        "k(1)",
        "return 1;",
        "odd()",
        "if (f) {",
        "}",
        "when",
        "all",
        "any(상점 x)",
        "foreach (상점 x)",
        "count(상점 x)",
        "sum(상점 x)",
        "times",
        "stage",
        "limit",
        "clamp",
        "const",
        "true",
        "2147483647",
        "p",
        "x",
        "a",
        "/*",
        "\"",
    ];
    let (mut valid, mut broken) = (0, 0);
    for _ in 0..4000 {
        let source = random_story(&mut random);
        let mut words: Vec<&str> = source.split_inclusive([' ', '\n']).collect();
        for _ in 0..=random(3) {
            let at = random(words.len() as u64) as usize;
            match random(5) {
                0 => drop(words.remove(at)),
                1 => words.insert(at, extra[random(extra.len() as u64) as usize]),
                2 => words[at] = extra[random(extra.len() as u64) as usize],
                3 => words[at] = words[random(words.len() as u64) as usize],
                _ => {
                    let other = random(words.len() as u64) as usize;
                    words.swap(at, other);
                }
            }
        }

        let text = words.join(" ");
        match std::panic::catch_unwind(|| {
            model(&text)
                .1
                .map(|model| check::check(&model, 1, 5_000, false))
                .map(|_| ())
        }) {
            Ok(Ok(())) => valid += 1,
            Ok(Err(errors)) => {
                assert!(!errors.is_empty(), "no reason given:\n{text}");
                broken += 1;
            }
            Err(_) => panic!("crashed on:\n{text}"),
        }
    }

    println!("{valid} still valid, {broken} rejected");
}

// Whatever a story holds, it ends in a result or an error, never in a crash.
#[test]
fn extreme_stories_give_errors_not_crashes() {
    let story = |declarations: &str, effect: &str, ending: &str| {
        format!(
            "bool 떠남 = false; {declarations} start 메가톤; stage 메가톤 {{ rule 이별 limit(1) {{ {effect} 떠남 = true; }} }} ending 끝 when({ending});"
        )
    };
    let nested = |open: &str, middle: &str, close: &str, n: usize| {
        format!("{}{middle}{}", open.repeat(n), close.repeat(n))
    };
    // Any depth works: nothing that reads, grounds or searches a story recurses.
    let n = 20_000;
    let calls = |first: &str, mark: &str| {
        (1..n).fold(format!("bool c0() {{ return {first}; }}"), |all, i| {
            all + &format!(" bool c{i}() {{ return {mark}c{}(); }}", i - 1)
        })
    };
    let chain = |first: &str, kind: &str| {
        (1..n).fold(format!("const {kind} c0 = {first};"), |all, i| {
            all + &format!(" const {kind} c{i} = c{};", i - 1)
        })
    };
    let backward = |first: &str| {
        (1..n)
            .rev()
            .map(|i| format!("const bool c{i} = !c{}; ", i - 1))
            .collect::<String>()
            + &format!("const bool c0 = {first};")
    };
    let twice = (1..n).fold("bool c0() { return 떠남; }".to_string(), |all, i| {
        all + &format!(" bool c{i}() {{ return c{}() && c{}(); }}", i - 1, i - 1)
    });
    for source in [
        story("", "", &nested("(", "떠남", ")", n)),
        story("", "", &nested("!", "떠남", "", n)),
        story(
            "",
            "",
            &format!("떠남 && 1 == {}", nested("- ", "1", "", n)),
        ),
        story(
            "",
            "",
            &format!("떠남 && 1 == {}", nested("-(", "1", ")", n)),
        ),
        story("", "", &nested("!(떠남 && ", "!떠남", ")", n + 1)),
        story(
            "enum 상점 { 고물상 }",
            "",
            &format!("떠남 && {}", nested("fold.any(상점 x, ", "떠남", ")", n)),
        ),
        story(
            "enum 상점 { 고물상 }",
            "",
            &format!(
                "떠남 && {} == 1",
                nested("fold.count(상점 x, 1 == ", "1", ")", n)
            ),
        ),
        story(
            "enum 상점 { 고물상 }",
            "",
            &format!("떠남 && {} == 1", nested("fold.sum(상점 x, ", "1", ")", n)),
        ),
        story("", &nested("if (!떠남) { ", "", "}", n), "떠남"),
        story(
            "enum 상점 { 고물상 }",
            &nested("foreach (상점 x) { ", "", "}", n),
            "떠남",
        ),
        story(
            "",
            &format!("if (떠남) {{ }} {}", "else if (떠남) { } ".repeat(n)),
            "떠남",
        ),
        story("", "", "떠남")
            + &format!(" assert 확인 {};", nested("!", "possibly(ends(끝))", "", n)),
        story("", "", "떠남")
            + &format!(
                " assert 확인 {};",
                nested("(", "possibly(ends(끝))", ")", n)
            ),
        story("", "", "떠남") + &format!(" assert 확인 {};", nested("possibly(", "true", ")", n)),
        // Each const reads the one before three times, and the sum is multiplied as it grows: both stay linear.
        story(
            &format!(
                "int 사슬(int x) {{ const int a0 = x; {} return a{}; }}",
                (1..n)
                    .map(|i| format!("const int a{i} = a{} + a{} - a{};", i - 1, i - 1, i - 1))
                    .collect::<String>(),
                n - 1
            ),
            "",
            "떠남 && 사슬(1) == 1",
        ),
        story(
            "",
            "",
            &format!("떠남 && {}1{} >= 0", "(".repeat(n), ") * 1 + 1".repeat(n)),
        ),
        story("enum 상점 { 고물상 }", "", "떠남")
            + &format!(
                " assert 확인 possibly({});",
                nested("fold.any(상점 x, possibly(", "true", "))", n)
            ),
        story(&calls("떠남", ""), "", &format!("c{}()", n - 1)),
        story(&calls("!떠남", "!"), "", &format!("c{}()", n - 1)),
        // Each function calls the one before twice: it is compiled once, and works out each call once in a state.
        story(&twice, "", &format!("c{}()", n - 1)),
        // Calls nested in sums, indexes and folds nested in calls: arguments are checked from a list, and each call once.
        story(
            "int 그대로(int x) { return x; }",
            "",
            &format!("떠남 && {}0{} >= 0", "그대로(1 + ".repeat(n), ")".repeat(n)),
        ),
        story(
            "enum 동료 { 가, 나 } 동료 고름(동료 x, int k) { return x; } int[0, 3] 값[동료] = 0;",
            "",
            &format!(
                "떠남 && {}0{} >= 0",
                "값[고름(가, 1 + ".repeat(n),
                ")]".repeat(n)
            ),
        ),
        story(
            "enum 상점 { 고물상 } int 그대로(int x) { return x; }",
            "",
            &format!(
                "떠남 && {}0{} >= 0",
                (0..n)
                    .map(|i| format!("그대로(fold.sum(상점 x{i}, "))
                    .collect::<String>(),
                "))".repeat(n)
            ),
        ),
        story(&backward("true"), "", &format!("떠남 && !c{}", n - 1)),
        story(
            &format!(
                "bool 깊음() {{ {} return 떠남; }}",
                nested("if (떠남) { ", "", "}", n)
            ),
            "",
            "깊음()",
        ),
        story(
            &format!(
                "bool 깊음() {{ if (떠남) {{ return true; }} {} return 떠남; }}",
                "else if (떠남) { } ".repeat(n)
            ),
            "",
            "깊음()",
        ),
        story(
            &format!("{} int[0, c{}] 캡 = 0;", chain("1", "int"), n - 1),
            "",
            "떠남 && 캡 == 0",
        ),
        story(
            &format!("{} bool 켜짐 = c{};", chain("true", "bool"), n - 1),
            "",
            "떠남 && 켜짐",
        ),
        // A const that names the one before stands for the first, and values kept in a function are not copied at each `if`.
        story(
            &format!("int 별칭() {{ {} return c{}; }}", chain("1", "int"), n - 1),
            "",
            "떠남 && 별칭() == 1",
        ),
        story(
            &format!(
                "int 많음() {{ {} {} return a0; }}",
                (0..n)
                    .map(|i| format!("int a{i} = {i};"))
                    .collect::<String>(),
                (0..n)
                    .map(|i| format!("if (떠남) {{ a{i} = a{i} + 1; }}"))
                    .collect::<String>()
            ),
            "",
            "떠남 && 많음() >= 0",
        ),
        // Each table reads the one before twice: an entry worked out before is read as its value.
        story(
            &format!(
                "enum 상점 {{ 고물상 }} const int t0[상점] = 0; {}",
                (1..n)
                    .map(|i| format!(
                        "const int t{i}[상점] = t{}[고물상] + t{}[고물상]; ",
                        i - 1,
                        i - 1
                    ))
                    .collect::<String>()
            ),
            "",
            &format!("떠남 && t{}[고물상] == 0", n - 1),
        ),
    ] {
        // A binder that hides the one around it is the only mistake.
        let found = messages(&source);
        assert!(
            found
                .iter()
                .all(|message| message == "name `x` is declared twice"),
            "{}: {:?}",
            source.chars().take(200).collect::<String>(),
            found.first()
        );
    }

    let circle = format!(
        "const bool c0 = c{}; {}",
        n - 1,
        chain("true", "bool").split_once(';').unwrap().1
    );
    assert_eq!(
        messages(&story(&circle, "", "떠남")),
        ["const `c0` refers to itself"]
    );

    let doubling = |first: &str| {
        (1..60).fold(format!("const bool c0 = {first};"), |all, i| {
            all + &format!(" const bool c{i} = c{} && c{};", i - 1, i - 1)
        })
    };
    let many = format!(
        "enum 상점 {{ {} }}",
        (0..40)
            .map(|i| format!("k{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let all = |word: &str, after: &str| {
        (0..8)
            .map(|i| format!("{word}(상점 x{i}) {after}"))
            .collect::<String>()
    };
    let parameters = (0..5)
        .map(|i| format!("상점 x{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    for source in [
        story(
            &format!("{many} bool 방문[{}] = false;", ["상점"; 8].join(", ")),
            "",
            "떠남",
        ),
        story(
            &format!("{many} bool 방문[{}] = false;", ["상점"; 4].join(", ")),
            "",
            "떠남",
        ),
        story(
            &many,
            "",
            &format!(
                "{}떠남{}",
                (0..8)
                    .map(|i| format!("fold.any(상점 x{i}, "))
                    .collect::<String>(),
                ")".repeat(8)
            ),
        ),
        story(
            &many,
            &format!("{}{}", all("foreach ", "{ "), "}".repeat(8)),
            "떠남",
        ),
        story(&many, "", "떠남").replace("이별 limit", &format!("이별[{parameters}] limit")),
        // More entries than a number holds.
        story(
            &format!(
                "enum 둘 {{ 가, 나 }} 둘 고른 = 가; const int 표[{}] = 1;",
                ["둘"; 64].join(", ")
            ),
            "",
            &format!("떠남 && 표[{}] == 1", ["고른"; 64].join(", ")),
        ),
    ] {
        assert_eq!(messages(&source), ["the story is too large"]);
    }

    // A const that is worked out before the search is worked out once, however often it is used.
    assert_eq!(
        messages(&story(
            &format!("{} bool 켜짐 = c59;", doubling("true")),
            "",
            "떠남 && 켜짐"
        )),
        Vec::<String>::new()
    );
}
