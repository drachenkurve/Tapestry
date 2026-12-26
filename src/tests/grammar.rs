use super::*;

#[test]
fn name_errors_are_collected() {
    let source = "
        bool 핍보이 = false;
        start 없는_장소;
        stage 볼트101 {
            rule 가 when(핍보이 >= 1) { 모름 += 1; }
        }
    ";
    let found = messages(source);
    assert!(
        has(
            &found,
            "`핍보이` is a bool and cannot be compared with an int"
        ),
        "{found:?}"
    );
    assert!(has(&found, "unknown name `모름`"), "{found:?}");
    assert!(has(&found, "unknown stage `없는_장소`"), "{found:?}");
}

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

// The functions of the built-in modules and other words can be names; the reserved words cannot.
#[test]
fn only_reserved_words_cannot_be_names() {
    let source = "
        enum value { sum, abs }
        bool not = false;
        bool move[value] = false;
        int[0, 2] max = 0;
        int min() { return max; }
        start count;
        stage count {
            rule all limit(1) when(min() == 0 && !not) { max += 1; move[sum] = true; }
        }

        ending any when(max == 1 && move[sum]);
    ";
    assert_eq!(messages(source), Vec::<String>::new());
    for (declaration, word) in [
        ("enum start { 가 }", "start"),
        ("enum ending { 가 }", "ending"),
        ("bool rule = false;", "rule"),
        ("int[0, 1] return = 0;", "return"),
        ("enum 방향 { when }", "when"),
        ("bool ends() { return true; }", "ends"),
        ("enum export { 가 }", "export"),
        ("bool print = false;", "print"),
    ] {
        assert_eq!(
            messages(&format!(
                "{declaration} start 메가톤; stage 메가톤 {{ }} ending 끝;"
            )),
            [format!("`{word}` is a keyword and cannot be a name")],
            "{declaration}"
        );
    }
}

#[test]
fn the_lowest_int_is_written_with_its_sign() {
    let story = |range: &str| {
        messages(&format!(
            "int[{range}] 빚 = 0; start 메가톤; stage 메가톤 {{ }} ending 끝 when(빚 - 2147483648 < 0);"
        ))
    };
    assert!(
        story("-2147483648, 0").is_empty(),
        "{:?}",
        story("-2147483648, 0")
    );
    assert_eq!(story("0, 2147483648"), ["number is too large"]);
}

#[test]
fn a_claim_inside_a_claim_is_named_after_a_call_too() {
    let story = |claim: &str| {
        messages(&format!(
            "import math; int[0, 3] 캡 = math.min(0, 1); start 메가톤; stage 메가톤 {{ rule 줍기 limit(2) {{ 캡 += 1; }} }} ending 끝; assert 확인 {claim};"
        ))
    };
    for claim in [
        "invariably(캡 >= 0 && possibly(캡 > 1))",
        "invariably(math.max(캡, 0) >= 0 && possibly(캡 > 1))",
    ] {
        assert!(story(claim).is_empty(), "{claim}");
    }

    assert!(story("invariably(math.max(캡, 0) >= 0) && possibly(캡 > 1)").is_empty());
}

// The words that stand where a type is written are reserved, so nothing can have them as its name.
#[test]
fn nothing_can_be_named_like_a_type() {
    for word in ["bool", "int"] {
        assert_eq!(
            messages(&format!(
                "enum {word} {{ 가 }} start 메가톤; stage 메가톤 {{ }} ending 끝;"
            )),
            [format!("`{word}` is a keyword and cannot be a name")]
        );
        assert_eq!(
            messages(&format!(
                "enum 사람 {{ 가 }} int[0, 1] {word}[사람] = 0; start 메가톤; stage 메가톤 {{ }} ending 끝;"
            ))[0],
            format!("`{word}` is a keyword and cannot be a name")
        );
    }

    for word in ["clamp", "const"] {
        assert_eq!(
            messages(&format!(
                "enum {word} {{ 가 }} start 메가톤; stage 메가톤 {{ }} ending 끝;"
            )),
            [format!("`{word}` is a keyword and cannot be a name")]
        );
    }
}

#[test]
fn a_broken_else_leaves_no_open_block() {
    let story = |last: &str| {
        format!(
            "bool 떠남 = false; stage 메가톤 {{ rule 가기 {{ if (떠남) {{ }} else if (!떠남) {{ }} {last} }} }} start 메가톤; ending 끝;"
        )
    };
    for last in [
        "else 떠남 = true;",
        "else }",
        "else if 떠남 { }",
        "else if (떠남) }",
        "else",
    ] {
        assert!(!messages(&story(last)).is_empty(), "{last}");
    }
}

#[test]
fn every_syntax_error_is_reported_at_once() {
    let source = "int[0, 3 캡 = 0;
        bool 떠남 = false
        bool 들름 = false;
        enum 동료 { 도그미트, 폭스 }
        start 메가톤;
        stage 메가톤 {
            rule 약탈 limit { 캡 += 1; }
            rule 줍기 when(캡 < 3) { 캡 + 1; 떠남 = ; if (떠남 { 캡 = 1; } else { 캡 = 2; } print($\"{캡 +}\"); 들름 = true; }
            rule 떠나기 { 캡 += 09; 캡 += 1 @ 2; }
            규칙 쉬기 { }
        }

        ending 끝 when ;
        assert 부자 invariably(캡 > );";
    assert_eq!(
        messages(source),
        [
            "expected `]`, found `캡`",
            "expected `;`, found `bool`",
            "the value of `limit` goes in brackets",
            "expected `=`, `+=`, `-=`, `*=`, `/=`, `%=`, found `+`",
            "expected a value, found `;`",
            "expected `)`, found `{`",
            "expected a value, found `}`",
            "invalid number `09`",
            "unexpected character `@`",
            "expected `rule`, `fallback rule`, `optional rule`, `fallback optional rule` or `}`, found `규칙`",
            "the value of `when` goes in brackets",
            "expected a value, found `)`",
        ]
    );

    // One missing brace is one mistake.
    let open = "start 메가톤; stage 메가톤 { rule 줍기 { 캡 += 1; } stage 볼트 { rule 쉬기 { 캡 = 1; } } ending 끝;";
    assert_eq!(
        messages(open),
        [
            "expected `rule`, `fallback rule`, `optional rule`, `fallback optional rule` or `}`, found `stage`"
        ]
    );
    assert_eq!(
        messages("start 메가톤; stage 메가톤 { rule 줍기 { 캡 = 1; rule 쉬기 { } } ending 끝;"),
        ["expected `}`, found `rule`"]
    );
    assert_eq!(
        messages("start 메가톤; stage 메가톤 { rule 줍기 { 캡 = 1;"),
        ["expected `}`, found end of file"]
    );
    assert_eq!(
        messages("start 메가톤; } stage 메가톤 { } ending 끝"),
        [
            "expected a declaration, found `}`",
            "expected `;`, found end of file"
        ]
    );
    // The files of an `import` are read too.
    assert_eq!(
        file_messages(&[
            ("main.tap", "import 볼트; import 없음; bool 떠남 = ;"),
            ("볼트.tap", "bool 열림 = ;")
        ])
        .len(),
        3
    );
}

#[test]
fn bools_are_compared_for_equality() {
    let story = |claim: &str| {
        format!(
            "bool 떠남 = false; bool 무장 = true; int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 {{ rule 이별 limit(1) {{ 떠남 = true; 무장 = false; 캡 += 1; }} }} ending 끝 when(캡 >= 0 && 무장 == 무장 && 떠남 == 떠남); assert 확인 {claim};"
        )
    };
    for holds in [
        "invariably(떠남 != 무장)",
        "invariably(떠남 == (캡 > 0))",
        "invariably((캡 == 0) == 무장 && 무장 == !떠남)",
        "invariably(떠남 == true || 떠남 == false)",
        "possibly(떠남 == true)",
    ] {
        assert!(
            messages(&story(holds)).is_empty(),
            "{holds}: {:?}",
            messages(&story(holds))
        );
    }

    assert_eq!(
        messages(&story("invariably(떠남 == 무장)")),
        ["assert `확인` failed"]
    );
    assert_eq!(
        messages(&story("invariably(떠남 < 무장)")),
        ["bools can only be compared with `==` or `!=`"]
    );
    assert_eq!(
        messages(&story("invariably(떠남 == 캡)")),
        ["`떠남` is a bool and cannot be compared with an int"]
    );
}

#[test]
fn true_and_false_are_no_names() {
    let story = |declaration: &str| {
        messages(&format!(
            "{declaration} start 메가톤; stage 메가톤 {{ }} ending 끝;"
        ))
    };
    for (declaration, word) in [
        ("bool true = false;", "true"),
        ("const bool false = true;", "false"),
        ("enum 답 { 예, false }", "false"),
        ("bool true() { return false; }", "true"),
        ("bool 맞음(int false) { return false > 0; }", "false"),
    ] {
        assert_eq!(
            story(declaration),
            [format!("`{word}` is a value and cannot be a name here")],
            "{declaration}"
        );
    }
}

#[test]
fn a_value_and_a_constant_share_no_name() {
    let story = |declarations: &str| {
        messages(&format!(
            "{declarations} start 메가톤; stage 메가톤 {{ }} ending 끝;"
        ))
    };
    assert_eq!(
        story("enum 동료 { 도그미트 } bool 도그미트 = false;"),
        ["`도그미트` is already a constant of an enum"]
    );
    assert_eq!(
        story("bool 도그미트() { return true; } enum 동료 { 도그미트 }"),
        ["`도그미트` is already a variable, a const or a function"]
    );
    // Another file's constant is hidden as a whole, so that is no mistake.
    let files = [
        (
            "main.tap",
            "import 동료들;\nbool 도그미트 = true;\nstart 메가톤;\nstage 메가톤 { }\nending 끝 when(도그미트);",
        ),
        ("동료들.tap", "export enum 동료 { 도그미트 }"),
    ];
    assert_eq!(file_messages(&files), Vec::<String>::new());
}

#[test]
fn a_misspelled_name_gets_a_suggestion() {
    let story = |rule: &str, ending: &str| {
        let source = format!(
            "enum 동료 {{ 도그미트, 포크스 }} int[0, 9] 병뚜껑 = 0; int[0, 9] 호감[동료] = 0; start 메가톤;
            stage 메가톤 {{ rule 줍기 limit(1) {{ 병뚜껑 += 1; }} {rule} }}
            ending 부자 when(병뚜껑 > 0 && {ending});"
        );
        let (diagnostics, _) = run(&source);
        (diagnostics[0].message.clone(), diagnostics[0].notes.clone())
    };
    assert_eq!(
        story("rule 팔기 limit(1) { 병뚜겅 -= 1; }", "true"),
        (
            "unknown name `병뚜겅`".to_string(),
            vec!["did you mean `병뚜껑`?".to_string()]
        )
    );
    assert_eq!(
        story("rule 돕기[동료 누구] limit(1) { 호감[누가] += 1; }", "true"),
        (
            "unknown name `누가`".to_string(),
            vec!["did you mean `누구`?".to_string()]
        )
    );
    assert_eq!(
        story("rule 돕기 limit(1) { 호감[도그미토] += 1; }", "true"),
        (
            "unknown name `도그미토`".to_string(),
            vec!["did you mean `도그미트`?".to_string()]
        )
    );
    assert_eq!(
        story("rule 떠나기 limit(1) { stage = 메가토; }", "true"),
        (
            "unknown stage `메가토`".to_string(),
            vec!["did you mean `메가톤`?".to_string()]
        )
    );
    assert_eq!(
        story("", "true); assert 주움 fires(줍긔"),
        (
            "unknown rule `줍긔`".to_string(),
            vec!["did you mean `줍기`?".to_string()]
        )
    );
    assert_eq!(
        story("rule 팔기 limit(1) { 은화 -= 1; }", "true"),
        ("unknown name `은화`".to_string(), Vec::new())
    );
}

#[test]
fn a_function_takes_a_bool() {
    let story = |rule: &str| {
        format!(
            "int[0, 9] 캡 = 0; bool 무장 = false;
            bool 둘_다(bool a, bool b) {{ return a && b; }}
            int 값(bool 비쌈, int n) {{ if (비쌈) {{ return n * 2; }} return n; }}
            start 메가톤;
            stage 메가톤 {{ rule 무장하기 limit(1) {{ 무장 = true; }} {rule} }}
            ending 끝 when(캡 == 4);"
        )
    };
    let (diagnostics, summary) = run(&story(
        "rule 사기 limit(1) when(둘_다(무장, 캡 < 5)) { 캡 += 값(무장 && 캡 == 0, 2); }",
    ));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, ["끝"]);
    assert_eq!(
        messages(&story(
            "rule 사기 limit(1) when(둘_다(캡, 무장)) { 캡 += 4; }"
        )),
        ["`캡` is an int, not a bool"]
    );
    assert_eq!(
        messages(&story("rule 사기[bool 급함] limit(1) { 캡 += 4; }")),
        ["only a function takes a `bool` or an `int` parameter"]
    );
}

#[test]
fn assert_names_must_exist() {
    let source = "
        start 텐페니_타워;
        stage 텐페니_타워 {
        }

        ending 끝;
        assert 가 possibly(ends(없는_엔딩)) || possibly(fires(없는_규칙));
    ";
    let found = messages(source);
    assert!(has(&found, "unknown ending `없는_엔딩`"), "{found:?}");
    assert!(has(&found, "unknown rule `없는_규칙`"), "{found:?}");
}

#[test]
fn type_errors_are_reported() {
    let source = "
        enum 동료 { 도그미트 }
        enum 무기 { 누카_런처 }
        bool 떠남[동료] = false;
        start 황무지;
        stage 황무지 {
            rule 가 when(!떠남[누카_런처]) { 떠남[도그미트, 도그미트] = true; }
        }
    ";
    let found = messages(source);
    assert!(has(&found, "`누카_런처` is not a `동료`"), "{found:?}");
    assert!(
        has(&found, "`떠남` takes 1 argument(s), got 2"),
        "{found:?}"
    );
}

#[test]
fn recursive_definition_is_an_error() {
    let source = "
        bool 선한_카르마() { return 악한_카르마(); }
        bool 악한_카르마() { return 선한_카르마(); }
        start 황무지;
        stage 황무지 {
        }

        ending 끝 when(선한_카르마());
    ";
    assert!(has(
        &messages(source),
        "function `선한_카르마` refers to itself"
    ));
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

#[test]
fn declarations_need_a_start_value() {
    let found = messages("bool 핍보이\nstart 볼트101;\nstage 볼트101 {\n}\n");
    assert!(
        has(&found, "start value of `핍보이` is required"),
        "{found:?}"
    );
}

#[test]
fn types_never_convert() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        enum 무기 { 누카_런처 }
        동료 동행 = 누카_런처;
        bool 떠남 = false;
        int[0, 3] 캡 = 0;
        const int 월세 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 가 when(캡) {
                떠남 += 1;
                캡 = 떠남 && 떠남;
            }

            rule 나 when(동행 == 누카_런처 && 동행 > 도그미트) {
                동행 += 1;
                월세 = 1;
            }

            rule 다 when(떠남 == 1 && true + 1 > 캡) { 캡 = true; }
        }
    ";
    let found = messages(source);
    for wanted in [
        "`누카_런처` is not a `동료`",
        "`캡` is an int, not a bool",
        "`떠남` is a bool; `+=` and the like take an int",
        "this expression is a bool, not an int",
        "cannot compare a `동료` with a `무기`",
        "enums can only be compared with `==` or `!=`",
        "`동행` is a `동료`; `+=` and the like take an int",
        "`월세` is a const and cannot be changed",
        "`떠남` is a bool and cannot be compared with an int",
        "`true` is a bool, not an int",
    ] {
        assert!(has(&found, wanted), "{wanted}: {found:?}");
    }

    let (diagnostics, _) = run(source);
    let condition = diagnostics
        .iter()
        .find(|d| d.message == "`캡` is an int, not a bool")
        .unwrap();
    assert_eq!(condition.notes, vec!["compare it, for example `캡 >= 1`"]);
}

#[test]
fn statements_branch_and_assign_conditions() {
    let source = "
        int[0, 9] 캡 = 4;
        bool 부자 = false;
        bool 가난 = false;
        start 메가톤;
        stage 메가톤 {
            fallback rule 정산 {
                if (캡 >= 8) { 부자 = true; } else if (캡 >= 4) { 캡 += 1; } else { 가난 = true; }
                가난 = 캡 < 5 && !부자;
                stage = 끝;
            }
        }

        stage 끝 { }
        ending 중간 when(!부자 && !가난 && 캡 == 5);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["중간"]);
}

#[test]
fn brackets_index_variables_and_parentheses_call_functions() {
    let source = "
        enum 동료 { 도그미트 }
        int[0, 2] 호감[동료] = 0;
        bool 친함(동료 x) { return 호감[x] >= 2; }
        start 메가톤;
        stage 메가톤 {
            rule 가 when(친함[도그미트]) { 호감(도그미트) += 1; }
        }
    ";
    let found = messages(source);
    assert!(
        has(&found, "`친함` is a function; call it with `( )`"),
        "{found:?}"
    );
    assert!(
        has(&found, "`호감` is a variable; index it with `[ ]`"),
        "{found:?}"
    );
}

#[test]
fn comments_are_skipped() {
    let source = "
        // a line comment
        int[0, 2] 남은_도선 = 2; // after code
        /* a block comment
           over two lines */
        start 메가톤;
        stage 메가톤 {
            rule 도선_절단 when(남은_도선 > 0) { 남은_도선 -= 1; /* inside a block */ }
        }

        ending 폭탄_해체 when(남은_도선 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["폭탄_해체"]);
    assert!(has(&messages("/* never closed"), "unterminated comment"));
}

#[test]
fn what_stands_in_front_binds_before_a_comparison() {
    for condition in [
        "!(캡 >= 4)",
        "fold.all(동료 x, 호감[x] >= 2)",
        "!fold.any(동료 x, 호감[x] > 2)",
        "fold.any(동료 x, !떠남[x]) && fold.any(동료 x, 떠남[x])",
        "fold.all(동료 x, fold.any(동료 y, x != y))",
        "fold.count(동료 x, 떠남[x]) == 1",
        "fold.count(동료 x, !떠남[x]) + 1 == 2",
        "fold.count(동료 x, 호감[x] >= 2) == 2",
        "fold.sum(동료 x, 호감[x]) + 1 == 5",
        "(캡 >= 1) == 떠남[도그미트]",
    ] {
        assert!(holds(condition), "{condition}");
    }

    for condition in [
        "!캡 >= 4",
        "fold.all(동료 x, 호감[x]) >= 2",
        "(1 <= 캡) <= 3",
    ] {
        let source = format!(
            "enum 동료 {{ 도그미트 }} int[0, 9] 캡 = 3; int[0, 9] 호감[동료] = 2; bool 떠남[동료] = false; start 메가톤; stage 메가톤 {{ }} ending 끝 when({condition});"
        );
        assert_eq!(
            messages(&source),
            ["a condition cannot be compared with an int"],
            "{condition}"
        );
    }
}

#[test]
fn parentheses_group_numbers_anywhere() {
    for condition in [
        "(캡 + 1) >= 4",
        "캡 - (셋 - 1) == 1",
        "10 - (캡 - (1 - 셋)) == 5",
        "-(캡 - 4) == 1",
        "((캡)) == (셋)",
        "fold.sum(동료 x, 호감[x] - 1) == 2",
        "fold.sum(동료 x, -호감[x]) == -4",
        "캡 - -1 == 4 && 캡 + -1 == 2 && - -캡 == 3 && 5 - (-캡) == 8",
        "((캡 + 1) >= 4 && (캡 >= 3))",
    ] {
        assert!(holds(condition), "{condition}");
    }
}

#[test]
fn constants_are_accepted_wherever_a_constant_is() {
    let source = "
        const int 두_번 = 2;
        const bool 항상 = 두_번 >= 2 && !false;
        bool 열림 = 항상;
        int[0, 9] 캡 = 0;
        start 메가톤;
        stage 메가톤 { rule 약탈 limit(두_번 + 1) when(열림) { 캡 += 1; } }
        ending 셋 when(캡 == 3);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, ["셋"]);

    let around = |declaration: &str, head: &str| {
        messages(&format!(
            "int[0, 3] 캡 = 0; {declaration} start 메가톤; stage 메가톤 {{ rule 약탈 {head} {{ 캡 = 1; }} }} ending 끝 when(캡 >= 0);"
        ))
    };
    let first = |list: Vec<String>| list.into_iter().next().unwrap_or_default();
    assert_eq!(
        first(around("bool 열림 = 캡 >= 1;", "limit(1)")),
        "expected a constant number"
    );
    assert_eq!(
        first(around("bool 문 = false; bool 열림 = 문;", "limit(1)")),
        "expected a constant bool"
    );
    assert_eq!(
        first(around(
            "const bool 고리 = 고리; bool 열림 = 고리;",
            "limit(1)"
        )),
        "const `고리` refers to itself"
    );
    assert_eq!(first(around("", "limit(캡)")), "expected a constant number");
    assert_eq!(first(around("", "limit(-1)")), "`limit` must be at least 0");
    assert_eq!(first(around("", "limit(-1)")), "`limit` must be at least 0");
}

#[test]
fn a_parameter_hides_outer_names() {
    let story = |rule: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }} int[0, 3] x = 0; bool 떠남 = false; bool 개인가(동료 x) {{ return x == 도그미트; }} start 메가톤; stage 메가톤 {{ {rule} }} ending 끝 when(떠남); ending 남음 when(x == 0 && !떠남);"
        )
    };
    for rule in [
        "rule 이별[동료 x] limit(1) when(x == 도그미트) { 떠남 = true; }",
        "rule 이별 limit(1) when(fold.any(동료 x, x == 도그미트) && x == 0) { 떠남 = true; }",
        "rule 이별 limit(1) when(개인가(도그미트)) { 떠남 = true; }",
    ] {
        assert_eq!(run(&story(rule)).1.expect(rule).reached, ["끝"], "{rule}");
    }

    assert_eq!(
        messages(&story("rule 이별[동료 x] limit(1) { x = 1; }")),
        ["`x` is a parameter and cannot be changed"]
    );
    assert_eq!(
        messages(&story(
            "rule 이별[동료 x, 동료 x] limit(1) { 떠남 = true; }"
        )),
        ["parameter `x` is declared twice"]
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

#[test]
fn stage_is_the_only_reserved_word() {
    for source in [
        "int[0, 3] stage = 0;",
        "const int stage = 0;",
        "enum 곳 { stage }",
        "enum stage { 곳 }",
        "stage stage { }",
        "stage 곳 { rule stage { } }",
        "stage 곳 { rule 가기[곳 stage] { } }",
        "ending stage;",
    ] {
        assert_eq!(
            messages(source),
            ["`stage` is the current stage and cannot be a name here"],
            "{source}"
        );
    }
}

#[test]
fn clamp_goes_before_int_only() {
    assert_eq!(
        messages("clamp bool 떠남 = false;"),
        ["expected `int` after `clamp`, found `bool`"]
    );
    assert_eq!(
        messages("int[0, 3] 캡 = 0 clamp;"),
        ["expected `;`, found `clamp`"]
    );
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

#[test]
fn every_mistake_in_a_sum_is_reported() {
    let source = "start 메가톤; stage 메가톤 { } ending 끝 when(가 + 나 > 다 - 라);";
    assert_eq!(
        messages(source),
        [
            "unknown name `가`",
            "unknown name `나`",
            "unknown name `다`",
            "unknown name `라`"
        ]
    );
}

// A fold reads its body inside its own brackets, and one without a body says so.
#[test]
fn a_fold_has_its_body_in_its_brackets() {
    assert_eq!(verdict("fold.sum(상점 x, 값[x] + 1) == 17"), Ok(true));
    assert_eq!(verdict("fold.sum(상점 x, 값[x]) + 1 == 15"), Ok(true));
    assert_eq!(
        verdict("fold.sum(상점 x) 값[x] == 14").unwrap_err(),
        ["the body of a fold goes inside its brackets, after a comma"]
    );
}

// Two comparisons in a row are an error unless one of them is in brackets.
#[test]
fn comparisons_do_not_chain() {
    let story = |condition: &str| {
        messages(&format!(
            "int[0, 9] 캡 = 0; bool 문 = true; start 메가톤; stage 메가톤 {{}} ending 끝 when({condition});"
        ))
    };
    for condition in [
        "0 <= 캡 <= 10",
        "문 == 문 == 문",
        "캡 < 3 == 문",
        "문 == 캡 < 3",
    ] {
        assert_eq!(
            story(condition),
            ["comparisons do not chain"],
            "{condition}"
        );
    }

    assert!(story("(문 == 문) == 문 && 문 == (캡 < 3) && 0 <= 캡 && 캡 <= 10").is_empty());
}

// What the review of the 0.6 grammar found: each is read by its own grammar now.
#[test]
fn reserved_values_brackets_and_qualified_rules() {
    let story = |more: &str| {
        messages(&format!(
            "enum 동료 {{ 도그미트 }} bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별 when(!떠남) {{ 떠남 = true; }} }} ending 끝 when(떠남); {more}"
        ))
    };
    assert_eq!(
        story("ending true;"),
        ["`true` is a keyword and cannot be a name"]
    );
    assert_eq!(
        story("checkpoint 시작 { foreach [동료 x) { 떠남 = true; } }"),
        ["expected `(`, found `[`"]
    );
    assert_eq!(
        story("assert 가 invariably(떠남 == true || !떠남);"),
        Vec::<String>::new()
    );
    assert_eq!(
        story("stage 볼트 { rule 돕기(동료 x) { } }"),
        ["the instances of a rule go in `[ ]`"]
    );
    let (diagnostics, _) = run(
        "int[0, 3] 캡 = 0; bool 문 = false; start 메가톤; stage 메가톤 {} ending 끝 when(!캡 == 0 || 문);",
    );
    assert_eq!(
        diagnostics[0].notes,
        ["`!` applies before a comparison: write `!(a == b)`, and join comparisons with `&&`"]
    );

    // A stage and a module of one name: the module is meant where the stage has no such rule.
    let main = "import 메가톤;\nstart 메가톤;\nstage 메가톤 { rule 쉬기 limit(1) { } }\nending 끝;\nassert 쉼 possibly(fires(메가톤.쉬기)) && possibly(fires(메가톤.볼트.자기));";
    let module = |rule: &str| format!("export stage 볼트 {{ rule {rule} limit(1) {{ }} }}");
    let files = |main: &str, rule: &str| {
        file_messages(&[("main.tap", main), ("메가톤.tap", module(rule).as_str())])
    };
    // The stage `볼트` is never reached, so only the assert fails: both names were found.
    assert_eq!(
        files(&main.replace("메가톤.볼트.자기", "메가톤.자기"), "자기"),
        ["assert `쉼` failed", "rule `볼트.자기` never fires"]
    );
    let ambiguous = main.replace(" && possibly(fires(메가톤.볼트.자기))", "");
    assert_eq!(
        files(&ambiguous, "쉬기"),
        ["`메가톤` is both a stage and a module with the rule `쉬기`"]
    );
}
