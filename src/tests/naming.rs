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
