use super::*;

#[test]
fn a_function_and_a_const_give_a_constant_of_an_enum() {
    let story = |more: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스, 카론 }}
            enum 무기 {{ 권총 }}
            const 동료 첫_동료 = 도그미트;
            동료 동행 = 첫_동료;
            int[0, 3] 호감[동료] = 0;
            동료 다음(동료 x) {{ if (x == 도그미트) {{ return 포크스; }} if (x == 포크스) {{ return 카론; }} return 첫_동료; }}
            동료 단짝() {{ const 동료 후보 = 다음(도그미트); if (호감[포크스] >= 2) {{ return 후보; }} return 첫_동료; }}
            {more}
            start 메가톤;
            stage 메가톤 {{
                rule 교대[동료 x] limit(1) when(동행 == x && x != 카론) {{ const 동료 새 = 다음(x); 동행 = 새; }}
                rule 돕기 when(호감[포크스] < 2 && 동행 == 첫_동료) {{ 호감[포크스] += 1; }}
            }}
            ending 단짝과 when(단짝() == 포크스) {{ print($\"{{단짝()}}, {{다음(카론)}}\"); }}
            fallback ending 따로;"
        )
    };
    let (diagnostics, summary) = run(&story(""));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, ["단짝과", "따로"]);
    assert_eq!(summary.prints[0], ["포크스, 도그미트"]);
    for (more, wanted) in [
        (
            "동료 틀림() { return 3; }",
            "this expression is an int, not a `동료`",
        ),
        ("동료 틀림() { return 권총; }", "`권총` is not a `동료`"),
        (
            "const 동료 틀림 = 1 >= 1;",
            "this expression is a bool, not a `동료`",
        ),
        ("없는 틀림() { return 도그미트; }", "unknown enum `없는`"),
        (
            "const 틀림 = 3;",
            "expected a type after `const`, found `틀림`",
        ),
        (
            "bool 틀림() { return 단짝() >= 1; }",
            "cannot compare a `동료` with an int",
        ),
    ] {
        assert_eq!(messages(&story(more)), [wanted], "{more}");
    }
}

#[test]
fn what_a_const_or_a_function_gives_is_an_argument_too() {
    let source = "
        enum 동료 { 도그미트, 포크스, 카론 }
        const 동료 첫_동료 = 도그미트;
        동료 동행 = 첫_동료;
        int[0, 3] 호감[동료] = 0;
        동료 다음(동료 x) { if (x == 도그미트) { return 포크스; } if (x == 포크스) { return 카론; } return 도그미트; }
        동료 단짝() { const 동료 후보 = 다음(동행); if (호감[후보] >= 2) { return 후보; } return 첫_동료; }
        start 메가톤;
        stage 메가톤 {
            rule 교대 limit(2) { const 동료 새 = 다음(동행); 동행 = 새; }
            rule 돕기 when(호감[다음(첫_동료)] < 2) { 호감[다음(다음(카론))] += 1; }
        }

        ending 끝 when(동행 == 카론 && 호감[포크스] == 2 && 단짝() == 다음(동행)) { print($\"{호감[다음(첫_동료)]} {단짝()}\"); }
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(
        (summary.states, summary.prints),
        (9, vec![vec!["2 도그미트".to_string()]])
    );
}

#[test]
fn functions_can_read_variables() {
    let source = "
        int[0, 3] 캡 = 1;
        int[0, 3] 빚 = 1;
        int 남는_캡() { return 캡 - 빚; }
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(남는_캡() < 2) { 캡 += 1; }
        }

        ending 끝 when(남는_캡() == 2);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["끝"]);
}

#[test]
fn functions_work_out_a_value() {
    let source = "enum 상점 { 고물상, 술집, 병원 } int[0, 9] 캡 = 7; int[0, 9] 물 = 0; int[0, 9] 값[상점] = 3; bool 끝남 = false;
        int 몫(int 양, int 사람) { if (사람 == 0) { return 0; } return 양 / 사람; }
        int 등급() { const int 두_배 = 캡 * 2; const bool 많음 = 두_배 > 10; if (많음 && 물 == 0) { return 두_배 - 1; } else if (많음) { return 2; } else { return 1; } }
        bool 비쌈(상점 곳) { foreach (상점 x) { if (x != 곳 && 값[x] >= 값[곳]) { return false; } } return true; }
        bool 아무거나() { if (캡 > 100) { return false; } if (math.max(캡, 물) > 100) { return false; } return 등급() == 13; }
        start 메가톤; stage 메가톤 { rule 사기 limit(1) { 값[술집] = 8; const int 나눔 = 몫(9, 물); 끝남 = 나눔 == 0 && 등급() == 13; } }
        ending 끝 when(끝남 && 비쌈(술집) && !비쌈(병원) && 몫(캡, 2) == 3 && 몫(캡, 물) == 0 && 아무거나());";
    let source = format!("import math; {source}");
    assert_eq!(messages(&source), Vec::<String>::new());

    let changed = |from: &str, to: &str| messages(&source.replace(from, to));
    assert_eq!(
        changed("return 양 / 사람; }", "}"),
        ["function `몫` can end without a `return`"]
    );
    assert_eq!(
        changed("else { return 1; }", ""),
        ["function `등급` can end without a `return`"]
    );
    assert_eq!(
        changed("return 0;", "캡 = 0; return 0;"),
        ["a function cannot change the story"]
    );
    assert_eq!(
        changed("return 0;", "stage = 메가톤; return 0;"),
        ["a function cannot change the story"]
    );
    assert_eq!(
        changed("return 0;", "print(\"x\"); return 0;"),
        ["a function cannot print"]
    );
    assert_eq!(
        changed("return 2;", "return 많음;"),
        ["`많음` is a bool, not an int"]
    );
    assert_eq!(
        changed("return true;", "return 캡;"),
        ["`캡` is an int, not a bool"]
    );
    assert_eq!(
        changed("&& 아무거나()", "&& 아무거나"),
        ["`아무거나` is a function; call it with `( )`"]
    );
    assert_eq!(
        changed("몫(캡, 2) == 3", "캡() == 7"),
        ["`캡` is a variable; write it without `( )`"]
    );
    assert_eq!(
        changed("값[술집] = 8;", "값[술집] = 8; return 3;"),
        ["`return` stands only in a function"]
    );
    assert_eq!(
        changed("값[술집] = 8;", "값[술집] = 8; 등급() = 3;"),
        ["`등급` is a function and cannot be changed"]
    );
    // A value that fails does so on its line, used or not.
    assert_eq!(
        changed(
            "const int 두_배 = 캡 * 2;",
            "const int 두_배 = 캡 * 2; const int 없음 = 캡 / 물;"
        )[0],
        "division by zero"
    );
    assert_eq!(
        changed("if (사람 == 0) { return 0; }", "")[0],
        "division by zero"
    );
}

// An argument that can fail is worked out even where the choice it makes needs no test, and a deep nesting of calls does not use the stack.
#[test]
fn arguments_keep_their_failures_and_nest_deeply() {
    let failing = "enum 동료 { 도그미트 } int[0, 1] 캡 = 0; bool 떠남[동료] = true;
        동료 고르기() { if (1 / 캡 > 0) { return 도그미트; } return 도그미트; }
        start 메가톤; stage 메가톤 {} ending 끝 when(떠남[고르기()]);";
    assert!(
        has(&messages(failing), "division by zero"),
        "{:?}",
        messages(failing)
    );
    let assigned = failing.replace(
        "ending 끝 when(떠남[고르기()]);",
        "stage 메가톤_끝 {} ending 끝; checkpoint 바꿈 { 떠남[고르기()] = false; }",
    );
    assert!(
        has(&messages(&assigned), "division by zero"),
        "{:?}",
        messages(&assigned)
    );

    let n = 20_000;
    let deep_enum = format!(
        "enum 동료 {{ 도그미트 }} 동료 그대로(동료 x) {{ return x; }} bool 떠남[동료] = true; start 메가톤; stage 메가톤 {{}} ending 끝 when(떠남[{}도그미트{}]);",
        "그대로(".repeat(n),
        ")".repeat(n)
    );
    assert_eq!(messages(&deep_enum), Vec::<String>::new());
    let deep_int = format!(
        "int 그대로(int x) {{ return x; }} start 메가톤; stage 메가톤 {{}} ending 끝 when({}1{} == 1);",
        "그대로(".repeat(n),
        ")".repeat(n)
    );
    assert_eq!(messages(&deep_int), Vec::<String>::new());

    // Each function passes on what the next one gives, so the chain goes through the bodies.
    let chain: String = (0..n)
        .map(|i| format!("동료 고리_{i}() {{ return 그대로(고리_{}()); }} ", i + 1))
        .collect();
    let deep_calls = format!(
        "enum 동료 {{ 도그미트 }} 동료 그대로(동료 x) {{ return x; }} {chain}동료 고리_{n}() {{ return 도그미트; }} start 메가톤; stage 메가톤 {{}} ending 끝 when(고리_0() == 도그미트);"
    );
    assert_eq!(messages(&deep_calls), Vec::<String>::new());
}

// An argument for a parameter that the function never reads still has to have its type.
#[test]
fn an_unread_argument_is_checked() {
    let source = "int 답(int 무시) { return 42; } start 메가톤; stage 메가톤 {} ending 끝 when(답(true) == 42);";
    assert_eq!(messages(source), ["`true` is a bool, not an int"]);
    let inside = source.replace("답(true)", "답(true + 1)");
    assert_eq!(messages(&inside), ["`true` is a bool, not an int"]);
}

// A const keeps the value of its line, a value handed to a function is the one kept, and a binder hides no name around it.
#[test]
fn values_of_a_function_keep_their_place() {
    let story = |functions: &str, claim: &str| {
        format!("{functions} start 곳; stage 곳 {{ }} ending 끝; assert 확인 invariably({claim});")
    };
    assert_eq!(
        messages(&story(
            "int 처음() { int x = 1; const int 보관 = x; x = 2; return 보관; }",
            "처음() == 1"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        messages(&story(
            "int 두_배(int n) { return n * 2; } int 보상() { int x = 5; return 두_배(x); }",
            "보상() == 10"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        messages(&story(
            "int 처음() { int x = 1; const int 보관 = x; 보관 = 2; return 보관; }",
            "처음() == 1"
        )),
        ["`보관` is a const and cannot be changed"]
    );
    assert_eq!(
        messages(&story(
            "int 처음() { const int 보관 = 1; 보관 = 2; return 보관; }",
            "처음() == 1"
        )),
        ["`보관` is a const and cannot be changed"]
    );
    assert_eq!(
        messages(&story(
            "int 처음(int n) { n = 2; return n; }",
            "처음(1) == 1"
        )),
        ["`n` is a parameter and cannot be changed"]
    );
    let binder = "enum 동료 { 도그미트, 포크스 } bool 도움[동료] = false; start 곳; stage 곳 { rule 돕기[동료 x] limit(1) { foreach (동료 x) { 도움[x] = true; } } } fallback ending 끝; assert 읽음 invariably(도움[도그미트] || true);";
    assert_eq!(messages(binder), ["name `x` is declared twice"]);
}

// A function is like a const method of C++: it reads the story and never changes it, and the values of its own can change.
#[test]
fn a_value_of_a_function_can_change() {
    let source = "enum 물건 { 시계, 오르골, 고글 } const int 값[물건] = { [시계] = 3, [오르골] = 5, [고글] = 4 }; bool 고침[물건] = false;
        int 고친_값() { int 합 = 0; foreach (물건 x) { if (고침[x]) { 합 += 값[x]; } } return 합; }
        bool 하나라도() { bool 찾음 = false; foreach (물건 x) { if (고침[x]) { 찾음 = true; } } return 찾음; }
        int 두_배() { int 값_하나 = 고친_값(); 값_하나 *= 2; return 값_하나; }
        start 가게; stage 가게 { rule 고치기[물건 x] when(!고침[x]) { 고침[x] = true; } }
        ending 끝 when(고친_값() == 12); fallback ending 그_외;
        assert 함께 invariably(두_배() == 고친_값() * 2 && 하나라도() == (고친_값() > 0) && 고친_값() <= 12);";
    let (diagnostics, summary) = run(source);
    assert!(
        diagnostics
            .iter()
            .all(|d| d.level != Level::Error || d.message.contains("unreachable")),
        "{diagnostics:?}"
    );
    assert_eq!(summary.unwrap().reached, ["끝"]);
    assert_eq!(
        messages(&source.replace("bool 찾음 = false;", "const bool 찾음 = false;")),
        ["`찾음` is a const and cannot be changed"]
    );
    assert_eq!(
        messages(&source.replace("값_하나 *= 2;", "값_하나 = true;")),
        ["`true` is a bool, not an int"]
    );
}

// A function is compiled once for any value of its parameters, so what it works out is checked against that.
#[test]
fn a_function_compiled_once_still_finds_overflow() {
    let rounds = (0..40)
        .map(|i| format!("회{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        "enum 회차 {{ {rounds} }} int 제곱(int x) {{ int n = x; foreach (회차 r) {{ n *= n; }} return n; }} int[0, 2] 캡 = 2; start 메가톤; stage 메가톤 {{}} ending 끝 when(제곱(캡) == 0);"
    );
    assert!(
        has(&messages(&source), "number does not fit in 64 bits"),
        "{:?}",
        messages(&source)
    );
}
