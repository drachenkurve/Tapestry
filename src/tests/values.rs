use super::*;

#[test]
fn out_of_range_effect_is_reported() {
    let source = "
        int[0, 3] 방사능 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 오염수_마시기 when(방사능 >= 0) { 방사능 += 2; }
        }

        ending 끝 when(방사능 >= 0);
    ";
    assert!(has(&messages(source), "`방사능` goes out of range [0, 3]"));
}

#[test]
fn a_condition_asks_what_is_still_ahead() {
    let story = |claim: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }} bool 텐페니_사망 = false; bool 떠남[동료] = false; int[0, 9] 캡 = 0;
            start 텐페니_타워;
            stage 텐페니_타워 {{
                rule 처형 when(!텐페니_사망) {{ 텐페니_사망 = true; }}
                rule 약탈 limit(2) {{ 캡 += 1; }}
                rule 이별[동료 x] limit(1) when(x == 도그미트 || 떠남[도그미트]) {{ 떠남[x] = true; }}
                rule 협상 {{ stage = 결말; }}
            }}
            stage 결말 {{ }}
            ending 평화 when(stage == 결말 && !텐페니_사망);
            ending 유혈 when(stage == 결말 && 텐페니_사망 && 캡 >= 0 && !(떠남[도그미트] && 떠남[포크스] && 캡 > 9));
            assert 확인 {claim};"
        )
    };
    for claim in [
        "possibly(ends(평화)) && possibly(!possibly(ends(평화)))",
        "invariably(텐페니_사망 || stage == 결말 || possibly(ends(평화)))",
        "invariably(stage != 텐페니_타워 || possibly(ends(유혈)))",
        "invariably(!텐페니_사망 || !possibly(ends(평화)) && !possibly(fires(처형)))",
        "invariably(stage != 텐페니_타워 || 캡 == 2 || possibly(fires(약탈))) && invariably(캡 < 2 || !possibly(fires(약탈)))",
        "invariably(fold.all(동료 x, stage == 결말 || 떠남[x] || possibly(fires(이별[x]))))",
        "possibly(떠남[도그미트] && !possibly(fires(이별[도그미트])) && possibly(fires(이별[포크스])))",
        "invariably(fold.count(동료 x, possibly(fires(이별[x]))) <= 2) && possibly(fires(이별[도그미트])) && !invariably(possibly(fires(이별[도그미트])))",
        "invariably((possibly(ends(평화)) == true) == (!텐페니_사망 && (stage == 결말 || possibly(ends(평화)))))",
        "possibly(fires(처형, possibly(ends(유혈)))) && !possibly(fires(처형, possibly(ends(평화))))",
        "invariably(possibly(stage == 결말)) && possibly(fires(약탈, 캡 == 2))",
    ] {
        for threads in [1, 4] {
            let model = model(&story(claim))
                .1
                .unwrap_or_else(|errors| panic!("{claim}: {errors:?}"));
            let found = check::check(&model, threads, search::STATE_LIMIT, true).0;
            assert!(found.is_empty(), "{claim}: {found:?}");
            assert!(check::check_unmasked(&model).0.is_empty(), "{claim}");
        }
    }

    let (diagnostics, _) = run(&story("invariably(stage == 결말 || possibly(ends(평화)))"));
    assert_eq!(
        diagnostics[0].notes,
        [
            "`invariably` is broken",
            "trace: start `텐페니_타워` -> 텐페니_타워.처형",
            "state: stage `텐페니_타워`, 텐페니_사망 = true (the rest as at the start)"
        ]
    );
    assert_eq!(
        messages(&story("invariably(possibly(fires(이별[동행])))")),
        ["unknown name `동행`"]
    );
    assert_eq!(
        messages(&story("invariably(possibly(ends(없음)))")),
        ["unknown ending `없음`"]
    );
    // Once the play is over with nothing taken, there is no way back to it.
    assert_eq!(
        messages(&story("invariably(possibly(캡 > 0))")),
        ["assert `확인` failed"]
    );
    // Two claims about one instance both see it fire.
    assert_eq!(
        messages(
            &(story("possibly(fires(이별[도그미트]))")
                + " assert 또 possibly(fires(이별[도그미트]));")
        ),
        Vec::<String>::new()
    );
}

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
fn a_value_of_an_enum_is_an_index_and_an_argument() {
    let story = |help: &str, friend: &str, part: &str, more: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스, 카론 }}
            enum 장소 {{ 메가톤, 리벳_시티 }}
            동료 동행 = 도그미트;
            장소 여기 = 메가톤;
            int[0, 3] 호감[동료] = 0;
            bool 들름[동료, 장소] = false;
            bool 떠남[동료] = false;
            bool 친함(동료 x) {{ return 호감[x] >= 2; }}
            int 갑절(동료 x, int n) {{ return 호감[x] * n; }}
            동료 다음(동료 x) {{ if (x == 도그미트) {{ return 포크스; }} if (x == 포크스) {{ return 카론; }} return 도그미트; }}
            {more}
            start 황무지;
            stage 황무지 {{
                rule 교대 limit(2) {{ 동행 = 다음(동행); }}
                rule 이동 limit(1) {{ 여기 = 리벳_시티; }}
                rule 돕기 {help}
                rule 이별 limit(1) {friend}
                rule 들르기 limit(2) {part}
            }}
            ending 끝 when(떠남[포크스] && 들름[포크스, 리벳_시티]);
            fallback ending 그_외;"
        )
    };
    let short = story(
        "when(호감[동행] < 3) { 호감[동행] += 1; }",
        "when(친함(동행) && 갑절(동행, 2) >= 4) { 떠남[동행] = true; }",
        "{ 들름[동행, 여기] = true; }",
        "assert 따라감 invariably(!떠남[다음(동행)] || 호감[다음(동행)] >= 2);",
    );
    let long = story(
        "when(fold.any(동료 x, 동행 == x && 호감[x] < 3)) { foreach (동료 x) { if (동행 == x) { 호감[x] += 1; } } }",
        "when(fold.any(동료 x, 동행 == x && 친함(x) && 갑절(x, 2) >= 4)) { foreach (동료 x) { if (동행 == x) { 떠남[x] = true; } } }",
        "{ foreach (동료 x) { foreach (장소 y) { if (동행 == x && 여기 == y) { 들름[x, y] = true; } } } }",
        "assert 따라감 invariably(fold.all(동료 x, 다음(동행) != x || !떠남[x] || 호감[x] >= 2));",
    );
    let [(short_found, short_summary), (long_found, long_summary)] =
        [short.as_str(), long.as_str()].map(run);
    assert!(
        short_found.is_empty() && long_found.is_empty(),
        "{short_found:?} {long_found:?}"
    );
    let [short_summary, long_summary] = [short_summary, long_summary].map(Option::unwrap);
    assert_eq!(
        (
            short_summary.states,
            &short_summary.reached,
            &short_summary.end_states
        ),
        (
            long_summary.states,
            &long_summary.reached,
            &long_summary.end_states
        )
    );
    assert_eq!(short_summary.reached, ["끝", "그_외"]);

    let wrong = |help: &str, more: &str| {
        messages(&story(
            help,
            "when(친함(동행)) { 떠남[동행] = true; }",
            "{ 들름[동행, 여기] = true; }",
            more,
        ))
    };
    assert_eq!(
        wrong("when(호감[여기] < 3) { 호감[동행] += 1; }", ""),
        ["`여기` is not a `동료`"]
    );
    assert_eq!(
        wrong("when(호감[호감[동행]] < 3) { 호감[동행] += 1; }", ""),
        ["`호감` is an int, not a `동료`"]
    );
    assert_eq!(
        wrong("when(호감[동행] < 3) { 친함(동행) = true; }", ""),
        ["`친함` is a function and cannot be changed"]
    );
    assert_eq!(
        wrong(
            "when(호감[동행] < 3) { 호감[동행] += 1; }",
            "int[0, 호감[동행]] 틀림 = 0;"
        ),
        ["expected a constant number"]
    );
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
fn single_instances_start_with_a_value_of_their_own() {
    let story = |declarations: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스, 카론 }}
            enum 장소 {{ 메가톤, 리벳_시티 }}
            {declarations}
            start 황무지;
            stage 황무지 {{ rule 돕기[동료 x] when(호감[x] < 3) {{ 호감[x] += 1; }} }}
            ending 끝 when(fold.all(동료 x, 호감[x] == 3));"
        )
    };
    let plain = "int[0, 3] 호감[동료] = { [포크스] = 3, [도그미트] = 1, [카론] = 0, };
        bool 들름[동료, 장소] = { [도그미트, 메가톤] = false, [도그미트, 리벳_시티] = true, [포크스, 메가톤] = false, [포크스, 리벳_시티] = false, [카론, 메가톤] = false, [카론, 리벳_시티] = false };
        동료 짝[동료] = { [도그미트] = 포크스, [포크스] = 도그미트, [카론] = 도그미트 };
        assert 시작 possibly(호감[도그미트] == 1 && 호감[포크스] == 3 && 호감[카론] == 0 && 들름[도그미트, 리벳_시티] && !들름[포크스, 리벳_시티] && 짝[도그미트] == 포크스 && 짝[카론] == 도그미트);";
    let (diagnostics, summary) = run(&story(plain));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    // 도그미트 goes from 1 to 3 and 카론 from 0 to 3.
    assert_eq!(summary.unwrap().states, 12);
    for (declarations, wanted) in [
        (
            "int[0, 3] 호감[동료] = { [도그미트] = 0, [포크스] = 4, [카론] = 0 };",
            "start value of `호감` is outside [0, 3]",
        ),
        (
            "int[0, 3] 호감[동료] = { [메가톤] = 1 };",
            "`메가톤` is not a `동료`",
        ),
        (
            "int[0, 3] 호감[동료] = { [없음] = 1 };",
            "unknown constant `없음`",
        ),
        (
            "int[0, 3] 호감[동료] = { [포크스, 메가톤] = 1 };",
            "an entry of `호감` takes 1 constant(s), got 2",
        ),
        (
            "int[0, 3] 호감[동료] = { [포크스] = 1, [포크스] = 2 };",
            "an entry of `호감` is given twice",
        ),
        (
            "int[0, 3] 호감[동료] = { [도그미트] = 0, [포크스] = true, [카론] = 0 };",
            "`true` is a bool, not an int",
        ),
        (
            "int[0, 3] 호감[동료] = 0; int[0, 3] 캡 = { [포크스] = 1 };",
            "`캡` has no index, so it takes one value",
        ),
        (
            "int[0, 3] 호감[동료] = { [포크스] = 1 };",
            "`호감` has no value for `[도그미트]`, `[카론]`",
        ),
        (
            "int[0, 3] 호감[동료] = 0; bool 들름[동료, 동료] = { [도그미트, 카론] = true };",
            "`들름` has no value for `[도그미트, 도그미트]`, `[도그미트, 포크스]`, `[포크스, 도그미트]`, `[포크스, 포크스]`, `[포크스, 카론]`, 3 more",
        ),
        (
            "int[0, 3] 호감[동료] = 0; int[0, 3] 캡[동료] = { };",
            "expected `[`, found `}`",
        ),
    ] {
        assert_eq!(messages(&story(declarations)), [wanted], "{declarations}");
    }
}

#[test]
fn a_const_with_an_index_is_a_table() {
    let story = |more: &str| {
        format!(
            "enum 상점 {{ 고물상, 술집, 병원 }}
            enum 등급 {{ 싼, 비싼 }}
            const int 기본 = 3;
            const int 술값 = 기본 + 2;
            const int 값[상점] = {{ [고물상] = 기본, [술집] = 술값, [병원] = 술값 * 2 }};
            const bool 밤에_엶[상점] = {{ [고물상] = false, [술집] = true, [병원] = false }};
            const 등급 가격대[상점] = {{ [고물상] = 싼, [술집] = 싼, [병원] = 비싼 }};
            상점 여기 = 고물상;
            int[0, 20] 캡 = 20;
            {more}
            start 메가톤;
            stage 메가톤 {{
                rule 이동[상점 x] limit(1) when(여기 != x) {{ 여기 = x; }}
                rule 사기 limit(1) when(캡 >= 값[여기]) {{ 캡 -= 값[여기]; }}
            }}
            ending 끝 when(밤에_엶[여기] || 가격대[여기] == 비싼) {{ print($\"{{값[여기]}} {{가격대[여기]}}\"); }}
            fallback ending 그_외;
            assert 표 invariably(값[고물상] == 3 && 값[술집] == 5 && 값[병원] == 10 && 밤에_엶[술집] && !밤에_엶[병원] && 가격대[고물상] == 싼);
            assert 남는_돈 invariably(캡 == 20 || 캡 == 17 || 캡 == 15 || 캡 == 10);"
        )
    };
    let (diagnostics, summary) = run(&story(""));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, ["끝", "그_외"]);
    assert_eq!(summary.prints[0], ["[5, 10] {싼, 비싼}"]);
    for (more, wanted) in [
        (
            "bool 틀림() { return 값 > 1; }",
            "`값` is a const; index it with `[ ]`",
        ),
        (
            "bool 틀림() { return 기본[술집] > 1; }",
            "`기본` is a const; write it without brackets",
        ),
        ("bool 틀림() { return 값[싼] > 1; }", "`싼` is not a `상점`"),
        ("const int 틀림[상점] = 캡;", "expected a constant number"),
        (
            "const int 틀림[상점] = { [고물상] = 0, [술집] = 캡, [병원] = 0 };",
            "expected a constant number",
        ),
        (
            "const int 틀림[상점] = { [고물상] = 0, [술집] = 틀림[병원], [병원] = 틀림[술집] };",
            "const `틀림` refers to itself",
        ),
        ("const int 틀림[없는] = 0;", "unknown enum `없는`"),
    ] {
        assert_eq!(messages(&story(more)), [wanted], "{more}");
    }

    let block = story("").replace(
        "{ 캡 -= 값[여기]; }",
        "{ const int 틀림[상점] = 1; 캡 -= 값[여기]; }",
    );
    assert_eq!(messages(&block), ["a value in a block takes no index"]);
}

#[test]
fn a_claim_names_one_instance_of_a_rule() {
    let story = |condition: &str, claim: &str| {
        format!(
            "enum 동료 {{ 도그미트, 포크스 }}
            bool 떠남[동료] = false;
            동료 동행 = 도그미트;
            start 메가톤;
            stage 메가톤 {{ rule 이별[동료 x] limit(2) when({condition}) {{ 떠남[x] = true; }} }}
            ending 끝 when(동행 == 도그미트 && fold.all(동료 x, 떠남[x] || !떠남[x]));
            assert 확인 {claim};"
        )
    };
    let both = "x == 도그미트 || 떠남[도그미트]";
    let found = messages(&story(
        both,
        "possibly(fires(이별[도그미트])) && possibly(fires(메가톤.이별[포크스])) && possibly(fires(이별))",
    ));
    assert!(found.is_empty(), "{found:?}");

    let (diagnostics, _) = run(&story(
        "x == 도그미트",
        "possibly(fires(이별[도그미트])) && possibly(fires(이별[포크스]))",
    ));
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].message, "assert `확인` failed");
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note == "rule `메가톤.이별[포크스]` never fires in a play from `start`"),
        "{:?}",
        diagnostics[0].notes
    );
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.ends_with("-> 메가톤.이별[도그미트]")),
        "{:?}",
        diagnostics[0].notes
    );
    // An index that follows the state picks, in each state, the instance it names there.
    let by_state = "possibly(fires(이별[동행])) && possibly(fires(이별[동행], 떠남[도그미트])) && invariably(fires(이별[동행]) == fold.any(동료 x, x == 동행 && fires(이별[x])))";
    assert_eq!(messages(&story(both, by_state)), Vec::<String>::new());
    let model = model(&story(both, by_state)).1.unwrap();
    assert!(check::check_unmasked(&model).0.is_empty());
    assert_eq!(
        messages(&story(both, "fires(이별(도그미트))")),
        ["a rule is not called: one instance of it is written with `[ ]`"]
    );
    assert_eq!(
        messages(&story(both, "possibly(fires(이별[도그미트, 포크스]))")),
        ["`이별` takes 1 argument(s), got 2"]
    );
}

#[test]
fn print_shows_the_stage() {
    let source = "bool 떠남 = false; start 메가톤;
        stage 메가톤 { rule 이별 limit(1) { print($\"{stage}에서\"); 떠남 = true; stage = 황무지; } rule 남기 limit(1) { 떠남 = false; } }
        stage 황무지 { }
        ending 끝 when(떠남 == 떠남) { print($\"{stage}\"); }";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().prints, [["황무지"]]);
    let (diagnostics, _) = run(&format!("{source} assert 남음 invariably(!떠남);"));
    assert!(
        diagnostics[0]
            .notes
            .iter()
            .any(|note| note.ends_with("메가톤.이별 (\"메가톤에서\")")),
        "{:?}",
        diagnostics[0].notes
    );
    assert_eq!(
        messages(&source.replace("{stage}에서", "{stage == 메가톤}")),
        Vec::<String>::new()
    );
}

#[test]
fn grounded_instances_share_one_range_report() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        int[0, 1] 호감[동료] = 0;
        start 메가톤;
        stage 메가톤 {
            rule 선물[동료 x] { 호감[x] += 2; }
        }

        ending 끝;
    ";
    let found = messages(source);
    assert_eq!(
        found
            .iter()
            .filter(|m| m.contains("goes out of range"))
            .count(),
        1,
        "{found:?}"
    );
}

#[test]
fn fallback_rule_moves_on_when_the_stage_is_done() {
    let source = "
        int[0, 2] 남은_문 = 2;
        start 볼트101;
        stage 볼트101 {
            rule 문_열기 when(남은_문 > 0) { 남은_문 -= 1; }
            fallback rule 탈출 { stage = 황무지; }
        }

        stage 황무지 {
        }

        ending 탈출_성공 when(남은_문 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["탈출_성공"]);
}

#[test]
fn typed_rules_are_grounded_per_constant() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        int[0, 2] 호감[동료] = 0;
        bool 떠남[동료] = false;
        int[0, 4] 남은_날 = 4;
        bool 친함(동료 x) { return 호감[x] >= 2; }
        start 황무지;
        stage 황무지 {
            rule 돕기[동료 x] when(남은_날 > 0 && 호감[x] < 2 && !떠남[x]) {
                남은_날 -= 1;
                호감[x] += 1;
            }

            rule 내보내기[동료 x, 동료 y] when(남은_날 > 0 && x != y && 친함(y) && !떠남[x]) {
                남은_날 -= 1;
                떠남[x] = true;
                foreach (동료 z) { 호감[z] = 0; }
            }
        }

        ending 모두_동행 when(fold.all(동료 x, 친함(x)));
        ending 누군가_떠남 when(fold.any(동료 x, 떠남[x]));
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["모두_동행", "누군가_떠남"]);
}

#[test]
fn limit_caps_a_rule() {
    let source = "
        int[0, 9] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 퀘스트_보상 limit(2) { 캡 += 1; }
        }

        ending 끝 when(캡 == 2);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["끝"]);
}

#[test]
fn flags_can_start_true() {
    let source = "
        bool 텐페니_생존 = true;
        bool 타워_완료 = false;
        start 텐페니_타워;
        stage 텐페니_타워 {
            rule 구울_입주_협상 when(텐페니_생존 && !타워_완료) { 타워_완료 = true; }
        }

        ending 평화 when(타워_완료);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["평화"]);
}

#[test]
fn values_compare_with_values_and_numbers() {
    let source = "
        const int 월세 = 2;
        const int 최대 = 월세 * 0 + 9;
        int[0, 최대] 캡 = 5;
        int[0, 9] 빚 = 1;
        start 메가톤;
        stage 메가톤 {
            rule 집세_내기 limit(1) when(캡 >= 월세 + 빚) {
                캡 -= 월세 + 빚;
                빚 = 0;
            }
        }

        ending 끝 when(캡 == 2 && 빚 < 캡);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["끝"]);
}

#[test]
fn count_and_sum_aggregate_over_a_type() {
    let source = "
        enum 동료 { 도그미트, 파우크스, 찰리 }
        bool 떠남[동료] = false;
        int[0, 2] 호감[동료] = 0;
        start 황무지;
        stage 황무지 {
            rule 돕기[동료 x] when(!떠남[x] && 호감[x] < 2 && fold.sum(동료 y, 호감[y]) < 3) { 호감[x] += 1; }
            rule 다툼[동료 x] limit(1) when(fold.count(동료 y, 떠남[y]) < 2) { 떠남[x] = true; }
        }

        ending 둘이_떠남 when(fold.count(동료 x, 떠남[x]) == 2 && fold.sum(동료 x, 호감[x]) >= 3);
        fallback ending 그_외;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.iter().all(|d| !d.is_error()), "{diagnostics:?}");
    assert!(summary.unwrap().reached.contains(&"둘이_떠남".to_string()));
}

#[test]
fn clamp_stops_at_the_bound() {
    let source = "
        clamp int[0, 3] 방사능 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 노출 limit(1) { 방사능 += 5; }
        }

        ending 끝 when(방사능 == 3);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["끝"]);
}

#[test]
fn stage_conditions_test_the_current_stage() {
    let source = "
        int[0, 9] 캡 = 0;
        start 볼트101;
        stage 볼트101 {
            fallback rule 탈출 { stage = 황무지; }
        }

        stage 황무지 {
            rule 약탈 limit(1) { 캡 += 3; }
        }

        assert 볼트에서는_빈손 invariably(stage != 볼트101 || 캡 == 0);
        assert 황무지에서는_부자 invariably(stage == 볼트101 || 캡 > 0);
        ending 끝 when(캡 == 3);
    ";
    let (diagnostics, _) = run(source);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(found, vec!["assert `황무지에서는_부자` failed"]);
}

#[test]
fn conditional_effects_pick_a_branch() {
    let source = "
        int[0, 9] 캡 = 0;
        bool 빚짐 = false;
        bool 정산 = false;
        start 메가톤;
        stage 메가톤 {
            optional rule 약탈 { 캡 += 5; }
            fallback rule 집세 when(!정산) {
                정산 = true;
                if (캡 >= 3) { 캡 -= 3; } else { 빚짐 = true; }
            }
        }

        ending 갚음 when(정산 && !빚짐 && 캡 == 2);
        ending 못갚음 when(정산 && 빚짐 && 캡 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["갚음", "못갚음"]);
}

#[test]
fn offers_can_be_accepted_or_declined_once() {
    let source = "
        int[0, 9] 캡 = 0;
        start 파라다이스_폴스;
        stage 파라다이스_폴스 {
            optional rule 노예상과_거래 { 캡 += 5; }
        }

        ending 거래함 when(캡 == 5);
        ending 거절함 when(캡 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["거래함", "거절함"]);
}

#[test]
fn enum_variables_hold_one_constant() {
    let source = "
        enum 동료 { 도그미트, 파우크스, 찰리 }
        동료 동행 = 도그미트;
        start 메가톤;
        stage 메가톤 {
            rule 바꾸기[동료 x] when(동행 == 도그미트 && x != 도그미트) { 동행 = x; }
        }

        ending 파우크스와 when(동행 == 파우크스);
        fallback ending 그대로;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["파우크스와", "그대로"]);

    // An enum is not a number, so random runs leave it out of the final int ranges.
    let text = run::random(&model(source).1.unwrap(), 0, 10, &mut run::Random::new(1)).unwrap();
    assert!(!text.contains("동행"), "{text}");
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
fn numbers_stay_inside_an_int() {
    let story = |n: &str| {
        messages(&format!(
            "const int 큰 = 2147483647; int[-큰 - 1, {n}] 캡 = 0; start 메가톤; stage 메가톤 {{ }} ending 끝 when(캡 + 큰 + 큰 > 큰);"
        ))
    };
    assert!(
        !story("큰").iter().any(|m| m.contains("number")),
        "{:?}",
        story("큰")
    );
    assert_eq!(story("큰 + 1"), ["number does not fit in an `int`"]);
    assert_eq!(story("2147483648"), ["number is too large"]);
    for wrong in ["010", "0x10", "1_000", "3번"] {
        assert_eq!(story(wrong), [format!("invalid number `{wrong}`")]);
    }

    assert_eq!(
        messages(
            "int[0, 9] 캡 = 1; int[0, 캡] 짐 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(짐 < 1) { 짐 += 1; } } ending 끝;"
        ),
        ["expected a constant number"]
    );
}

#[test]
fn a_const_nothing_uses_is_checked() {
    assert_eq!(
        messages(
            "enum 동료 { 도그미트 } bool 틀림(동료 x) { return x >= 1 && 없음; } start 메가톤; stage 메가톤 { } ending 끝;"
        ),
        ["cannot compare a `동료` with an int", "unknown name `없음`"]
    );
}

#[test]
fn stage_is_the_current_stage_everywhere() {
    let story = |rule: &str, ending: &str| {
        let source = format!(
            "int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 {{ rule 떠나기 limit(1) {{ {rule} }} }} stage 볼트 {{ }} ending 맞음 when({ending}); fallback ending 틀림;"
        );
        run(&source)
            .1
            .map(|s| s.reached)
            .unwrap_or_else(|| messages(&source))
    };

    assert_eq!(
        story(
            "stage = 볼트;",
            "stage == 볼트 && 볼트 == stage && !(stage != 볼트) && 메가톤 != stage"
        ),
        ["맞음"]
    );
    // It is an assignment: later statements run, and read the new stage.
    assert_eq!(
        story("stage = 볼트; if (stage == 볼트) { 캡 += 2; }", "캡 == 2"),
        ["맞음"]
    );

    let misuse = "`stage` compares only with the name of a stage, by `==` or `!=`";
    for condition in [
        "stage == 볼트 + 1",
        "stage < 볼트",
        "stage == stage",
        "1 == stage",
    ] {
        assert_eq!(story("캡 = 1;", condition), [misuse], "{condition}");
    }

    assert_eq!(
        story("캡 = 1;", "stage"),
        ["`stage` is not a value of its own"]
    );
    assert_eq!(story("캡 = 1;", "stage == 캡"), ["unknown stage `캡`"]);
    assert_eq!(
        story("stage += 1;", "캡 == 0"),
        ["expected `=`, found `+=`"]
    );
}

#[test]
fn arithmetic_follows_c_sharp() {
    for condition in [
        "캡 / 2 == 3 && 캡 % 2 == 1",
        "빚 / 2 == -3 && 빚 % 2 == -1",
        "2 + 캡 * 2 == 16",
        "(2 + 캡) * 2 == 18",
        "20 - 캡 - 3 == 10",
        "-캡 * 빚 == 49",
        "캡 * 캡 * 캡 == 343",
        "100 / 캡 / 2 == 7",
        "100 / (캡 / 2) == 33",
        "10 - 캡 / 2 * 3 == 1",
        "7 / -2 == -3",
        "7 % -2 == 1",
        "math.min(캡, 빚) == -7",
        "math.max(캡, 빚) == 7",
        "math.clamp(캡 * 9, 0, 10) == 10",
        "math.clamp(빚, -3, 캡) == -3",
        "-math.max(캡, 1) == 빚",
        "fold.sum(상점 x, 값[x]) == 14",
        "(fold.max(상점 x, 값[x])) == 8",
        "(fold.min(상점 x, -값[x])) == -8",
        "fold.max(상점 x, 값[x]) >= 8",
        "fold.count(상점 x, 값[x] * 2 > 6) == 1",
        "fold.sum(상점 x, 값[x] * 캡) == 98",
        "이자(캡) == 3",
        "합(캡, 캡) == 13",
        "합(이자(20), 이자(캡 * 2)) == 16",
        "캡 == 7 || 캡 / (빚 + 7) == 1",
    ] {
        assert_eq!(verdict(condition), Ok(true), "{condition}");
    }

    assert_eq!(verdict("캡 * 2 == 15"), Ok(false));
    assert_eq!(verdict("캡 / 0 == 1").unwrap_err(), ["division by zero"]);
    assert_eq!(
        verdict("5 % (3 - 3) == 1").unwrap_err(),
        ["division by zero"]
    );
    assert_eq!(
        verdict("math.clamp(캡, 3, 1) == 1").unwrap_err(),
        ["`math.clamp` has its low bound above its high bound"]
    );
    assert_eq!(
        verdict("2147483647 * 2147483647 * 2147483647 == 1").unwrap_err(),
        ["number does not fit in 64 bits"]
    );
    assert_eq!(
        verdict("(캡 > 1) * 2 == 1").unwrap_err(),
        ["this expression is a bool, not an int"]
    );
    assert_eq!(
        verdict("이자(캡 > 1) == 1").unwrap_err(),
        ["this expression is a bool, not an int"]
    );
    assert_eq!(
        verdict("foo(캡, 1) == 1").unwrap_err(),
        ["unknown name `foo`"]
    );
}

#[test]
fn compound_assignments_work() {
    let source = "int[0, 100] 캡 = 7; int[0, 100] 물 = 50; clamp int[0, 10] 방사능 = 3; start 메가톤; stage 메가톤 { rule 거래 limit(1) { 캡 *= 6; 물 /= 캡 / 6; 캡 %= 5; 방사능 *= 9; } }
        ending 끝 when(캡 == 2 && 물 == 7 && 방사능 == 10);";
    assert_eq!(messages(source), Vec::<String>::new());
    assert_eq!(
        messages(&source.replace("캡 %= 5", "캡 %= 0"))[0],
        "division by zero"
    );
    assert_eq!(
        messages(&source.replace("캡 *= 6", "캡 *= 60"))[0],
        "`캡` goes out of range [0, 100]"
    );
}

#[test]
fn a_local_const_keeps_its_value() {
    let source = "int[0, 9] 캡 = 7; int[0, 9] 물 = 1; bool 부자 = false; start 메가톤; stage 메가톤 { rule 교환 limit(1) {
            const int 전 = 캡;
            캡 = 물;
            물 = 전;
            if (전 > 5) { const bool 많음 = 전 * 2 > 10; const int 남음 = 전 - 5; 부자 = 많음; 캡 += 남음; }
        } } ending 끝 when(캡 == 3 && 물 == 7 && 부자);";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().states, 2);

    assert_eq!(
        messages(&source.replace("캡 = 물;", "전 = 물;"))[0],
        "`전` is a const and cannot be changed"
    );
    assert_eq!(
        messages(&source.replace("캡 = 물;", "const int 전 = 물;"))[0],
        "name `전` is declared twice"
    );
    // It ends with its block.
    assert_eq!(
        messages(&source.replace("캡 += 남음; }", "} 캡 += 남음;"))[0],
        "unknown name `남음`"
    );
}

#[test]
fn endings_print_ranges_and_rules_print_in_traces() {
    let source = "enum 동료 { 도그미트, 폭스 } 동료 친구 = 도그미트; int[0, 9] 캡 = 2; bool 끝남 = false; start 메가톤; stage 메가톤 {
            rule 줍기 when(!끝남 && 캡 < 5) { 캡 += 1; print($\"캡 {캡}\"); }
            rule 떠나기[동료 x] when(!끝남) { 친구 = x; 끝남 = true; }
        } ending 끝 when(끝남) { print($\"캡 {캡} {{둘}} {캡 * 2}, {친구}, {끝남}\"); if (캡 > 4) { print(\"부자\"); } foreach (동료 x) { print($\"{x}\"); } }";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(
        summary.unwrap().prints,
        [[
            "캡 [2, 5] {둘} [4, 10], {도그미트, 폭스}, true",
            "부자",
            "도그미트",
            "폭스"
        ]]
    );

    let trace =
        dead_end_trace(&source.replace("ending 끝 when(끝남)", "ending 끝 when(끝남 && 캡 != 4)"));
    assert_eq!(
        trace,
        "trace: start `메가톤` -> 메가톤.줍기 (\"캡 3\") -> 메가톤.줍기 (\"캡 4\") -> 메가톤.떠나기[도그미트]"
    );

    let model = model(source).1.unwrap();
    let report = run::random(&model, 0, 500, &mut run::Random::new(3)).unwrap();
    assert!(
        report.contains("ending `끝` prints (min / average / max):\n  캡 2 / "),
        "{report}"
    );
    let mut output = Vec::new();
    run::play(&model, 0, &mut "1\n3\n".as_bytes(), &mut output).unwrap();
    let output = String::from_utf8(output).unwrap();
    assert!(
        output.contains("> 캡 3\n")
            && output.ends_with("ending `끝`\n캡 3 {둘} 6, 폭스, true\n도그미트\n폭스\n"),
        "{output}"
    );

    for change in ["캡 = 1;", "stage = 메가톤;"] {
        assert_eq!(
            messages(&source.replace("print(\"부자\");", change))[0],
            "an ending cannot change the story"
        );
    }

    // What is only printed is still searched as if it were not there, and does not count as unread.
    let printed = "int[0, 9] 캡 = 0; start 메가톤; stage 메가톤 { rule 줍기 limit(9) { 캡 += 1; print($\"{캡}\"); } } ending 끝;";
    let (diagnostics, _) = run(printed);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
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

#[test]
fn a_const_never_follows_the_state() {
    let story = |declarations: &str| {
        messages(&format!(
            "int[0, 9] 캡 = 0; {declarations} start 메가톤; stage 메가톤 {{ rule 줍기 when(캡 < 9) {{ 캡 += 1; }} }} ending 끝 when(캡 == 9);"
        ))
    };
    assert_eq!(
        story(
            "int 두_배(int x) { if (x > 3) { return 9; } return x * 2; } const int 여섯 = 두_배(3); int[여섯 - 6, 두_배(여섯)] 물 = 여섯; assert 그대로 invariably(물 == 6);"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        story("const int 돈 = 캡 + 1;"),
        ["expected a constant number"]
    );
    assert_eq!(
        story("const bool 부자 = 캡 > 3;"),
        ["expected a constant number"]
    );
    assert_eq!(
        story("const bool 여기 = stage == 메가톤;"),
        ["expected a constant bool"]
    );
    assert_eq!(
        story("const int 돈 = 얼마(); int 얼마() { return 캡; }"),
        ["expected a constant number"]
    );
    assert_eq!(
        story("const int 빚 = 3; const int 돈() = 3;"),
        ["a `const` takes no parameters"]
    );
    assert_eq!(
        story("const int 빚 = 3; assert 있음 invariably(빚() == 3);"),
        ["`빚` is a const; write it without brackets"]
    );
}

// Sums and comparisons are worked out exactly, however the steps were rearranged; only a number that leaves an expression has to fit in 64 bits.
#[test]
fn sums_and_comparisons_are_exact() {
    let story = |condition: &str| {
        format!(
            "int[0, 2000000000] 캡 = 2000000000; start 메가톤; stage 메가톤 {{}} ending 끝; assert 맞음 invariably({condition});"
        )
    };
    let conditions = [
        "캡 * 캡 * 2 > -(캡 * 캡)",
        "캡 * 캡 * 2 + 2000000000 * 1000000000 > 2000000000 * 1000000000",
        "캡 * 캡 * 2 + 2000000000 * 1000000000 > 0",
    ];
    for condition in conditions {
        assert_eq!(
            messages(&story(condition)),
            Vec::<String>::new(),
            "{condition}"
        );
    }

    let printed = r#"int[0, 2000000000] 캡 = 2000000000; start 메가톤; stage 메가톤 {} ending 끝 { print($"{캡 * 캡 * 3}"); }"#;
    assert!(
        has(&messages(printed), "number does not fit in 64 bits"),
        "{:?}",
        messages(printed)
    );
}

// An int or an enum compared with 1 inside `count` counts 1 only where it is 1; only a bool counts for its own value.
#[test]
fn a_count_of_an_int_comparison_is_not_the_int() {
    let source = "enum 동료 { 도그미트 } int[0, 2] 캡 = 2; start 메가톤; stage 메가톤 {} ending 끝; assert 맞음 invariably(fold.count(동료 x, 캡 == 1) == 0);";
    assert_eq!(messages(source), Vec::<String>::new());
}

// What an ending prints is checked in plays from a checkpoint too.
#[test]
fn an_ending_print_is_checked_from_a_checkpoint() {
    let source = r#"int[0, 1] 캡 = 1; start 메가톤; stage 메가톤 {} checkpoint 빈손 { 캡 = 0; } ending 끝 { print($"{1 / 캡}"); }"#;
    assert_eq!(messages(source), ["division by zero"]);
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

// A const table cannot change, arguments are worked out at the call, and a nested condition fails only where its answer matters.
#[test]
fn values_and_arguments_hold_what_they_say() {
    let table = "enum 물건 { 사과 } const int 값[물건] = 3; start 가게; stage 가게 { rule 할인 limit(1) { 값[사과] = 1; } } ending 끝; assert 그대로 invariably(값[사과] == 3);";
    assert_eq!(messages(table), ["`값` is a const and cannot be changed"]);
    assert_eq!(
        messages(&table.replace("값[사과] = 1;", "값[사과] += 1;")),
        ["`값` is a const and cannot be changed"]
    );
    assert_eq!(
        messages(
            "enum 사람 { 갑 } bool 끝남 = false; start 곳; stage 곳 { rule 가기 limit(1) { int x = 0; x[갑] = 1; 끝남 = true; } } ending 끝 when(끝남); fallback ending 그_외;"
        )[0],
        "`x` is a value of its block and takes no arguments"
    );

    // A value of a function that changes, used as an index, is worked out once.
    let index = "enum 사람 { 갑, 을 } bool 준비[사람] = true; bool 다_됨() { 사람 누구 = 갑; 누구 = 을; return 준비[누구]; } start 집; stage 집 { rule 바꾸기 limit(1) { 준비[을] = false; } } ending 끝 when(!다_됨()); fallback ending 그_외;";
    assert_eq!(
        messages(index),
        [
            "ending `그_외` is unreachable",
            "every play from `start` that ends matches another ending"
        ]
    );

    // An argument that the function never reads is worked out all the same.
    let unread = "bool 받기(bool 안_씀) { return true; } int 답(int 안_씀) { return 42; } int[0, 1] 사람 = 0; start 집; stage 집 {} ending 끝;";
    assert_eq!(
        messages(&format!("{unread} assert 가 invariably(받기(ends(없음)));")),
        ["unknown ending `없음`"]
    );
    assert!(
        messages(&format!(
            "{unread} assert 나 invariably(답(1 / 사람) == 42);"
        ))
        .contains(&"division by zero".to_string())
    );

    // The condition after a firing is asked where the firing leads, and a state only a checkpoint reaches does not count.
    assert_eq!(
        messages(
            "int[0, 1] 사람 = 0; start 홀; stage 홀 { rule 도착 when(사람 == 0) { 사람 = 1; } } ending 끝; assert 안전 possibly(fires(도착, 1 / 사람 == 1));"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        messages(
            "int[0, 1] 사람 = 1; start 홀; stage 홀 {} checkpoint 빈 { 사람 = 0; } ending 끝; assert 안전 inevitably(1 / 사람 == 1);"
        ),
        Vec::<String>::new()
    );

    // A constant of one used module and a variable of another of the same name are ambiguous.
    let cast = "export enum 사람 { 앤, 밥 }\nexport const bool 준비[사람] = { [앤] = true, [밥] = false };";
    let main = "import 출연;\nimport 파티;\nstart 집;\nstage 집 {}\nending 끝;\nassert 이상 invariably(앤 == 밥 && 준비[앤]);";
    assert_eq!(
        file_messages(&[
            ("main.tap", main),
            ("출연.tap", cast),
            ("파티.tap", "import 출연;\nexport 사람 앤 = 밥;")
        ])[0],
        "`앤` is exported by both `출연` and `파티`"
    );

    // Modules of one name in other folders are told apart by their path.
    let (_, model) = load_files(&[
        (
            "main.tap",
            "import 동.준비;\nimport 서.준비;\nstart 집;\nstage 집 {}\nending 끝;",
        ),
        ("동/준비.tap", "checkpoint 시험 { }"),
        ("서/준비.tap", "checkpoint 시험 { }"),
    ]);
    let names: Vec<String> = model
        .unwrap()
        .unwrap()
        .checkpoints
        .iter()
        .map(|checkpoint| checkpoint.name.clone())
        .collect();
    assert_eq!(names, ["start", "동.준비.시험", "서.준비.시험"]);

    // A hint names the function it is about.
    let (diagnostics, _) =
        run("import math; int[0, 9] 캡 = math.max(1); start 곳; stage 곳 {} ending 끝;");
    assert_eq!(
        diagnostics[0].notes[0],
        "write `math.max(a, b)`; for one value per constant, write `fold.max(T x, a[x])`"
    );
}

// `limit` counts each instance on its own, `total` all of them together.
#[test]
fn total_counts_every_instance_together() {
    let story = |clauses: &str, claim: &str| {
        format!("enum 동료 {{ 도그미트, 포크스, 카론 }} int[0, 9] 고용[동료] = 0; start 메가톤;
            stage 메가톤 {{ rule 고용하기[동료 x] {clauses} {{ 고용[x] += 1; }} }} ending 끝; assert 고용_수 {claim};")
    };
    let holds = |clauses: &str, claim: &str| messages(&story(clauses, claim)).is_empty();
    assert!(holds(
        "total(1)",
        "invariably(fold.sum(동료 x, 고용[x]) <= 1) && possibly(fold.sum(동료 x, 고용[x]) == 1)"
    ));
    assert!(holds(
        "limit(1)",
        "possibly(fold.sum(동료 x, 고용[x]) == 3)"
    ));
    assert!(holds(
        "limit(2) total(3)",
        "invariably(fold.sum(동료 x, 고용[x]) <= 3) && possibly(고용[도그미트] == 2) && !possibly(고용[포크스] == 3)"
    ));
    assert!(!holds(
        "total(1)",
        "possibly(fold.sum(동료 x, 고용[x]) == 2)"
    ));
    assert!(
        messages(&story("when(true) total(1)", "invariably(true)"))
            .iter()
            .any(|m| m == "`total` stands before `when`")
    );
    let optional =
        story("total(1)", "invariably(true)").replace("rule 고용하기", "optional rule 고용하기");
    assert!(
        messages(&optional)
            .iter()
            .any(|m| m == "an `optional rule` is decided once and takes no `total`")
    );
}

// A `fallback optional rule` is offered only when no ordinary rule applies, and can be declined there.
#[test]
fn a_fallback_rule_can_be_optional() {
    let source = "bool 일함 = false; bool 받음 = false; start 메가톤;
        stage 메가톤 { rule 일하기 when(!일함) { 일함 = true; } fallback optional rule 제안 { 받음 = true; } }
        ending 받고_끝 when(받음); fallback ending 거절하고_끝;
        assert 먼저_일한다 invariably(!받음 || 일함) && possibly(ends(받고_끝)) && possibly(ends(거절하고_끝));";
    assert_eq!(messages(source), Vec::<String>::new());
    assert_eq!(
        messages(&source.replace("fallback optional rule", "optional fallback rule")),
        ["`fallback` stands before `optional`"]
    );
    assert_eq!(
        messages(&source.replace("rule 제안 {", "rule 제안 limit(1) {")),
        ["an `optional rule` is decided once and takes no `limit`"]
    );
}

// What a claim names is checked as it is read, and a `foreach` whose block returns is a return: every enum has a constant.
#[test]
fn claim_targets_and_foreach_returns() {
    let story = |more: &str| {
        messages(&format!(
            "enum 동료 {{ 도그미트 }} bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별[동료 x] when(!떠남) {{ 떠남 = true; }} }} ending 끝 when(떠남); {more}"
        ))
    };
    assert_eq!(
        story("assert 가 possibly(ends(끝[도그미트]));"),
        ["an ending takes no arguments"]
    );
    assert_eq!(
        story("assert 가 possibly(ends(끝(도그미트)));"),
        ["an ending takes no arguments"]
    );
    assert_eq!(
        story("assert 가 possibly(fires(이별(도그미트)));"),
        ["a rule is not called: one instance of it is written with `[ ]`"]
    );
    assert_eq!(
        story("assert 가 possibly(fires(이별[도그미트])) && possibly(fires(이별));"),
        Vec::<String>::new()
    );
    assert_eq!(
        story("int 첫째() { foreach (동료 x) { return 1; } } assert 가 invariably(첫째() == 1);"),
        Vec::<String>::new()
    );
    assert_eq!(
        story(
            "int 첫째() { foreach (동료 x) { if (떠남) { return 1; } } } assert 가 invariably(첫째() == 1);"
        ),
        ["function `첫째` can end without a `return`"]
    );
}

// The integer functions of `math`: those of C# and the divisions and the ring of Unreal, exact for any signs.
#[test]
fn math_has_the_integer_functions() {
    for condition in [
        "math.abs(-7) == 7 && math.abs(7) == 7 && math.sign(-7) == -1 && math.sign(0) == 0 && math.sign(9) == 1",
        "math.divide_and_round_up(7, 2) == 4 && math.divide_and_round_up(-7, 2) == -3 && math.divide_and_round_up(6, 2) == 3",
        "math.divide_and_round_down(7, 2) == 3 && math.divide_and_round_down(-7, 2) == -4 && math.divide_and_round_down(7, -2) == -4",
        "math.divide_and_round_nearest(7, 2) == 4 && math.divide_and_round_nearest(-7, 2) == -4 && math.divide_and_round_nearest(5, 3) == 2 && math.divide_and_round_nearest(4, 3) == 1",
        "math.wrap(7, 0, 6) == 0 && math.wrap(-1, 0, 6) == 6 && math.wrap(15, 1, 7) == 1 && math.wrap(3, 3, 3) == 3",
        "math.abs(캡 - 5) == 2 && math.wrap(캡 + 4, 0, 6) == 0 && math.divide_and_round_up(캡, 2) == 2",
    ] {
        let source = format!(
            "import math; int[0, 9] 캡 = 3; start 메가톤; stage 메가톤 {{}} ending 끝 when({condition}); fallback ending 아님;"
        );
        let (diagnostics, summary) = run(&source);
        assert_eq!(
            summary.map(|summary| summary.reached),
            Some(vec!["끝".to_string()]),
            "{condition}: {diagnostics:?}"
        );
    }

    let story = |condition: &str| {
        messages(&format!(
            "import math; int[0, 9] 캡 = 0; start 메가톤; stage 메가톤 {{}} ending 끝 when({condition}); fallback ending 아님;"
        ))
    };
    assert!(story("math.divide_and_round_up(3, 캡) == 0")[0].starts_with("division by zero"));
    assert_eq!(
        story("math.wrap(1, 5, 2) == 1"),
        ["`math.wrap` has its low bound above its high bound"]
    );
    assert_eq!(
        story("math.sign(1, 2) == 1"),
        ["this function takes 1 argument(s), got 2"]
    );
}

// A value of a block written without `const` can change in the statements after it, in a rule, a checkpoint and an ending.
#[test]
fn a_value_of_a_block_can_change() {
    let source = "enum 동료 { 도그미트, 포크스 } int[0, 20] 캡 = 0; bool 떠남[동료] = false; start 메가톤;
        stage 메가톤 { rule 세기 limit(1) { int 합 = 1; foreach (동료 x) { if (!떠남[x]) { 합 += 2; } } 합 *= 2; 캡 = 합; } }
        ending 끝 when(캡 == 10) { int 보임 = 캡; 보임 -= 1; print($\"{보임}\"); }
        fallback ending 그_외;";
    let (diagnostics, summary) = run(source);
    assert!(
        diagnostics
            .iter()
            .all(|d| d.level != Level::Error || d.message.contains("unreachable")),
        "{diagnostics:?}"
    );
    let summary = summary.unwrap();
    assert_eq!(summary.reached, ["끝"]);
    assert_eq!(summary.prints, [vec!["9".to_string()]]);
    // Both places that change it are named.
    assert_eq!(
        messages(&source.replace("int 합 = 1;", "const int 합 = 1;")),
        [
            "`합` is a const and cannot be changed",
            "`합` is a const and cannot be changed"
        ]
    );
    assert_eq!(
        messages(&source.replace("int 합 = 1;", "int[0, 9] 합 = 1;")),
        ["a value in a block has no range"]
    );
    assert_eq!(
        messages(&source.replace("합 *= 2;", "합 = true;")),
        ["`true` is a bool, not an int"]
    );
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

// A table read by a value of the state is worked out once, callees first: each entry once, and only the part the indices that follow the state pick.
#[test]
fn tables_read_by_the_state_are_worked_out_once() {
    let through_const = "enum 열쇠 { 가, 나 } const int 기본 = 7; const 열쇠 고름 = 가; const int 값[열쇠] = 기본; const int 결과 = 값[고름]; start 메가톤; stage 메가톤 {} ending 끝 when(결과 == 7);";
    assert_eq!(messages(through_const), Vec::<String>::new());
    let n = 2000;
    let chain: String = (1..n)
        .map(|i| format!("const int 표_{i}[열쇠] = 표_{}[고름]; ", i - 1))
        .collect();
    let deep = format!(
        "enum 열쇠 {{ 가, 나 }} const 열쇠 고름 = 가; const int 표_0[열쇠] = 7; {chain}start 메가톤; stage 메가톤 {{}} ending 끝 when(표_{}[고름] == 7);",
        n - 1
    );
    assert_eq!(messages(&deep), Vec::<String>::new());
    let wide = format!(
        "enum 비트 {{ 영, 일 }} 비트 고름 = 영; const int 값[{}] = 7; start 메가톤; stage 메가톤 {{ rule 바꾸기 limit(1) {{ 고름 = 일; }} }} ending 끝 when(값[고름, {}] == 7);",
        ["비트"; 40].join(", "),
        ["영"; 39].join(", ")
    );
    assert_eq!(messages(&wide), Vec::<String>::new());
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
