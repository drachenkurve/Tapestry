use super::*;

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
