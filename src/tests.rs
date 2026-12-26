use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::diagnostic::Level;

// An empty folder of its own for a test, deleted at the end.
pub struct Folder(pub PathBuf);

impl Folder {
    pub fn new() -> Self {
        static MADE: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!("tapestry-test-{}-{}", std::process::id(), MADE.fetch_add(1, Ordering::Relaxed)));
        // An older process with the same number may have left one.
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl std::ops::Deref for Folder {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

// A story that uses `fold` gets its `import` at the end, so that no line or column moves.
fn with_fold(text: &str) -> String {
    if text.contains("fold.") && !text.contains("import fold;") { format!("{text}\nimport fold;") } else { text.to_string() }
}

fn model(source: &str) -> (SourceMap, Result<Model, Vec<Diagnostic>>) {
    let directory = Folder::new();
    let path = directory.join("main.tap");
    std::fs::write(&path, with_fold(source)).unwrap();
    let mut map = SourceMap::default();
    let model = load(&path, &mut map).and_then(|model| model.ok_or_else(|| vec![Diagnostic::error("no `start`", 0..0, "")]));
    (map, model)
}

fn run(source: &str) -> (Vec<Diagnostic>, Option<check::Summary>) {
    match model(source).1 {
        Ok(model) => {
            let (diagnostics, summary) = check::check(&model, 4, search::STATE_LIMIT, false);

            // Every test also checks that the abstraction changes nothing but the number of states searched.
            let (plain, plain_summary) = check::check_unmasked(&model);
            let headline = |list: &[Diagnostic]| list.iter().filter(|d| !d.message.starts_with("rule counters multiply")).map(|d| (d.level, d.message.clone())).collect::<Vec<_>>();
            assert_eq!(headline(&diagnostics), headline(&plain), "abstraction changed the diagnostics");
            assert_eq!((&summary.reached, &summary.end_states), (&plain_summary.reached, &plain_summary.end_states), "abstraction changed the endings");
            (diagnostics, Some(summary))
        }
        Err(diagnostics) => (diagnostics, None),
    }
}

// Random steps that a grounded expression could have: skips only lead forward, inside the number they are in.
fn random_steps(random: &mut run::Random, depth: usize, steps: &mut Vec<model::Op>) {
    use model::Op;
    use syntax::Operator;

    let (mut skips, mut places) = (Vec::new(), Vec::new());
    for _ in 0..random.below(9) {
        places.push(steps.len());
        let (variable, n) = (random.below(3) as u32, random.below(3) as i64);
        match random.below(12) {
            0 | 1 => steps.push(Op::Constant(n > 0)),
            2 => steps.push(Op::Flip),
            3 | 4 => steps.push(Op::TestVariable(variable, Operator::Less, n)),
            5 => steps.push(Op::Stage(variable, n > 0)),
            6 => steps.extend([Op::Add(n, variable), Op::AddConstant(1), Op::Test(Operator::Greater, n)]),
            7 if depth > 0 => {
                steps.push(Op::Save);
                random_steps(random, depth - 1, steps);
                steps.push(if n > 0 { Op::Count(n) } else { Op::Join(2) });
            }
            _ => {
                skips.push(steps.len());
                steps.push(Op::SkipIf(n > 0, 0));
            }
        }
    }

    places.push(steps.len());
    for skip in skips {
        let later: Vec<usize> = places.iter().copied().filter(|&place| place > skip).collect();
        if let Op::SkipIf(_, to) = &mut steps[skip] {
            *to = later[random.below(later.len() as u64) as usize] as u32;
        }
    }
}

#[test]
fn simplified_steps_end_the_same() {
    let mut random = run::Random::new(7);
    let mut shorter = 0;
    for _ in 0..20_000 {
        let mut steps = Vec::new();
        random_steps(&mut random, 2, &mut steps);
        let simple = slim::simplified(steps.clone());
        assert!(simple.len() <= steps.len());
        shorter += usize::from(simple.len() < steps.len());
        let known = slim::answers(&steps)[steps.len()];
        for state in (0..27).map(|i| [i % 2, i % 3, i / 3 % 3, i / 9]) {
            let end = model::run::<i64>(&steps, model::Links { calls: &[], tables: &[] }, 0, &state).ok().unwrap();
            assert_eq!(end, model::run::<i64>(&simple, model::Links { calls: &[], tables: &[] }, 0, &state).ok().unwrap(), "{steps:?} became {simple:?} in {state:?}");
            assert!(known.unwrap().is_none_or(|on| on == end.1), "{steps:?} is not always {known:?}");
        }
    }

    assert!(shorter > 10_000);
}

#[test]
fn what_is_settled_is_left_out_of_the_search_only() {
    let source = "enum 상점 { 고물상, 술집, 병원 }
        bool 폐업[상점] = false; bool 다리_끊김 = false; bool 소문 = false; int[0, 5] 캡 = 0; int[0, 9] 물값 = 3;
        bool 단골임(상점 x) { return x == 술집; }
        start 메가톤;
        stage 메가톤 {
            rule 끊기 when(1 == 2) { 다리_끊김 = true; }
            rule 닫기[상점 x] when(다리_끊김) { 폐업[x] = true; }
            rule 거래[상점 x] when(캡 < 5 && !폐업[x]) { 캡 += 1; if (단골임(x) && 다리_끊김) { 캡 = 0; } else { 소문 = true; } }
            fallback rule 떠나기 { stage = 끝; }
        }
        stage 끝 { }
        ending 부자 when(캡 == 5);
        assert 헛소문 invariably(물값 == 3 || !소문);
        assert 가난 invariably(캡 < 4);";
    let model = model(source).1.unwrap();
    let slimmed = slim::slim(&model);
    let names: Vec<&str> = slimmed.variables.iter().map(|variable| variable.name.as_str()).collect();
    assert_eq!(names, ["소문", "캡"]);
    // Only the three trades are left, and they do the same.
    assert_eq!(slimmed.stages[0].rules.len(), 3);
    assert!(slimmed.stages[0].rules.windows(2).all(|two| slimmed.rules[two[0]].changes == slimmed.rules[two[1]].changes));

    let (diagnostics, _) = run(source);
    let messages: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(messages, ["assert `가난` failed", "rule `메가톤.끊기` never fires", "rule `메가톤.닫기` never fires"]);
    assert_eq!(diagnostics[0].notes.last().unwrap(), "state: stage `메가톤`, 소문 = true, 캡 = 4 (the rest as at the start)");
}

#[test]
fn a_profile_names_rules_and_asserts_and_changes_nothing() {
    let source = "int[0, 3] caps = 0;\nstart town;\nstage town {\n    rule work limit(3) { caps += 1; }\n    fallback rule rest { stage = end; }\n}\nstage end { }\nending done when(stage == end);\nassert poor invariably(caps <= 3);";
    let model = model(source).1.unwrap();
    let (plain, plain_summary) = check::check(&model, 4, search::STATE_LIMIT, false);
    let (profiled, summary) = check::check(&model, 4, search::STATE_LIMIT, true);
    let messages = |list: &[Diagnostic]| list.iter().map(|d| d.message.clone()).collect::<Vec<_>>();
    assert_eq!((messages(&plain), plain_summary.states), (messages(&profiled), summary.states));
    assert!(plain_summary.profile.is_none());
    let profile = summary.profile.unwrap();
    for part in [&format!("{} states", summary.states), "rule `town.work`", "rule `town.rest`", "assert `poor`"] {
        assert!(profile.contains(part), "{part} is not in\n{profile}");
    }

    let arguments = |words: &[&str]| parse_arguments(&words.iter().map(|word| word.to_string()).collect::<Vec<_>>());
    let parsed = arguments(&["story.tap", "--profile", "--threads", "2"]).unwrap_or_else(|error| panic!("{error}"));
    assert!(parsed.profile && parsed.threads == 2);
}

#[test]
fn a_profile_of_a_search_cut_at_the_limit_reads_only_numbered_states() {
    let model = model("int[0, 1] 캡 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 == 0) { 캡 = 1; }\n}\nending 끝;").1.unwrap();
    let (_, summary) = check::check(&model, 1, 1, true);
    assert_eq!(summary.states, 1);
    assert!(summary.profile.is_some());
}

#[test]
fn a_missed_inevitably_is_traced_through_a_play_that_surely_misses_it() {
    let (diagnostics, _) = run("int[0, 2] 캡 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 나눔 when(캡 == 0) { 캡 = 1; }\n    rule 놓침 when(캡 == 0) { 캡 = 2; }\n}\nending 끝;\nassert 확인 inevitably(캡 != 0 && 1 / (캡 - 1) > 1);");
    let broken = diagnostics.iter().find(|d| d.message == "assert `확인` failed").expect("the assert holds");
    assert!(broken.notes.iter().any(|note| note == "trace: start `메가톤` -> 메가톤.놓침"), "{:?}", broken.notes);
}

#[test]
fn only_an_inevitably_that_breaks_invariably_gets_its_play() {
    let source = "bool 준비 = false;\nbool 끝남 = false;\nstart 메가톤;\nstage 메가톤 {\n    rule 준비하기 when(!끝남) { 준비 = true; }\n    rule 마치기 when(준비) { 끝남 = true; 준비 = false; }\n}\nending 멈춤;\nassert 가 invariably(준비 || inevitably(끝남));\nassert 나 invariably(!준비 || inevitably(끝남) && 끝남);";
    let (diagnostics, _) = run(source);
    let notes = |name: &str| diagnostics.iter().find(|d| d.message == format!("assert `{name}` failed")).expect("the assert holds").notes.clone();
    let played = |notes: &[String]| notes.iter().any(|note| note.starts_with("and then, without the condition of `inevitably`"));
    assert!(played(&notes("가")), "{:?}", notes("가"));
    assert!(!played(&notes("나")), "{:?}", notes("나"));
}

// A variable a rule always sets before it reads it needs no value kept between states.
#[test]
fn a_variable_set_before_it_is_read_is_not_kept() {
    let (_, summary) = run("int[0, 9] 캡 = 0;\nint[0, 9] 잔돈 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 < 9) { 잔돈 = 캡; 캡 = 잔돈 + 1; }\n    rule 세기 when(캡 < 9) { 잔돈 = 9 - 캡; }\n}\nending 끝 when(캡 == 9);");
    assert_eq!(summary.unwrap().states, 10);
}

// Where only a masked way leads out, only the counter of that way comes back, not the one of a rule that never loops.
#[test]
fn an_undecided_end_brings_back_only_the_counters_in_its_way() {
    let (_, summary) = run("int[0, 2000] 걸음 = 0;\nstart 길;\nstage 길 {\n    rule 걷기 when(걸음 < 2000) { 걸음 += 1; }\n    rule 뛰기 limit(3) when(걸음 < 1000) { 걸음 += 1; }\n    rule 나가기 limit(1) when(걸음 == 2000) { stage = 밖; }\n    rule 서성이기 when(걸음 == 2000) { }\n}\nstage 밖 { }\nending 끝 when(stage == 밖);");
    assert_eq!(summary.unwrap().states, 2002);
}

// How many states each story needs, where something used to keep values that mean nothing more.
#[test]
fn states_keep_only_what_can_still_matter() {
    let states = |source: &str| run(source).1.unwrap().states;
    // An assert reads the caps only in the town.
    assert_eq!(states("int[0, 9] 캡 = 0;\nbool 쉼 = false;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 < 9) { 캡 += 1; }\n    rule 떠나기 { stage = 길; }\n}\nstage 길 {\n    rule 쉬기 when(!쉼) { 쉼 = true; }\n}\nending 끝 when(쉼);\nassert 가득 invariably(stage != 메가톤 || 캡 <= 9);"), 12);
    // The way to the vault sets the flag again before anything reads it.
    assert_eq!(states("bool 소문 = false;\nstart 가;\nstage 가 {\n    rule 듣기 { 소문 = true; stage = 나; }\n    rule 지나기 { 소문 = false; stage = 나; }\n}\nstage 나 {\n    rule 잊기 { 소문 = false; stage = 다; }\n}\nstage 다 {\n    rule 끝내기 when(!소문) { stage = 라; }\n}\nstage 라 { }\nending 끝;"), 4);
    // A rule that only passes through a stage on its way does not stop there.
    assert_eq!(states("bool 소문 = false;\nstart 가;\nstage 가 {\n    rule 듣기 { 소문 = true; }\n    rule 떠나기 {\n        stage = 나;\n        stage = 다;\n    }\n}\nstage 나 {\n    rule 확인 when(소문) { stage = 다; }\n}\nstage 다 { }\nending 끝;"), 2);
    // Nothing leads to the vault, so its rule never opens the door.
    assert_eq!(states("bool 문 = false;\nbool 소문 = false;\nstart 방;\nstage 방 {\n    rule 듣기 { 소문 = true; }\n    rule 못감 when(문 && 소문) { stage = 밖; }\n    rule 나가기 { stage = 밖; }\n}\nstage 볼트 {\n    rule 열기 { 문 = true; }\n}\nstage 밖 { }\nending 끝;"), 2);
    // Only the rule a real state could not take gets its counter back, not every limited rule there.
    assert_eq!(states("enum 물건 { 가, 나, 다 }\nint[0, 2] 걸음 = 0;\nstart 방;\nstage 방 {\n    rule 걷기 limit(1) when(걸음 < 2) { 걸음 += 1; }\n    rule 뒤지기[물건 x] limit(1) { }\n    rule 나가기 { stage = 밖; }\n}\nstage 밖 { }\nending 끝;"), 3);
}

#[test]
fn every_place_a_rule_fails_at_is_reported() {
    let found = messages("int[0, 2] 캡 = 0;\nint[0, 1] 빚 = 0;\nstart 메가톤;\nstage 메가톤 {\n    rule 벌기 when(캡 < 2) { 캡 += 1; }\n    rule 빌리기 {\n        if (캡 == 0) {\n            빚 = 2;\n        }\n\n        if (캡 == 1) {\n            빚 = 1 / (캡 - 1);\n        }\n    }\n}\nending 끝;");
    assert!(has(&found, "`빚` goes out of range [0, 1]") && has(&found, "division by zero"), "{found:?}");
}

#[test]
fn faults_of_eventual_claims_come_out_the_same_every_time() {
    let source = "int[0, 2] 캡 = 2;\n\nint 나눔(int 값)\n{\n    return 1 / 값;\n}\n\nstart 메가톤;\nstage 메가톤 {\n    rule 비움 when(캡 == 2) { 캡 = 0; }\n    rule 하나 when(캡 == 2) { 캡 = 1; }\n}\nending 끝;\nassert 가 inevitably(캡 != 2 && (캡 == 1 || 나눔(캡) > 0));\nassert 나 inevitably(캡 != 2 && (캡 == 0 || 나눔(캡 - 1) > 0));";
    let shown = || run(source).0.iter().map(|d| (d.message.clone(), d.notes.clone())).collect::<Vec<_>>();
    let first = shown();
    assert!(first.iter().any(|(message, _)| message == "division by zero"), "{first:?}");
    for _ in 0..8 {
        assert_eq!(shown(), first);
    }
}

fn messages(source: &str) -> Vec<String> {
    run(source).0.iter().map(|d| d.message.clone()).collect()
}

fn has(messages: &[String], wanted: &str) -> bool {
    messages.iter().any(|m| m == wanted)
}

fn dead_end_trace(source: &str) -> String {
    let (diagnostics, _) = run(source);
    let dead = diagnostics.iter().find(|d| d.message.starts_with("dead end")).expect("dead end not reported");
    dead.notes[0].clone()
}

#[test]
fn valid_story_has_no_diagnostics() {
    let source = "
        int[0, 2] 남은_도선 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 도선_절단 when(남은_도선 > 0) { 남은_도선 -= 1; }
        }

        ending 폭탄_해체 when(남은_도선 == 0);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, vec!["폭탄_해체"]);
}

// Holloway (2016), section 6.3: the stash quest cannot be finished if Three Dog dies before you ask him.
#[test]
fn three_dog_stash_dead_end_is_found() {
    let source = "
        bool 메모_획득 = false;
        bool 쓰리_독_사망 = false;
        bool 질문함 = false;
        bool 은닉처_발견 = false;
        start 황무지;
        stage 황무지 {
            rule 메모_줍기 when(!메모_획득) { 메모_획득 = true; }
            rule 쓰리_독_살해 when(!쓰리_독_사망) { 쓰리_독_사망 = true; }
            rule 쓰리_독에게_질문 when(메모_획득 && !쓰리_독_사망 && !질문함) { 질문함 = true; }
            rule 은닉처_찾기 when(질문함 && !은닉처_발견) { 은닉처_발견 = true; }
        }

        ending 은닉처_완료 when(은닉처_발견);
    ";
    let trace = dead_end_trace(source);
    assert!(trace.contains("황무지.쓰리_독_살해"), "{trace}");
}

// Holloway (2016), section 6.1: Tenpenny Tower and You Gotta Shoot 'em in the Head share Allistair Tenpenny.
#[test]
fn tenpenny_shared_character_dead_end_is_found() {
    let source = "
        bool 텐페니_사망 = false;
        bool 타워_완료 = false;
        bool 계약_완료 = false;
        start 수도_황무지;
        stage 수도_황무지 {
            rule 구울_입주_협상 when(!텐페니_사망 && !타워_완료) { 타워_완료 = true; }
            rule 텐페니_처형 when(!텐페니_사망 && !계약_완료) {
                텐페니_사망 = true;
                계약_완료 = true;
            }
        }

        ending 둘_다_완료 when(타워_완료 && 계약_완료);
    ";
    let trace = dead_end_trace(source);
    assert_eq!(trace, "trace: start `수도_황무지` -> 수도_황무지.텐페니_처형");
}

#[test]
fn unreachable_ending_is_reported() {
    let source = "
        int[0, 5] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 2) { 캡 += 1; }
        }

        ending 부자 when(캡 >= 5);
        ending 평범 when(캡 < 5);
    ";
    assert!(has(&messages(source), "ending `부자` is unreachable"));
}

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
fn never_firing_rule_is_a_warning() {
    let source = "
        int[0, 3] 캡 = 0;
        start 황무지;
        stage 황무지 {
            rule 불가능 when(캡 > 3) { 캡 = 0; }
        }

        ending 끝 when(캡 == 0);
    ";
    let (diagnostics, _) = run(source);
    assert!(diagnostics.iter().all(|d| !d.is_error()), "{diagnostics:?}");
    assert!(diagnostics.iter().any(|d| d.message == "rule `황무지.불가능` never fires"));
}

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
    assert!(has(&found, "`핍보이` is a bool and cannot be compared with an int"), "{found:?}");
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
    assert!(out.contains(&format!("  | {}^^^^ here", " ".repeat(15))), "{out}");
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
        assert_eq!(messages(&format!("{declaration} start 메가톤; stage 메가톤 {{ }} ending 끝;")), [format!("`{word}` is a keyword and cannot be a name")], "{declaration}");
    }
}

#[test]
fn the_lowest_int_is_written_with_its_sign() {
    let story = |range: &str| messages(&format!("int[{range}] 빚 = 0; start 메가톤; stage 메가톤 {{ }} ending 끝 when(빚 - 2147483648 < 0);"));
    assert!(story("-2147483648, 0").is_empty(), "{:?}", story("-2147483648, 0"));
    assert_eq!(story("0, 2147483648"), ["number is too large"]);
}

#[test]
fn a_claim_inside_a_claim_is_named_after_a_call_too() {
    let story = |claim: &str| messages(&format!("import math; int[0, 3] 캡 = math.min(0, 1); start 메가톤; stage 메가톤 {{ rule 줍기 limit(2) {{ 캡 += 1; }} }} ending 끝; assert 확인 {claim};"));
    for claim in ["invariably(캡 >= 0 && possibly(캡 > 1))", "invariably(math.max(캡, 0) >= 0 && possibly(캡 > 1))"] {
        assert!(story(claim).is_empty(), "{claim}");
    }

    assert!(story("invariably(math.max(캡, 0) >= 0) && possibly(캡 > 1)").is_empty());
}

// The words that stand where a type is written are reserved, so nothing can have them as its name.
#[test]
fn nothing_can_be_named_like_a_type() {
    for word in ["bool", "int"] {
        assert_eq!(messages(&format!("enum {word} {{ 가 }} start 메가톤; stage 메가톤 {{ }} ending 끝;")), [format!("`{word}` is a keyword and cannot be a name")]);
        assert_eq!(messages(&format!("enum 사람 {{ 가 }} int[0, 1] {word}[사람] = 0; start 메가톤; stage 메가톤 {{ }} ending 끝;"))[0], format!("`{word}` is a keyword and cannot be a name"));
    }

    for word in ["clamp", "const"] {
        assert_eq!(messages(&format!("enum {word} {{ 가 }} start 메가톤; stage 메가톤 {{ }} ending 끝;")), [format!("`{word}` is a keyword and cannot be a name")]);
    }
}

#[test]
fn a_broken_else_leaves_no_open_block() {
    let story = |last: &str| format!("bool 떠남 = false; stage 메가톤 {{ rule 가기 {{ if (떠남) {{ }} else if (!떠남) {{ }} {last} }} }} start 메가톤; ending 끝;");
    for last in ["else 떠남 = true;", "else }", "else if 떠남 { }", "else if (떠남) }", "else"] {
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
    assert_eq!(messages(source), [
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
    ]);

    // One missing brace is one mistake.
    let open = "start 메가톤; stage 메가톤 { rule 줍기 { 캡 += 1; } stage 볼트 { rule 쉬기 { 캡 = 1; } } ending 끝;";
    assert_eq!(messages(open), ["expected `rule`, `fallback rule`, `optional rule`, `fallback optional rule` or `}`, found `stage`"]);
    assert_eq!(messages("start 메가톤; stage 메가톤 { rule 줍기 { 캡 = 1; rule 쉬기 { } } ending 끝;"), ["expected `}`, found `rule`"]);
    assert_eq!(messages("start 메가톤; stage 메가톤 { rule 줍기 { 캡 = 1;"), ["expected `}`, found end of file"]);
    assert_eq!(messages("start 메가톤; } stage 메가톤 { } ending 끝"), ["expected a declaration, found `}`", "expected `;`, found end of file"]);
    // The files of an `import` are read too.
    assert_eq!(file_messages(&[("main.tap", "import 볼트; import 없음; bool 떠남 = ;"), ("볼트.tap", "bool 열림 = ;")]).len(), 3);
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
            let model = model(&story(claim)).1.unwrap_or_else(|errors| panic!("{claim}: {errors:?}"));
            let found = check::check(&model, threads, search::STATE_LIMIT, true).0;
            assert!(found.is_empty(), "{claim}: {found:?}");
            assert!(check::check_unmasked(&model).0.is_empty(), "{claim}");
        }
    }

    let (diagnostics, _) = run(&story("invariably(stage == 결말 || possibly(ends(평화)))"));
    assert_eq!(diagnostics[0].notes, ["`invariably` is broken", "trace: start `텐페니_타워` -> 텐페니_타워.처형", "state: stage `텐페니_타워`, 텐페니_사망 = true (the rest as at the start)"]);
    assert_eq!(messages(&story("invariably(possibly(fires(이별[동행])))")), ["unknown name `동행`"]);
    assert_eq!(messages(&story("invariably(possibly(ends(없음)))")), ["unknown ending `없음`"]);
    // Once the play is over with nothing taken, there is no way back to it.
    assert_eq!(messages(&story("invariably(possibly(캡 > 0))")), ["assert `확인` failed"]);
    // Two claims about one instance both see it fire.
    assert_eq!(messages(&(story("possibly(fires(이별[도그미트]))") + " assert 또 possibly(fires(이별[도그미트]));")), Vec::<String>::new());
}

#[test]
fn a_repeated_or_late_limit_is_named() {
    let story = |head: &str| messages(&format!("bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별 {head} {{ 떠남 = true; }} }} ending 끝 when(떠남);"));
    assert_eq!(story("limit(1) limit(2)"), ["`limit` is given twice"]);
    assert_eq!(story("when(!떠남) limit(1)"), ["`limit` stands before `total` and `when`"]);
    assert_eq!(story("total(1) limit(1)"), ["`limit` stands before `total` and `when`"]);
}

#[test]
fn the_hint_for_a_variable_nobody_reads_is_valid() {
    let source = "bool 떠남 = false; start 메가톤; stage 메가톤 { rule 이별 limit(1) { 떠남 = true; } } ending 끝;";
    let (diagnostics, _) = run(source);
    let note = &diagnostics.iter().find(|d| d.message == "`떠남` is never read").expect("no warning").notes[0];
    let example = note.split('`').nth(3).expect(note);
    assert!(messages(&format!("{source} {example};")).is_empty(), "{example}");
}

// Whichever thread a visit panics on, the search ends with a panic and no thread is left waiting.
#[test]
fn a_panic_on_a_search_thread_ends_the_search() {
    struct Fails(usize);

    impl search::Visit for Fails {
        fn visit(&mut self, at: usize, _: &model::State, _: &search::Choices, _: bool, _: bool) {
            assert!(at != self.0, "as the test wants");
        }

        fn join(&mut self, _: Self) {}

        fn kept_bytes(&self) -> usize {
            0
        }
    }

    let source = "int[0, 9] 캡 = 0; int[0, 9] 물 = 0; int[0, 9] 약 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(캡 < 9) { 캡 += 1; } rule 긷기 when(물 < 9) { 물 += 1; } rule 사기 when(약 < 9) { 약 += 1; } } ending 끝;";
    let model = model(source).1.unwrap();
    let (mask, forgotten) = (vec![false; model.variables.len()], vec![store::Bits::default(); model.stages.len()]);
    for at in [0, 1, 500, 999] {
        let search = search::Search { mask: &mask, forgotten: &forgotten, limit: search::STATE_LIMIT, threads: 4, profile: false, stop: &|_| false };
        let found = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| search::explore(&model, &search, || Fails(at)).0.states.len()));
        assert!(found.is_err(), "state {at}: {found:?}");
    }

    let search = search::Search { mask: &mask, forgotten: &forgotten, limit: search::STATE_LIMIT, threads: 4, profile: false, stop: &|_| false };
    assert_eq!(search::explore(&model, &search, || Fails(usize::MAX)).0.states.len(), 1000);
}

#[test]
fn bools_are_compared_for_equality() {
    let story = |claim: &str| format!("bool 떠남 = false; bool 무장 = true; int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 {{ rule 이별 limit(1) {{ 떠남 = true; 무장 = false; 캡 += 1; }} }} ending 끝 when(캡 >= 0 && 무장 == 무장 && 떠남 == 떠남); assert 확인 {claim};");
    for holds in ["invariably(떠남 != 무장)", "invariably(떠남 == (캡 > 0))", "invariably((캡 == 0) == 무장 && 무장 == !떠남)", "invariably(떠남 == true || 떠남 == false)", "possibly(떠남 == true)"] {
        assert!(messages(&story(holds)).is_empty(), "{holds}: {:?}", messages(&story(holds)));
    }

    assert_eq!(messages(&story("invariably(떠남 == 무장)")), ["assert `확인` failed"]);
    assert_eq!(messages(&story("invariably(떠남 < 무장)")), ["bools can only be compared with `==` or `!=`"]);
    assert_eq!(messages(&story("invariably(떠남 == 캡)")), ["`떠남` is a bool and cannot be compared with an int"]);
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
        ("동료 틀림() { return 3; }", "this expression is an int, not a `동료`"),
        ("동료 틀림() { return 권총; }", "`권총` is not a `동료`"),
        ("const 동료 틀림 = 1 >= 1;", "this expression is a bool, not a `동료`"),
        ("없는 틀림() { return 도그미트; }", "unknown enum `없는`"),
        ("const 틀림 = 3;", "expected a type after `const`, found `틀림`"),
        ("bool 틀림() { return 단짝() >= 1; }", "cannot compare a `동료` with an int"),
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
    let [(short_found, short_summary), (long_found, long_summary)] = [short.as_str(), long.as_str()].map(run);
    assert!(short_found.is_empty() && long_found.is_empty(), "{short_found:?} {long_found:?}");
    let [short_summary, long_summary] = [short_summary, long_summary].map(Option::unwrap);
    assert_eq!((short_summary.states, &short_summary.reached, &short_summary.end_states), (long_summary.states, &long_summary.reached, &long_summary.end_states));
    assert_eq!(short_summary.reached, ["끝", "그_외"]);

    let wrong = |help: &str, more: &str| messages(&story(help, "when(친함(동행)) { 떠남[동행] = true; }", "{ 들름[동행, 여기] = true; }", more));
    assert_eq!(wrong("when(호감[여기] < 3) { 호감[동행] += 1; }", ""), ["`여기` is not a `동료`"]);
    assert_eq!(wrong("when(호감[호감[동행]] < 3) { 호감[동행] += 1; }", ""), ["`호감` is an int, not a `동료`"]);
    assert_eq!(wrong("when(호감[동행] < 3) { 친함(동행) = true; }", ""), ["`친함` is a function and cannot be changed"]);
    assert_eq!(wrong("when(호감[동행] < 3) { 호감[동행] += 1; }", "int[0, 호감[동행]] 틀림 = 0;"), ["expected a constant number"]);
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
    assert_eq!((summary.states, summary.prints), (9, vec![vec!["2 도그미트".to_string()]]));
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
        ("int[0, 3] 호감[동료] = { [도그미트] = 0, [포크스] = 4, [카론] = 0 };", "start value of `호감` is outside [0, 3]"),
        ("int[0, 3] 호감[동료] = { [메가톤] = 1 };", "`메가톤` is not a `동료`"),
        ("int[0, 3] 호감[동료] = { [없음] = 1 };", "unknown constant `없음`"),
        ("int[0, 3] 호감[동료] = { [포크스, 메가톤] = 1 };", "an entry of `호감` takes 1 constant(s), got 2"),
        ("int[0, 3] 호감[동료] = { [포크스] = 1, [포크스] = 2 };", "an entry of `호감` is given twice"),
        ("int[0, 3] 호감[동료] = { [도그미트] = 0, [포크스] = true, [카론] = 0 };", "`true` is a bool, not an int"),
        ("int[0, 3] 호감[동료] = 0; int[0, 3] 캡 = { [포크스] = 1 };", "`캡` has no index, so it takes one value"),
        ("int[0, 3] 호감[동료] = { [포크스] = 1 };", "`호감` has no value for `[도그미트]`, `[카론]`"),
        ("int[0, 3] 호감[동료] = 0; bool 들름[동료, 동료] = { [도그미트, 카론] = true };", "`들름` has no value for `[도그미트, 도그미트]`, `[도그미트, 포크스]`, `[포크스, 도그미트]`, `[포크스, 포크스]`, `[포크스, 카론]`, 3 more"),
        ("int[0, 3] 호감[동료] = 0; int[0, 3] 캡[동료] = { };", "expected `[`, found `}`"),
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
        ("bool 틀림() { return 값 > 1; }", "`값` is a const; index it with `[ ]`"),
        ("bool 틀림() { return 기본[술집] > 1; }", "`기본` is a const; write it without brackets"),
        ("bool 틀림() { return 값[싼] > 1; }", "`싼` is not a `상점`"),
        ("const int 틀림[상점] = 캡;", "expected a constant number"),
        ("const int 틀림[상점] = { [고물상] = 0, [술집] = 캡, [병원] = 0 };", "expected a constant number"),
        ("const int 틀림[상점] = { [고물상] = 0, [술집] = 틀림[병원], [병원] = 틀림[술집] };", "const `틀림` refers to itself"),
        ("const int 틀림[없는] = 0;", "unknown enum `없는`"),
    ] {
        assert_eq!(messages(&story(more)), [wanted], "{more}");
    }

    let block = story("").replace("{ 캡 -= 값[여기]; }", "{ const int 틀림[상점] = 1; 캡 -= 값[여기]; }");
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
    let found = messages(&story(both, "possibly(fires(이별[도그미트])) && possibly(fires(메가톤.이별[포크스])) && possibly(fires(이별))"));
    assert!(found.is_empty(), "{found:?}");

    let (diagnostics, _) = run(&story("x == 도그미트", "possibly(fires(이별[도그미트])) && possibly(fires(이별[포크스]))"));
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].message, "assert `확인` failed");
    assert!(diagnostics[0].notes.iter().any(|note| note == "rule `메가톤.이별[포크스]` never fires in a play from `start`"), "{:?}", diagnostics[0].notes);
    assert!(diagnostics[0].notes.iter().any(|note| note.ends_with("-> 메가톤.이별[도그미트]")), "{:?}", diagnostics[0].notes);
    // An index that follows the state picks, in each state, the instance it names there.
    let by_state = "possibly(fires(이별[동행])) && possibly(fires(이별[동행], 떠남[도그미트])) && invariably(fires(이별[동행]) == fold.any(동료 x, x == 동행 && fires(이별[x])))";
    assert_eq!(messages(&story(both, by_state)), Vec::<String>::new());
    let model = model(&story(both, by_state)).1.unwrap();
    assert!(check::check_unmasked(&model).0.is_empty());
    assert_eq!(messages(&story(both, "fires(이별(도그미트))")), ["a rule is not called: one instance of it is written with `[ ]`"]);
    assert_eq!(messages(&story(both, "possibly(fires(이별[도그미트, 포크스]))")), ["`이별` takes 1 argument(s), got 2"]);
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
    assert!(diagnostics[0].notes.iter().any(|note| note.ends_with("메가톤.이별 (\"메가톤에서\")")), "{:?}", diagnostics[0].notes);
    assert_eq!(messages(&source.replace("{stage}에서", "{stage == 메가톤}")), Vec::<String>::new());
}

#[test]
fn true_and_false_are_no_names() {
    let story = |declaration: &str| messages(&format!("{declaration} start 메가톤; stage 메가톤 {{ }} ending 끝;"));
    for (declaration, word) in [
        ("bool true = false;", "true"),
        ("const bool false = true;", "false"),
        ("enum 답 { 예, false }", "false"),
        ("bool true() { return false; }", "true"),
        ("bool 맞음(int false) { return false > 0; }", "false"),
    ] {
        assert_eq!(story(declaration), [format!("`{word}` is a value and cannot be a name here")], "{declaration}");
    }
}

#[test]
fn a_value_and_a_constant_share_no_name() {
    let story = |declarations: &str| messages(&format!("{declarations} start 메가톤; stage 메가톤 {{ }} ending 끝;"));
    assert_eq!(story("enum 동료 { 도그미트 } bool 도그미트 = false;"), ["`도그미트` is already a constant of an enum"]);
    assert_eq!(story("bool 도그미트() { return true; } enum 동료 { 도그미트 }"), ["`도그미트` is already a variable, a const or a function"]);
    // Another file's constant is hidden as a whole, so that is no mistake.
    let files = [("main.tap", "import 동료들;\nbool 도그미트 = true;\nstart 메가톤;\nstage 메가톤 { }\nending 끝 when(도그미트);"), ("동료들.tap", "export enum 동료 { 도그미트 }")];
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
    assert_eq!(story("rule 팔기 limit(1) { 병뚜겅 -= 1; }", "true"), ("unknown name `병뚜겅`".to_string(), vec!["did you mean `병뚜껑`?".to_string()]));
    assert_eq!(story("rule 돕기[동료 누구] limit(1) { 호감[누가] += 1; }", "true"), ("unknown name `누가`".to_string(), vec!["did you mean `누구`?".to_string()]));
    assert_eq!(story("rule 돕기 limit(1) { 호감[도그미토] += 1; }", "true"), ("unknown name `도그미토`".to_string(), vec!["did you mean `도그미트`?".to_string()]));
    assert_eq!(story("rule 떠나기 limit(1) { stage = 메가토; }", "true"), ("unknown stage `메가토`".to_string(), vec!["did you mean `메가톤`?".to_string()]));
    assert_eq!(story("", "true); assert 주움 fires(줍긔"), ("unknown rule `줍긔`".to_string(), vec!["did you mean `줍기`?".to_string()]));
    assert_eq!(story("rule 팔기 limit(1) { 은화 -= 1; }", "true"), ("unknown name `은화`".to_string(), Vec::new()));
}

#[test]
fn a_missing_import_says_where_paths_start() {
    let (_, loaded) = load_files(&[("이야기/main.tap", "import 상태;\nstart 메가톤;\nstage 메가톤 { }\nending 끝;")]);
    let errors = loaded.unwrap_err();
    assert!(errors[0].message.starts_with("cannot read"), "{errors:?}");
    assert!(errors[0].notes[0].starts_with("an `import` starts at the folder of the file that is checked, `"), "{errors:?}");
    assert!(errors[0].notes[0].ends_with("이야기`"), "{errors:?}");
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
    let (diagnostics, summary) = run(&story("rule 사기 limit(1) when(둘_다(무장, 캡 < 5)) { 캡 += 값(무장 && 캡 == 0, 2); }"));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, ["끝"]);
    assert_eq!(messages(&story("rule 사기 limit(1) when(둘_다(캡, 무장)) { 캡 += 4; }")), ["`캡` is an int, not a bool"]);
    assert_eq!(messages(&story("rule 사기[bool 급함] limit(1) { 캡 += 4; }")), ["only a function takes a `bool` or an `int` parameter"]);
}

#[test]
fn stuck_on_range_is_not_an_endless_loop() {
    let source = "
        int[0, 3] 방사능 = 2;
        start 메가톤;
        stage 메가톤 {
            rule 노출 { 방사능 += 2; }
        }

        ending 끝 when(방사능 == 3);
    ";
    let found = messages(source);
    assert!(has(&found, "`방사능` goes out of range [0, 3]"), "{found:?}");
    assert!(!found.iter().any(|m| m.starts_with("endless loop")), "{found:?}");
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
    assert_eq!(found.iter().filter(|m| m.contains("goes out of range")).count(), 1, "{found:?}");
}

#[test]
fn endless_loop_is_reported() {
    let source = "
        bool 방송_중 = false;
        start 갤럭시_뉴스;
        stage 갤럭시_뉴스 {
            rule 켜기 when(!방송_중) { 방송_중 = true; }
            rule 끄기 when(방송_중) { 방송_중 = false; }
        }

        ending 끝 when(방송_중);
    ";
    let (diagnostics, _) = run(source);
    let endless = diagnostics.iter().find(|d| d.message.starts_with("endless loop")).expect("endless loop not reported");
    assert!(endless.notes[0].starts_with("trace: start `갤럭시_뉴스`"), "{:?}", endless.notes);
}

#[test]
fn loop_with_an_exit_is_fine() {
    let source = "
        bool 방송_중 = false;
        bool 떠남 = false;
        start 갤럭시_뉴스;
        stage 갤럭시_뉴스 {
            rule 켜기 when(!방송_중 && !떠남) { 방송_중 = true; }
            rule 끄기 when(방송_중 && !떠남) { 방송_중 = false; }
            rule 떠나기 when(!떠남) { 떠남 = true; }
        }

        ending 끝 when(떠남);
    ";
    let (diagnostics, _) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn broken_always_has_a_trace() {
    let source = "
        int[0, 5] 캡 = 0;
        bool 노예상_협력 = false;
        start 파라다이스_폴스;
        stage 파라다이스_폴스 {
            rule 노예상과_거래 when(!노예상_협력) {
                노예상_협력 = true;
                캡 += 3;
            }
        }

        assert 노예상이면_가난 invariably(!노예상_협력 || 캡 < 3);
        ending 끝 when(노예상_협력);
    ";
    let (diagnostics, _) = run(source);
    let violated = diagnostics.iter().find(|d| d.message == "assert `노예상이면_가난` failed").expect("not reported");
    assert_eq!(violated.notes[0], "`invariably` is broken");
    assert!(violated.notes[1].contains("파라다이스_폴스.노예상과_거래"), "{:?}", violated.notes);
}

#[test]
fn asserts_combine_search_results() {
    let source = "
        int[0, 9] 캡 = 0;
        bool 텐페니_사망 = false;
        start 텐페니_타워;
        stage 텐페니_타워 {
            rule 텐페니_처형 when(!텐페니_사망) { 텐페니_사망 = true; }
            fallback rule 체납 limit(1) when(캡 > 5) { 캡 = 0; }
        }

        ending 처형 when(텐페니_사망);
        ending 숨겨진_엔딩 when(캡 > 100);
        assert 처형할_수_있다 possibly(ends(처형)) && possibly(텐페니_사망);
        assert 체납은_미정 !possibly(fires(체납));
        assert 숨겨진_엔딩은_막힘 !possibly(ends(숨겨진_엔딩));
        assert 둘_중_하나 possibly(ends(숨겨진_엔딩)) || possibly(fires(텐페니_처형));
    ";

    // The asserts hold; the unreachable ending and the rule that never fires are reported all the same.
    let (diagnostics, summary) = run(source);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(found, ["ending `숨겨진_엔딩` is unreachable", "its condition never holds when a play from `start` ends", "rule `텐페니_타워.체납` never fires"]);
    assert_eq!(summary.unwrap().reached, vec!["처형"]);
}

#[test]
fn failing_assert_reports_each_part() {
    let source = "
        bool 텐페니_사망 = false;
        start 텐페니_타워;
        stage 텐페니_타워 {
            rule 텐페니_처형 when(!텐페니_사망) { 텐페니_사망 = true; }
        }

        ending 처형 when(텐페니_사망);
        assert 처형하지_않는다 !possibly(fires(텐페니_처형));
    ";
    let (diagnostics, _) = run(source);
    let failed = diagnostics.iter().find(|d| d.message == "assert `처형하지_않는다` failed").expect("not reported");
    assert_eq!(failed.notes[0], "rule `텐페니_타워.텐페니_처형` fires");
    assert_eq!(failed.notes[1], "trace: start `텐페니_타워` -> 텐페니_타워.텐페니_처형");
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
    assert!(has(&found, "`떠남` takes 1 argument(s), got 2"), "{found:?}");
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
    assert!(has(&messages(source), "function `선한_카르마` refers to itself"));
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
fn checkpoint_dead_end_names_the_checkpoint() {
    let source = "
        int[0, 9] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 3) { 캡 += 1; }
        }

        checkpoint 부자로_시작 { 캡 = 9; }
        ending 끝 when(캡 == 3);
    ";
    assert!(dead_end_trace(source).starts_with("trace: checkpoint `부자로_시작`"));
}

// The files by name, the first one as the root.
fn load_files(files: &[(&str, &str)]) -> (SourceMap, Result<Option<Model>, Vec<Diagnostic>>) {
    let directory = Folder::new();
    for (name, text) in files {
        let path = directory.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, with_fold(text)).unwrap();
    }

    let mut map = SourceMap::default();
    let model = load(&directory.join(files[0].0), &mut map);
    (map, model)
}

fn file_messages(files: &[(&str, &str)]) -> Vec<String> {
    match load_files(files).1 {
        Ok(Some(model)) => check::check(&model, 4, search::STATE_LIMIT, false).0.iter().map(|d| d.message.clone()).collect(),
        Ok(None) => vec!["no start".to_string()],
        Err(errors) => errors.iter().map(|d| d.message.clone()).collect(),
    }
}

const LOOT: &str = "start 메가톤;\nstage 메가톤 {\n rule 약탈 when(캡 < 3) { 캡 += 1; }\n}\n\nending 끝 when(캡 == 3);\n";

#[test]
fn a_module_shares_only_what_it_exports() {
    let main = format!("import 상태;\n{LOOT}");
    assert_eq!(file_messages(&[("main.tap", &main), ("상태.tap", "export int[0, 3] 캡 = 0;")]), Vec::<String>::new());
    assert_eq!(file_messages(&[("main.tap", &main), ("상태.tap", "int[0, 3] 캡 = 0;")])[0], "`캡` is not exported by `상태`");
    assert!(file_messages(&[("main.tap", &main)])[0].starts_with("cannot read `"));
    assert_eq!(file_messages(&[("main.tap", "import main;")]), ["`main` uses itself"]);
    assert_eq!(file_messages(&[("main.tap", "import 공용.math;"), ("공용/math.tap", "")]), ["`math` is a built-in module, so no file can have its name"]);

    // The built-in module needs its `import` like any other, in each file that calls it.
    let main = format!("import 상태;\n{LOOT}");
    let state = "export int[0, 3] 캡 = math.min(0, 1);";
    assert_eq!(file_messages(&[("main.tap", &format!("import math;\n{main}")), ("상태.tap", state)]), ["`math` is not imported in this file"]);
    assert_eq!(file_messages(&[("main.tap", &main), ("상태.tap", &format!("{state}\nimport math;"))]), Vec::<String>::new());

    // A folder is a part of the path, and equal private names have nothing to do with each other.
    let main = format!("import 공용.상태;\nbool 비밀 = false;\nassert 비밀임 invariably(!비밀);\n{LOOT}");
    let state = "export int[0, 3] 캡 = 0;\nint[0, 9] 비밀 = 5;\nassert 다섯 invariably(비밀 == 5);";
    assert_eq!(file_messages(&[("main.tap", &main), ("공용/상태.tap", state)]), Vec::<String>::new());

    // What a used module uses is not passed on.
    let files = [("main.tap", format!("import 중간;\n{LOOT}")), ("중간.tap", "import 상태;".to_string()), ("상태.tap", "export int[0, 3] 캡 = 0;".to_string())];
    let files: Vec<(&str, &str)> = files.iter().map(|(name, text)| (*name, text.as_str())).collect();
    assert_eq!(file_messages(&files)[0], "unknown name `캡`");
}

#[test]
fn a_name_exported_by_two_modules_needs_its_module() {
    let main = |name: &str| format!("import 가;\nimport 나;\n{}", LOOT.replace("캡", name));
    let used = |main: &str| file_messages(&[("main.tap", main), ("가.tap", "export int[0, 3] 캡 = 0;"), ("나.tap", "export int[0, 9] 캡 = 0;\nassert 그대로 invariably(캡 == 0);")]);
    assert_eq!(used(&main("캡"))[0], "`캡` is exported by both `가` and `나`");
    assert_eq!(used(&main("가.캡")), Vec::<String>::new());
    assert_eq!(used(&main("다.캡"))[0], "unknown module `다`");

    // An own name comes first.
    assert_eq!(used(&format!("import 가;\nimport 나;\nint[0, 3] 캡 = 0;\nassert 안_씀 invariably(가.캡 == 0);\n{LOOT}")), Vec::<String>::new());
}

// The endings, asserts and checkpoints of every loaded file are in the story, exported or not.
#[test]
fn what_imported_files_hold_joins_the_story() {
    let main = "import 볼트;\nstart 메가톤;\nstage 메가톤 { rule 떠나기 { stage = 볼트_안; } }\nfallback ending 끝;";
    let vault = "bool 쉬었음 = false;\nexport stage 볼트_안 { rule 쉬기 when(!쉬었음) { 쉬었음 = true; } }\nassert 안_쉼 !possibly(fires(볼트_안.쉬기));\ncheckpoint 안에서 { stage = 볼트_안; }";
    let messages = file_messages(&[("main.tap", main), ("볼트.tap", vault)]);
    assert!(messages.iter().any(|message| message == "assert `안_쉼` failed"), "{messages:?}");
    let (_, model) = load_files(&[("main.tap", main), ("볼트.tap", vault)]);
    let model = model.unwrap().unwrap();
    // The checkpoints hold `start` first.
    assert_eq!((model.asserts.len(), model.checkpoints.len()), (1, 2));
    assert_eq!(file_messages(&[("main.tap", main), ("볼트.tap", &vault.replace("assert 안_쉼", "export assert 안_쉼"))])[0], "`assert` cannot be exported");
}

#[test]
fn modules_may_use_each_other_and_are_read_once() {
    let main = format!("import 가;\nimport 나;\nimport 상태;\n{LOOT}");
    let files = [("main.tap", main.as_str()), ("가.tap", "import 나;\nexport const int 하나 = 1;"), ("나.tap", "import 가;\nimport 상태;\nexport const int 둘 = 하나 + 1;\nassert 셋 possibly(캡 == 둘 + 하나);"), ("상태.tap", "export int[0, 3] 캡 = 0;")];
    assert_eq!(file_messages(&files), Vec::<String>::new());
    assert_eq!(load_files(&files).0.files.len(), 4);
}

#[test]
fn stages_rules_and_endings_cross_modules() {
    let main = "import 볼트;\nstart 메가톤;\nstage 메가톤 { rule 떠나기 { stage = 볼트_안; } }\nfallback ending 여기;\nassert 쉼 possibly(fires(볼트_안.쉬기)) && possibly(fires(볼트.쉬기)) && possibly(fires(쉬기)) && !possibly(ends(여기));";
    let vault = "bool 쉬었음 = false;\nexport stage 볼트_안 { rule 쉬기 limit(1) { 쉬었음 = true; } }\nexport ending 먼저 when(쉬었음);";
    let (_, model) = load_files(&[("main.tap", main), ("볼트.tap", vault)]);
    let (diagnostics, summary) = check::check(&model.unwrap().unwrap(), 4, search::STATE_LIMIT, false);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(found, ["ending `여기` is unreachable", "every play from `start` that ends matches another ending"]);
    // An ending of another file is in the story, exported or not.
    assert_eq!(summary.reached, ["먼저"]);
    let (_, model) = load_files(&[("main.tap", main), ("볼트.tap", &vault.replace("export ending", "ending"))]);
    assert_eq!(check::check(&model.unwrap().unwrap(), 4, search::STATE_LIMIT, false).1.reached, ["먼저"]);

    assert_eq!(file_messages(&[("main.tap", &main.replace("import 볼트;", "import 볼트;\nimport 둘째;")), ("볼트.tap", vault), ("둘째.tap", "start 곳; export stage 곳 { }")])[0], "`start` is only allowed in the file that is checked");
    assert_eq!(file_messages(&[("볼트.tap", vault)]), ["no start"]);
    assert_eq!(file_messages(&[("볼트.tap", "stage 곳 { rule 가기 { stage = 없음; } }")]), ["unknown stage `없음`"]);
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
    assert!(has(&found, "constant `도그미트` is declared twice"), "{found:?}");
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
    assert!(diagnostics[0].render(&map).contains("main.tap:2:1\n"), "{}", diagnostics[0].render(&map));
}

#[test]
fn missing_root_file_reports_without_panicking() {
    let mut map = SourceMap::default();
    let errors = load(Path::new("no-such-file.tap"), &mut map).unwrap_err();
    assert!(errors[0].render(&map).starts_with("error: cannot read `no-such-file.tap`"));
}

#[test]
fn random_runs_are_reproducible() {
    let source = "
        bool 결정함 = false;
        start 메가톤;
        stage 메가톤 {
            rule 폭탄_해체 when(!결정함) {
                결정함 = true;
                stage = 메가톤_보존;
            }

            rule 폭탄_폭파 when(!결정함) {
                결정함 = true;
                stage = 텐페니_타워;
            }
        }

        stage 메가톤_보존 {
        }

        stage 텐페니_타워 {
        }

        ending 끝 when(결정함);
    ";
    let model = model(source).1.unwrap();
    let a = run::random(&model, 0, 200, &mut run::Random::new(7)).unwrap();
    let b = run::random(&model, 0, 200, &mut run::Random::new(7)).unwrap();
    assert_eq!(a, b);
    assert!(a.contains("100.00%  ending `끝` (200)"), "{a}");
}

#[test]
fn a_failure_shows_only_what_changed() {
    let source = "enum 동료 { 도그미트, 포크스, 카론 } bool 떠남[동료] = false; int[0, 9] 캡 = 0; int[0, 9] 물 = 3; start 메가톤;
        stage 메가톤 { rule 줍기 when(캡 < 3) { 캡 += 1; } fallback rule 이별 when(!떠남[카론]) { 떠남[도그미트] = true; 떠남[카론] = true; } }
        ending 끝 when(물 > 3);";
    let (diagnostics, _) = run(source);
    assert_eq!(diagnostics[0].notes, ["trace: start `메가톤` -> 메가톤.줍기 x3 -> 메가톤.이별", "state: stage `메가톤`, 떠남[{도그미트, 카론}] = true, 캡 = 3 (the rest as at the start)"]);
}

#[test]
fn play_follows_typed_choices() {
    let source = "
        int[0, 2] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 2) { 캡 += 1; }
        }

        ending 끝 when(캡 == 2);
    ";
    let model = model(source).1.unwrap();
    let mut out = Vec::new();
    run::play(&model, 0, &mut "1\nu\n1\ns\n1\n".as_bytes(), &mut out).unwrap();
    let text = String::from_utf8(out).unwrap();
    let states: Vec<&str> = text.lines().filter(|line| line.starts_with("stage ")).collect();
    assert_eq!(states, ["stage `메가톤`, 캡 = 0", "stage `메가톤`, 캡: 0 -> 1", "stage `메가톤`, 캡: 1 -> 0", "stage `메가톤`, 캡: 0 -> 1", "stage `메가톤`, 캡 = 1", "stage `메가톤`, 캡: 1 -> 2"]);
    assert!(text.contains("ending `끝`"), "{text}");
}

#[test]
fn declarations_need_a_start_value() {
    let found = messages("bool 핍보이\nstart 볼트101;\nstage 볼트101 {\n}\n");
    assert!(has(&found, "start value of `핍보이` is required"), "{found:?}");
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
fn random_plays_pick_every_choice_equally_often() {
    let source = "
        bool 결정함 = false;
        start 메가톤;
        stage 메가톤 {
            rule 폭탄_해체 when(!결정함) {
                결정함 = true;
                stage = 메가톤_보존;
            }

            rule 폭탄_폭파 when(!결정함) {
                결정함 = true;
                stage = 텐페니_타워;
            }
        }

        stage 메가톤_보존 {
        }

        stage 텐페니_타워 {
        }

        ending 보존 when(stage == 메가톤_보존);
        ending 폭파 when(stage == 텐페니_타워);
    ";
    let model = model(source).1.unwrap();
    let report = run::random(&model, 0, 4000, &mut run::Random::new(11)).unwrap();
    let share = |name: &str| -> f64 {
        let line = report.lines().find(|l| l.contains(&format!("`{name}`"))).unwrap();
        line.trim().split('%').next().unwrap().trim().parse().unwrap()
    };

    assert!((share("보존") - 50.0).abs() < 3.0, "{report}");
}

#[test]
fn unreachable_ending_parts_are_explained() {
    let source = "
        int[0, 9] 캡 = 0;
        bool 방사능 = false;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 limit(2) { 캡 += 3; }
        }

        ending 부자 when(캡 >= 9 && !방사능);
        fallback ending 평범;
    ";
    let (diagnostics, _) = run(source);
    let information = diagnostics.iter().find(|d| d.level == Level::Information).expect("no explanation");
    assert_eq!(information.message, "this part never holds when a play from `start` ends");
    let (map, _) = model(source);
    assert!(information.render(&map).contains("ending 부자 when(캡 >= 9"), "{}", information.render(&map));
}

#[test]
fn state_nobody_reads_is_a_warning() {
    let source = "
        enum 동료 { 도그미트, 파우크스 }
        bool 그림자_손 = false;
        bool 결정함 = false;
        int[0, 3] 호감[동료] = 0;
        start 볼트101;
        stage 볼트101 {
            rule 시작 when(!결정함) {
                결정함 = true;
                그림자_손 = true;
                foreach (동료 x) { 호감[x] += 1; }
            }
        }

        ending 끝 when(결정함);
    ";
    let found = messages(source);
    assert_eq!(found, vec!["`그림자_손` is never read", "`호감` is never read"]);

    // Reading a marker bool in an assert also checks that it can be set.
    let quiet = source.replace("ending 끝 when(결정함);", "ending 끝 when(결정함);\nassert 그림자를_본다 possibly(그림자_손) && possibly(호감[도그미트] == 1);");
    assert!(messages(&quiet).is_empty(), "{:?}", messages(&quiet));

    let (diagnostics, _) = run(source);
    assert!(diagnostics[1].notes[0].contains("possibly(호감[도그미트] != 0)"), "{:?}", diagnostics[1].notes);
}

#[test]
fn random_plays_that_can_never_end_are_endless() {
    // Half the plays fall into a loop of 1000 states; the others end after one step.
    let source = "int[0, 999] 캡 = 0; bool 감금 = false; bool 자유 = false; start 볼트; stage 볼트 {
            rule 탈출 when(!감금 && !자유) { 자유 = true; }
            rule 갇힘 when(!감금 && !자유) { 감금 = true; }
            rule 세기 when(감금 && 캡 < 999) { 캡 += 1; }
            rule 다시 when(감금 && 캡 == 999) { 캡 = 0; }
        } ending 끝 when(자유);";
    let report = run::random(&model(source).1.unwrap(), 0, 100, &mut run::Random::new(1)).unwrap();
    assert!(report.contains("endless: no ending or dead end can be reached (") && report.contains("ending `끝` ("), "{report}");
    // Endless plays count for neither the average length nor the final values.
    assert!(report.contains("average length: 1.0 steps\n") && report.contains("캡: 0 / 0.00 / 0\n"), "{report}");

    let always = source.replace("자유 = false", "자유 = false; bool 문 = false").replace("탈출 when(", "탈출 when(문 && ");
    let report = run::random(&model(&always).1.unwrap(), 0, 100, &mut run::Random::new(1)).unwrap();
    assert_eq!(report, "100 random plays from `start`\n  100.00%  endless: no ending or dead end can be reached (100)\n");
}

#[test]
fn a_long_random_play_may_finish() {
    let source = "int[0, 150000] 캡 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(캡 < 150000) { 캡 += 1; } } ending 끝 when(캡 == 150000);";
    let report = run::random(&model(source).1.unwrap(), 0, 2, &mut run::Random::new(1)).unwrap();
    assert!(report.contains("ending `끝` (2)") && report.contains("average length: 150000.0 steps"), "{report}");

    // Every choice of the last state fails, which stops a play too.
    let stuck = source.replace(" when(캡 < 150000)", "").replace("150000", "3000");
    let report = run::random(&model(&stuck).1.unwrap(), 0, 2, &mut run::Random::new(1)).unwrap();
    assert!(report.contains("stuck: every choice goes out of range or fails (2)"), "{report}");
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
    let condition = diagnostics.iter().find(|d| d.message == "`캡` is an int, not a bool").unwrap();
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
    assert!(has(&found, "`친함` is a function; call it with `( )`"), "{found:?}");
    assert!(has(&found, "`호감` is a variable; index it with `[ ]`"), "{found:?}");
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
fn end_states_are_counted_per_ending() {
    let source = "
        int[0, 2] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 when(캡 < 2) { 캡 += 1; }
            rule 떠나기 { stage = 끝; }
        }

        stage 끝 { }
        ending 부자 when(캡 == 2);
        fallback ending 그_외;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, vec!["부자", "그_외"]);
    assert_eq!(summary.end_states, vec![1, 2]);
}
#[test]
fn end_states_ignore_rule_counters() {
    let source = "
        bool 떠남 = false;
        start 메가톤;
        stage 메가톤 {
            rule 정문 limit(1) when(!떠남) { 떠남 = true; }
            rule 하수구 limit(1) when(!떠남) { 떠남 = true; }
        }

        ending 떠났다 when(떠남);
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.states, 3);
    assert_eq!(summary.end_states, vec![1]);
}
#[test]
fn costly_rule_counters_get_a_hint() {
    let source = "
        enum 상점 { a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q }
        start 메가톤;
        stage 메가톤 {
            rule 거래[상점 x] limit(1) { }
        }

        ending 끝;
    ";
    let (diagnostics, summary) = run(source);
    assert_eq!(summary.unwrap().states, 1 << 17);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].level, Level::Hint);
    assert!(diagnostics[0].message.starts_with("rule counters multiply the states by 131072.0x"), "{}", diagnostics[0].message);
}

// A story of `water * caps` declared states, with or without a counter that splits each in two.
fn counted_story(water: usize, caps: usize, limited: bool) -> String {
    let trade = if limited { "rule 거래 limit(1) { }" } else { "" };
    format!("int[1, {water}] 물 = 1; int[1, {caps}] 캡 = 1; start 메가톤; stage 메가톤 {{ {trade} rule 뜨기 when(물 < {water}) {{ 물 += 1; }} rule 줍기 when(캡 < {caps}) {{ 캡 += 1; }} }} ending 끝;")
}

// What counts is how many states the counters add, not how many times they multiply them.
#[test]
fn counters_get_a_hint_for_the_states_they_add() {
    let messages = |source: &str| {
        let (diagnostics, _) = check::check(&model(source).1.unwrap(), 4, search::STATE_LIMIT, false);
        diagnostics.into_iter().map(|d| d.message).collect::<Vec<_>>()
    };
    assert_eq!(messages(&counted_story(27, 37, true)), Vec::<String>::new());
    assert_eq!(messages(&counted_story(25, 40, true)), ["rule counters multiply the states by 2.0x (1000 declared states, 2000 in all)"]);
    assert_eq!(messages(&counted_story(50, 40, false)), Vec::<String>::new());
}

// The total gives away each counter from the others, so no rule splits anything alone.
#[test]
fn counters_that_only_split_together_get_a_hint_too() {
    let stages = 10;
    let rules = |i: usize| format!("rule 일{i} limit(1) when(합계 < 3) {{ 합계 += 1; }} rule 걷기{i} {{ stage = s{}; }} rule 떠나기{i} when(합계 == 3) {{ stage = 밖; }}", (i + 1) % stages);
    let source = (0..stages).fold("int[0, 3] 합계 = 0; start s0; stage 밖 { } ending 끝 when(stage == 밖);".to_string(), |all, i| all + &format!(" stage s{i} {{ {} }}", rules(i)));
    let model = model(&source).1.unwrap();
    let hints: Vec<_> = [1, 4].iter().map(|&threads| check::check(&model, threads, search::STATE_LIMIT, false).0).collect();
    assert_eq!(hints[0].len(), 1, "{:?}", hints[0]);
    assert!(hints[0][0].message.contains("(41 declared states, "), "{}", hints[0][0].message);
    assert!(hints[0][0].notes[0].ends_with("alone: x1.0"), "{:?}", hints[0][0].notes);
    assert_eq!(hints[0][0].notes, hints[1][0].notes);
}

// A state with many choices keeps its next states in the order first met, so the trace is the same as with few.
#[test]
fn a_trace_does_not_change_with_how_many_choices_lead_the_same_way() {
    let trace = |stays: usize| {
        let rules: String = (0..stays).map(|i| format!(" rule 머물기{i} {{ }}")).collect();
        let source = format!("start 거리; stage 거리 {{ rule 가게로 {{ stage = 가게; }} rule 집으로 {{ stage = 집; }} }} stage 가게 {{ rule 집에 {{ stage = 집; }}{rules} }} stage 집 {{ rule 쉬기 {{ }} }} stage 마지막 {{ }} ending 끝 when(stage == 마지막); assert 끝남 inevitably(ends);");
        let (diagnostics, _) = run(&source);
        let broken = diagnostics.iter().find(|d| d.message == "assert `끝남` failed").expect("the assert holds");
        broken.notes.iter().find(|note| note.starts_with("trace:")).cloned().expect("no trace")
    };
    assert_eq!(trace(40), trace(1));
}

// Counters that come from `optional` and not from a `limit` are named for what they are.
#[test]
fn a_hint_names_what_adds_the_counters() {
    let rules: String = (0..11).map(|i| format!(" optional rule 제안{i} {{ }}")).collect();
    let (diagnostics, _) = run(&format!("start 메가톤; stage 메가톤 {{{rules} }} ending 끝;"));
    let hint = diagnostics.iter().find(|d| d.message.starts_with("rule counters multiply")).expect("no hint");
    assert_eq!(hint.label, "its `optional` splits the states the most");
    assert!(hint.notes.iter().any(|note| note == "6 more rules with counters are left out: by an estimate, each splits the states less"), "{:?}", hint.notes);
    assert!(hint.notes.last().unwrap().ends_with("drop its `optional`"), "{:?}", hint.notes);
}

#[test]
fn abstraction_drops_counters_that_change_nothing() {
    let source = "
        enum 상점 { a, b, c, d, e }
        int[0, 3] 시간 = 0;
        start 낮;
        stage 낮 {
            rule 고물 when(시간 < 3) { 시간 += 1; }
            rule 거래[상점 x] limit(1) when(시간 < 3) { 시간 += 1; }
            fallback rule 저녁 { stage = 밤; }
        }

        stage 밤 { }
        ending 끝;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().states, 5);
    assert!(check::check_unmasked(&model(source).1.unwrap()).1.states > 5);
}
#[test]
fn abstraction_keeps_a_limit_that_bounds_a_value() {
    let source = "
        int[0, 10] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 약탈 limit(3) { 캡 += 1; }
            rule 떠나기 { stage = 끝; }
        }

        stage 끝 { }
        ending 부자 when(캡 == 3);
        fallback ending 그_외;
    ";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, vec!["부자", "그_외"]);
    assert_eq!(summary.states, check::check_unmasked(&model(source).1.unwrap()).1.states);
}
// Whether `condition` holds at the start of a play with 캡 = 3, 떠남[도그미트] and 호감 = 2 for both.
fn holds(condition: &str) -> bool {
    let source = format!(
        "enum 동료 {{ 도그미트, 포크스 }}
        const int 셋 = 3;
        int[0, 9] 캡 = 3;
        int[0, 9] 호감[동료] = 2;
        bool 떠남[동료] = false;
        start 메가톤;
        stage 메가톤 {{ rule 이별 limit(1) {{ 떠남[도그미트] = true; stage = 끝; }} }}
        stage 끝 {{ }}
        ending 참 when({condition});
        fallback ending 거짓;"
    );
    let (diagnostics, summary) = run(&source);
    let errors: Vec<_> = diagnostics.iter().filter(|d| d.level == Level::Error && !d.message.contains("unreachable")).collect();
    assert!(errors.is_empty(), "{condition}: {errors:?}");
    summary.unwrap().reached == ["참"]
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

    for condition in ["!캡 >= 4", "fold.all(동료 x, 호감[x]) >= 2", "(1 <= 캡) <= 3"] {
        let source = format!("enum 동료 {{ 도그미트 }} int[0, 9] 캡 = 3; int[0, 9] 호감[동료] = 2; bool 떠남[동료] = false; start 메가톤; stage 메가톤 {{ }} ending 끝 when({condition});");
        assert_eq!(messages(&source), ["a condition cannot be compared with an int"], "{condition}");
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

    let around = |declaration: &str, head: &str| messages(&format!("int[0, 3] 캡 = 0; {declaration} start 메가톤; stage 메가톤 {{ rule 약탈 {head} {{ 캡 = 1; }} }} ending 끝 when(캡 >= 0);"));
    let first = |list: Vec<String>| list.into_iter().next().unwrap_or_default();
    assert_eq!(first(around("bool 열림 = 캡 >= 1;", "limit(1)")), "expected a constant number");
    assert_eq!(first(around("bool 문 = false; bool 열림 = 문;", "limit(1)")), "expected a constant bool");
    assert_eq!(first(around("const bool 고리 = 고리; bool 열림 = 고리;", "limit(1)")), "const `고리` refers to itself");
    assert_eq!(first(around("", "limit(캡)")), "expected a constant number");
    assert_eq!(first(around("", "limit(-1)")), "`limit` must be at least 0");
    assert_eq!(first(around("", "limit(-1)")), "`limit` must be at least 0");
}

#[test]
fn claims_about_the_story_ignore_checkpoints() {
    let source = "
        int[0, 5] 캡 = 0;
        start 메가톤;
        stage 메가톤 {
            rule 떠나기 { stage = 끝; }
            rule 매수 when(캡 >= 5) { stage = 끝; }
        }

        stage 끝 { }
        checkpoint 부자 { 캡 = 5; }
        ending 끝남;
        assert 늘_가난함 invariably(캡 < 5);
        assert 부자가_아님 !possibly(캡 >= 5);
    ";
    assert_eq!(messages(source), ["rule `메가톤.매수` never fires"]);

    // What breaks a play is still reported from a checkpoint.
    let source = "
        int[0, 5] 캡 = 0;
        start 메가톤;
        stage 메가톤 { rule 약탈 when(캡 >= 5) { 캡 += 1; } }
        checkpoint 부자 { 캡 = 5; }
        ending 끝남;
        assert 약탈_없음 !possibly(fires(약탈));
    ";
    assert_eq!(messages(source), ["`캡` goes out of range [0, 5]", "rule `메가톤.약탈` never fires"]);
}

#[test]
fn declining_an_offer_is_not_firing_it() {
    // Accepting always goes out of range, so the deal can only be declined.
    let source = "
        int[0, 1] 캡 = 1;
        start 메가톤;
        stage 메가톤 { optional rule 거래 { 캡 += 1; } }
        ending 끝 when(캡 == 1);
        assert 거래는_없다 !possibly(fires(거래)) && invariably(캡 == 1);
    ";
    assert_eq!(messages(source), ["`캡` goes out of range [0, 1]"]);
}

#[test]
fn a_claim_cannot_pick_the_instance_of_fires() {
    let story = |selector: &str| format!("enum 동료 {{ 도그미트, 포크스 }} 동료 고름(bool x) {{ if (x) {{ return 도그미트; }} return 포크스; }} start 메가톤; stage 메가톤 {{ rule 영입[동료 x] limit(1) {{ }} }} ending 끝; assert 확인 possibly(fires(영입[{selector}]));");
    assert_eq!(messages(&story("고름(ends)")), ["a claim cannot pick the instance of `fires`"]);
    assert_eq!(messages(&story("고름(fires(영입[고름(ends)]))")), ["a claim cannot pick the instance of `fires`"]);
}

#[test]
fn a_pick_that_fails_is_reported_where_its_claim_is_read() {
    let story = |claim: &str| format!("enum 동료 {{ 도그미트, 포크스 }} int[0, 1] 캡 = 0; 동료 고름(int x) {{ if (x == 0) {{ return 도그미트; }} return 포크스; }} start 메가톤; stage 메가톤 {{ rule 영입[동료 x] limit(1) {{ 캡 = 1; }} }} ending 끝; assert 안전 invariably({claim});");
    assert_eq!(messages(&story("true || fires(영입[고름(1 / 캡)])")), Vec::<String>::new());
    assert_eq!(messages(&story("fires(영입[고름(1 / 캡)]) || 캡 == 1")), ["division by zero"]);
}

#[test]
fn a_claim_that_fails_is_traced_to_where_its_condition_fails() {
    let source = "int[0, 2] 캡 = 0; start 메가톤; stage 메가톤 { rule 모으기 when(캡 < 2) { 캡 += 1; } } ending 끝; assert 확인 invariably(캡 != 2 || possibly((캡 == 0 && 1 / 캡 > 0) || (캡 == 2 && 1 / (캡 - 2) > 0)));";
    let (diagnostics, _) = run(source);
    assert_eq!(diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(), ["division by zero"]);
    assert!(diagnostics[0].notes.iter().any(|note| note.contains("모으기 x2")), "{:?}", diagnostics[0].notes);
}

// The last 1024 states are searched by several threads, and the failed pick is in a later share.
#[test]
fn a_pick_that_fails_in_any_thread_is_reported() {
    let source = "enum 동료 { 도그미트, 포크스 } int[1, 2047] 캡 = 1; 동료 고름(int n) { if (n == 0) { return 도그미트; } return 포크스; } start 메가톤; stage 메가톤 { rule 왼쪽[동료 i] when(캡 < 1024) { 캡 = 캡 * 2; } rule 오른쪽 when(캡 < 1024) { 캡 = 캡 * 2 + 1; } } ending 끝; assert 안전 invariably(캡 != 2047 || !fires(왼쪽[고름(1 / (캡 - 2047))]));";
    assert_eq!(messages(source), ["division by zero"]);
}

// A play stops where `inevitably` holds, so a failure behind that does not explain the claim.
#[test]
fn an_inevitable_claim_is_traced_to_a_play_before_it_holds() {
    let source = "int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 { rule 좋음 when(캡 == 0) { 캡 = 1; } rule 나쁨 when(캡 == 0) { 캡 = 2; } rule 나중 when(캡 == 1) { 캡 = 3; } } ending 끝; assert 확인 invariably(캡 != 0 || inevitably(캡 == 1 || (캡 == 2 && 1 / (캡 - 2) > 0) || (캡 == 3 && 1 / (캡 - 3) > 0)));";
    let (diagnostics, _) = run(source);
    assert_eq!(diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(), ["division by zero"]);
    assert!(diagnostics[0].notes.iter().any(|note| note.contains("나쁨")) && !diagnostics[0].notes.iter().any(|note| note.contains("나중")), "{:?}", diagnostics[0].notes);
    let (map, _) = model(source);
    let column = source[..source.find("1 / (캡 - 2)").unwrap()].chars().count() + 1;
    assert!(diagnostics[0].render(&map).contains(&format!(":1:{column}")), "{}", diagnostics[0].render(&map));
}

#[test]
fn a_parameter_hides_outer_names() {
    let story = |rule: &str| format!("enum 동료 {{ 도그미트, 포크스 }} int[0, 3] x = 0; bool 떠남 = false; bool 개인가(동료 x) {{ return x == 도그미트; }} start 메가톤; stage 메가톤 {{ {rule} }} ending 끝 when(떠남); ending 남음 when(x == 0 && !떠남);");
    for rule in ["rule 이별[동료 x] limit(1) when(x == 도그미트) { 떠남 = true; }", "rule 이별 limit(1) when(fold.any(동료 x, x == 도그미트) && x == 0) { 떠남 = true; }", "rule 이별 limit(1) when(개인가(도그미트)) { 떠남 = true; }"] {
        assert_eq!(run(&story(rule)).1.expect(rule).reached, ["끝"], "{rule}");
    }

    assert_eq!(messages(&story("rule 이별[동료 x] limit(1) { x = 1; }")), ["`x` is a parameter and cannot be changed"]);
    assert_eq!(messages(&story("rule 이별[동료 x, 동료 x] limit(1) { 떠남 = true; }")), ["parameter `x` is declared twice"]);
}

#[test]
fn numbers_stay_inside_an_int() {
    let story = |n: &str| messages(&format!("const int 큰 = 2147483647; int[-큰 - 1, {n}] 캡 = 0; start 메가톤; stage 메가톤 {{ }} ending 끝 when(캡 + 큰 + 큰 > 큰);"));
    assert!(!story("큰").iter().any(|m| m.contains("number")), "{:?}", story("큰"));
    assert_eq!(story("큰 + 1"), ["number does not fit in an `int`"]);
    assert_eq!(story("2147483648"), ["number is too large"]);
    for wrong in ["010", "0x10", "1_000", "3번"] {
        assert_eq!(story(wrong), [format!("invalid number `{wrong}`")]);
    }

    assert_eq!(messages("int[0, 9] 캡 = 1; int[0, 캡] 짐 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(짐 < 1) { 짐 += 1; } } ending 끝;"), ["expected a constant number"]);
}

#[test]
fn a_const_nothing_uses_is_checked() {
    assert_eq!(messages("enum 동료 { 도그미트 } bool 틀림(동료 x) { return x >= 1 && 없음; } start 메가톤; stage 메가톤 { } ending 끝;"), ["cannot compare a `동료` with an int", "unknown name `없음`"]);
}

// Run with `cargo test -- --ignored` after changing the lexer, the parser or the grounder: broken sources must give errors, never a crash.
#[test]
#[ignore]
fn broken_sources_never_crash() {
    let mut seed: u64 = std::env::var("TAPESTRY_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x9E37_79B9_7F4A_7C15);
    let mut random = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };

    let extra = ["-", "!", "(", ")", "{", "}", "[", "]", ";", "=", "==", "<", "+", "--", ".", "*", "/", "%", "*=", "$\"", "{x}", "\"{\"", ",", "math.max(a, b)", "math.", "fold.min(상점 x, ", "fold.max(상점 x, ", "export", "import", "print(\"x\");", "const int z = a;", "k(1)", "return 1;", "odd()", "if (f) {", "}", "when", "all", "any(상점 x)", "foreach (상점 x)", "count(상점 x)", "sum(상점 x)", "times", "stage", "limit", "clamp", "const", "true", "2147483647", "p", "x", "a", "/*", "\""];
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
        match std::panic::catch_unwind(|| model(&text).1.map(|model| check::check(&model, 1, 5_000, false)).map(|_| ())) {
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
fn stage_is_the_current_stage_everywhere() {
    let story = |rule: &str, ending: &str| {
        let source = format!("int[0, 3] 캡 = 0; start 메가톤; stage 메가톤 {{ rule 떠나기 limit(1) {{ {rule} }} }} stage 볼트 {{ }} ending 맞음 when({ending}); fallback ending 틀림;");
        run(&source).1.map(|s| s.reached).unwrap_or_else(|| messages(&source))
    };

    assert_eq!(story("stage = 볼트;", "stage == 볼트 && 볼트 == stage && !(stage != 볼트) && 메가톤 != stage"), ["맞음"]);
    // It is an assignment: later statements run, and read the new stage.
    assert_eq!(story("stage = 볼트; if (stage == 볼트) { 캡 += 2; }", "캡 == 2"), ["맞음"]);

    let misuse = "`stage` compares only with the name of a stage, by `==` or `!=`";
    for condition in ["stage == 볼트 + 1", "stage < 볼트", "stage == stage", "1 == stage"] {
        assert_eq!(story("캡 = 1;", condition), [misuse], "{condition}");
    }

    assert_eq!(story("캡 = 1;", "stage"), ["`stage` is not a value of its own"]);
    assert_eq!(story("캡 = 1;", "stage == 캡"), ["unknown stage `캡`"]);
    assert_eq!(story("stage += 1;", "캡 == 0"), ["expected `=`, found `+=`"]);
}

#[test]
fn stage_is_the_only_reserved_word() {
    for source in ["int[0, 3] stage = 0;", "const int stage = 0;", "enum 곳 { stage }", "enum stage { 곳 }", "stage stage { }", "stage 곳 { rule stage { } }", "stage 곳 { rule 가기[곳 stage] { } }", "ending stage;"] {
        assert_eq!(messages(source), ["`stage` is the current stage and cannot be a name here"], "{source}");
    }
}

#[test]
fn an_assert_is_a_name_and_a_claim() {
    let story = |claim: &str| messages(&format!("start 곳; stage 곳 {{ }} ending 끝; assert {claim};"));
    assert_eq!(story("하나 possibly(ends(끝))"), Vec::<String>::new());
    assert_eq!(story("하나 (possibly(ends(끝)) || !possibly(ends(끝))) && invariably(stage == 곳)"), Vec::<String>::new());
    assert_eq!(story("invariably(stage == 곳)"), ["expected a name for the assert, found `invariably`"]);
    assert_eq!(story("하나: possibly(ends(끝))"), ["unexpected character `:`"]);
}

#[test]
fn what_nothing_reads_any_more_is_forgotten() {
    let source = |last: &str| format!("
        int[0, 9] 캡 = 0;
        bool 들름 = false;
        start 메가톤;
        stage 메가톤 {{
            rule 약탈 when(캡 < 9) {{ 캡 += 1; }}
            rule 떠나기 {{ stage = 황무지; }}
        }}

        stage 황무지 {{ rule 쉬기 when(!들름) {{ 들름 = true; }} }}
        ending 끝 when(들름);
        {last}
    ");

    // Only in 메가톤 do the caps matter: 10 states there, and 2 after it instead of 20.
    let (diagnostics, summary) = run(&source(""));
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!((summary.states, summary.end_states), (12, vec![1]));

    // An assert can look at any state, so it keeps what it reads, and the count of end states stays the same.
    let summary = run(&source("assert 부자가_아님 invariably(캡 <= 9);")).1.unwrap();
    assert_eq!((summary.states, summary.end_states), (30, vec![1]));

    // A report shows the values the play really has.
    let (diagnostics, _) = run(&source("assert 안_들름 invariably(!들름);"));
    let source = source("assert 안_들름 invariably(!들름);").replace("rule 떠나기 {", "rule 떠나기 when(캡 >= 2) {");
    let state = |list: &[Diagnostic]| list.iter().flat_map(|d| d.notes.clone()).find(|n| n.starts_with("state:")).unwrap();
    assert!(!state(&diagnostics).contains("캡"));
    assert!(state(&run(&source).0).contains("캡 = 2"), "{}", state(&run(&source).0));
}

#[test]
fn clamp_goes_before_int_only() {
    assert_eq!(messages("clamp bool 떠남 = false;"), ["expected `int` after `clamp`, found `bool`"]);
    assert_eq!(messages("int[0, 3] 캡 = 0 clamp;"), ["expected `;`, found `clamp`"]);
}

#[test]
fn stored_states_come_back_unchanged() {
    // Odd widths, so values cross from one word into the next, a constant that needs no bits, and the widest range.
    let (low, high) = (i64::from(i32::MIN), i64::from(i32::MAX));
    let ranges = [(0, 3), (-10, 20), (7, 7), (-300, 300), (low, high), (0, 100_000), (0, 1)];
    let mut states = store::States::with_ranges(ranges.into_iter());
    let state = |i: i64| vec![i % 4, i % 31 - 10, 7, i % 601 - 300, if i % 2 == 0 { low + i } else { high - i }, i * 20, i % 2];

    let mut packed = Vec::new();
    // Enough states to grow the table several times.
    for i in 0..5000 {
        states.pack(&state(i), &mut packed);
        assert_eq!(states.find(store::hash(&packed), &packed), None);
        states.add(&packed);
    }

    assert_eq!(states.len(), 5000);
    for i in 0..5000 {
        assert_eq!(states.get(i as usize), state(i));
        states.pack(&state(i), &mut packed);
        states.add(&packed);
        assert_eq!(states.find(store::hash(&packed), &packed), Some(i as usize));
    }
}

// A small random story: limits, fallback and optional rules, a parameterized rule, `if`, a checkpoint and asserts.
fn random_story(random: &mut impl FnMut(u64) -> u64) -> String {
    let mut pick = |n: u64| random(n) as usize;
    let numbers = ["a", "b"];
    let condition = |pick: &mut dyn FnMut(u64) -> usize| -> String {
        match pick(14) {
            0 | 1 => format!("{} < {}", numbers[pick(2)], pick(4) + 1),
            2 => format!("{} >= {}", numbers[pick(2)], pick(3) + 1),
            3 => "f".to_string(),
            4 => "!f".to_string(),
            7 => format!("a * b {} {}", ["<", ">="][pick(2)], pick(6) + 1),
            8 => format!("a % {} == {}", pick(3) + 1, pick(2)),
            9 => format!("b != 0 && a / b == {}", pick(2)),
            10 if pick(3) == 0 => format!("{} / b < 3", pick(9)),
            11 => format!("math.{}(a, b) > {}", ["min", "max"][pick(2)], pick(3)),
            13 => format!("k(a - {}) > {} || over(b)", pick(3), pick(3)),
            6 => format!("part({}) - a > {} || odd()", ["p", "q", "r"][pick(3)], pick(3)),
            12 => format!("math.clamp(a - b, -1, {}) != {}", pick(3), pick(2)),
            _ => format!("a + b <= {}", pick(5) + 1),
        }
    };

    let mut out = String::from("import math;\nenum 상점 { p, q, r }\nint[0, 4] a = 0;\nclamp int[0, 4] b = 0;\nbool f = false;\nint k(int n) { return n * 2 - b; }\nbool over(int n) { return n > a + 1; }\nint part(상점 x) { if (x == p || b == 0) { return a; } const int left = 6 / b; foreach (상점 y) { if (y != x && left > a) { return left - 1; } } return left * 2; }\nbool odd() { if (f) { return b >= 1; } else if (a % 2 == 1) { return true; } return part(q) > 3; }\nstart s0;\n");
    let mut names = Vec::new();
    for stage in 0..2 {
        out += &format!("stage s{stage} {{\n");
        for rule in 0..pick(4) + 2 {
            let name = format!("r{stage}_{rule}");
            let kind = match pick(8) {
                0 => "fallback ",
                1 => "optional ",
                _ => "",
            };

            let parameter = kind.is_empty() && pick(5) == 0;
            let limit = kind != "optional " && pick(2) == 0;
            let mut head = format!("    {kind}rule {name}{}", if parameter { "[상점 x]" } else { "" });
            if limit {
                head += &format!(" limit({})", pick(3) + 1);
            }

            if pick(3) > 0 {
                head += &format!(" when({})", condition(&mut pick));
            }

            let mut body = Vec::new();
            for _ in 0..pick(3) + 1 {
                body.push(match pick(12) {
                    0 => format!("{} += 1;", numbers[pick(2)]),
                    1 => format!("{} -= 1;", numbers[pick(2)]),
                    2 => "f = !f;".to_string(),
                    3 => format!("if ({}) {{ a += 1; }} else {{ b += 1; }}", condition(&mut pick)),
                    4 => format!("{} {}= {};", numbers[pick(2)], ["*", "/", "%"][pick(3)], ["2", "3", "b"][pick(3)]),
                    5 => format!("if (a > 0) {{ const int c = a - {}; const bool d = c > b; b = math.max(c, 0); f = d; }}", pick(3)),
                    6 => format!("print($\"{{a}} {{f}} {{a {} b}}\");", ["+", "*", "/"][pick(3)]),
                    _ => format!("{} += 1;", numbers[pick(2)]),
                });
            }

            if pick(3) == 0 {
                body.push(format!("stage = s{};", stage + 1 + pick(2 - stage as u64)));
            }

            out += &format!("{head} {{ {} }}\n", body.join(" "));
            names.push(format!("s{stage}.{name}"));
        }

        out += "}\n";
    }

    out += "stage s2 { }\n";
    if pick(3) == 0 {
        out += "checkpoint c { a = 2; stage = s1; }\n";
    }

    out += &format!("ending e1 when({}) {{ print($\"{{a}} {{f}}\"); if (f) {{ print($\"{{b * 2}}\"); }} }}\nending e2 when({});\n", condition(&mut pick), condition(&mut pick));
    if pick(2) == 0 {
        out += "ending e3;\n";
    }

    out += &format!("assert x1 invariably({});\n", condition(&mut pick));
    out += &format!("assert x2 possibly({});\n", condition(&mut pick));
    out += &format!("assert x3 possibly(fires({})) || !possibly(ends(e1));\n", names[pick(names.len() as u64)]);
    out
}

// Run with `cargo test --release -- --ignored` after changing the abstraction; `TAPESTRY_SEED` picks other stories.
#[test]
#[ignore]
fn abstraction_matches_the_plain_search_on_random_stories() {
    let mut seed: u64 = std::env::var("TAPESTRY_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x9E37_79B9_7F4A_7C15);
    let mut random = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };

    let (mut checked, mut smaller) = (0, 0);
    for case in 0..3000 {
        let source = random_story(&mut random);
        let Ok(model) = model(&source).1 else {
            continue;
        };

        let (diagnostics, summary) = check::check(&model, 4, search::STATE_LIMIT, false);
        let (plain, plain_summary) = check::check_unmasked(&model);
        // The state count hint differs by design: the abstraction searches fewer states.
        let headline = |list: &[Diagnostic]| list.iter().filter(|d| !d.message.starts_with("rule counters multiply")).map(|d| (d.level, d.message.clone())).collect::<Vec<_>>();
        assert_eq!(headline(&diagnostics), headline(&plain), "case {case}:\n{source}");
        assert_eq!((&summary.reached, &summary.prints), (&plain_summary.reached, &plain_summary.prints), "case {case}:\n{source}");
        assert_eq!(summary.end_states, plain_summary.end_states, "case {case}:\n{source}");
        checked += 1;
        smaller += usize::from(summary.states < plain_summary.states);
    }

    println!("{checked} stories checked, {smaller} searched fewer states");
    assert!(checked > 1000, "only {checked} stories were valid");
    assert!(smaller > 50, "the abstraction helped in only {smaller} stories");
}
#[test]
fn command_line_arguments_parse() {
    let raw: Vec<String> = ["run", "a.tap", "--runs", "5", "--seed", "3", "--checkpoint", "c"].iter().map(|s| s.to_string()).collect();
    let a = parse_arguments(&raw).unwrap();
    assert_eq!((a.command.as_str(), a.file.as_str(), a.runs, a.seed, a.checkpoint.as_deref()), ("run", "a.tap", 5, Some(3), Some("c")));
    assert_eq!(parse_arguments(&["x.tap".to_string()]).unwrap().command, "check");
    let threads = |n: &str| parse_arguments(&["x.tap", "--threads", n].map(String::from)).map(|a| a.threads);
    assert_eq!((threads("3"), threads("0").is_err()), (Ok(3), true));
    let command = |words: &[&str]| parse_arguments(&words.iter().map(|word| word.to_string()).collect::<Vec<_>>()).map(|a| a.command);
    assert_eq!(command(&["--help"]), Ok("help".to_string()));
    assert_eq!(command(&["run", "a.tap", "-h"]), Ok("help".to_string()));
    assert_eq!(command(&["--version"]), Ok("version".to_string()));
}

// Whatever a story holds, it ends in a result or an error, never in a crash.
#[test]
fn extreme_stories_give_errors_not_crashes() {
    let story = |declarations: &str, effect: &str, ending: &str| {
        format!("bool 떠남 = false; {declarations} start 메가톤; stage 메가톤 {{ rule 이별 limit(1) {{ {effect} 떠남 = true; }} }} ending 끝 when({ending});")
    };
    let nested = |open: &str, middle: &str, close: &str, n: usize| format!("{}{middle}{}", open.repeat(n), close.repeat(n));
    // Any depth works: nothing that reads, grounds or searches a story recurses.
    let n = 20_000;
    let calls = |first: &str, mark: &str| (1..n).fold(format!("bool c0() {{ return {first}; }}"), |all, i| all + &format!(" bool c{i}() {{ return {mark}c{}(); }}", i - 1));
    let chain = |first: &str, kind: &str| (1..n).fold(format!("const {kind} c0 = {first};"), |all, i| all + &format!(" const {kind} c{i} = c{};", i - 1));
    let backward = |first: &str| (1..n).rev().map(|i| format!("const bool c{i} = !c{}; ", i - 1)).collect::<String>() + &format!("const bool c0 = {first};");
    let twice = (1..n).fold("bool c0() { return 떠남; }".to_string(), |all, i| all + &format!(" bool c{i}() {{ return c{}() && c{}(); }}", i - 1, i - 1));
    for source in [
        story("", "", &nested("(", "떠남", ")", n)),
        story("", "", &nested("!", "떠남", "", n)),
        story("", "", &format!("떠남 && 1 == {}", nested("- ", "1", "", n))),
        story("", "", &format!("떠남 && 1 == {}", nested("-(", "1", ")", n))),
        story("", "", &nested("!(떠남 && ", "!떠남", ")", n + 1)),
        story("enum 상점 { 고물상 }", "", &format!("떠남 && {}", nested("fold.any(상점 x, ", "떠남", ")", n))),
        story("enum 상점 { 고물상 }", "", &format!("떠남 && {} == 1", nested("fold.count(상점 x, 1 == ", "1", ")", n))),
        story("enum 상점 { 고물상 }", "", &format!("떠남 && {} == 1", nested("fold.sum(상점 x, ", "1", ")", n))),
        story("", &nested("if (!떠남) { ", "", "}", n), "떠남"),
        story("enum 상점 { 고물상 }", &nested("foreach (상점 x) { ", "", "}", n), "떠남"),
        story("", &format!("if (떠남) {{ }} {}", "else if (떠남) { } ".repeat(n)), "떠남"),
        story("", "", "떠남") + &format!(" assert 확인 {};", nested("!", "possibly(ends(끝))", "", n)),
        story("", "", "떠남") + &format!(" assert 확인 {};", nested("(", "possibly(ends(끝))", ")", n)),
        story("", "", "떠남") + &format!(" assert 확인 {};", nested("possibly(", "true", ")", n)),
        // Each const reads the one before three times, and the sum is multiplied as it grows: both stay linear.
        story(&format!("int 사슬(int x) {{ const int a0 = x; {} return a{}; }}", (1..n).map(|i| format!("const int a{i} = a{} + a{} - a{};", i - 1, i - 1, i - 1)).collect::<String>(), n - 1), "", "떠남 && 사슬(1) == 1"),
        story("", "", &format!("떠남 && {}1{} >= 0", "(".repeat(n), ") * 1 + 1".repeat(n))),
        story("enum 상점 { 고물상 }", "", "떠남") + &format!(" assert 확인 possibly({});", nested("fold.any(상점 x, possibly(", "true", "))", n)),
        story(&calls("떠남", ""), "", &format!("c{}()", n - 1)),
        story(&calls("!떠남", "!"), "", &format!("c{}()", n - 1)),
        // Each function calls the one before twice: it is compiled once, and works out each call once in a state.
        story(&twice, "", &format!("c{}()", n - 1)),
        // Calls nested in sums, indexes and folds nested in calls: arguments are checked from a list, and each call once.
        story("int 그대로(int x) { return x; }", "", &format!("떠남 && {}0{} >= 0", "그대로(1 + ".repeat(n), ")".repeat(n))),
        story("enum 동료 { 가, 나 } 동료 고름(동료 x, int k) { return x; } int[0, 3] 값[동료] = 0;", "", &format!("떠남 && {}0{} >= 0", "값[고름(가, 1 + ".repeat(n), ")]".repeat(n))),
        story("enum 상점 { 고물상 } int 그대로(int x) { return x; }", "", &format!("떠남 && {}0{} >= 0", (0..n).map(|i| format!("그대로(fold.sum(상점 x{i}, ")).collect::<String>(), "))".repeat(n))),
        story(&backward("true"), "", &format!("떠남 && !c{}", n - 1)),
        story(&format!("bool 깊음() {{ {} return 떠남; }}", nested("if (떠남) { ", "", "}", n)), "", "깊음()"),
        story(&format!("bool 깊음() {{ if (떠남) {{ return true; }} {} return 떠남; }}", "else if (떠남) { } ".repeat(n)), "", "깊음()"),
        story(&format!("{} int[0, c{}] 캡 = 0;", chain("1", "int"), n - 1), "", "떠남 && 캡 == 0"),
        story(&format!("{} bool 켜짐 = c{};", chain("true", "bool"), n - 1), "", "떠남 && 켜짐"),
        // A const that names the one before stands for the first, and values kept in a function are not copied at each `if`.
        story(&format!("int 별칭() {{ {} return c{}; }}", chain("1", "int"), n - 1), "", "떠남 && 별칭() == 1"),
        story(&format!("int 많음() {{ {} {} return a0; }}", (0..n).map(|i| format!("int a{i} = {i};")).collect::<String>(), (0..n).map(|i| format!("if (떠남) {{ a{i} = a{i} + 1; }}")).collect::<String>()), "", "떠남 && 많음() >= 0"),
        // Each table reads the one before twice: an entry worked out before is read as its value.
        story(&format!("enum 상점 {{ 고물상 }} const int t0[상점] = 0; {}", (1..n).map(|i| format!("const int t{i}[상점] = t{}[고물상] + t{}[고물상]; ", i - 1, i - 1)).collect::<String>()), "", &format!("떠남 && t{}[고물상] == 0", n - 1)),
    ] {
        // A binder that hides the one around it is the only mistake.
        let found = messages(&source);
        assert!(found.iter().all(|message| message == "name `x` is declared twice"), "{}: {:?}", source.chars().take(200).collect::<String>(), found.first());
    }

    let circle = format!("const bool c0 = c{}; {}", n - 1, chain("true", "bool").split_once(';').unwrap().1);
    assert_eq!(messages(&story(&circle, "", "떠남")), ["const `c0` refers to itself"]);

    let doubling = |first: &str| (1..60).fold(format!("const bool c0 = {first};"), |all, i| all + &format!(" const bool c{i} = c{} && c{};", i - 1, i - 1));
    let many = format!("enum 상점 {{ {} }}", (0..40).map(|i| format!("k{i}")).collect::<Vec<_>>().join(", "));
    let all = |word: &str, after: &str| (0..8).map(|i| format!("{word}(상점 x{i}) {after}")).collect::<String>();
    let parameters = (0..5).map(|i| format!("상점 x{i}")).collect::<Vec<_>>().join(", ");
    for source in [
        story(&format!("{many} bool 방문[{}] = false;", ["상점"; 8].join(", ")), "", "떠남"),
        story(&format!("{many} bool 방문[{}] = false;", ["상점"; 4].join(", ")), "", "떠남"),
        story(&many, "", &format!("{}떠남{}", (0..8).map(|i| format!("fold.any(상점 x{i}, ")).collect::<String>(), ")".repeat(8))),
        story(&many, &format!("{}{}", all("foreach ", "{ "), "}".repeat(8)), "떠남"),
        story(&many, "", "떠남").replace("이별 limit", &format!("이별[{parameters}] limit")),
        // More entries than a number holds.
        story(&format!("enum 둘 {{ 가, 나 }} 둘 고른 = 가; const int 표[{}] = 1;", ["둘"; 64].join(", ")), "", &format!("떠남 && 표[{}] == 1", ["고른"; 64].join(", "))),
    ] {
        assert_eq!(messages(&source), ["the story is too large"]);
    }

    // A const that is worked out before the search is worked out once, however often it is used.
    assert_eq!(messages(&story(&format!("{} bool 켜짐 = c59;", doubling("true")), "", "떠남 && 켜짐")), Vec::<String>::new());
}

#[test]
fn a_long_chain_of_modules_works() {
    let directory = Folder::new();
    for i in 0..1000 {
        std::fs::write(directory.join(format!("m{i}.tap")), format!("import m{};", i + 1)).unwrap();
    }

    std::fs::write(directory.join("m1000.tap"), "ending 깊은_끝;").unwrap();
    std::fs::write(directory.join("m0.tap"), "import m1; start 메가톤; stage 메가톤 { } ending 끝;").unwrap();
    let model = load(&directory.join("m0.tap"), &mut SourceMap::default());
    // The ending at the far end of the chain is in the story too.
    assert_eq!(model.unwrap().unwrap().endings.len(), 2);
}

#[test]
fn a_search_stops_at_its_limit() {
    let source = "int[0, 1000] 캡 = 0; start 메가톤; stage 메가톤 { rule 줍기 when(캡 < 1000) { 캡 += 1; } } ending 끝 when(캡 == 1000);";
    let (diagnostics, _) = check::check(&model(source).1.unwrap(), 4, 100, false);
    assert_eq!(diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(), ["state space is larger than 100 states"]);
    // The limit itself still fits.
    assert_eq!(check::check(&model(source).1.unwrap(), 4, 1001, false).0.len(), 0);
    assert_eq!(check::check(&model(source).1.unwrap(), 4, 1000, false).0.len(), 1);
    let source = format!("{source} checkpoint 다른 {{ 캡 = 5; }}").replace("캡 += 1;", "캡 = 1000;");
    assert_eq!(check::check(&model(&source).1.unwrap(), 4, 3, false).0.iter().filter(|d| d.message.starts_with("state space")).count(), 0);
    assert_eq!(check::check(&model(&source).1.unwrap(), 4, 2, false).0[0].message, "state space is larger than 2 states");
}

#[test]
fn every_mistake_in_a_sum_is_reported() {
    let source = "start 메가톤; stage 메가톤 { } ending 끝 when(가 + 나 > 다 - 라);";
    assert_eq!(messages(source), ["unknown name `가`", "unknown name `나`", "unknown name `다`", "unknown name `라`"]);
}

#[test]
fn a_long_trace_is_shown_whole() {
    let source = "int[0, 500] 걸음 = 0; start 황무지; stage 황무지 { rule 걷기 when(걸음 < 500) { 걸음 += 1; } }";
    let trace = dead_end_trace(source);
    assert_eq!(trace, "trace: start `황무지` -> 황무지.걷기 x500");
}

// Each stage needs its own counter back.
#[test]
fn many_needed_counters_come_back_in_few_searches() {
    let stages = 300;
    let source = (0..stages).fold("start s0;".to_string(), |all, i| all + &format!(" stage s{i} {{ rule 전진 limit(1) {{ stage = s{}; }} }}", i + 1));
    assert_eq!(messages(&format!("{source} stage s{stages} {{ }} ending 끝 when(stage == s{stages});")), Vec::<String>::new());
}

#[test]
fn a_value_of_no_bits_fits_after_a_full_word() {
    let mut states = store::States::with_ranges((0..32).map(|_| (0, 1)).chain([(7, 7)]));
    let state: Vec<i64> = (0..32).map(|i| i % 2).chain([7]).collect();
    let mut packed = Vec::new();
    states.pack(&state, &mut packed);
    states.add(&packed);
    assert_eq!(states.get(0), state);
}

#[test]
fn what_a_later_stage_reads_is_kept_around_loops_too() {
    let source = "bool 열쇠 = false; start 메가톤;
        stage 메가톤 { rule 줍기 when(!열쇠) { 열쇠 = true; } rule 나가기 { stage = 황무지; } }
        stage 황무지 { rule 돌아가기 { stage = 메가톤; } rule 들어가기 { stage = 볼트; } }
        stage 볼트 { rule 열기 when(열쇠) { stage = 안; } fallback rule 포기 { stage = 황무지; } }
        stage 안 { }
        ending 끝 when(stage == 안);";
    assert_eq!(messages(source), Vec::<String>::new());
}

// More rules than a hint names: the estimate still has to find the ones that split the states the most.
#[test]
fn the_costliest_of_many_counters_are_found() {
    let offers: String = (0..18).map(|i| format!(" optional rule 제안{i} when(단계 == {i}) {{ 단계 += 1; }}")).collect();
    let source = format!("int[0, 18] 단계 = 0; int[0, 15] 물 = 0; start 메가톤; stage 메가톤 {{
        optional rule 큰_제안[상점 x] {{ }} rule 마시기 {{ 물 = 0; }} rule 뜨기 when(물 < 15) {{ 물 += 1; }} {offers}
        }} enum 상점 {{ {} }} ending 끝 when(물 == 0);", (0..5).map(|i| format!("상점{i}")).collect::<Vec<_>>().join(", "));
    let (_, result) = model(&source);
    let (diagnostics, _) = check::check(&result.unwrap(), 4, search::STATE_LIMIT, false);
    let hint = diagnostics.iter().find(|d| d.message.starts_with("rule counters multiply")).unwrap();
    assert!(hint.notes[0].starts_with("`메가톤.큰_제안` alone: x32.0"), "{:?}", hint.notes);
}

// Whether this condition holds in a story with 캡 = 7 and 빚 = -7.
fn verdict(condition: &str) -> Result<bool, Vec<String>> {
    let source = format!("import math; int[0, 9] 캡 = 7; int[-9, 9] 빚 = -7; enum 상점 {{ 고물상, 술집, 병원 }} int[0, 9] 값[상점] = 3;
        int 이자(int 원금) {{ return 원금 / 2; }} int 합(int x, int y) {{ return x + 이자(y) * 2; }} start 메가톤; stage 메가톤 {{ rule 사기 limit(1) {{ 값[술집] = 8; }} }}
        ending 끝; assert 읽음 invariably(캡 + 빚 + 값[고물상] >= 0); assert 맞음 possibly(값[술집] == 8 && ({condition}));");
    let messages = messages(&source);
    match messages.as_slice() {
        [] => Ok(true),
        [one] if one == "assert `맞음` failed" => Ok(false),
        _ => Err(messages),
    }
}

#[test]
fn arithmetic_follows_c_sharp() {
    for condition in [
        "캡 / 2 == 3 && 캡 % 2 == 1", "빚 / 2 == -3 && 빚 % 2 == -1", "2 + 캡 * 2 == 16", "(2 + 캡) * 2 == 18", "20 - 캡 - 3 == 10", "-캡 * 빚 == 49",
        "캡 * 캡 * 캡 == 343", "100 / 캡 / 2 == 7", "100 / (캡 / 2) == 33", "10 - 캡 / 2 * 3 == 1", "7 / -2 == -3", "7 % -2 == 1",
        "math.min(캡, 빚) == -7", "math.max(캡, 빚) == 7", "math.clamp(캡 * 9, 0, 10) == 10", "math.clamp(빚, -3, 캡) == -3", "-math.max(캡, 1) == 빚",
        "fold.sum(상점 x, 값[x]) == 14", "(fold.max(상점 x, 값[x])) == 8", "(fold.min(상점 x, -값[x])) == -8", "fold.max(상점 x, 값[x]) >= 8", "fold.count(상점 x, 값[x] * 2 > 6) == 1", "fold.sum(상점 x, 값[x] * 캡) == 98",
        "이자(캡) == 3", "합(캡, 캡) == 13", "합(이자(20), 이자(캡 * 2)) == 16", "캡 == 7 || 캡 / (빚 + 7) == 1",
    ] {
        assert_eq!(verdict(condition), Ok(true), "{condition}");
    }

    assert_eq!(verdict("캡 * 2 == 15"), Ok(false));
    assert_eq!(verdict("캡 / 0 == 1").unwrap_err(), ["division by zero"]);
    assert_eq!(verdict("5 % (3 - 3) == 1").unwrap_err(), ["division by zero"]);
    assert_eq!(verdict("math.clamp(캡, 3, 1) == 1").unwrap_err(), ["`math.clamp` has its low bound above its high bound"]);
    assert_eq!(verdict("2147483647 * 2147483647 * 2147483647 == 1").unwrap_err(), ["number does not fit in 64 bits"]);
    assert_eq!(verdict("(캡 > 1) * 2 == 1").unwrap_err(), ["this expression is a bool, not an int"]);
    assert_eq!(verdict("이자(캡 > 1) == 1").unwrap_err(), ["this expression is a bool, not an int"]);
    assert_eq!(verdict("foo(캡, 1) == 1").unwrap_err(), ["unknown name `foo`"]);
}

#[test]
fn what_can_fail_in_play_is_found_with_a_trace() {
    let source = |body: &str| format!("int[0, 3] 사람 = 2; int[0, 100] 몫 = 0; start 메가톤; stage 메가톤 {{ rule 떠나기 when(사람 > 0) {{ 사람 -= 1; }} {body} }} ending 끝 when(몫 >= 0);");
    let (diagnostics, _) = run(&source("rule 나누기 limit(1) { 몫 = 100 / 사람; }"));
    assert_eq!(diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(), ["division by zero"]);
    assert_eq!(diagnostics[0].notes[0], "trace: start `메가톤` -> 메가톤.떠나기 x2 -> 메가톤.나누기");

    // A condition fails as a statement does.
    assert_eq!(messages(&source("rule 나누기 limit(1) when(100 / 사람 > 60) { 몫 = 1; }")), ["division by zero"]);
    assert_eq!(messages(&source("rule 나누기 limit(1) when(사람 != 0 && 100 / 사람 > 60) { 몫 = 1; }")), Vec::<String>::new());
    assert_eq!(messages(&source("rule 나누기 limit(1) { 몫 = 1; 몫 /= 사람; }")), ["division by zero"]);
    // A condition that fails at the end is not said to never hold there.
    assert_eq!(messages(&source("").replace("몫 >= 0", "몫 / 사람 >= 0")), ["division by zero"]);
    assert_eq!(messages(&(source("") + " assert 나눔 invariably(6 / 사람 > 1);")), ["division by zero"]);
}

#[test]
fn compound_assignments_work() {
    let source = "int[0, 100] 캡 = 7; int[0, 100] 물 = 50; clamp int[0, 10] 방사능 = 3; start 메가톤; stage 메가톤 { rule 거래 limit(1) { 캡 *= 6; 물 /= 캡 / 6; 캡 %= 5; 방사능 *= 9; } }
        ending 끝 when(캡 == 2 && 물 == 7 && 방사능 == 10);";
    assert_eq!(messages(source), Vec::<String>::new());
    assert_eq!(messages(&source.replace("캡 %= 5", "캡 %= 0"))[0], "division by zero");
    assert_eq!(messages(&source.replace("캡 *= 6", "캡 *= 60"))[0], "`캡` goes out of range [0, 100]");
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

    assert_eq!(messages(&source.replace("캡 = 물;", "전 = 물;"))[0], "`전` is a const and cannot be changed");
    assert_eq!(messages(&source.replace("캡 = 물;", "const int 전 = 물;"))[0], "name `전` is declared twice");
    // It ends with its block.
    assert_eq!(messages(&source.replace("캡 += 남음; }", "} 캡 += 남음;"))[0], "unknown name `남음`");
}

#[test]
fn endings_print_ranges_and_rules_print_in_traces() {
    let source = "enum 동료 { 도그미트, 폭스 } 동료 친구 = 도그미트; int[0, 9] 캡 = 2; bool 끝남 = false; start 메가톤; stage 메가톤 {
            rule 줍기 when(!끝남 && 캡 < 5) { 캡 += 1; print($\"캡 {캡}\"); }
            rule 떠나기[동료 x] when(!끝남) { 친구 = x; 끝남 = true; }
        } ending 끝 when(끝남) { print($\"캡 {캡} {{둘}} {캡 * 2}, {친구}, {끝남}\"); if (캡 > 4) { print(\"부자\"); } foreach (동료 x) { print($\"{x}\"); } }";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(summary.unwrap().prints, [["캡 [2, 5] {둘} [4, 10], {도그미트, 폭스}, true", "부자", "도그미트", "폭스"]]);

    let trace = dead_end_trace(&source.replace("ending 끝 when(끝남)", "ending 끝 when(끝남 && 캡 != 4)"));
    assert_eq!(trace, "trace: start `메가톤` -> 메가톤.줍기 (\"캡 3\") -> 메가톤.줍기 (\"캡 4\") -> 메가톤.떠나기[도그미트]");

    let model = model(source).1.unwrap();
    let report = run::random(&model, 0, 500, &mut run::Random::new(3)).unwrap();
    assert!(report.contains("ending `끝` prints (min / average / max):\n  캡 2 / "), "{report}");
    let mut output = Vec::new();
    run::play(&model, 0, &mut "1\n3\n".as_bytes(), &mut output).unwrap();
    let output = String::from_utf8(output).unwrap();
    assert!(output.contains("> 캡 3\n") && output.ends_with("ending `끝`\n캡 3 {둘} 6, 폭스, true\n도그미트\n폭스\n"), "{output}");

    for change in ["캡 = 1;", "stage = 메가톤;"] {
        assert_eq!(messages(&source.replace("print(\"부자\");", change))[0], "an ending cannot change the story");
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
    assert_eq!(changed("return 양 / 사람; }", "}"), ["function `몫` can end without a `return`"]);
    assert_eq!(changed("else { return 1; }", ""), ["function `등급` can end without a `return`"]);
    assert_eq!(changed("return 0;", "캡 = 0; return 0;"), ["a function cannot change the story"]);
    assert_eq!(changed("return 0;", "stage = 메가톤; return 0;"), ["a function cannot change the story"]);
    assert_eq!(changed("return 0;", "print(\"x\"); return 0;"), ["a function cannot print"]);
    assert_eq!(changed("return 2;", "return 많음;"), ["`많음` is a bool, not an int"]);
    assert_eq!(changed("return true;", "return 캡;"), ["`캡` is an int, not a bool"]);
    assert_eq!(changed("&& 아무거나()", "&& 아무거나"), ["`아무거나` is a function; call it with `( )`"]);
    assert_eq!(changed("몫(캡, 2) == 3", "캡() == 7"), ["`캡` is a variable; write it without `( )`"]);
    assert_eq!(changed("값[술집] = 8;", "값[술집] = 8; return 3;"), ["`return` stands only in a function"]);
    assert_eq!(changed("값[술집] = 8;", "값[술집] = 8; 등급() = 3;"), ["`등급` is a function and cannot be changed"]);
    // A value that fails does so on its line, used or not.
    assert_eq!(changed("const int 두_배 = 캡 * 2;", "const int 두_배 = 캡 * 2; const int 없음 = 캡 / 물;")[0], "division by zero");
    assert_eq!(changed("if (사람 == 0) { return 0; }", "")[0], "division by zero");
}

#[test]
fn a_const_never_follows_the_state() {
    let story = |declarations: &str| messages(&format!("int[0, 9] 캡 = 0; {declarations} start 메가톤; stage 메가톤 {{ rule 줍기 when(캡 < 9) {{ 캡 += 1; }} }} ending 끝 when(캡 == 9);"));
    assert_eq!(story("int 두_배(int x) { if (x > 3) { return 9; } return x * 2; } const int 여섯 = 두_배(3); int[여섯 - 6, 두_배(여섯)] 물 = 여섯; assert 그대로 invariably(물 == 6);"), Vec::<String>::new());
    assert_eq!(story("const int 돈 = 캡 + 1;"), ["expected a constant number"]);
    assert_eq!(story("const bool 부자 = 캡 > 3;"), ["expected a constant number"]);
    assert_eq!(story("const bool 여기 = stage == 메가톤;"), ["expected a constant bool"]);
    assert_eq!(story("const int 돈 = 얼마(); int 얼마() { return 캡; }"), ["expected a constant number"]);
    assert_eq!(story("const int 빚 = 3; const int 돈() = 3;"), ["a `const` takes no parameters"]);
    assert_eq!(story("const int 빚 = 3; assert 있음 invariably(빚() == 3);"), ["`빚` is a const; write it without brackets"]);
}

#[test]
fn every_path_starts_at_the_folder_of_the_root() {
    let main = format!("import 공용.상태;\n{LOOT}");
    let files = [("main.tap", main.as_str()), ("공용/상태.tap", "import 공용.돈;\nimport 위;\nexport int[0, 3] 캡 = 처음 + 끝;"), ("공용/돈.tap", "export const int 처음 = 0;"), ("위.tap", "export const int 끝 = 0;")];
    assert_eq!(file_messages(&files), Vec::<String>::new());
}

// What an assert reports does not depend on the threads: a state after the one that settles a condition is not judged.
#[test]
fn assert_faults_do_not_depend_on_threads() {
    let source = "int[0, 1] 물 = 1; start 메가톤; stage 메가톤 { rule 마시기 { 물 = 0; stage = 텐페니_타워; } } stage 텐페니_타워 {} ending 끝;
        assert 마실_수_있음 possibly(possibly(ends(끝)) && 1 / 물 > 0);";
    let model = model(source).1.unwrap();
    let found = |threads: usize| check::check(&model, threads, search::STATE_LIMIT, false).0.iter().map(|d| d.message.clone()).collect::<Vec<_>>();
    assert_eq!(found(1), Vec::<String>::new());
    for threads in [2, 4, 8] {
        assert_eq!(found(threads), found(1), "{threads} threads");
    }
}

// Sums and comparisons are worked out exactly, however the steps were rearranged; only a number that leaves an expression has to fit in 64 bits.
#[test]
fn sums_and_comparisons_are_exact() {
    let story = |condition: &str| format!("int[0, 2000000000] 캡 = 2000000000; start 메가톤; stage 메가톤 {{}} ending 끝; assert 맞음 invariably({condition});");
    let conditions = ["캡 * 캡 * 2 > -(캡 * 캡)", "캡 * 캡 * 2 + 2000000000 * 1000000000 > 2000000000 * 1000000000", "캡 * 캡 * 2 + 2000000000 * 1000000000 > 0"];
    for condition in conditions {
        assert_eq!(messages(&story(condition)), Vec::<String>::new(), "{condition}");
    }

    let printed = r#"int[0, 2000000000] 캡 = 2000000000; start 메가톤; stage 메가톤 {} ending 끝 { print($"{캡 * 캡 * 3}"); }"#;
    assert!(has(&messages(printed), "number does not fit in 64 bits"), "{:?}", messages(printed));
}

// An ending that an assert names is still reported when no play reaches it: naming it does not ask about it.
#[test]
fn an_ending_named_in_an_assert_is_still_reported() {
    let source = "start 메가톤; stage 메가톤 {} ending 불가능 when(false); fallback ending 보통; assert 금지 invariably(!ends(불가능) || false);";
    assert_eq!(messages(source), ["ending `불가능` is unreachable", "its condition never holds when a play from `start` ends"]);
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
    assert!(has(&messages(failing), "division by zero"), "{:?}", messages(failing));
    let assigned = failing.replace("ending 끝 when(떠남[고르기()]);", "stage 메가톤_끝 {} ending 끝; checkpoint 바꿈 { 떠남[고르기()] = false; }");
    assert!(has(&messages(&assigned), "division by zero"), "{:?}", messages(&assigned));

    let n = 20_000;
    let deep_enum = format!("enum 동료 {{ 도그미트 }} 동료 그대로(동료 x) {{ return x; }} bool 떠남[동료] = true; start 메가톤; stage 메가톤 {{}} ending 끝 when(떠남[{}도그미트{}]);", "그대로(".repeat(n), ")".repeat(n));
    assert_eq!(messages(&deep_enum), Vec::<String>::new());
    let deep_int = format!("int 그대로(int x) {{ return x; }} start 메가톤; stage 메가톤 {{}} ending 끝 when({}1{} == 1);", "그대로(".repeat(n), ")".repeat(n));
    assert_eq!(messages(&deep_int), Vec::<String>::new());

    // Each function passes on what the next one gives, so the chain goes through the bodies.
    let chain: String = (0..n).map(|i| format!("동료 고리_{i}() {{ return 그대로(고리_{}()); }} ", i + 1)).collect();
    let deep_calls = format!("enum 동료 {{ 도그미트 }} 동료 그대로(동료 x) {{ return x; }} {chain}동료 고리_{n}() {{ return 도그미트; }} start 메가톤; stage 메가톤 {{}} ending 끝 when(고리_0() == 도그미트);");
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

// Endings have no order: two that match one end state are an error with its trace, and a fallback ending that nothing needs is unreachable.
// `ends` asks how plays end, and `fires` with a claim what comes right after a rule fires; both need a claim around them.
#[test]
fn ends_and_fires_ask_about_the_state() {
    let story = |claim: &str| format!("int[0, 3] 캡 = 0; bool 처형 = false; start 메가톤; stage 메가톤 {{ rule 약탈 when(캡 < 3) {{ 캡 += 1; }} rule 쏘기 when(!처형) {{ 처형 = true; }} }} ending 끝 when(캡 == 3); assert 확인 {claim};");
    for claim in [
        "invariably(!ends(끝) || 캡 == 3)",
        "invariably(!ends || 캡 == 3)",
        "inevitably(ends(끝))",
        "!invariably(!ends(끝) || !처형) && possibly(!처형)",
        "possibly(fires(쏘기, possibly(ends(끝))))",
        "!possibly(fires(쏘기, !possibly(ends(끝))))",
        "invariably(possibly(캡 == 3))",
        "!possibly(fires(쏘기, !처형))",
    ] {
        let found = messages(&story(claim));
        assert!(found.is_empty(), "{claim}: {found:?}");
    }

    let failed = run(&story("invariably(!ends(끝) || !처형)")).0;
    let notes = &failed.iter().find(|d| d.message == "assert `확인` failed").expect("failed").notes;
    assert_eq!(notes[0], "`invariably` is broken");
    assert!(notes[1].contains("메가톤.쏘기"), "{notes:?}");

    assert_eq!(messages(&story("ends(끝)")), ["this asks about the state it is asked in, so it needs a claim around it"]);
    assert_eq!(messages(&story("possibly(fires(쏘기)) && fires(쏘기, true)")), ["this asks about the state it is asked in, so it needs a claim around it"]);
    assert_eq!(messages(&story("possibly(fires(쏘기, true, true))")), ["`fires` takes 1 or 2 arguments, got 3"]);
    assert_eq!(messages(&story("possibly(fires(캡 + 1, true))")), ["expected the name of a rule"]);
    assert_eq!(messages(&story("possibly(fires(쏘기(), true))")), ["a rule is not called: one instance of it is written with `[ ]`"]);
    assert_eq!(messages(&story("possibly(ends(없음))")), ["unknown ending `없음`"]);
    assert_eq!(messages(&story("possibly(ends(끝)) && invariably(처형 || !ends(끝[1]))")), ["an ending takes no arguments"]);
}

// A const keeps the value of its line, a value handed to a function is the one kept, and a binder hides no name around it.
#[test]
fn values_of_a_function_keep_their_place() {
    let story = |functions: &str, claim: &str| format!("{functions} start 곳; stage 곳 {{ }} ending 끝; assert 확인 invariably({claim});");
    assert_eq!(messages(&story("int 처음() { int x = 1; const int 보관 = x; x = 2; return 보관; }", "처음() == 1")), Vec::<String>::new());
    assert_eq!(messages(&story("int 두_배(int n) { return n * 2; } int 보상() { int x = 5; return 두_배(x); }", "보상() == 10")), Vec::<String>::new());
    assert_eq!(messages(&story("int 처음() { int x = 1; const int 보관 = x; 보관 = 2; return 보관; }", "처음() == 1")), ["`보관` is a const and cannot be changed"]);
    assert_eq!(messages(&story("int 처음() { const int 보관 = 1; 보관 = 2; return 보관; }", "처음() == 1")), ["`보관` is a const and cannot be changed"]);
    assert_eq!(messages(&story("int 처음(int n) { n = 2; return n; }", "처음(1) == 1")), ["`n` is a parameter and cannot be changed"]);
    let binder = "enum 동료 { 도그미트, 포크스 } bool 도움[동료] = false; start 곳; stage 곳 { rule 돕기[동료 x] limit(1) { foreach (동료 x) { 도움[x] = true; } } } fallback ending 끝; assert 읽음 invariably(도움[도그미트] || true);";
    assert_eq!(messages(binder), ["name `x` is declared twice"]);
}

// A const table cannot change, arguments are worked out at the call, and a nested condition fails only where its answer matters.
#[test]
fn values_and_arguments_hold_what_they_say() {
    let table = "enum 물건 { 사과 } const int 값[물건] = 3; start 가게; stage 가게 { rule 할인 limit(1) { 값[사과] = 1; } } ending 끝; assert 그대로 invariably(값[사과] == 3);";
    assert_eq!(messages(table), ["`값` is a const and cannot be changed"]);
    assert_eq!(messages(&table.replace("값[사과] = 1;", "값[사과] += 1;")), ["`값` is a const and cannot be changed"]);
    assert_eq!(messages("enum 사람 { 갑 } bool 끝남 = false; start 곳; stage 곳 { rule 가기 limit(1) { int x = 0; x[갑] = 1; 끝남 = true; } } ending 끝 when(끝남); fallback ending 그_외;")[0], "`x` is a value of its block and takes no arguments");

    // A value of a function that changes, used as an index, is worked out once.
    let index = "enum 사람 { 갑, 을 } bool 준비[사람] = true; bool 다_됨() { 사람 누구 = 갑; 누구 = 을; return 준비[누구]; } start 집; stage 집 { rule 바꾸기 limit(1) { 준비[을] = false; } } ending 끝 when(!다_됨()); fallback ending 그_외;";
    assert_eq!(messages(index), ["ending `그_외` is unreachable", "every play from `start` that ends matches another ending"]);

    // An argument that the function never reads is worked out all the same.
    let unread = "bool 받기(bool 안_씀) { return true; } int 답(int 안_씀) { return 42; } int[0, 1] 사람 = 0; start 집; stage 집 {} ending 끝;";
    assert_eq!(messages(&format!("{unread} assert 가 invariably(받기(ends(없음)));")), ["unknown ending `없음`"]);
    assert!(messages(&format!("{unread} assert 나 invariably(답(1 / 사람) == 42);")).contains(&"division by zero".to_string()));

    // The condition after a firing is asked where the firing leads, and a state only a checkpoint reaches does not count.
    assert_eq!(messages("int[0, 1] 사람 = 0; start 홀; stage 홀 { rule 도착 when(사람 == 0) { 사람 = 1; } } ending 끝; assert 안전 possibly(fires(도착, 1 / 사람 == 1));"), Vec::<String>::new());
    assert_eq!(messages("int[0, 1] 사람 = 1; start 홀; stage 홀 {} checkpoint 빈 { 사람 = 0; } ending 끝; assert 안전 inevitably(1 / 사람 == 1);"), Vec::<String>::new());

    // A constant of one used module and a variable of another of the same name are ambiguous.
    let cast = "export enum 사람 { 앤, 밥 }\nexport const bool 준비[사람] = { [앤] = true, [밥] = false };";
    let main = "import 출연;\nimport 파티;\nstart 집;\nstage 집 {}\nending 끝;\nassert 이상 invariably(앤 == 밥 && 준비[앤]);";
    assert_eq!(file_messages(&[("main.tap", main), ("출연.tap", cast), ("파티.tap", "import 출연;\nexport 사람 앤 = 밥;")])[0], "`앤` is exported by both `출연` and `파티`");

    // Modules of one name in other folders are told apart by their path.
    let (_, model) = load_files(&[("main.tap", "import 동.준비;\nimport 서.준비;\nstart 집;\nstage 집 {}\nending 끝;"), ("동/준비.tap", "checkpoint 시험 { }"), ("서/준비.tap", "checkpoint 시험 { }")]);
    let names: Vec<String> = model.unwrap().unwrap().checkpoints.iter().map(|checkpoint| checkpoint.name.clone()).collect();
    assert_eq!(names, ["start", "동.준비.시험", "서.준비.시험"]);

    // A hint names the function it is about.
    let (diagnostics, _) = run("import math; int[0, 9] 캡 = math.max(1); start 곳; stage 곳 {} ending 끝;");
    assert_eq!(diagnostics[0].notes[0], "write `math.max(a, b)`; for one value per constant, write `fold.max(T x, a[x])`");
}

// What the fifth review found: kept values, retries, threads, picked instances, endings, labels and refinement.
#[test]
fn kept_values_and_claims_hold_up() {
    // A value kept for an argument leaves the sum around the call alone, and one past 64 bits fails.
    assert_eq!(messages("int 두_배(int x) { return x + x; } start 곳; stage 곳 {} ending 끝; assert 가 invariably(10 + 두_배(2 * 3) == 22);"), Vec::<String>::new());
    assert!(messages("int 크게() { int x = 2000000000 * 2000000000; x += x; x += x; return 0; } start 곳; stage 곳 {} ending 끝 when(크게() == 0);").contains(&"number does not fit in 64 bits".to_string()));

    // An argument worked out between rounds gives its places back, so the next round finds it.
    assert_eq!(messages("enum T { 가, 나 } bool 됨[T] = true; T 열쇠() { T t = 가; return t; } bool 확인() { int n = 0; return 됨[열쇠()]; } start 곳; stage 곳 {} ending 끝 when(확인());"), Vec::<String>::new());

    // The faults of a nested condition are the same with any number of threads.
    let faults = "int[0, 1] n = 0; start 곳; stage 곳 { rule 가기 when(n == 0) { n = 1; } } ending 끝; assert 가 inevitably(1 / n > 0 && 1 / (1 - n) > 0);";
    let threaded = model(faults).1.unwrap();
    let found = |threads: usize| check::check(&threaded, threads, search::STATE_LIMIT, false).0.iter().map(|d| (d.message.clone(), d.span.clone())).collect::<Vec<_>>();
    assert_eq!(found(1), found(4));

    // An instance picked by the state is the only one looked at.
    let picked = "enum T { 가, 나 } T 고름 = 가; int[0, 1] n = 1; start 곳; stage 곳 { rule 가기[T x] { if (x == 나) { n = 0; } stage = 끝_곳; } } stage 끝_곳 {} ending 끝; assert 가 possibly(fires(가기[고름], 1 / n > 0));";
    assert_eq!(messages(picked), Vec::<String>::new());
    assert!(messages(&picked.replace("T 고름 = 가;", "T 고름 = 나;")).contains(&"division by zero".to_string()));

    // Every ending is worked out: a fault after two that match is found too.
    let endings = "int[0, 1] n = 0; start 곳; stage 곳 {} ending 가 when(true); ending 나 when(true); ending 다 when(1 / n > 0);";
    let found = messages(endings);
    assert!(found.contains(&"endings `가` and `나` both match".to_string()) && found.contains(&"division by zero".to_string()), "{found:?}");

    // Same names of one kind in modules of one name in other folders are told apart by their paths.
    let main = "import 동.상태;\nimport 서.상태;\nstart 곳;\nstage 곳 {}\nending 끝;\nassert 가 invariably(동.상태.x || 서.상태.x == 0);";
    let (_, loaded) = load_files(&[("main.tap", main), ("동/상태.tap", "export bool x = false;\nassert 바뀜 invariably(!x);"), ("서/상태.tap", "export int[0, 1] x = 0;\nassert 바뀜 invariably(x == 0);")]);
    let names: Vec<String> = loaded.unwrap().unwrap().asserts.iter().map(|assert| assert.name.clone()).collect();
    assert_eq!(names, ["동.상태.바뀜", "서.상태.바뀜", "가"]);
    assert!(crate::parse::is_reserved("print") && crate::parse::is_reserved("int") && crate::parse::is_reserved("stage") && !crate::parse::is_reserved("abs"));

    // A claim about one rule brings back only the counter of that rule.
    let rules: String = (0..30).map(|i| format!("rule r{i} limit(1) {{ }} ")).collect();
    // With every counter the story has 2^30 states, so it is checked only the usual way.
    let counted = model(&format!("start 곳; stage 곳 {{ {rules}rule 떠나기 {{ stage = 끝_곳; }} }} stage 끝_곳 {{ }} ending 끝; assert 가 possibly(fires(r0));")).1.unwrap();
    let (diagnostics, summary) = check::check(&counted, 4, search::STATE_LIMIT, false);
    assert!(diagnostics.is_empty() && summary.states < 10, "{diagnostics:?} {}", summary.states);

    // Nested calls that pick a constant by the state work each argument out once.
    let nested = format!("enum T {{ 가, 나, 다 }} T 고름 = 가; T 다음(T x) {{ if (x == 가) {{ return 나; }} return 다; }} bool 켜짐[T] = true; start 곳; stage 곳 {{ rule 가기 limit(1) {{ 고름 = 나; }} }} ending 끝 when(켜짐[{}고름{}]); fallback ending 그_외;", "다음(".repeat(40), ")".repeat(40));
    assert_eq!(messages(&nested), ["ending `그_외` is unreachable", "every play from `start` that ends matches another ending"]);
}

// A claim inside a condition fails only where the condition reads it: `||` and `&&` that do not get to it leave it alone.
#[test]
fn a_failing_claim_shows_only_where_it_is_read() {
    let story = |claim: &str| messages(&format!("int[0, 1] n = 0; start 곳; stage 곳 {{ rule 가기 when(n == 0) {{ n = 1; }} }} ending 끝; assert 가 {claim};"));
    assert_eq!(story("invariably(true || possibly(1 / n > 0))"), Vec::<String>::new());
    assert_eq!(story("invariably(stage != 곳 || n == 1 || possibly(1 / n > 0))"), Vec::<String>::new());
    // Some play gets to where it holds, so where it fails does not matter.
    assert_eq!(story("possibly(possibly(1 / n > 0))"), Vec::<String>::new());
    // Read where it cannot be worked out, it shows the fault inside it, where that is written.
    let (diagnostics, _) = run("int[0, 1] n = 0; start 곳; stage 곳 {} ending 끝; assert 가 invariably(false || possibly(1 / n > 0));");
    let fault = diagnostics.iter().find(|d| d.message == "division by zero").expect("not shown");
    assert_eq!(fault.span.start, "int[0, 1] n = 0; start 곳; stage 곳 {} ending 끝; assert 가 invariably(false || possibly(".len());
}

#[test]
fn two_endings_that_match_together_are_an_error() {
    let source = "bool 고름 = false; start 메가톤; stage 메가톤 { optional rule 고르기 { 고름 = true; } } ending 예 when(고름); ending 아니오 when(!고름); fallback ending 그_밖;";
    let (diagnostics, _) = run(source);
    let found: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(found, ["ending `그_밖` is unreachable", "every play from `start` that ends matches another ending"]);
    let (diagnostics, _) = run(&source.replace("ending 아니오 when(!고름);", "ending 아니오 when(true);"));
    let overlap = diagnostics.iter().find(|d| d.message == "endings `예` and `아니오` both match").expect("no overlap");
    assert!(overlap.notes[0].starts_with("trace: start `메가톤` -> 메가톤.고르기"), "{:?}", overlap.notes);
    assert_eq!(messages(&source.replace("fallback ending 그_밖;", "fallback ending 그_밖 when(true);")), ["a fallback ending takes no condition"]);
    // Each pair is reported, also two that share their second ending.
    let three = "bool 고름 = false; start 메가톤; stage 메가톤 { optional rule 고르기 { 고름 = true; } } ending 예 when(고름); ending 늘 when(!고름); ending 또 when(true);";
    assert_eq!(messages(three), ["endings `예` and `또` both match", "endings `늘` and `또` both match"]);
    assert_eq!(messages(&format!("{source} fallback ending 또;"))[0], "a story has one fallback ending");
}

// Of the instances of a rule that fail the same way, the one met first gives the shortest trace.
#[test]
fn a_fault_shows_its_shortest_trace() {
    let source = "enum 동료 { 도그미트, 파우더 } 동료 곁 = 파우더; int[0, 1] 캡 = 0;
        start 메가톤; stage 메가톤 { rule 쓰기[동료 x] when(곁 == x) { 캡 -= 1; } rule 바꾸기 when(곁 == 파우더) { 곁 = 도그미트; } } ending 끝;";
    let (diagnostics, _) = run(source);
    assert!(diagnostics.iter().any(|d| d.notes.iter().any(|note| note == "trace: start `메가톤` -> 메가톤.쓰기[파우더]")), "{diagnostics:?}");
}

// An earlier ending that could not be worked out is reported, and the later one is not said to lose to itself.
#[test]
fn an_ending_does_not_win_over_itself() {
    let source = "int[0, 1] 캡 = 0; start 메가톤; stage 메가톤 {} ending 고장 when(1 / 캡 > 0); fallback ending 끝;";
    let (diagnostics, _) = run(source);
    assert!(!diagnostics.iter().any(|d| d.message.contains("matches first")), "{diagnostics:?}");
}

// A fold reads its body inside its own brackets, and one without a body says so.
#[test]
fn a_fold_has_its_body_in_its_brackets() {
    assert_eq!(verdict("fold.sum(상점 x, 값[x] + 1) == 17"), Ok(true));
    assert_eq!(verdict("fold.sum(상점 x, 값[x]) + 1 == 15"), Ok(true));
    assert_eq!(verdict("fold.sum(상점 x) 값[x] == 14").unwrap_err(), ["the body of a fold goes inside its brackets, after a comma"]);
}

// `limit` counts each instance on its own, `total` all of them together.
#[test]
fn total_counts_every_instance_together() {
    let story = |clauses: &str, claim: &str| {
        format!("enum 동료 {{ 도그미트, 포크스, 카론 }} int[0, 9] 고용[동료] = 0; start 메가톤;
            stage 메가톤 {{ rule 고용하기[동료 x] {clauses} {{ 고용[x] += 1; }} }} ending 끝; assert 고용_수 {claim};")
    };
    let holds = |clauses: &str, claim: &str| messages(&story(clauses, claim)).is_empty();
    assert!(holds("total(1)", "invariably(fold.sum(동료 x, 고용[x]) <= 1) && possibly(fold.sum(동료 x, 고용[x]) == 1)"));
    assert!(holds("limit(1)", "possibly(fold.sum(동료 x, 고용[x]) == 3)"));
    assert!(holds("limit(2) total(3)", "invariably(fold.sum(동료 x, 고용[x]) <= 3) && possibly(고용[도그미트] == 2) && !possibly(고용[포크스] == 3)"));
    assert!(!holds("total(1)", "possibly(fold.sum(동료 x, 고용[x]) == 2)"));
    assert!(messages(&story("when(true) total(1)", "invariably(true)")).iter().any(|m| m == "`total` stands before `when`"));
    let optional = story("total(1)", "invariably(true)").replace("rule 고용하기", "optional rule 고용하기");
    assert!(messages(&optional).iter().any(|m| m == "an `optional rule` is decided once and takes no `total`"));
}

// `inevitably` holds only if no play ends, or goes around forever, before the condition; a limit that ends the loop counts.
#[test]
fn inevitably_asks_every_play() {
    let notes = |rules: &str, claim: &str| {
        let source = format!("bool 밖 = false; bool 빚 = false; start 방; stage 방 {{ {rules} fallback rule 나가기 {{ 밖 = true; stage = 바깥; }} }} stage 바깥 {{}} ending 탈출; assert 확인 {claim};");
        let (diagnostics, _) = run(&source);
        diagnostics.into_iter().find(|d| d.message == "assert `확인` failed").map(|d| d.notes)
    };
    assert_eq!(notes("rule 기다리기 limit(3) {}", "inevitably(밖)"), None);
    assert_eq!(notes("", "invariably(!밖 || inevitably(stage == 바깥)) && inevitably(밖)"), None);
    let around = notes("rule 기다리기 {}", "inevitably(밖)").unwrap();
    assert_eq!(around[..2], ["`inevitably` is broken: this play comes back to a state it was in, in everything the story still reads, so it can go around forever without it", "trace: start `방` -> 방.기다리기"]);
    let ends = notes("rule 멈추기 { stage = 바깥; }", "inevitably(밖)").unwrap();
    assert_eq!(ends[..2], ["`inevitably` is broken: this play ends without it", "trace: start `방` -> 방.멈추기"]);
    assert_eq!(messages("bool 밖 = false; start 방; stage 방 {} ending 끝; assert 확인 invariably(inevitably(possibly(밖)));"), ["assert `확인` failed"]);

    // Inside `invariably`, the trace goes to where it breaks, and a note shows how a play goes on from there without the condition.
    let inside = notes("rule 빚지기 when(!빚) { 빚 = true; } rule 놀기 when(빚) { }", "invariably(!빚 || inevitably(밖))").unwrap();
    assert!(inside.iter().any(|note| note == "and then, without the condition of `inevitably`, around forever: 방.놀기"), "{inside:?}");
}

// Two comparisons in a row are an error unless one of them is in brackets.
#[test]
fn comparisons_do_not_chain() {
    let story = |condition: &str| messages(&format!("int[0, 9] 캡 = 0; bool 문 = true; start 메가톤; stage 메가톤 {{}} ending 끝 when({condition});"));
    for condition in ["0 <= 캡 <= 10", "문 == 문 == 문", "캡 < 3 == 문", "문 == 캡 < 3"] {
        assert_eq!(story(condition), ["comparisons do not chain"], "{condition}");
    }

    assert!(story("(문 == 문) == 문 && 문 == (캡 < 3) && 0 <= 캡 && 캡 <= 10").is_empty());
}

// A `fallback optional rule` is offered only when no ordinary rule applies, and can be declined there.
#[test]
fn a_fallback_rule_can_be_optional() {
    let source = "bool 일함 = false; bool 받음 = false; start 메가톤;
        stage 메가톤 { rule 일하기 when(!일함) { 일함 = true; } fallback optional rule 제안 { 받음 = true; } }
        ending 받고_끝 when(받음); fallback ending 거절하고_끝;
        assert 먼저_일한다 invariably(!받음 || 일함) && possibly(ends(받고_끝)) && possibly(ends(거절하고_끝));";
    assert_eq!(messages(source), Vec::<String>::new());
    assert_eq!(messages(&source.replace("fallback optional rule", "optional fallback rule")), ["`fallback` stands before `optional`"]);
    assert_eq!(messages(&source.replace("rule 제안 {", "rule 제안 limit(1) {")), ["an `optional rule` is decided once and takes no `limit`"]);
}

// What a claim names is checked as it is read, and a `foreach` whose block returns is a return: every enum has a constant.
#[test]
fn claim_targets_and_foreach_returns() {
    let story = |more: &str| messages(&format!("enum 동료 {{ 도그미트 }} bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별[동료 x] when(!떠남) {{ 떠남 = true; }} }} ending 끝 when(떠남); {more}"));
    assert_eq!(story("assert 가 possibly(ends(끝[도그미트]));"), ["an ending takes no arguments"]);
    assert_eq!(story("assert 가 possibly(ends(끝(도그미트)));"), ["an ending takes no arguments"]);
    assert_eq!(story("assert 가 possibly(fires(이별(도그미트)));"), ["a rule is not called: one instance of it is written with `[ ]`"]);
    assert_eq!(story("assert 가 possibly(fires(이별[도그미트])) && possibly(fires(이별));"), Vec::<String>::new());
    assert_eq!(story("int 첫째() { foreach (동료 x) { return 1; } } assert 가 invariably(첫째() == 1);"), Vec::<String>::new());
    assert_eq!(story("int 첫째() { foreach (동료 x) { if (떠남) { return 1; } } } assert 가 invariably(첫째() == 1);"), ["function `첫째` can end without a `return`"]);
}

// What the review of the 0.6 grammar found: each is read by its own grammar now.
#[test]
fn reserved_values_brackets_and_qualified_rules() {
    let story = |more: &str| messages(&format!("enum 동료 {{ 도그미트 }} bool 떠남 = false; start 메가톤; stage 메가톤 {{ rule 이별 when(!떠남) {{ 떠남 = true; }} }} ending 끝 when(떠남); {more}"));
    assert_eq!(story("ending true;"), ["`true` is a keyword and cannot be a name"]);
    assert_eq!(story("checkpoint 시작 { foreach [동료 x) { 떠남 = true; } }"), ["expected `(`, found `[`"]);
    assert_eq!(story("assert 가 invariably(떠남 == true || !떠남);"), Vec::<String>::new());
    assert_eq!(story("stage 볼트 { rule 돕기(동료 x) { } }"), ["the instances of a rule go in `[ ]`"]);
    let (diagnostics, _) = run("int[0, 3] 캡 = 0; bool 문 = false; start 메가톤; stage 메가톤 {} ending 끝 when(!캡 == 0 || 문);");
    assert_eq!(diagnostics[0].notes, ["`!` applies before a comparison: write `!(a == b)`, and join comparisons with `&&`"]);

    // A stage and a module of one name: the module is meant where the stage has no such rule.
    let main = "import 메가톤;\nstart 메가톤;\nstage 메가톤 { rule 쉬기 limit(1) { } }\nending 끝;\nassert 쉼 possibly(fires(메가톤.쉬기)) && possibly(fires(메가톤.볼트.자기));";
    let module = |rule: &str| format!("export stage 볼트 {{ rule {rule} limit(1) {{ }} }}");
    let files = |main: &str, rule: &str| file_messages(&[("main.tap", main), ("메가톤.tap", module(rule).as_str())]);
    // The stage `볼트` is never reached, so only the assert fails: both names were found.
    assert_eq!(files(&main.replace("메가톤.볼트.자기", "메가톤.자기"), "자기"), ["assert `쉼` failed", "rule `볼트.자기` never fires"]);
    let ambiguous = main.replace(" && possibly(fires(메가톤.볼트.자기))", "");
    assert_eq!(files(&ambiguous, "쉬기"), ["`메가톤` is both a stage and a module with the rule `쉬기`"]);
}

// The folds live in the built-in module `fold`, so their names are free for anything else.
#[test]
fn folds_come_from_their_module() {
    let story = "enum 동료 { 도그미트 } int[0, 3] sum = 1; bool all = true; start 메가톤; stage 메가톤 {} ending 끝 when(all && fold.all(동료 x, sum == 1));";
    assert_eq!(messages(story), Vec::<String>::new());
    let path = Folder::new();
    std::fs::write(path.join("main.tap"), story).unwrap();
    let errors = load(&path.join("main.tap"), &mut SourceMap::default()).unwrap_err();
    assert_eq!(errors.iter().map(|e| e.message.as_str()).collect::<Vec<_>>(), ["`fold` is not imported in this file"]);
    assert_eq!(messages(&story.replace("fold.all", "fold.every")), ["expected `all`, `any`, `count`, `sum`, `min` or `max`, found `every`"]);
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
        let source = format!("import math; int[0, 9] 캡 = 3; start 메가톤; stage 메가톤 {{}} ending 끝 when({condition}); fallback ending 아님;");
        let (diagnostics, summary) = run(&source);
        assert_eq!(summary.map(|summary| summary.reached), Some(vec!["끝".to_string()]), "{condition}: {diagnostics:?}");
    }

    let story = |condition: &str| messages(&format!("import math; int[0, 9] 캡 = 0; start 메가톤; stage 메가톤 {{}} ending 끝 when({condition}); fallback ending 아님;"));
    assert!(story("math.divide_and_round_up(3, 캡) == 0")[0].starts_with("division by zero"));
    assert_eq!(story("math.wrap(1, 5, 2) == 1"), ["`math.wrap` has its low bound above its high bound"]);
    assert_eq!(story("math.sign(1, 2) == 1"), ["this function takes 1 argument(s), got 2"]);
}

// A value of a block written without `const` can change in the statements after it, in a rule, a checkpoint and an ending.
#[test]
fn a_value_of_a_block_can_change() {
    let source = "enum 동료 { 도그미트, 포크스 } int[0, 20] 캡 = 0; bool 떠남[동료] = false; start 메가톤;
        stage 메가톤 { rule 세기 limit(1) { int 합 = 1; foreach (동료 x) { if (!떠남[x]) { 합 += 2; } } 합 *= 2; 캡 = 합; } }
        ending 끝 when(캡 == 10) { int 보임 = 캡; 보임 -= 1; print($\"{보임}\"); }
        fallback ending 그_외;";
    let (diagnostics, summary) = run(source);
    assert!(diagnostics.iter().all(|d| d.level != Level::Error || d.message.contains("unreachable")), "{diagnostics:?}");
    let summary = summary.unwrap();
    assert_eq!(summary.reached, ["끝"]);
    assert_eq!(summary.prints, [vec!["9".to_string()]]);
    // Both places that change it are named.
    assert_eq!(messages(&source.replace("int 합 = 1;", "const int 합 = 1;")), ["`합` is a const and cannot be changed", "`합` is a const and cannot be changed"]);
    assert_eq!(messages(&source.replace("int 합 = 1;", "int[0, 9] 합 = 1;")), ["a value in a block has no range"]);
    assert_eq!(messages(&source.replace("합 *= 2;", "합 = true;")), ["`true` is a bool, not an int"]);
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
    assert!(diagnostics.iter().all(|d| d.level != Level::Error || d.message.contains("unreachable")), "{diagnostics:?}");
    assert_eq!(summary.unwrap().reached, ["끝"]);
    assert_eq!(messages(&source.replace("bool 찾음 = false;", "const bool 찾음 = false;")), ["`찾음` is a const and cannot be changed"]);
    assert_eq!(messages(&source.replace("값_하나 *= 2;", "값_하나 = true;")), ["`true` is a bool, not an int"]);
}

// Steps with kept values, positions, calls and nested sums, made from a list of the sums that are open, with skips that stay inside the sum they start in.
fn random_kept_steps(random: &mut run::Random, calls: bool) -> Vec<model::Op> {
    use model::Op;
    use syntax::Operator;

    let mut steps = Vec::new();
    // The skips and the places they can go to, for each sum that is open.
    let mut open: Vec<(Vec<usize>, Vec<usize>)> = vec![(Vec::new(), Vec::new())];
    let close = |steps: &mut Vec<Op>, random: &mut run::Random, (skips, mut places): (Vec<usize>, Vec<usize>)| {
        places.push(steps.len());
        for skip in skips {
            let later: Vec<usize> = places.iter().copied().filter(|&place| place > skip).collect();
            if let Op::SkipIf(_, to) = &mut steps[skip] {
                *to = later[random.below(later.len() as u64) as usize] as u32;
            }
        }
    };
    for _ in 0..random.below(24) {
        let level = open.last_mut().unwrap();
        level.1.push(steps.len());
        let (variable, n) = (random.below(3) as u32, random.below(3) as i64);
        let value = if n > 0 { Op::AddConstant(n) } else { Op::Add(1, variable) };
        match random.below(19) {
            0 => steps.push(Op::Constant(n > 0)),
            1 => steps.push(Op::Flip),
            2 => steps.push(Op::TestVariable(variable, Operator::Less, n)),
            3 => steps.extend([Op::Add(n, variable), Op::AddConstant(1), Op::Test(Operator::Greater, n)]),
            4 => steps.push(Op::AddConstant(n - 1)),
            5 => steps.push(Op::Add(1, variable)),
            6 => steps.extend([Op::Save, value, Op::Store(random.below(3) as u32), Op::Join(0)]),
            7 => steps.push(Op::Load(n - 1, random.below(3) as u32)),
            8 => steps.extend([Op::Save, value, Op::Index(0, 3), Op::Join(1)]),
            9 if calls => steps.extend([Op::Save, value, Op::Store(3), Op::Join(0), Op::Save, Op::Call(random.below(4) as u32, 3, 1), if n > 0 { Op::Count(0) } else { Op::Join(1) }]),
            10 => steps.push(Op::Test(Operator::Equal, n)),
            // Numbers at the edge of 64 bits, and a table read by a position.
            15 => steps.push(Op::AddConstant(if n > 0 { i64::MAX } else { i64::MIN + 1 })),
            16 => steps.extend([Op::Save, value, Op::Table(0), Op::Join(1)]),
            11 | 12 if open.len() < 3 => {
                steps.push(Op::Save);
                open.push((Vec::new(), Vec::new()));
            }
            13 | 14 if open.len() > 1 => {
                let level = open.pop().unwrap();
                close(&mut steps, random, level);
                steps.push([Op::Count(0), Op::Count(2), Op::Join(1), Op::Join(2)][random.below(4) as usize]);
            }
            _ => {
                open.last_mut().unwrap().0.push(steps.len());
                steps.push(Op::SkipIf(n > 0, 0));
            }
        }
    }

    while let Some(level) = open.pop() {
        let nested = !open.is_empty();
        close(&mut steps, random, level);
        if nested {
            steps.push(Op::Join(1));
        }
    }

    steps
}

#[test]
fn what_is_known_put_in_ends_the_same() {
    use model::{Code, Op};
    use std::sync::Arc;

    let pure = Arc::new(Code::new(vec![Op::Load(1, 0), Op::AddConstant(1)]));
    let reading = Arc::new(Code::new(vec![Op::Load(1, 0), Op::Add(1, 1), Op::Test(syntax::Operator::Greater, 1)]));
    let reads = |code: &Arc<Code>| code.steps.iter().any(|op| matches!(op, Op::Add(..) | Op::TestVariable(..) | Op::Stage(..) | Op::Index(..) | Op::Claim(_)));
    let cost = |code: &Arc<Code>| code.steps.len();
    let fits = |_: &Arc<Code>| false;
    let functions = crate::propagate::Functions { reads: &reads, cost: &cost, fits: &fits };
    let table: Arc<[i64]> = Arc::from([5, -3, 7]);
    let mut random = run::Random::new(11);
    let mut changed = 0;
    for _ in 0..100_000 {
        // Two more functions made at random, with skips, kept values and sums of their own, which read their value from place 0.
        let made: Vec<Arc<Code>> = (0..2).map(|_| {
            let mut made = Code::new(random_kept_steps(&mut random, false));
            made.tables = vec![table.clone()];
            Arc::new(made)
        }).collect();
        let steps = random_kept_steps(&mut random, true);
        let mut code = Code::new(steps.clone());
        code.calls = vec![pure.clone(), reading.clone(), made[0].clone(), made[1].clone()];
        code.tables = vec![table.clone()];
        let (mut calls, mut tables) = (code.calls.clone(), code.tables.clone());
        let Some((known, _)) = crate::propagate::propagate(&code, &mut calls, &mut tables, &functions) else {
            continue;
        };

        changed += 1;
        for state in (0..27).map(|i| [0, i % 2, i % 3, i / 3 % 3, i / 9]) {
            // What fails fails for the same reason, though at another step of the steps.
            let before = model::run::<i128>(&steps, code.links(), 0, &state).map_err(|(reason, _)| reason);
            let after = model::run::<i128>(&known, model::Links { calls: &calls, tables: &tables }, 0, &state).map_err(|(reason, _)| reason);
            assert_eq!(before, after, "{steps:?} became {known:?} in {state:?}, calling {:?} and {:?}", made[0].steps, made[1].steps);
        }
    }

    assert!(changed > 10_000, "{changed}");
}

// A table read by a value of the state is worked out once, callees first: each entry once, and only the part the indices that follow the state pick.
#[test]
fn tables_read_by_the_state_are_worked_out_once() {
    let through_const = "enum 열쇠 { 가, 나 } const int 기본 = 7; const 열쇠 고름 = 가; const int 값[열쇠] = 기본; const int 결과 = 값[고름]; start 메가톤; stage 메가톤 {} ending 끝 when(결과 == 7);";
    assert_eq!(messages(through_const), Vec::<String>::new());
    let n = 2000;
    let chain: String = (1..n).map(|i| format!("const int 표_{i}[열쇠] = 표_{}[고름]; ", i - 1)).collect();
    let deep = format!("enum 열쇠 {{ 가, 나 }} const 열쇠 고름 = 가; const int 표_0[열쇠] = 7; {chain}start 메가톤; stage 메가톤 {{}} ending 끝 when(표_{}[고름] == 7);", n - 1);
    assert_eq!(messages(&deep), Vec::<String>::new());
    let wide = format!("enum 비트 {{ 영, 일 }} 비트 고름 = 영; const int 값[{}] = 7; start 메가톤; stage 메가톤 {{ rule 바꾸기 limit(1) {{ 고름 = 일; }} }} ending 끝 when(값[고름, {}] == 7);", ["비트"; 40].join(", "), ["영"; 39].join(", "));
    assert_eq!(messages(&wide), Vec::<String>::new());
}

// A function is compiled once for any value of its parameters, so what it works out is checked against that.
#[test]
fn a_function_compiled_once_still_finds_overflow() {
    let rounds = (0..40).map(|i| format!("회{i}")).collect::<Vec<_>>().join(", ");
    let source = format!("enum 회차 {{ {rounds} }} int 제곱(int x) {{ int n = x; foreach (회차 r) {{ n *= n; }} return n; }} int[0, 2] 캡 = 2; start 메가톤; stage 메가톤 {{}} ending 끝 when(제곱(캡) == 0);");
    assert!(has(&messages(&source), "number does not fit in 64 bits"), "{:?}", messages(&source));
}

// Completion offers a parameter inside its function, a local const up to the end of its block, and the name a fold binds only inside its brackets.
#[test]
fn completion_offers_what_is_in_scope() {
    let source = "import fold; enum 동료 { 가 } int 함수(int 인자) { int 지역 = 인자; return 지역; } int sum(int 값) { return 값; } start 메가톤; stage 메가톤 {} ending 끝 when(fold.all(동료 묶음, true) && true);";
    let directory = Folder::new();
    std::fs::write(directory.join("main.tap"), source).unwrap();
    let mut map = SourceMap::default();
    let loaded = crate::load::load(&directory.join("main.tap"), &mut map, &crate::load::Disk).ok().unwrap();
    let index = crate::index::Index::new(&loaded);
    let base = map.files[0].base;
    let (tokens, _) = crate::lexer::tokenize(source, base);
    let seen = |marker: &str| {
        let offset = base + source.find(marker).unwrap();
        let scope = crate::lsp::Scope::new(&tokens, offset);
        let mut names: Vec<&str> = index.names.symbols.iter().filter(|s| matches!(s.kind, crate::names::SymbolKind::Parameter | crate::names::SymbolKind::Local) && scope.reaches(s)).map(|s| s.name.as_str()).collect();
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
