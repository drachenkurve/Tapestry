use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::diagnostic::Level;

mod broken;
mod claims;
mod counters;
mod functions;
mod grammar;
mod modules;
mod naming;
mod numbers;
mod optimize;
mod play;
mod rules;
mod searches;
mod values;

// An empty folder of its own for a test, deleted at the end.
pub struct Folder(pub PathBuf);

impl Folder {
    pub fn new() -> Self {
        static MADE: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "tapestry-test-{}-{}",
            std::process::id(),
            MADE.fetch_add(1, Ordering::Relaxed)
        ));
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
    if text.contains("fold.") && !text.contains("import fold;") {
        format!("{text}\nimport fold;")
    } else {
        text.to_string()
    }
}

fn model(source: &str) -> (SourceMap, Result<Model, Vec<Diagnostic>>) {
    let directory = Folder::new();
    let path = directory.join("main.tap");
    std::fs::write(&path, with_fold(source)).unwrap();
    let mut map = SourceMap::default();
    let model = load(&path, &mut map)
        .and_then(|model| model.ok_or_else(|| vec![Diagnostic::error("no `start`", 0..0, "")]));
    (map, model)
}

fn run(source: &str) -> (Vec<Diagnostic>, Option<check::Summary>) {
    match model(source).1 {
        Ok(model) => {
            let (diagnostics, summary) = check::check(&model, 4, search::STATE_LIMIT, false);

            // Every test also checks that the abstraction changes nothing but the number of states searched.
            let (plain, plain_summary) = check::check_unmasked(&model);
            let headline = |list: &[Diagnostic]| {
                list.iter()
                    .filter(|d| !d.message.starts_with("rule counters multiply"))
                    .map(|d| (d.level, d.message.clone()))
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                headline(&diagnostics),
                headline(&plain),
                "abstraction changed the diagnostics"
            );
            assert_eq!(
                (&summary.reached, &summary.end_states),
                (&plain_summary.reached, &plain_summary.end_states),
                "abstraction changed the endings"
            );
            (diagnostics, Some(summary))
        }
        Err(diagnostics) => (diagnostics, None),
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
    let dead = diagnostics
        .iter()
        .find(|d| d.message.starts_with("dead end"))
        .expect("dead end not reported");
    dead.notes[0].clone()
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
        Ok(Some(model)) => check::check(&model, 4, search::STATE_LIMIT, false)
            .0
            .iter()
            .map(|d| d.message.clone())
            .collect(),
        Ok(None) => vec!["no start".to_string()],
        Err(errors) => errors.iter().map(|d| d.message.clone()).collect(),
    }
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
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.level == Level::Error && !d.message.contains("unreachable"))
        .collect();
    assert!(errors.is_empty(), "{condition}: {errors:?}");
    summary.unwrap().reached == ["참"]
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
            6 => format!(
                "part({}) - a > {} || odd()",
                ["p", "q", "r"][pick(3)],
                pick(3)
            ),
            12 => format!("math.clamp(a - b, -1, {}) != {}", pick(3), pick(2)),
            _ => format!("a + b <= {}", pick(5) + 1),
        }
    };

    let mut out = String::from(
        "import math;\nenum 상점 { p, q, r }\nint[0, 4] a = 0;\nclamp int[0, 4] b = 0;\nbool f = false;\nint k(int n) { return n * 2 - b; }\nbool over(int n) { return n > a + 1; }\nint part(상점 x) { if (x == p || b == 0) { return a; } const int left = 6 / b; foreach (상점 y) { if (y != x && left > a) { return left - 1; } } return left * 2; }\nbool odd() { if (f) { return b >= 1; } else if (a % 2 == 1) { return true; } return part(q) > 3; }\nstart s0;\n",
    );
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
            let mut head = format!(
                "    {kind}rule {name}{}",
                if parameter { "[상점 x]" } else { "" }
            );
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

    out += &format!(
        "ending e1 when({}) {{ print($\"{{a}} {{f}}\"); if (f) {{ print($\"{{b * 2}}\"); }} }}\nending e2 when({});\n",
        condition(&mut pick),
        condition(&mut pick)
    );
    if pick(2) == 0 {
        out += "ending e3;\n";
    }

    out += &format!("assert x1 invariably({});\n", condition(&mut pick));
    out += &format!("assert x2 possibly({});\n", condition(&mut pick));
    out += &format!(
        "assert x3 possibly(fires({})) || !possibly(ends(e1));\n",
        names[pick(names.len() as u64)]
    );
    out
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
