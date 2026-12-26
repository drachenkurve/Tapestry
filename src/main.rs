mod check;
mod diagnostic;
mod ground;
mod index;
mod lexer;
mod load;
mod lsp;
mod memory;
mod model;
mod names;
mod parse;
mod profile;
mod propagate;
mod report;
mod run;
mod search;
mod slim;
mod store;
mod syntax;
#[cfg(test)]
mod tests;

use std::io::{IsTerminal, Write};
use std::path::Path;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

use diagnostic::{Diagnostic, SourceMap};
use model::Model;

const USAGE: &str = "usage:
  tapestry [check] <file.tap> [--threads N] [--profile]
  tapestry run <file.tap> [--runs N] [--seed SEED] [--checkpoint NAME]
  tapestry play <file.tap> [--checkpoint NAME]
  tapestry lsp
  tapestry --help | --version";

struct Arguments {
    command: String,
    file: String,
    runs: usize,
    seed: Option<u64>,
    checkpoint: Option<String>,
    threads: usize,
    profile: bool,
}

fn parse_arguments(raw: &[String]) -> Result<Arguments, String> {
    let mut words = raw.iter();
    let first = words.next().ok_or(USAGE)?;
    let alone = |command: &str| Arguments {
        command: command.to_string(),
        file: String::new(),
        runs: 0,
        seed: None,
        checkpoint: None,
        threads: 0,
        profile: false,
    };

    if raw.iter().any(|word| word == "--help" || word == "-h") || first == "help" {
        return Ok(alone("help"));
    }

    if first == "--version" || first == "-V" {
        return Ok(alone("version"));
    }

    if first == "lsp" {
        return Ok(alone("lsp"));
    }

    let (command, file) = if ["check", "run", "play"].contains(&first.as_str()) {
        (first.clone(), words.next().ok_or(USAGE)?.clone())
    } else {
        ("check".to_string(), first.clone())
    };

    let mut arguments = Arguments {
        command,
        file,
        runs: 1000,
        seed: None,
        checkpoint: None,
        threads: search::default_threads(),
        profile: false,
    };
    while let Some(option) = words.next() {
        if option == "--profile" {
            arguments.profile = true;
            continue;
        }

        let value = words
            .next()
            .ok_or_else(|| format!("`{option}` needs a value"))?;
        let number = || {
            value
                .parse::<u64>()
                .map_err(|_| format!("`{option}` needs a number, got `{value}`"))
        };
        match option.as_str() {
            "--runs" => arguments.runs = number()? as usize,
            "--seed" => arguments.seed = Some(number()?),
            "--threads" => match number()? as usize {
                0 => return Err("`--threads` must be at least 1".to_string()),
                threads => arguments.threads = threads,
            },
            "--checkpoint" => arguments.checkpoint = Some(value.clone()),
            _ => return Err(format!("unknown option `{option}`\n{USAGE}")),
        }
    }

    Ok(arguments)
}

fn main() -> ExitCode {
    let raw: Result<Vec<String>, _> = std::env::args_os()
        .skip(1)
        .map(|word| word.into_string())
        .collect();
    let arguments = match raw
        .map_err(|word| format!("`{}` is not valid Unicode", word.display()))
        .and_then(|raw| parse_arguments(&raw))
    {
        Ok(a) => a,
        Err(message) => {
            complain(&format!("{message}\n"));
            return ExitCode::from(2);
        }
    };

    match arguments.command.as_str() {
        "help" => return print(&format!("{USAGE}\n")),
        "version" => return print(&format!("tapestry {}\n", env!("CARGO_PKG_VERSION"))),
        _ => {}
    }

    if arguments.command == "lsp" {
        if let Err(error) = lsp::serve() {
            complain(&format!("error: {error}\n"));
            return ExitCode::FAILURE;
        }

        return ExitCode::SUCCESS;
    }

    let started = Instant::now();
    let mut map = SourceMap::default();
    let model = match load(Path::new(&arguments.file), &mut map) {
        Ok(Some(model)) => model,
        Ok(None) if arguments.command == "check" => {
            return print("no `start` here, so only names and types were checked\n");
        }
        Ok(None) => {
            complain(&format!(
                "error: `{}` has no `start <stage>;`, so there is no story to play\n",
                arguments.file
            ));
            return ExitCode::FAILURE;
        }
        Err(diagnostics) => {
            report(&diagnostics, &map);
            return ExitCode::FAILURE;
        }
    };

    if arguments.command == "check" {
        let loaded = started.elapsed();
        let loaded_peak = if arguments.profile {
            memory::peak()
        } else {
            None
        };
        // The second in which whoever watches was last told how far a long search is.
        let (watched, told) = (std::io::stderr().is_terminal(), AtomicU64::new(0));
        let tell = |states: usize| {
            let seconds = started.elapsed().as_secs();
            if watched && states > 0 && told.fetch_max(seconds, Ordering::Relaxed) < seconds {
                complain(&format!(
                    "\r{:<60}",
                    format!("searching: {states} states, {seconds} s")
                ));
            }

            false
        };
        let checked = check::check_until(
            &model,
            arguments.threads,
            search::STATE_LIMIT,
            arguments.profile,
            &tell,
        );
        let (diagnostics, summary) = checked.unwrap_or_else(|| unreachable!("nobody calls it off"));
        if told.load(Ordering::Relaxed) > 0 {
            complain(&format!("\r{:<60}\r", ""));
        }

        report(&diagnostics, &map);
        if let Some(profile) = &summary.profile {
            complain(&format!(
                "profile:\n{:8.2} s  reading the story, memory {} at most\n{profile}",
                loaded.as_secs_f64(),
                memory::megabytes(loaded_peak)
            ));
        }

        let counted: Vec<String> = summary
            .reached
            .iter()
            .zip(&summary.end_states)
            .map(|(name, count)| format!("{name} ({count})"))
            .collect();
        let reached = if counted.is_empty() {
            "none".to_string()
        } else {
            counted.join(", ")
        };
        let mut text = format!("{} states, endings reached: {reached}\n", summary.states);
        for (name, lines) in summary
            .reached
            .iter()
            .zip(&summary.prints)
            .filter(|(_, lines)| !lines.is_empty())
        {
            text += &format!("ending `{name}` prints:\n");
            lines.iter().for_each(|line| text += &format!("  {line}\n"));
        }

        let printed = print(&text);
        return if diagnostics.iter().any(Diagnostic::is_error) {
            ExitCode::FAILURE
        } else {
            printed
        };
    }

    let checkpoint = match &arguments.checkpoint {
        Some(name) => match model.checkpoints.iter().position(|s| s.name == *name) {
            Some(index) => index,
            None => {
                let known: Vec<String> = model
                    .checkpoints
                    .iter()
                    .map(|checkpoint| format!("`{}`", checkpoint.name))
                    .collect();
                complain(&format!(
                    "error: unknown checkpoint `{name}`; the checkpoints are {}\n",
                    known.join(", ")
                ));
                return ExitCode::from(2);
            }
        },
        None => 0,
    };

    match arguments.command.as_str() {
        "run" => {
            let seed = arguments.seed.unwrap_or_else(|| {
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_nanos() as u64)
            });
            match run::random(
                &model,
                checkpoint,
                arguments.runs,
                &mut run::Random::new(seed),
            ) {
                Ok(report) => return print(&format!("{report}seed: {seed}\n")),
                Err(message) => {
                    complain(&format!("error: {message}\nseed: {seed}\n"));
                    return ExitCode::FAILURE;
                }
            }
        }
        // `play`, the only command left.
        _ => {
            if let Err(error) = run::play(
                &model,
                checkpoint,
                &mut std::io::stdin().lock(),
                &mut std::io::stdout(),
            ) {
                complain(&format!("error: {error}\n"));
                return ExitCode::FAILURE;
            }
        }
    }

    ExitCode::SUCCESS
}

// A reader that stops early, such as `| head`, is not an error; a full disk is.
fn print(text: &str) -> ExitCode {
    let mut out = std::io::stdout().lock();
    match out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        Err(error) if error.kind() != std::io::ErrorKind::BrokenPipe => {
            complain(&format!("error: cannot write the output: {error}\n"));
            ExitCode::FAILURE
        }
        _ => ExitCode::SUCCESS,
    }
}

// `eprint!` panics when nobody can read the errors any more.
fn complain(text: &str) {
    let _ = std::io::stderr().write_all(text.as_bytes());
}

// Written at once: the errors have no buffer, so one write for each would wait on a slow reader every time.
fn report(diagnostics: &[Diagnostic], map: &SourceMap) {
    let text: String = diagnostics
        .iter()
        .map(|diagnostic| diagnostic.render(map))
        .collect();
    complain(&text);
}

// The search needs the other half of the memory.
fn load(path: &Path, map: &mut SourceMap) -> Result<Option<Model>, Vec<Diagnostic>> {
    let mut loaded = load::load(path, map, &load::Disk).map_err(|d| vec![d])?;
    // Names are only looked up in a story that was read whole.
    if !loaded.errors.is_empty() {
        return Err(std::mem::take(&mut loaded.errors));
    }

    let room = if cfg!(test) {
        64 << 20
    } else {
        memory::available() / 2
    };
    ground::ground(
        &loaded,
        &index::Index::new(&loaded),
        room,
        &AtomicBool::new(false),
    )
}
