# Tapestry

[한국어](README.ko-KR.md)

Based on Lane Thomas Holloway, [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455) (Ph.D. dissertation, The University of Texas at Austin, 2016) and Chris Martens, [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784) (AIIDE 2015).

Checks a game's story flow like a compiler: it explores every play and reports unreachable endings, dead ends, endless loops, broken invariants and out-of-range values, each with a shortest trace.

The model follows two research languages: Holloway's storyline checker (plot points, boolean plot objects, gates, checked with a model checker) and Martens' Ceptre (resources consumed and produced by rules, stages that end when nothing applies).

```
tapestry [check] story.tap
tapestry run story.tap [--runs N] [--seed SEED] [--scenario NAME]
tapestry play story.tap [--scenario NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
```

- `check`: exhaustive search over every play (default command).
- `run`: random plays, picking uniformly among the choices; prints how plays end and final value ranges.
- `play`: step through by hand; type a choice number, `u` to undo, `0` to quit.
- `dot`: the whole state graph for GraphViz; endings are double circles, dead ends red.
- `lsp`: language server over standard input and output, used by the editor extension.

## Example

Holloway's thesis (2016, section 6.1) found that two Fallout 3 quests, Tenpenny Tower and You Gotta Shoot 'em in the Head, share one character. Simplified:

```
flag 텐페니사망, 타워완료, 계약완료

start 텐페니타워

stage 텐페니타워 {
    rule 구울입주협상: not 텐페니사망, not 타워완료 -> 타워완료
    rule 텐페니처형: not 텐페니사망, not 계약완료 -> 텐페니사망, 계약완료
}

ending 둘다완료: 타워완료, 계약완료
```

```
$ tapestry tenpenny.tap
error: dead end: no rule applies and no ending matches
 --> tenpenny.tap:5:7
  |
5 | stage 텐페니타워 {
  |       ^^^^^^^^^^ play gets stuck in this stage
  = trace: start `텐페니타워` -> 텐페니타워.텐페니처형
  = state: stage `텐페니타워`, 텐페니사망 = true, 타워완료 = false, 계약완료 = true

4 states, endings reached: 둘다완료
```

Shooting Tenpenny first closes the peaceful branch of the tower quest.

## Language (`.tap`, UTF-8)

Names can be any Unicode identifier, Hangul included. `#` starts a comment.

Keywords are contextual: a word is a keyword only where the grammar expects one, so every keyword can also be a name.
The one rule to remember: a condition after `ending NAME:` must start on the same line; a line that starts with a declaration begins the next item.

```
include "companions.tap"                 # splice another file here, path relative to this file

type 동료 = 도그미트, 파우크스               # a finite set of constants

flag 텐페니사망, 타워완료, 계약완료           # booleans, start false
flag 떠남(동료)                            # one flag per constant
value 캡 0..30 = 5                        # integer with range and start value (default: min)
value 호감(동료) 0..2

define 친함(x: 동료): 호감(x) >= 2           # named condition with a parameter

start 메가톤                               # first stage of the main play

stage 메가톤 {
    rule 약탈 max 3: -> 캡 +3              # fires at most 3 times
    rule 돕기(x: 동료): not 떠남(x), 호감(x) < 2 -> 호감(x) +1
    rule 내보내기(x: 동료, y: 동료) max 1: x != y, 친함(y), not 떠남(x) -> 떠남(x), all(z: 동료) 호감(z) = 0
    fallback rule 출발: -> goto 텐페니타워   # only when no other rule of the stage applies
}

stage 텐페니타워 {
    rule 구울입주협상: not 텐페니사망, not 타워완료 -> 타워완료
    rule 텐페니처형: not 텐페니사망, not 계약완료 -> 텐페니사망, 계약완료
}

invariant 약탈하면_캡있음: fired(약탈) == 0 or 캡 >= 8

scenario 타워에서시작: goto 텐페니타워      # extra starting state, checked too

ending 둘다완료: 타워완료, 계약완료
ending 동료와함께: 타워완료 and any(x: 동료) 친함(x)
ending 그외:                               # no condition: always matches
```

`check` on this file reports `ending 동료와함께 is unreachable`: `텐페니처형` always fires before the play can end, so `둘다완료` or `그외` always matches first.
Endings are tried in order.

Declarations: `type`, `flag`, `value`, `define`, `start`, `stage`, `ending`, `invariant`, `scenario`, `include`.

Conditions:
- `flag`, `flag(arguments)`, `value OP n` with `== != >= <= > <`, a `define` name, `fired(rule) OP n`, `x == y` / `x != y` between parameters or constants.
- `not c`, `a, b` or `a and b`, `a or b`, `(c)`, `all(x: T) c`, `any(x: T) c`.

Effects: `flag` (set), `not flag` (clear), `value +n`, `value -n`, `value = n`, `goto stage`, `all(x: T) effect`.

Rules:
- `rule name(parameters) max N: condition -> effects`. Parameters are grounded over every constant of their type.
- `max N` lets a rule fire at most N times; `fired(name)` reads how often it fired (`fired(stage.name)` when the name is used in several stages).
- `fallback rule` fires only when no ordinary rule of its stage applies.

## Semantics

- A state is the current stage plus every flag, value and rule counter.
- From each state, every rule of the current stage whose condition holds is a possible player choice; if none holds, the fallback rules are the choices.
- When nothing applies, the play is over and the first ending whose condition holds is reached.
- An effect that would push a value outside its range is an error.
- Stages also serve as Holloway's atomic sections: only the current stage's rules can fire.
- Side-quest gates ("opens after A, closes after B") are conditions on flags or `fired`.

## Checks

- error: ending is unreachable from `start`
- error: dead end (nothing applies and no ending matches)
- error: endless loop (rules keep applying but no ending or dead end can be reached)
- error: invariant is violated
- error: value goes out of range
- error: names, types, argument counts, recursive definitions, include cycles
- warning: rule never fires

Scenarios are explored too: their dead ends, loops, invariant and range errors are reported with `trace: scenario <name>`, but only plays from `start` decide whether an ending is reachable.

## Editor support

`editors/vscode` holds a VS Code extension that runs `tapestry lsp`:

- name and type errors while typing; the full search on save
- go to definition, find references and rename across `include`d files
- outline, completion, hover
- highlighting that follows the contextual keywords

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.1.0.vsix
```

Put `target/release/tapestry` on `PATH`, or set `tapestry.serverPath`. In a folder, every `.tap` file that no other file includes is checked as its own story.
## License

[PolyForm Shield 1.0.0](LICENSE.md): free to use, change and share, including for commercial games; you may not offer a product that competes with Tapestry itself.
