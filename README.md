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
- `run`: random plays, picking among the choices by rule `weight`; prints how plays end and final value ranges.
- `play`: step through by hand; type a choice number, `u` to undo, `0` to quit.
- `dot`: the whole state graph for GraphViz; endings are double circles, dead ends red.
- `lsp`: language server over standard input and output, used by the editor extension.

## Example

Holloway's thesis (2016, section 6.1) found that two Fallout 3 quests, Tenpenny Tower and You Gotta Shoot 'em in the Head, share one character. Simplified:

```
flag tenpenny_dead = false, tower_done = false, contract_done = false

start tenpenny_tower

stage tenpenny_tower {
    rule ghoul_negotiation: not tenpenny_dead, not tower_done -> tower_done
    rule shoot_tenpenny: not tenpenny_dead, not contract_done -> tenpenny_dead, contract_done
}

ending both_done: tower_done, contract_done
```

```
$ tapestry tenpenny.tap
error: dead end: no rule applies and no ending matches
 --> tenpenny.tap:5:7
  |
5 | stage tenpenny_tower {
  |       ^^^^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `tenpenny_tower` -> tenpenny_tower.shoot_tenpenny
  = state: stage `tenpenny_tower`, tenpenny_dead = true, tower_done = false, contract_done = true

4 states, endings reached: both_done
```

Shooting Tenpenny first closes the peaceful branch of the tower quest.

## Language (`.tap`, UTF-8)

Names can be any Unicode identifier, Hangul included. `#` starts a comment.

A tour of every feature:

```
include "companions.tap"                    # splice another file here, path relative to this file

type companion = dogmeat, fawkes            # a finite set of constants

number rent = 3                             # a named number
number cap_limit = 30

flag tenpenny_alive = true                  # every declaration needs a start value
flag tower_done = false, contract_done = false, in_debt = false
flag left(companion) = false                # one flag per constant
value caps 0..cap_limit = 5                 # integer with range and start value
value affinity(companion) 0..2 = 0 clamp    # stops at the bound instead of failing

define friendly(x: companion): affinity(x) >= 2

start megaton                               # first stage of the main play

stage megaton {
    rule scavenge max 3 weight 2: -> caps + 3                    # at most 3 times; twice as likely in `run`
    rule help(x: companion): not left(x), affinity(x) < 2 -> affinity(x) + 1
    rule send_away(x: companion, y: companion) max 1: x != y, friendly(y), not left(x) -> left(x), all(z: companion) affinity(z) = 0
    offer rule slaver_deal: -> caps + 5                          # accept or decline, once
    fallback rule pay_rent: -> if caps >= rent { caps - rent } else { in_debt }, goto tenpenny_tower
}

stage tenpenny_tower {
    rule ghoul_negotiation: tenpenny_alive, not tower_done -> tower_done
    rule shoot_tenpenny: tenpenny_alive, not contract_done -> not tenpenny_alive, contract_done
}

invariant debt_means_poor: not in_debt or caps < rent
invariant affinity_budget: sum(x: companion) affinity(x) <= 4

scenario rich_start: caps = 25, goto tenpenny_tower    # extra starting state, checked too

ending both_done: tower_done, contract_done
ending with_friends: tower_done, count(x: companion) friendly(x) >= 1
ending other:                               # no condition: always matches
```

`check` on this file reports `ending with_friends is unreachable`, with a hint: `shoot_tenpenny` always fires before the play can end, so `both_done` always matches first. Endings are tried in order.

### Keywords

Keywords are contextual: a word is a keyword only where the grammar expects one, so every keyword can also be a name.
The one rule to remember: a condition after `ending NAME:` must start on the same line; a line that starts with a declaration begins the next item.

| Keyword | Where | Meaning |
| --- | --- | --- |
| `type` | declaration | a finite set of constants |
| `flag` | declaration | a boolean, optionally one per constant |
| `value` | declaration | an integer with a range, optionally one per constant |
| `number` | declaration | a named constant number |
| `define` | declaration | a named condition, optionally with parameters |
| `start` | declaration | the first stage of the main play |
| `stage` | declaration | a group of rules; only the current stage's rules can fire |
| `ending` | declaration | an end of play, matched in order when nothing applies |
| `invariant` | declaration | a condition that must hold in every reachable state |
| `scenario` | declaration | an extra starting state, made by effects on the `start` state |
| `include` | declaration | splices another file in place |
| `rule` | stage body | a choice: condition `->` effects |
| `fallback` | before `rule` | fires only when no ordinary rule of the stage applies |
| `offer` | before `rule` | a choice the player can accept or decline, decided once |
| `max` | rule header | fires at most N times |
| `weight` | rule header | how likely `run` picks the rule (default 1) |
| `clamp` | after a value's start value | out-of-range results stop at the bound instead of failing |
| `true`, `false` | flag start value | start values of flags |
| `not`, `and`, `or` | condition | logic; `,` also means and |
| `all`, `any` | condition, before `(x: T)` | holds for every or some constant |
| `count` | number, before `(x: T)` | how many constants satisfy a condition |
| `sum` | number, before `(x: T)` | the sum of an indexed value |
| `fired` | number, before `(` | how often a rule with `max` or an `offer` fired |
| `stage` | condition, before `==` or `!=` | tests the current stage |
| `goto` | effect | moves to another stage |
| `if`, `else` | effect | applies one block or the other |

### Grammar

```
file        = { declaration } ;
declaration = "type" name "=" name { "," name }
            | "flag" flag { "," flag }
            | "value" name [ types ] numeric ".." numeric "=" numeric [ "clamp" ]
            | "number" name "=" numeric
            | "define" name [ parameters ] ":" condition
            | "start" name
            | "stage" name "{" { rule } "}"
            | "ending" name ":" [ condition ]
            | "invariant" name ":" condition
            | "scenario" name ":" effects
            | "include" quoted ;
flag        = name [ types ] "=" ( "true" | "false" ) ;
types       = "(" name { "," name } ")" ;
parameters  = "(" name ":" name { "," name ":" name } ")" ;
rule        = [ "fallback" | "offer" ] "rule" name [ parameters ]
              { "max" integer | "weight" integer } ":" [ condition ] "->" effects ;

condition   = conjunction { "or" conjunction } ;
conjunction = unary { ( "," | "and" ) unary } ;
unary       = "not" unary
            | ( "all" | "any" ) "(" name ":" name ")" unary
            | "stage" ( "==" | "!=" ) name
            | "(" condition ")"
            | numeric [ operator numeric ] ;
operator    = "==" | "!=" | ">=" | "<=" | ">" | "<" ;

numeric     = [ "-" ] term { ( "+" | "-" ) term } ;
term        = integer
            | reference
            | "fired" "(" reference ")"
            | "count" "(" name ":" name ")" simple
            | "sum" "(" name ":" name ")" reference ;
simple      = "not" simple | ( "all" | "any" ) "(" name ":" name ")" simple | "(" condition ")" | reference ;
reference   = [ name "." ] name [ "(" name { "," name } ")" ] ;

effects     = effect { "," effect } ;
effect      = "goto" name
            | "all" "(" name ":" name ")" effect
            | "if" condition block [ "else" block ]
            | "not" reference
            | reference [ ( "+" | "-" | "=" ) numeric ] ;
block       = "{" [ effects ] "}" ;
```

Notes:
- A bare `reference` as a condition is a flag or a `define` name; as a number it is a value, a flag (0 or 1), or a `number`.
- `x == y` and `x != y` between parameters or constants compare constants.
- `value + n`, `value - n` and `value = n` take any numeric; `value - a - b` subtracts both.
- `count(x: T)` takes a simple condition, so `count(x: T) a(x) >= 2` compares the count; write `count(x: T) (v(x) >= 2)` for a comparison inside.
- Range bounds, start values and `number`s must be constant: integers and `number` names.

## Semantics

- A state is the current stage plus every flag, value and rule counter.
- From each state, every rule of the current stage whose condition holds is a possible player choice; if none holds, the fallback rules are the choices.
- An `offer rule` adds a second choice that declines it; either one decides the offer for good.
- Effects run in order, and each one sees the state left by the ones before it.
- When nothing applies, the play is over and the first ending whose condition holds is reached.
- An effect that would push a value outside its range is an error, unless the value is `clamp`.
- Stages also serve as Holloway's atomic sections: only the current stage's rules can fire.
- Side-quest gates ("opens after A, closes after B") are conditions on flags or `fired`.

## Checks

Diagnostics use the four levels of the Language Server Protocol.

- error: ending is unreachable from `start`
- error: dead end (nothing applies and no ending matches)
- error: endless loop (rules keep applying but no ending or dead end can be reached)
- error: invariant is violated
- error: value goes out of range
- error: names, types, argument counts, missing start values, recursive definitions or numbers, include cycles
- warning: rule never fires
- information: why an ending is unreachable (a part that never holds when a play ends, or parts that never hold together)
- hint: an earlier ending always matches first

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
code --install-extension tapestry-0.1.1.vsix
```

Put `target/release/tapestry` on `PATH`, or set `tapestry.serverPath`. In a folder, every `.tap` file that no other file includes is checked as its own story.

## License

[PolyForm Shield 1.0.0](LICENSE.md): free to use, change and share, including for commercial games; you may not offer a product that competes with Tapestry itself.