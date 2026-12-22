# Tapestry

[한국어](README.ko-KR.md)

Based on Lane Thomas Holloway, [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455) (Ph.D. dissertation, The University of Texas at Austin, 2016) and Chris Martens, [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784) (AIIDE 2015).

Checks a game's story flow like a compiler: it explores every play and reports unreachable endings, dead ends, endless loops, failed asserts and out-of-range values, each with a shortest trace.

From Holloway it takes the model and the check: a story is a state machine over a fixed set of variables, and every play is explored the way his tool explored it with the SPIN model checker.
From Ceptre it takes the structure: stages that end when no rule applies, rules as player choices, and rules with parameters.
Ceptre's linear logic is not used; a resource is a bounded `int`, so the search stays finite.

```
tapestry [check] story.tap [--threads N]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
```

- `check`: exhaustive search over every play (default command); for each ending reached, prints how many different end states from `start` land on it, told apart by the variables the endings read. It uses every processor; `--threads N` sets how many threads, and the result is the same for any number.
- `run`: random plays, picking among the choices by rule `weight`; prints how plays end and the final range of each `int`.
- `play`: step through by hand; type a choice number, `u` to undo, `0` to quit.
- `dot`: the whole state graph for GraphViz; endings are double circles, dead ends red.
- `lsp`: language server over standard input and output, used by the editor extension.

## Example

Holloway's thesis (2016, section 6.1) found that two Fallout 3 quests, Tenpenny Tower and You Gotta Shoot 'em in the Head, share one character. Simplified:

```
bool tenpenny_dead = false;
bool tower_done = false;
bool contract_done = false;

start tenpenny_tower;

stage tenpenny_tower {
    rule ghoul_negotiation requires !tenpenny_dead && !tower_done { tower_done = true; }
    rule shoot_tenpenny requires !tenpenny_dead && !contract_done {
        tenpenny_dead = true;
        contract_done = true;
    }
}

ending both_done requires tower_done && contract_done;
```

```
$ tapestry tenpenny.tap
error: dead end: no rule applies and no ending matches
 --> tenpenny.tap:7:7
  |
7 | stage tenpenny_tower {
  |       ^^^^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `tenpenny_tower` -> tenpenny_tower::shoot_tenpenny
  = state: stage `tenpenny_tower`, tenpenny_dead = true, tower_done = false, contract_done = true

4 states, endings reached: both_done (1)
```

Shooting Tenpenny first closes the peaceful branch of the tower quest.

## Language (`.tap`, UTF-8)

The syntax is C++ style: types come first, statements and declarations end with `;`, and blocks use `{ }`.
Names can be any Unicode identifier, Hangul included. `//` starts a line comment, and `/* */` encloses a block comment.

There are three types: `bool`, `int(min..max)` and each `enum`.
Types never convert: a condition is a `bool`, arithmetic takes only `int`s, and an enum compares only with the same enum.
Operators are C style: `!`, `&&` and `||` for logic, `==`, `!=`, `<`, `<=`, `>`, `>=` for comparison, `+` and `-` for arithmetic.
They bind as in C++, from tightest to loosest: `!`, then `+` and `-`, comparisons, `&&`, `||`; `( )` groups any of them.
An `int` holds what a 32-bit C++ `int` does, written in plain decimal digits. There is no `++`, `--`, `*` or `/`.
There is no `float`; write a ratio as an `int`, such as `int(0..100) chance = 50;`.

A tour of every feature:

```
import "companions.tap";                    // read another file once, path relative to this file

enum companion { dogmeat, fawkes }          // a finite set of constants

const int rent = 3;                         // a named number
const int cap_limit = 30;
const bool friendly(companion x) = affinity[x] >= 2;    // a named condition, called with ( )

bool tenpenny_alive = true;                 // every variable needs a start value
bool tower_done = false;
bool contract_done = false;
bool in_debt = false;
bool left[companion] = false;               // one bool per constant, indexed with [ ]
int(0..cap_limit) caps = 5;                 // an integer with a range
clamp int(0..2) affinity[companion] = 0;    // stops at the bound instead of failing
companion follower = dogmeat;               // holds one constant of the enum

start megaton;                              // first stage of the main play

stage megaton {
    rule scavenge limit 3 weight 2 { caps += 3; }    // at most 3 times; twice as likely in `run`
    rule help(companion x) requires !left[x] && affinity[x] < 2 { affinity[x] += 1; }

    rule send_away(companion x, companion y) limit 1
        requires x != y && friendly(y) && !left[x]
    {
        left[x] = true;
        follower = y;
        for (companion z) { affinity[z] = 0; }
    }

    offer rule slaver_deal { caps += 5; }   // accept or decline, once

    default rule pay_rent {                 // only when no other rule of the stage applies
        if (caps >= rent) { caps -= rent; } else { in_debt = true; }
        stage = tenpenny_tower;
    }
}

stage tenpenny_tower {
    rule ghoul_negotiation requires tenpenny_alive && !tower_done { tower_done = true; }
    rule shoot_tenpenny requires tenpenny_alive && !contract_done {
        tenpenny_alive = false;
        contract_done = true;
    }
}

assert debt_means_poor: always(!in_debt || caps < rent);
assert affinity_budget: always(sum(companion x) affinity[x] <= 4);
assert tower_story: reachable(both_done) && fires(shoot_tenpenny);

checkpoint rich_start { caps = 25; stage = tenpenny_tower; }    // extra starting state, checked too

ending both_done requires tower_done && contract_done;
ending with_fawkes requires tower_done && follower == fawkes && count(companion x) friendly(x) >= 1;
ending other;                               // no condition: always matches
```

`check` on this file reports `ending with_fawkes is unreachable`, with a hint: `shoot_tenpenny` always fires before the play can end, so `both_done` always matches first. Endings are tried in order.

### Keywords

Keywords are contextual: a word is a keyword only where the grammar expects one, so it can also be a name.
The one exception is `stage`. Like `this` in C++, it is built in and available everywhere: it is the stage the play is in, so nothing else can be called `stage`.

| Keyword | Where | Meaning |
| --- | --- | --- |
| `import` | declaration | reads another file once, in place |
| `enum` | declaration | a finite set of constants; its name is also a variable type |
| `bool` | declaration | a true or false variable, optionally one per constant |
| `int` | declaration, before `(min..max)` | an integer variable with a range, optionally one per constant |
| `const` | declaration, before `bool` or `int` | a named condition or number, optionally with parameters |
| `start` | declaration | the first stage of the main play |
| `stage` | declaration | a group of rules; only the current stage's rules can fire |
| `ending` | declaration | an end of play, matched in order when nothing applies |
| `assert` | declaration | a claim about the search results, checked after the search |
| `checkpoint` | declaration | an extra starting state, made by statements on the `start` state |
| `rule` | stage body | a choice: an optional condition and a block of statements |
| `default` | before `rule` | fires only when no ordinary rule of the stage applies |
| `offer` | before `rule` | a choice the player can accept or decline, decided once |
| `limit` | rule head | fires at most N times |
| `weight` | rule head | how likely `run` picks the rule (default 1) |
| `requires` | rule head, ending | the condition under which the rule fires or the ending matches |
| `clamp` | declaration, before `int` | out-of-range results stop at the bound instead of failing |
| `true`, `false` | `bool` value | the two bool values |
| `all`, `any` | condition, before `(T x)` | holds for every or some constant |
| `count` | number, before `(T x)` | how many constants satisfy a condition |
| `sum` | number, before `(T x)` | the sum of an indexed `int` |
| `times` | number, before `(` | how often a rule with `limit` or an `offer` fired |
| `stage` | condition, on either side of `==` or `!=` | compares the current stage with a stage name |
| `always` | assert, before `(` | the condition holds in every state reached from `start` |
| `sometimes` | assert, before `(` | some state reached from `start` satisfies the condition |
| `reachable` | assert, before `(` | some play from `start` ends in the ending |
| `fires` | assert, before `(` | some play from `start` fires the rule |
| `stage` | statement, before `=` | goes on in another stage; the statements after it still run |
| `if`, `else` | statement | runs one block or the other |
| `for` | statement, before `(T x)` | runs a block once per constant |

### Grammar

```
file        = { declaration } ;
declaration = "import" quoted ";"
            | "enum" name "{" name { "," name } [ "," ] "}"
            | "bool" name [ indices ] "=" condition ";"
            | [ "clamp" ] "int" "(" numeric ".." numeric ")" name [ indices ] "=" numeric ";"
            | name name [ indices ] "=" name ";"
            | "const" "bool" name [ parameters ] "=" condition ";"
            | "const" "int" name [ parameters ] "=" numeric ";"
            | "start" name ";"
            | "stage" name "{" { rule } "}"
            | "ending" name [ "requires" condition ] ";"
            | "assert" name ":" assertion ";"
            | "checkpoint" name block ;
indices     = "[" name { "," name } "]" ;
parameters  = "(" name name { "," name name } ")" ;
rule        = [ "default" | "offer" ] "rule" name [ parameters ]
              { "limit" numeric | "weight" numeric } [ "requires" condition ] block ;

block       = "{" { statement } "}" ;
statement   = "stage" "=" name ";"
            | if
            | "for" "(" name name ")" block
            | reference ( "=" condition | "+=" numeric | "-=" numeric ) ";" ;
if          = "if" "(" condition ")" block [ "else" ( block | if ) ] ;

condition   = conjunction { "||" conjunction } ;
conjunction = comparison { "&&" comparison } ;
comparison  = "stage" ( "==" | "!=" ) name
            | name ( "==" | "!=" ) "stage"
            | operand
            | numeric operator numeric
            | numeric ;
operator    = "==" | "!=" | ">=" | "<=" | ">" | "<" ;

numeric     = term { ( "+" | "-" ) term } ;
term        = "-" term
            | integer
            | reference
            | "times" "(" reference ")"
            | "count" "(" name name ")" operand
            | "sum" "(" name name ")" term
            | "(" numeric ")" ;
operand     = "!" operand
            | ( "all" | "any" ) "(" name name ")" operand
            | "(" condition ")"
            | term ;
reference   = [ name "::" ] name [ "[" name { "," name } "]" | "(" name { "," name } ")" ] ;

assertion   = claims { "||" claims } ;
claims      = claim { "&&" claim } ;
claim       = "!" claim
            | "(" assertion ")"
            | "always" "(" condition ")"
            | "sometimes" "(" condition ")"
            | "reachable" "(" name ")"
            | "fires" "(" reference ")" ;
```

Notes:
- `name name = name;` declares a variable of an enum: the first name is the enum, the start value one of its constants.
- Parameters and the variables of `all`, `any`, `count`, `sum` and `for` put the type first: `(companion x)`.
- A parameter hides a variable, const or constant of the same name, as an inner scope does in C++, and cannot be changed.
- An indexed variable is read and written with `[ ]`, a `const` with parameters is called with `( )`, and so is a rule instance in `times`.
- A bare name as a condition is a `bool` or a `const bool`; as a number it is an `int` or a `const int`.
- `==` and `!=` compare two `int`s or two values of one enum; `<`, `<=`, `>`, `>=` compare only `int`s. A `bool` is never compared.
- `x = value;` sets any variable, including a `bool` to a condition (`poor = caps < 3;`); `x += n;` and `x -= n;` change an `int`.
- `all(T x)`, `any(T x)`, `count(T x)` and `sum(T x)` bind as tightly as `!`: they take the one name or `( )` that follows. So `count(T x) a[x] >= 2` compares the count, and a comparison inside needs `( )`: `all(T x) (v[x] >= 2)`, `!(caps >= 2)`.
- Range bounds, `limit`, `weight` and the start values of `int` and `bool` must be constant: numbers, `true`, `false`, and `const` names without parameters.
- `stage::rule` names a rule of one stage inside `times` and `fires`, when the name is used in several stages.
- Game variables appear in an `assert` only inside `always(...)` and `sometimes(...)`.

## Semantics

The syntax looks like C++, but a rule is not a function that something calls: it is a choice the player may take.

- A state is the current stage plus every variable and rule counter.
- From each state, every rule of the current stage whose condition holds is a possible player choice; if none holds, the `default` rules are the choices.
- An `offer rule` adds a second choice that declines it; either one decides the offer for good.
- Statements run in order, and each one sees the state left by the ones before it.
- When nothing applies, the play is over and the first ending whose condition holds is reached.
- A statement that would push an `int` outside its range is an error, unless the `int` is `clamp`.
- Stages also serve as Holloway's atomic sections: only the current stage's rules can fire.
- Side-quest gates ("opens after A, closes after B") are conditions on bools or `times`.
- Every claim about the story looks only at plays from `start`: `always`, `sometimes`, `reachable`, `fires`, and the "unreachable" and "never fires" diagnostics. So `always(x)` is the same as `!sometimes(!x)`.
- Declining an `offer rule` does not count as firing it, in `fires` or in `times`.
- A rule or ending named in an `assert` is left to the assert: it gets no "never fires" or "unreachable" diagnostic of its own.

## Checks

Diagnostics use the four levels of the Language Server Protocol.

- error: ending is unreachable from `start`
- error: dead end (nothing applies and no ending matches)
- error: endless loop (rules keep applying but no ending or dead end can be reached)
- error: assert fails, with the result of each part and a trace where there is one
- error: an `int` goes out of range
- error: names, types, argument counts, missing start values, recursive consts, import cycles
- warning: rule never fires
- warning: variable is never read (read it in an `assert` if it is only a marker)
- information: why an ending is unreachable (a part that never holds when a play ends, or parts that never hold together)
- hint: an earlier ending always matches first
- hint: rule counters multiply the states (at least 4 times, in a search of 1,000,000 states or more), with the rules that cost the most

A `limit` that nothing else reads often changes nothing but the number of states.
So the search first leaves those counters out, and brings back the ones that turn out to matter (counterexample-guided abstraction refinement).
The results are the same as with every counter kept; only the printed number of states is smaller.
It also forgets a variable once nothing later can read it, so plays that differ only in the past are searched as one.

Checkpoints are explored too, for what breaks a play: their dead ends, loops and range errors are reported with `trace: checkpoint <name>`.
A trace of more than 100 steps shows only its first and last 50.

## Performance

Measured with `tapestry check` on Windows 11, on a Ryzen 7 5800H (8 cores, 16 threads) with 32 GB of memory.
Each story has 5, 6 or 7 independent `int(0..9)` variables, each raised by a rule of its own, so it has 10^5, 10^6 or 10^7 states.
Times are the median of at least five runs, start of the program included.

| Threads \ states | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.09 s | 1.02 s | 12.91 s |
| 2 | 0.08 s | 0.63 s | 8.81 s |
| 4 | 0.07 s | 0.54 s | 5.64 s |
| 8 | 0.08 s | 0.45 s | 4.45 s |
| 16 | 0.09 s | 0.49 s | 4.40 s |
| Peak memory, any number of threads | 17 MB | 88 MB | 522 MB |

`check` stops with an error when free memory runs short, or above 2,000,000,000 states.
The language server stops at 10,000,000 states, so that saving stays quick.
Every independent flag doubles the states, so each one also doubles the time and the memory.

One story may have up to 100,000 variables and 20,000,000 rule instances, conditions and effects once its parameters are filled in.

## Editor support

`editors/vscode` holds a VS Code extension that runs `tapestry lsp`:

- name and type errors while typing; on save, the full search of the stories that changed, in the background
- go to definition, find references and rename across `import`ed files
- outline, completion, hover
- highlighting that follows the contextual keywords

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.3.2.vsix
```

Put `target/release/tapestry` on `PATH`, or set `tapestry.serverPath`. In a folder, every `.tap` file that no other file imports is checked as its own story.

## License

[PolyForm Shield 1.0.0](LICENSE.md): free to use, change and share, including for commercial games; you may not offer a product that competes with Tapestry itself.
