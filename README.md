# Tapestry

[한국어](README.ko-KR.md)

Checks a game's story flow like a compiler.

It explores every play and finds unreachable endings, dead ends, endless loops, failed asserts and out-of-range values.
Each problem comes with a shortest trace that reproduces it.

- Model and check: Lane Thomas Holloway, [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455) (Ph.D. dissertation, The University of Texas at Austin, 2016)
- Stages and rules: Chris Martens, [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784) (AIIDE 2015)
- Syntax: C style. Integer ranges and folds come from UPPAAL, and modules work as in Rust.

## Commands

```
tapestry [check] story.tap [--threads N] [--profile]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
tapestry --help | --version
```

| Command | What it does |
| --- | --- |
| `check` | explores every play; the default command |
| `run` | plays at random, every choice as likely as the others, and prints statistics |
| `play` | steps through by hand: a number to choose, `s` for the whole state, `u` to undo, `0` to quit |
| `dot` | prints the state graph for GraphViz; endings are double circles, dead ends red |
| `lsp` | the language server that the editor extension runs |

`check` uses every processor, and in a terminal it shows every second how many states a long search has found. The result is the same for any number of threads.
`--profile` also shows on stderr where the time and memory went: each phase of the search, the most costly rules and asserts, and the most memory the process held, with what the search keeps at its end and the most one batch of work took.
The phases are measured; what is inside them is estimated from a sample of the states after the search.

`run` plays on until each play stops. A play counts as endless only when no ending or dead end can be reached any more.
It reports a long play on stderr every second; Ctrl+C stops it.

The number next to an ending is how many different end states land on it, told apart by the stage they end in and the values the endings read.

## Example

Holloway's thesis (section 6.1) found that two Fallout 3 quests share one character. Simplified:

```
bool tenpenny_dead = false;
bool tower_done = false;
bool contract_done = false;

start tenpenny_tower;

stage tenpenny_tower {
    rule ghoul_negotiation when(!tenpenny_dead && !tower_done) { tower_done = true; }
    rule shoot_tenpenny when(!tenpenny_dead && !contract_done) {
        tenpenny_dead = true;
        contract_done = true;
    }
}

ending both_done when(tower_done && contract_done);
```

```
$ tapestry tenpenny.tap
error: dead end: no rule applies and no ending matches
 --> tenpenny.tap:7:7
  |
7 | stage tenpenny_tower {
  |       ^^^^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `tenpenny_tower` -> tenpenny_tower.shoot_tenpenny
  = state: stage `tenpenny_tower`, tenpenny_dead = true, contract_done = true (the rest as at the start)

4 states, endings reached: both_done (1)
```

Shooting Tenpenny first closes the peaceful branch of the tower quest.
A play ends when no rule applies, and then the first ending whose condition holds is reached. After the shooting no rule applies and `both_done` does not hold, so the play is stuck.

## Language

A story is a `.tap` file in UTF-8. A tour of every feature:

```
// companions.tap
export enum companion { dogmeat, fawkes }               // a finite set of constants
export clamp int[0, 2] affinity[companion] = 0;         // stops at the bound instead of failing
export bool friendly(companion x) { return affinity[x] >= enough; }    // a function that gives a condition, called with ( )
const int enough = 2;                                   // not `export`: only this file sees it
```

```
// main.tap
import companions;                           // companions.tap in the same folder
import math;                                 // the built-in module

const int rent = 3;                         // a named integer that never changes
const int cap_limit = 30;
int with_interest(int debt) { return debt + debt / 2; }    // a function from an integer to an integer
const int price[companion] = { [dogmeat] = 2, [fawkes] = 4 };    // a table: a value for every constant
companion other(companion x) { if (x == dogmeat) { return fawkes; } return dogmeat; }    // a function that gives a constant

bool tenpenny_alive = true;                 // every variable needs a start value
bool tower_done = false;
bool contract_done = false;
int[0, cap_limit] caps = 5;                 // an integer from 0 to 30, both included
int[0, 10] debt = 0;
bool left[companion] = false;               // one bool per constant, indexed with [ ]
companion follower = dogmeat;               // holds one constant of the enum

start megaton;                              // first stage of the main play

stage megaton {
    rule scavenge limit(3) { caps += 3; }    // at most 3 times
    rule help[companion x] when(!left[x] && affinity[x] < 2) { affinity[x] += 1; }

    rule send_away[companion x, companion y] limit(1) when(x != y && friendly(y) && !left[x]) {
        left[x] = true;
        follower = y;
        foreach (companion z) { affinity[z] = 0; }
    }

    optional rule slaver_deal { caps *= 2; }   // accept or decline, once
    rule hire limit(1) when(caps >= price[follower]) {       // a value of an enum as an index and an argument
        caps -= price[follower];
        follower = other(follower);
    }

    fallback rule pay_rent {                // only when no other rule of the stage applies
        const int paid = math.min(caps, rent);     // fixed here, for the rest of the block
        caps -= paid;
        debt = with_interest(rent - paid);
        print($"paid {paid}, {caps} caps left");
        stage = tenpenny_tower;
    }
}

stage tenpenny_tower {
    rule ghoul_negotiation when(tenpenny_alive && !tower_done) { tower_done = true; }
    rule shoot_tenpenny when(tenpenny_alive && !contract_done) {
        tenpenny_alive = false;
        contract_done = true;
    }
}

assert debt_means_poor invariably(debt == 0 || caps == 0);
assert affinity_budget invariably(sum(companion x, affinity[x]) <= 4);
assert tower_story reaches(both_done) && fires(shoot_tenpenny);

checkpoint rich_start { caps = 25; stage = tenpenny_tower; }    // extra starting state, checked too

ending both_done when(tower_done && contract_done) {
    print($"{caps} caps, with {follower}");         // what this ending shows
}

ending with_fawkes when(tower_done && follower == fawkes && count(companion x, friendly(x)) >= 1);
ending other;                               // no condition: always matches
```

`check` on this file reports `ending with_fawkes is unreachable`.
`shoot_tenpenny` always fires before the play can end, so `both_done`, which is written first, always matches first.

### Elements

| | Element | Words |
| --- | --- | --- |
| Directives | file | `import`, `start` |
| Declarations | types and values | `enum`, variables and `const` of type `bool`, `int` or an enum |
| | functions | `bool name(...)`, `int name(...)`, `<enum> name(...)` |
| | flow | `stage`, `ending`, `checkpoint` |
| | in a stage | `rule` |
| | check | `assert` |
| Specifiers | in front of a declaration | `export`, `const`, `clamp`, `fallback`, `optional` |
| Clauses | after a rule or ending name | `when`, `limit`, `total` |
| Statements | change | `x = ...;`, `x += ...;` and the like, `stage = ...;` |
| | flow | `if`, `else`, `foreach`, `return` |
| | declaration in a block | `const` |
| | output | `print` |
| Expressions | values | integers, `true`, `false`, names |
| | operators | logic, comparison, arithmetic, the folds `all`, `any`, `count`, `sum`, `min`, `max` |
| | functions | `math.min`, `math.max`, `math.clamp`, your own functions |
| | claims | `invariably`, `possibly`, `inevitably`, `reaches`, `fires` |

What each block holds:

| Block | Holds |
| --- | --- |
| `enum` | names |
| `stage` | rules |
| `rule`, `checkpoint` | every statement but `return` |
| `ending` | statements that change nothing: `print`, `if`, `else`, `foreach`, `const` |
| a function | statements that work out a value: `return`, `if`, `else`, `foreach`, `const` |
| `if`, `else`, `foreach` | what the block around it holds |

### Keywords

These words are reserved and cannot be names: `true`, `false`, `import`, `export`, `enum`, `const`, `clamp`, `start`, `ending`, `assert`, `checkpoint`, `rule`, `fallback`, `optional`, `limit`, `total`, `when`, `if`, `else`, `foreach`, `return`, `invariably`, `possibly`, `inevitably`, `reaches`, `fires`.
`stage` is reserved too: it is a built-in value, the stage the play is in.
The folds `all`, `any`, `count`, `sum`, `min`, `max` and `print` are keywords only where their grammar fits, so they can also be names.
An enum cannot be called `bool` or `int`, which stand where a type is written.

| Keyword | Where | Meaning |
| --- | --- | --- |
| `import` | directive | makes the exported names of another file, or the built-in `math`, visible in this one |
| `export` | before a declaration | other files can use the name; without it only this file can |
| `enum` | declaration | a finite set of constants; its name is also a variable type |
| `bool` | declaration | a true or false variable, optionally one per constant; with `( )` after the name, a function that gives a condition |
| `int` | declaration, before `[min, max]` | an integer variable with a range, optionally one per constant |
| `int` | declaration, before `name(` | a function that gives an integer |
| the name of an enum | declaration, before `name(` | a function that gives a constant of the enum |
| `const` | declaration and statement, before a type | a named `bool`, `int` or enum value that never changes, set before the play, or at its line in a block; with `[ ]`, outside a block only, a table, one value per constant |
| `start` | directive | the first stage of the main play |
| `stage` | declaration | a group of rules; only the current stage's rules can fire |
| `ending` | declaration | an end of play, matched in order when nothing applies |
| `assert` | declaration | a claim about the search results, checked after the search |
| `checkpoint` | declaration | an extra starting state, made by statements on the `start` state |
| `rule` | stage body | a choice: an optional condition and a block of statements |
| `fallback` | before `rule` | fires only when no ordinary rule of the stage applies |
| `optional` | before `rule` | a choice the player can accept or decline, decided once; `fallback optional rule` offers it only when no ordinary rule of the stage applies |
| `limit` | rule head | each instance fires at most N times |
| `total` | rule head | all instances together fire at most N times |
| `when` | rule head, ending | the condition under which the rule fires or the ending matches |
| `clamp` | declaration, before `int` | out-of-range results stop at the bound instead of failing |
| `true`, `false` | `bool` value | the two bool values |
| `all`, `any` | condition, before `(T x, ...)` | holds for every or some constant |
| `count` | integer, before `(T x, ...)` | how many constants satisfy a condition |
| `sum`, `min`, `max` | integer, before `(T x, ...)` | the sum, least or most of an integer over the constants |
| `math.min`, `math.max` | integer, before `(` | the lesser or greater of two integers |
| `math.clamp` | integer, before `(` | `math.clamp(value, low, high)`: the value, kept between two bounds |
| `stage` | condition, on either side of `==` or `!=` | compares the current stage with a stage name |
| `invariably` | assert, before `(` | the condition holds in every state reached from `start` |
| `possibly` | assert, before `(` | some state reached from `start` satisfies the condition |
| `inevitably` | assert, before `(` | every play from `start` comes to a state where the condition holds; inside `invariably` and `possibly`, every play that goes on from that state |
| `reaches` | assert, before `(` | some play from `start` ends in the ending; inside `invariably` and `possibly`, one that goes on from that state |
| `fires` | assert, before `(` | some play from `start` fires some instance of the rule, or with `[ ]` that one instance; inside `invariably` and `possibly`, one that goes on from that state |
| `stage` | statement, before `=` | goes on in another stage; the statements after it still run |
| `if`, `else` | statement | runs one block or the other |
| `foreach` | statement, before `(T x)` | runs a block once per constant |
| `return` | statement in a function | ends the function with a value |
| `print` | statement, before `(` | shows a line of text; `$"..."` puts values in it |

### Grammar

```
file        = { declaration } ;
declaration = "import" path ";"
            | "start" path ";"
            | [ "export" ] "enum" name "{" name { "," name } [ "," ] "}"
            | [ "export" ] "bool" name [ indices ] "=" initial ";"
            | [ "export" ] [ "clamp" ] "int" "[" expression "," expression "]" name [ indices ] "=" initial ";"
            | [ "export" ] path name [ indices ] "=" initial ";"
            | [ "export" ] "const" type name [ indices ] "=" initial ";"
            | [ "export" ] type name "(" [ parameter { "," parameter } ] ")" block
            | [ "export" ] "stage" name "{" { rule } "}"
            | [ "export" ] "ending" name [ "when" "(" expression ")" ] ( block | ";" )
            | "ending" name "." path ";"    (* an ending of another file, placed here; only in the checked file *)
            | "checkpoint" name block
            | "assert" name claim ";" ;
type        = "bool" | "int" | path ;
indices     = "[" path { "," path } "]" ;
initial     = expression | "{" entry { "," entry } [ "," ] "}" ;    (* the second only after indices *)
entry       = "[" path { "," path } "]" "=" expression ;
parameters  = "[" path name { "," path name } "]" ;    (* one instance for each combination of constants *)
parameter   = type name ;
rule        = [ "fallback" ] "rule" name [ parameters ]
              [ "limit" "(" expression ")" ] [ "total" "(" expression ")" ] [ "when" "(" expression ")" ] block
            | [ "fallback" ] "optional" "rule" name [ parameters ] [ "when" "(" expression ")" ] block ;

block       = "{" { statement } "}" ;
statement   = "stage" "=" path ";"
            | variable ( "=" | "+=" | "-=" | "*=" | "/=" | "%=" ) expression ";"
            | if
            | "foreach" "(" path name ")" block
            | "print" "(" text ")" ";"
            | "return" expression ";"
            | "const" type name "=" expression ";" ;
if          = "if" "(" expression ")" block [ "else" ( block | if ) ] ;
text        = quoted | "$" quoted ;    (* "{" expression "}" in the second shows a value, "{{" and "}}" are braces *)

expression  = conjunction { "||" conjunction } ;
conjunction = equality { "&&" equality } ;
equality    = sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) sum ] ;    (* one comparison; two in a row need ( ) *)
sum         = product { ( "+" | "-" ) product } ;
product     = prefix { ( "*" | "/" | "%" ) prefix } ;
prefix      = { "!" | "-" } operand ;
fold        = "all" | "any" | "count" | "sum" | "min" | "max" ;
operand     = integer
            | "stage"
            | reference
            | "(" expression ")"
            | fold "(" path name "," expression ")"
            | "math" "." ( "min" | "max" ) "(" expression "," expression ")"
            | "math" "." "clamp" "(" expression "," expression "," expression ")"
            | target    (* only in a claim, also inside its condition *)
            | "inevitably" "(" expression ")" ;            (* only in a claim; no claim inside it *)
reference   = path [ "[" expression { "," expression } "]" | "(" [ expression { "," expression } ] ")" ] ;
variable    = path [ "[" expression { "," expression } "]" ] ;
path        = name { "." name } ;

claim       = claim_and { "||" claim_and } ;
claim_and   = claim_not { "&&" claim_not } ;
claim_not   = "!" claim_not
            | "(" claim ")"
            | ( "invariably" | "possibly" | "inevitably" ) "(" expression ")"
            | target ;
target      = "reaches" "(" path ")"
            | "fires" "(" path [ "[" expression { "," expression } "]" ] ")" ;    (* constants only *)
```

### Values and types

- There are three types: `bool`, `int` and `enum`. They never convert.
- A variable of `int` is stored in a range, `int[min, max]` with both ends included; a `const`, a parameter and what a function gives have none.
  `clamp` says what storing a value outside the range does: it stops at the bound instead of failing. `math.clamp(...)` bounds one value where it is written.
- A declaration with `[ ]` has one value for each constant. `= 0` starts them all with the same one, and `{ }` gives each its own: `int[0, 2] affinity[companion] = { [dogmeat] = 2, [fawkes] = 0 };`. A constant left out is an error.
- A `const` with `[ ]` is a table of such values. It is read like a variable: `price[fawkes]`.
- A value of an enum can be an index or an argument: `affinity[follower]` is the affinity of whoever follows now.
- An `int` has the range of 32 bits; what is worked out on the way has 64.
  Sums, differences and comparisons are exact; a product, quotient, remainder, `math.min`, `math.max` or `math.clamp`, and a value that is kept or printed, has to fit in 64 bits.
- There is no `float`, `++`, `--`, `?:` or `switch`. Write a ratio as `int[0, 100] chance = 50;`.
- Names can be any Unicode identifier.

Range bounds, `limit`, `total`, start values and a `const` outside a block are set before the play, so they cannot read a variable.

### Operators

From tightest to loosest; `( )` groups any of them.

1. `!` and `-` in front of a value
2. `*` `/` `%`
3. `+` `-`
4. `<` `<=` `>` `>=` `==` `!=`: one comparison; two in a row need `( )`, as in `(x < 10) == ready`
5. `&&`
6. `||`

- A fold reads its body inside its own brackets, after a comma. `sum(T x, price[x] * 2 + fee)` adds the fee for every constant, and `sum(T x, price[x] * 2) + fee` once.
- `math.max(a, b)` compares two integers; `max(T x, a[x])` goes through the constants of an enum.
- `==` and `!=` take two `int`s, two `bool`s or two values of one enum; the others compare only `int`s.
- Comparisons do not chain: `0 <= x <= 10` and `a == b == c` are errors. Write `0 <= x && x <= 10`, or put one comparison in `( )`.
- `/` rounds toward zero, and `%` has the sign of its left side: `-7 / 2` is `-3` and `-7 % 2` is `-1`.
- `&&` and `||` stop once the answer is known, so `people != 0 && caps / people > 2` never divides by zero.

### Functions and parameters

- A function is worked out at every call. It is called with `( )`, also without parameters.
- A function gives a `bool`, an `int` or a constant of an enum, by the type in front of its name.
- A function cannot change the state, print or call itself, and every way through it has to reach a `return`.
  An `if` counts when both of its blocks do; a `foreach` counts when its block does, since every enum has a constant.
- A function takes enums, `int`s and `bool`s; the instances of a rule go only by enums.
- A parameter or a `const` in a block cannot be changed. It may hide a variable outside, but not a parameter or `const` around it.
- A rule is never called, so it has no `( )`. Like a variable with a value for each constant, it has an instance for each constant: `rule help[companion x]`, and `rule rest` has one.
  In a claim `fires(help)` names every instance, and `fires(help[dogmeat])` one of them.

### Modules

One file is one module. `import common.state;` names `common/state.tap`.

- Every path starts at the folder of the file that is checked, whichever file it is written in.
- Other files see only names with `export`. The constants of an `enum` and the rules of a `stage` go with it.
- Imported names are not passed on. Files can import each other.
- An own name comes first. If two files export the same name, write `state.caps`.
- `town.help` is the rule of the stage `town`; where that stage has none, the one of the module `town`. If both have it, write `town.<stage>.help`.

`start` stands only in the file that is checked. A file without `start` has only its names and types checked.

The asserts and checkpoints of imported files are checked too.
An ending of another file joins the story only where the checked file places it: `ending common.abandoned;` puts it at that place of the order.
One that is not placed ends no play, so a play that would end only there is a dead end.

`math` is built in. Each file that uses it needs `import math;`.

### Print

`print` shows values without changing the story. It is the only place for a string.

- In a rule or checkpoint, the line shows up in `play` and in the traces of `check`.
- `{stage}` shows the name of the stage the play is in.
- In an ending, `play` shows the values, `check` their range over every play, and `run` the least, average and greatest.

```
1006 states, endings reached: both_done (4), other (4)
ending `both_done` prints:
  [7, 23] caps, with {dogmeat, fawkes}
```

What an ending prints is told apart until the end, so it can add states. What a rule prints adds none.

## How a play goes

A rule is not a function that something calls: it is a choice the player may take.

1. Every ordinary rule of the current stage whose condition holds and whose `limit` and `total` allow it is a choice; an `optional rule` only until it is decided.
2. If there is none, the `fallback` rules are the choices.
3. If there is none either, the play is over, and the first ending whose condition holds is reached.

`ending other;` is the same as `ending other {}`: an ending that prints nothing.

- A state is the current stage, every variable and the rule counters.
- Statements run in order, also those after `stage = ...;`.
- An `optional rule` is accepted or declined, once. Declining does not count as firing in `fires`.
- A rule with parameters is one instance for each combination of constants. `limit` counts each instance on its own, and `total` all of them together: `rule hire[companion x] total(1)` hires one companion, `limit(1)` each of them once.
- `limit` and `total` only hold a rule back, and their counts cannot be read. To count, change a variable in the rule: `int[0, 4] boxes = 0;` and `boxes += 1;`. A fifth time is then an error with its trace, not a rule that silently stops.
- An `int` outside its range is an error, unless it is `clamp`: then it stops at the bound.

`reaches` and `fires` also ask what is still possible in the middle of a play. In a story with an ending `peace` and a last stage `finale`:

```
assert only_shooting_ends_it invariably(tenpenny_dead || stage == finale || reaches(peace));    // nothing else closes the ending
assert can_be_missed possibly(!reaches(peace));                                                // it can close at all
```

On its own a claim is about the start; inside `invariably` it is about every state on the way:

```
assert possible reaches(peace);                    // some play from the start reaches peace
assert never_closed invariably(reaches(peace));    // from every state, peace can still be reached
```

If the first fails, the trace ends with the choice that closed the ending. Where a play has ended in another ending, `reaches(peace)` does not hold.

The claims ask about every play or about some play:

| | in every state on the way | in some state on the way |
| --- | --- | --- |
| every play | `invariably(c)` | `inevitably(c)` |
| some play | | `possibly(c)` |

`inevitably(c)` fails where a play ends, or can go around forever, before `c` holds. Its trace is that play.
`invariably(reaches(peace))` only says that peace stays possible. Whether every play gets there, also one that keeps putting it off, only `inevitably(...)` asks.
Inside `invariably` it asks from every state, so "after a loan, it is always paid back" is:

```
assert loan_is_repaid invariably(!loan_taken || inevitably(loan_paid));
```

Each claim of an assert is about plays of its own: `reaches(both_done) && fires(shoot_tenpenny)` holds when one play reaches the ending and another fires the rule.
For one play that does both, use the flag the rule changes, `tenpenny_alive = false;`, and ask `possibly(!tenpenny_alive && reaches(both_done))`.

The claims of an assert, and the "unreachable" and "never fires" diagnostics, look only at plays from `start`.

## Checks

| Level | What |
| --- | --- |
| error | an ending is unreachable |
| error | dead end: no rule applies and no ending matches |
| error | endless loop: no ending or dead end can be reached |
| error | an assert fails |
| error | an `int` out of range, a division by zero, a product or a kept value past 64 bits, `math.clamp` with its low bound above its high one |
| error | mistakes in the text, such as names, types and argument counts |
| warning | a rule never fires |
| warning | a variable is never read; read it in an `assert` if it is only a marker |
| information | why an ending is unreachable |
| hint | an earlier ending always matches first |
| hint | rule counters add 1,000,000 states or more |

A rule or ending named in an `assert` is left to the assert and gets no diagnostic of its own.

Plays from a checkpoint are searched for dead ends, loops and range errors. Their traces begin with `trace: checkpoint <name>`.

### Fewer states

`check` leaves out what does not change the result. Only the number of states is smaller.

- It starts without the counters of `limit`, and brings back the ones that matter (counterexample-guided abstraction refinement).
- It forgets a variable once nothing later can read it.
- It settles beforehand what never changes: such conditions and variables, and rules that can never apply.

## Performance

Time and peak memory of `tapestry check` for stories of 10^5, 10^6 and 10^7 states.

| Threads \ states | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.06 s / 13 MB | 0.67 s / 74 MB | 8.48 s / 496 MB |
| 2 | 0.04 s / 14 MB | 0.39 s / 78 MB | 4.70 s / 516 MB |
| 4 | 0.03 s / 15 MB | 0.26 s / 81 MB | 2.75 s / 519 MB |
| 8 | 0.03 s / 16 MB | 0.18 s / 94 MB | 1.97 s / 541 MB |
| 16 | 0.03 s / 16 MB | 0.17 s / 98 MB | 1.85 s / 583 MB |

- PC: Windows 11, Ryzen 7 5800H (8 cores, 16 threads), 32 GB of memory
- Stories: 5, 6 or 7 independent `int[0, 9]` variables, each raised by a rule of its own
- Times: the median of at least five runs, start of the program included
- Memory: the most the process held in any of those runs

Every independent flag doubles the states, the time and the memory.

### Limits

| | Limit |
| --- | --- |
| States | 2^31 - 1 |
| Steps between states | 2^61 - 1 |
| Memory | the search stops when free memory runs short |

On most PCs memory runs short before either of the two numbers.

A story with too many parameters to fit in memory is reported before the search.

## Editor support

`editors/vscode` holds a VS Code extension.

- Syntax, name and type errors show up while typing. The rest keeps working beside a syntax error.
- Saving searches the stories that changed, in the background. Saving another change calls the old search off.
- It has go to definition, find references, rename, outline, completion, hover and highlighting.

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.5.2.vsix
```

Put `target/release/tapestry` on `PATH`, or set `tapestry.serverPath`.

In a folder, every `.tap` file with a `start` is checked as its own story.

## License

[PolyForm Shield 1.0.0](LICENSE.md): free to use, change and share, including for commercial games.
You may not offer a product that competes with Tapestry itself.
