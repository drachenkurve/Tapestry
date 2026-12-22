# Tapestry

[한국어](README.ko-KR.md)

Based on Lane Thomas Holloway, [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455) (Ph.D. dissertation, The University of Texas at Austin, 2016) and Chris Martens, [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784) (AIIDE 2015).

Checks a game's story flow like a compiler: it explores every play and reports unreachable endings, dead ends, endless loops, failed asserts and out-of-range values, each with a shortest trace.

From Holloway it takes the model and the check: a story is a state machine over a fixed set of variables, and every play is explored the way his tool explored it with the SPIN model checker.
From Ceptre it takes the structure: stages that end when no rule applies, rules as player choices, and rules with parameters.
Ceptre's linear logic is not used; a resource is a bounded `int`, so the search stays finite.
The syntax is C style. Integer ranges such as `int[0, 30]` and folds such as `sum(T x)` come from UPPAAL, and modules work as in Rust.

```
tapestry [check] story.tap [--threads N]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
```

- `check`: exhaustive search over every play (default command); for each ending reached, prints how many different end states from `start` land on it, told apart by the variables the endings read, and the range of what the ending prints. It uses every processor; `--threads N` sets how many threads, and the result is the same for any number.
- `run`: random plays, picking among the choices by rule `weight`; prints how plays end, what the endings print and the final range of each `int`.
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
    rule ghoul_negotiation when !tenpenny_dead && !tower_done { tower_done = true; }
    rule shoot_tenpenny when !tenpenny_dead && !contract_done {
        tenpenny_dead = true;
        contract_done = true;
    }
}

ending both_done when tower_done && contract_done;
```

```
$ tapestry tenpenny.tap
error: dead end: no rule applies and no ending matches
 --> tenpenny.tap:7:7
  |
7 | stage tenpenny_tower {
  |       ^^^^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `tenpenny_tower` -> tenpenny_tower.shoot_tenpenny
  = state: stage `tenpenny_tower`, tenpenny_dead = true, tower_done = false, contract_done = true

4 states, endings reached: both_done (1)
```

Shooting Tenpenny first closes the peaceful branch of the tower quest.

## Language (`.tap`, UTF-8)

Types come first, statements and declarations end with `;`, and blocks use `{ }`.
Names can be any Unicode identifier, Hangul included. `//` starts a line comment, and `/* */` encloses a block comment.

There are three types: `bool`, `int[min, max]` with both ends included, and each `enum`.
Types never convert: a condition is a `bool`, arithmetic takes only `int`s, and an enum compares only with the same enum.
Operators bind in this order, from tightest to loosest: `!` and `-` in front of a value, `*` `/` `%`, `+` `-`, `<` `<=` `>` `>=`, `==` `!=`, `&&`, `||`; `( )` groups any of them.
An `int` holds what a 32-bit `int` does, written in plain decimal digits; what is worked out on the way has 64 bits.
There is no `float`; write a ratio as an `int`, such as `int[0, 100] chance = 50;`. There is no `++`, `--`, `?:` or `switch` either.

A tour of every feature, in two files:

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

bool tenpenny_alive = true;                 // every variable needs a start value
bool tower_done = false;
bool contract_done = false;
int[0, cap_limit] caps = 5;                 // an integer from 0 to 30, both included
int[0, 10] debt = 0;
bool left[companion] = false;               // one bool per constant, indexed with [ ]
companion follower = dogmeat;               // holds one constant of the enum

start megaton;                              // first stage of the main play

stage megaton {
    rule scavenge limit 3 weight 2 { caps += 3; }    // at most 3 times; twice as likely in `run`
    rule help(companion x) when !left[x] && affinity[x] < 2 { affinity[x] += 1; }

    rule send_away(companion x, companion y) limit 1 when x != y && friendly(y) && !left[x] {
        left[x] = true;
        follower = y;
        foreach (companion z) { affinity[z] = 0; }
    }

    offer rule slaver_deal { caps *= 2; }   // accept or decline, once

    default rule pay_rent {                 // only when no other rule of the stage applies
        const int paid = math.min(caps, rent);     // fixed here, for the rest of the block
        caps -= paid;
        debt = with_interest(rent - paid);
        print($"paid {paid}, {caps} caps left");
        stage = tenpenny_tower;
    }
}

stage tenpenny_tower {
    rule ghoul_negotiation when tenpenny_alive && !tower_done { tower_done = true; }
    rule shoot_tenpenny when tenpenny_alive && !contract_done {
        tenpenny_alive = false;
        contract_done = true;
    }
}

assert debt_means_poor always(debt == 0 || caps == 0);
assert affinity_budget always(sum(companion x) affinity[x] <= 4);
assert tower_story reachable(both_done) && fires(shoot_tenpenny);

checkpoint rich_start { caps = 25; stage = tenpenny_tower; }    // extra starting state, checked too

ending both_done when tower_done && contract_done {
    print($"{caps} caps, with {follower}");         // what this ending shows
}

ending with_fawkes when tower_done && follower == fawkes && count(companion x) friendly(x) >= 1;
ending other;                               // no condition: always matches
```

`check` on this file reports `ending with_fawkes is unreachable`, with a hint: `shoot_tenpenny` always fires before the play can end, so `both_done` always matches first. Endings are tried in order.

### Elements

What the language is made of:

| | Element | Words |
| --- | --- | --- |
| Declarations | file | `import`, `start` |
| | types and values | `enum`, `bool`, `int`, variables of an enum, `const` |
| | functions | `bool name(...)`, `int name(...)` |
| | flow | `stage`, `rule`, `ending`, `checkpoint` |
| | check | `assert` |
| Specifiers | in front of a declaration | `export`, `clamp`, `default`, `offer` |
| Clauses | after a rule or ending name | `when`, `limit`, `weight` |
| Statements | change | `x = ...;`, `x += ...;` and the like, `stage = ...;` |
| | flow | `if`, `else`, `foreach`, `return` |
| | declaration in a block | `const` |
| | output | `print` |
| Expressions | values | integers, `true`, `false`, names |
| | operators | logic, comparison, arithmetic, and the folds `all`, `any`, `count`, `sum`, `min`, `max` |
| | functions | `math.min`, `math.max`, `math.clamp`, `times`, your own functions |
| | claims | `always`, `sometimes`, `reachable`, `fires` |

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

Keywords are contextual: a word is a keyword only where the grammar expects one, so it can also be a name.
The one exception is `stage`. It is built in and available everywhere: it is the stage the play is in, so nothing else can be called `stage`.

| Keyword | Where | Meaning |
| --- | --- | --- |
| `import` | declaration | makes the exported names of another file, or the built-in `math`, visible in this one |
| `export` | before a declaration | other files can use the name; without it only this file can |
| `enum` | declaration | a finite set of constants; its name is also a variable type |
| `bool` | declaration | a true or false variable, optionally one per constant; with `( )` after the name, a function that gives a condition |
| `int` | declaration, before `[min, max]` | an integer variable with a range, optionally one per constant |
| `int` | declaration, before `name(` | a function that gives an integer |
| `const` | declaration, statement | a named `bool` or `int` value that never changes, set before the play, or at its line in a block |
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
| `when` | rule head, ending | the condition under which the rule fires or the ending matches |
| `clamp` | declaration, before `int` | out-of-range results stop at the bound instead of failing |
| `true`, `false` | `bool` value | the two bool values |
| `all`, `any` | condition, before `(T x)` | holds for every or some constant |
| `count` | integer, before `(T x)` | how many constants satisfy a condition |
| `sum`, `min`, `max` | integer, before `(T x)` | the sum, least or most of an integer over the constants |
| `math.min`, `math.max` | integer, before `(` | the lesser or greater of two integers |
| `math.clamp` | integer, before `(` | `math.clamp(value, low, high)`: the value, kept between two bounds |
| `times` | integer, before `(` | how often a rule with `limit` or an `offer` fired |
| `stage` | condition, on either side of `==` or `!=` | compares the current stage with a stage name |
| `always` | assert, before `(` | the condition holds in every state reached from `start` |
| `sometimes` | assert, before `(` | some state reached from `start` satisfies the condition |
| `reachable` | assert, before `(` | some play from `start` ends in the ending |
| `fires` | assert, before `(` | some play from `start` fires the rule |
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
            | [ "export" ] "bool" name [ indices ] "=" expression ";"
            | [ "export" ] [ "clamp" ] "int" "[" expression "," expression "]" name [ indices ] "=" expression ";"
            | [ "export" ] path name [ indices ] "=" expression ";"
            | [ "export" ] constant
            | [ "export" ] ( "bool" | "int" ) name "(" [ parameter { "," parameter } ] ")" block
            | [ "export" ] "stage" name "{" { rule } "}"
            | [ "export" ] "ending" name [ "when" expression ] ( block | ";" )
            | "checkpoint" name block
            | "assert" name expression ";" ;
constant    = "const" ( "bool" | "int" ) name "=" expression ";" ;
indices     = "[" path { "," path } "]" ;
parameters  = "(" parameter { "," parameter } ")" ;
parameter   = ( path | "int" ) name ;
rule        = [ "default" | "offer" ] "rule" name [ parameters ]
              { "limit" expression | "weight" expression } [ "when" expression ] block ;

block       = "{" { statement } "}" ;
statement   = "stage" "=" path ";"
            | reference ( "=" | "+=" | "-=" | "*=" | "/=" | "%=" ) expression ";"
            | if
            | "foreach" "(" path name ")" block
            | "print" "(" text ")" ";"
            | "return" expression ";"
            | constant ;
if          = "if" "(" expression ")" block [ "else" ( block | if ) ] ;
text        = quoted | "$" quoted ;    (* "{" expression "}" in the second shows a value, "{{" and "}}" are braces *)

expression  = conjunction { "||" conjunction } ;
conjunction = equality { "&&" equality } ;
equality    = comparison { ( "==" | "!=" ) comparison } ;
comparison  = sum { ( "<" | "<=" | ">" | ">=" ) sum } ;
sum         = product { ( "+" | "-" ) product } ;
product     = prefix { ( "*" | "/" | "%" ) prefix } ;
prefix      = { "!" | "-" | fold "(" path name ")" } operand ;
fold        = "all" | "any" | "count" | "sum" | "min" | "max" ;
operand     = integer
            | "stage"
            | reference
            | "(" expression ")"
            | "times" "(" reference ")"
            | "math" "." ( "min" | "max" ) "(" expression "," expression ")"
            | "math" "." "clamp" "(" expression "," expression "," expression ")"
            | ( "always" | "sometimes" ) "(" expression ")"
            | ( "reachable" | "fires" ) "(" reference ")" ;
reference   = path [ "[" expression { "," expression } "]" | "(" [ expression { "," expression } ] ")" ] ;
path        = name { "." name } ;
```

Notes:
- `companion follower = dogmeat;` declares a variable of an enum: the first name is the enum, the start value one of its constants.
- Parameters and the variables of folds and `foreach` put the type first: `(companion x)`.
- A parameter or a `const` in a block hides an outer name and cannot be changed. A `const` in a block cannot take the name of a parameter or `const` around it.
- A function is worked out at every call, so a variable it reads always has its value of that moment. It cannot change the state, print or call itself, and every way through it has to reach a `return`. Its parameters are enums and `int`s, and it may have none.
- A `const` outside a block is set before the play, so it cannot read a variable; write a function for a value that follows one.
- An indexed variable is read and written with `[ ]`; a function is called with `( )`, also without parameters, and a rule instance in `times` is written the same way.
- `==` and `!=` compare two `int`s or two values of one enum; `<`, `<=`, `>`, `>=` compare only `int`s. A `bool` is never compared.
- `x = value;` sets any variable, including a `bool` to a condition (`poor = caps < 3;`); `+=`, `-=`, `*=`, `/=` and `%=` change an `int`.
- `/` drops the fraction, toward zero, and the result of `%` has the sign of its left side: `-7 / 2` is `-3` and `-7 % 2` is `-1`.
- `&&` and `||` stop as soon as the answer is known, so `people != 0 && caps / people > 2` never divides by zero.
- Folds bind as tightly as `!`: they take the one name or `( )` that follows. So `count(T x) a[x] >= 2` compares the count, and a comparison inside needs `( )`: `all(T x) (v[x] >= 2)`, `!(caps >= 2)`.
- `math.max(a, b)` compares two integers; `max(T x) a[x]` goes through the constants of an enum.
- A rule parameter is an enum, because there is one choice for each of its constants. Only a function takes an `int` parameter.
- Range bounds, `limit`, `weight` and start values are worked out before the play, so they cannot read a variable.
- `always`, `sometimes`, `reachable` and `fires` stand only in an `assert`, joined by `!`, `&&` and `||`; game variables appear there only inside `always(...)` and `sometimes(...)`.
- `stage.rule` names a rule of one stage inside `times` and `fires`, when the name is used in several stages.

### Modules

One file is one module, and its name is the file name.

- `import state;` makes the exported names of `state.tap` visible in this file; `import common.state;` does so for `common/state.tap`.
- Every path starts at the folder of the file that is checked, whichever file it is written in. So `common/state.tap` also writes `import common.money;` for `common/money.tap`.
- A name belongs to its file alone unless `export` stands in front of its declaration. The constants of an exported `enum` and the rules of an exported `stage` are exported too.
- A file sees only its own names and the exported names of the files it imports; what those files use is not passed on.
- An own name comes first. If two of these files export the same name, write which one: `state.caps`.
- Files can use each other, and each is read once.
- `start` stands only in the file that is checked. The asserts and checkpoints of used files are checked too.
- The endings of used files are tried first, in the order of the `import` lines, and those of the file itself last.
- `math` is built in. It also needs `import math;` in each file that calls it, its functions are always written with `math.` in front, and no other file can have its name.
- `check` on a file without `start` checks only its names and types.

### Print

`print` shows values without changing the story.
It is a special case: it is written like a function call, but it is a statement and gives no value, and it is the only place for a string.

- In a rule or checkpoint, `play` shows the line when the rule is taken, and `check` shows it in a trace, next to the rule.
- In an ending, `play` shows the line at the end, `check` shows the range of each value over every play that reaches the ending, and `run` shows its least, average and greatest value.

```
314 states, endings reached: both_done (2), other (2)
ending `both_done` prints:
  [11, 25] caps, with {dogmeat, fawkes}
```

What a rule prints adds no states. What an ending prints is told apart until the end, so it can add some.

## Semantics

The syntax looks like C, but a rule is not a function that something calls: it is a choice the player may take.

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
- error: a division by zero, an integer past 64 bits, or `math.clamp` with its low bound above its high one, with a trace
- error: names, types, argument counts, missing start values, recursive consts, names that are not exported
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
Each story has 5, 6 or 7 independent `int[0, 9]` variables, each raised by a rule of its own, so it has 10^5, 10^6 or 10^7 states.
Times are the median of at least five runs, start of the program included.

| Threads \ states | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.06 s | 0.81 s | 10.63 s |
| 2 | 0.06 s | 0.51 s | 6.67 s |
| 4 | 0.06 s | 0.38 s | 4.54 s |
| 8 | 0.07 s | 0.32 s | 3.21 s |
| 16 | 0.08 s | 0.34 s | 3.24 s |
| Peak memory, any number of threads | 16 MB | 83 MB | 516 MB |

`check` stops with an error when free memory runs short, or above 2^31 - 1 (2,147,483,647) states.
It can count up to 2^61 - 1 steps between states, so memory always runs short first.
The language server stops at 10,000,000 states, so that saving stays quick.
Every independent flag doubles the states, so each one also doubles the time and the memory.

A story whose parameters would fill more than half of the free memory is reported before the search starts.

## Editor support

`editors/vscode` holds a VS Code extension that runs `tapestry lsp`:

- name and type errors while typing; on save, the full search of the stories that changed, in the background
- go to definition, find references and rename across files, also when several stories use the same one
- outline, completion, hover
- highlighting that follows the contextual keywords

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.4.0.vsix
```

Put `target/release/tapestry` on `PATH`, or set `tapestry.serverPath`. In a folder, every `.tap` file with a `start` is checked as its own story, and the names and types of files that no story uses are checked on their own.

## License

[PolyForm Shield 1.0.0](LICENSE.md): free to use, change and share, including for commercial games; you may not offer a product that competes with Tapestry itself.
