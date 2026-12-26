# Tapestry

[한국어](README.ko-KR.md)

Checks a game's story flow like a compiler.

It explores every play and finds unreachable endings, dead ends, endless loops, failed asserts and out-of-range values.
Each problem comes with a shortest trace that reproduces it.

- Model and check: Lane Thomas Holloway, [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455) (Ph.D. dissertation, The University of Texas at Austin, 2016)
- Stages and rules: Chris Martens, [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784) (AIIDE 2015)
- Syntax: C style. Integer ranges and folds come from UPPAAL, and modules work as in Rust.

## Example

Holloway's thesis (section 6.1) found that two Fallout 3 quests share one character. Simplified:

```
bool tenpenny_dead = false;
bool tower_done = false;
bool contract_done = false;

start tenpenny_tower;

stage tenpenny_tower
{
    rule ghoul_negotiation when(!tenpenny_dead && !tower_done)
    {
        tower_done = true;
    }

    rule shoot_tenpenny when(!tenpenny_dead && !contract_done)
    {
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
7 | stage tenpenny_tower
  |       ^^^^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `tenpenny_tower` -> tenpenny_tower.shoot_tenpenny
  = state: stage `tenpenny_tower`, tenpenny_dead = true, contract_done = true (the rest as at the start)

4 states, endings reached: both_done (1)
```

Shooting Tenpenny first closes the peaceful branch of the tower quest.
A play ends when no rule applies, and then the ending whose condition holds is reached. After the shooting no rule applies and `both_done` does not hold, so the play is stuck.

## Commands

```
tapestry [check] story.tap [--threads N] [--profile]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry lsp
tapestry --help | --version
```

| Command | What it does |
| --- | --- |
| `check` | explores every play; the default command |
| `run` | plays at random, every choice as likely as the others, and prints statistics |
| `play` | steps through by hand: a number to choose, `s` for the whole state, `u` to undo, `0` to quit |
| `lsp` | the language server that the editor extension runs |

`check` uses every processor, and in a terminal it shows every second how many states a long search has found. The result is the same for any number of threads.
`--threads N` sets how many threads it uses; more than the processor count uses the processor count.
`--profile` also shows on stderr where the time and memory went: each phase of the search, the most costly rules and asserts, and the most memory the process held, with what the search keeps at its end and the most one batch of work took.
The phases are measured; what is inside them is estimated from a sample of the states after the search.

`run` plays on until each play stops. A play counts as endless only when no ending or dead end can be reached any more.
It reports a long play on stderr every second; Ctrl+C stops it.

The number next to an ending is how many different end states land on it, told apart by the stage they end in and the values the endings read.

## How a play goes

A rule is not a function that something calls: it is a choice the player may take.

1. Every ordinary rule of the current stage whose condition holds and whose `limit` and `total` allow it is a choice; an `optional rule` only until it is decided.
2. If there is none, the `fallback` rules are the choices.
3. If there is none either, the play is over, and the ending whose condition holds is reached; where none holds, the `fallback ending`.
   Endings have no order: two that hold at once are an error.

- A state is the current stage, every variable and the rule counters.
- Statements run in order, also those after `stage = ...;`.
- Declining an `optional rule` does not count as firing in `fires`.
- A rule with parameters is one instance for each combination of constants. `limit` counts each instance on its own, and `total` all of them together: `rule hire[companion x] total(1)` hires one companion, `limit(1)` each of them once.
- `limit` and `total` only hold a rule back, and their counts cannot be read. To count, change a variable in the rule: `int[0, 4] boxes = 0;` and `boxes += 1;`. A fifth time is then an error with its trace, not a rule that silently stops.
- An `int` outside its range is an error, unless it is `clamp`: then it stops at the bound.

## Language

A story is a `.tap` file in UTF-8. A tour of every feature:

```
// companions.tap
export enum companion                                   // a finite set of constants
{
    dogmeat,
    fawkes,
}

export clamp int[0, 2] affinity[companion] = 0;         // stops at the bound instead of failing

export bool friendly(companion x)                       // a function that gives a condition, called with ( )
{
    return affinity[x] >= enough;
}

const int enough = 2;                                   // not `export`: only this file sees it
```

```
// main.tap
import companions;                           // companions.tap in the same folder
import math;                                 // a built-in module
import fold;                                 // the other one

const int rent = 3;                         // a named integer that never changes
const int cap_limit = 30;
const int price[companion] = { [dogmeat] = 2, [fawkes] = 4 };    // a table: a value for every constant

int with_interest(int debt)                 // a function from an integer to an integer
{
    return debt + debt / 2;
}

companion other(companion x)                // a function that gives a constant
{
    if (x == dogmeat)
    {
        return fawkes;
    }

    return dogmeat;
}

bool tenpenny_alive = true;                 // every variable needs a start value
bool tower_done = false;
bool contract_done = false;
int[0, cap_limit] caps = 5;                 // an integer from 0 to 30, both included
int[0, 10] debt = 0;
bool left[companion] = false;               // one bool per constant, indexed with [ ]
companion follower = dogmeat;               // holds one constant of the enum

start megaton;                              // first stage of the main play

stage megaton
{
    rule scavenge limit(3)                  // at most 3 times
    {
        caps += 3;
    }

    rule help[companion x] when(!left[x] && affinity[x] < 2)
    {
        affinity[x] += 1;
    }

    rule send_away[companion x, companion y] limit(1) when(x != y && friendly(y) && !left[x])
    {
        left[x] = true;
        follower = y;
        foreach (companion z)
        {
            affinity[z] = 0;
        }
    }

    optional rule slaver_deal               // accept or decline, once
    {
        caps *= 2;
    }

    rule hire limit(1) when(caps >= price[follower])    // a value of an enum as an index and an argument
    {
        caps -= price[follower];
        follower = other(follower);
    }

    fallback rule pay_rent                  // only when no other rule of the stage applies
    {
        const int paid = math.min(caps, rent);     // fixed here, for the rest of the block
        int owed = rent - paid;             // a value of the block, which can change
        owed = with_interest(owed);
        caps -= paid;
        debt = owed;
        print($"paid {paid}, {caps} caps left");
        stage = tenpenny_tower;
    }
}

stage tenpenny_tower
{
    rule ghoul_negotiation when(tenpenny_alive && !tower_done)
    {
        tower_done = true;
    }

    rule shoot_tenpenny when(tenpenny_alive && !contract_done)
    {
        tenpenny_alive = false;
        contract_done = true;
    }
}

assert debt_means_poor invariably(debt == 0 || caps == 0);
assert affinity_budget invariably(fold.sum(companion x, affinity[x]) <= 4);
assert tower_story possibly(ends(both_done)) && possibly(fires(shoot_tenpenny));
assert small_debt invariably(!ends(both_done) || debt <= 3);    // every play that ends in both_done ends like this

checkpoint rich_start                       // extra starting state, checked too
{
    caps = 25;
    stage = tenpenny_tower;
}

ending both_done when(tower_done && contract_done)
{
    print($"{caps} caps, with {follower}");     // what this ending shows
}

ending with_fawkes when(!contract_done && follower == fawkes && fold.count(companion x, friendly(x)) >= 1);
fallback ending other;                      // where no other ending holds
```

`check` on this file reports `ending with_fawkes is unreachable`.
`shoot_tenpenny` always fires before the play can end, so `!contract_done` never holds there.

`ending other;` is the same as `ending other {}`: an ending that prints nothing.

### Values and types

- There are three types: `bool`, `int` and `enum`. They never convert.
- A variable of `int` is stored in a range, `int[min, max]` with both ends included; a `const`, a parameter and what a function gives have none.
  `clamp` says what storing a value outside the range does: it stops at the bound instead of failing. The start value has to be in the range all the same. `math.clamp(...)` bounds one value where it is written.
- A declaration with `[ ]` has one value for each constant. `= 0` starts them all with the same one, and `{ }` gives each its own: `int[0, 2] affinity[companion] = { [dogmeat] = 2, [fawkes] = 0 };`. A constant left out is an error.
- A `const` with `[ ]` is a table of such values. It is read like a variable: `price[fawkes]`.
- A value of an enum can be an index or an argument: `affinity[follower]` is the affinity of whoever follows now.
- An `int` has the range of 32 bits; what is worked out on the way has 64.
  Sums, differences and comparisons are exact; a product, quotient, remainder, what a function of `math` gives, and a value that is kept or printed, has to fit in 64 bits.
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

- A fold reads its body inside its own brackets, after a comma. `fold.sum(T x, price[x] * 2 + fee)` adds the fee for every constant, and `fold.sum(T x, price[x] * 2) + fee` once.
- `math.max(a, b)` compares two integers; `fold.max(T x, a[x])` goes through the constants of an enum.
- `==` and `!=` take two `int`s, two `bool`s or two values of one enum; the others compare only `int`s.
- `/` rounds toward zero, and `%` has the sign of its left side: `-7 / 2` is `-3` and `-7 % 2` is `-1`.
- `&&` and `||` stop once the answer is known, so `people != 0 && caps / people > 2` never divides by zero.

### Functions and rules

- A function is worked out at every call. It is called with `( )`, also without parameters. Each argument is worked out once, at the call, also one the function never reads.
- A function is compiled once, for any values of its parameters. A call whose values are known before the search, such as constants of an enum, is worked out then, and a short function is written in where it is called, so a condition split into functions is not slower.
- A function gives a `bool`, an `int` or a constant of an enum, by the type in front of its name.
- A function reads the state and never changes it, like a `const` method of C++. It cannot print or call itself, and every way through it has to reach a `return`.
  An `if` counts when both of its blocks do; a `foreach` counts when its block does, since every enum has a constant.
- A function takes enums, `int`s and `bool`s; the instances of a rule go only by enums.
- A block, also the block of a function, can declare its own values: `int owed = 0;`, a `bool` or a value of an enum. They have no range and can be changed until the block ends.
- A parameter and a `const` cannot be changed. A name in a block may hide a variable outside, but not a parameter or value around it.
- A rule is never called, so it has no `( )`. Like a variable with a value for each constant, it has an instance for each constant: `rule help[companion x]`, and `rule rest` has one.
  In a claim `fires(help)` asks about any instance, and `fires(help[dogmeat])` about one of them; `fires(help[follower])` about the one `follower` names in that state.

### Modules

One file is one module. `import common.state;` names `common/state.tap`.

- Every path starts at the folder of the file that is checked, whichever file it is written in.
- Other files see only names with `export`. The constants of an `enum` and the rules of a `stage` go with it.
- Imported names are not passed on. Files can import each other.
- An own name comes first. If two files export the same name, write `state.caps`.
- `town.help` is the rule of the stage `town`; where that stage has none, the one of the module `town`. If both have it, write `town.<stage>.help`.

`start` stands only in the file that is checked. A file without `start` has only its names and types checked.

The endings, asserts and checkpoints of every file that is used, also through other files, are in the story. To check only some, put them in files of their own and import those.

`math` and `fold` are built in. Each file that uses one needs its `import`: `import math;`, `import fold;`.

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

## Asserts

An assert is made of claims, joined by `!`, `&&` and `||`; conditions, functions and folds stand inside the claims. Each claim is about the state it is asked in: in an assert that is the start, and inside another claim each state it goes through.

| | in every state on the way | in some state on the way |
| --- | --- | --- |
| every play | `invariably(c)` | `inevitably(c)` |
| some play | | `possibly(c)` |

Inside a claim, a condition can also ask:

| | holds in a state where |
| --- | --- |
| `ends(e)` | the play has ended, in the ending `e`; `ends` alone, in any ending |
| `fires(r)` | the rule `r` can fire without an error; with `[ ]`, that one instance, also one an index picks by the state |
| `fires(r, c)` | some firing of `r` leads to a state where `c` holds |

Claims nest freely. In a story with an ending `peace` and a last stage `finale`:

```
assert possible possibly(ends(peace));                                                        // some play ends in peace
assert never_closed invariably(possibly(ends(peace)));                                        // from every state, peace can still come
assert only_shooting_ends_it invariably(tenpenny_dead || stage == finale || possibly(ends(peace)));    // nothing else closes it
assert can_be_missed possibly(!possibly(ends(peace)));                                        // it can close at all
assert forgiven_in_peace invariably(!ends(peace) || forgiven);                                // every play that ends in peace ends forgiven
assert always_ends inevitably(ends);                                                          // every play ends, none goes around forever
assert peace_after_shooting possibly(fires(shoot, possibly(ends(peace))));                    // one play shoots and still ends in peace
assert shooting_closes_peace !possibly(fires(shoot, possibly(ends(peace))));                  // no play does
```

If `never_closed` fails, the trace ends with the choice that closed the ending.
`inevitably(c)` fails where a play ends, or can go around forever, before `c` holds. Its trace is that play.
`invariably(possibly(ends(peace)))` only says that peace stays possible. Whether every play gets there, also one that keeps putting it off, `inevitably(ends(peace))` asks.
"After a loan, it is always paid back" is:

```
assert loan_is_repaid invariably(!loan_taken || inevitably(loan_paid));
```

- Each claim joined by `&&` is about plays of its own: `possibly(ends(both_done)) && possibly(fires(shoot_tenpenny))` holds when one play reaches the ending and another fires the rule. `fires(r, c)` asks about one play.
- `fires(r)` says the rule is a choice in that state that fires without an error; one whose change goes out of range is reported as that error. `inevitably(fires(r))` is therefore not "every play fires it": a play can come where it could fire and choose something else. To ask that, have the rule set a flag and ask `inevitably(flag)`.
- There is some play that never loses a condition: `!inevitably(!c)`.
- A fault inside a claim, such as a division by zero, is shown only where a condition reads that claim: `invariably(true || possibly(1 / n > 0))` reports nothing. Where some play gets to a state where it holds, it holds, whatever fails elsewhere.
- The claims of an assert, and the "unreachable" and "never fires" diagnostics, look only at plays from `start`.

## Checks

| Level | What |
| --- | --- |
| error | an ending is unreachable |
| error | dead end: no rule applies and no ending matches |
| error | two endings match one end state |
| error | endless loop: no ending or dead end can be reached |
| error | an assert fails |
| error | an `int` out of range, a division by zero, a product or a kept value past 64 bits, `math.clamp` or `math.wrap` with its low bound above its high one |
| error | mistakes in the text, such as names, types and argument counts |
| warning | a rule never fires |
| warning | a variable is never read, or its value never matters; read it in an `assert` if it is only a marker |
| information | why an ending is unreachable |
| hint | rule counters add 1,000,000 states or more |

Plays from a checkpoint are searched for dead ends, loops and range errors. Their traces begin with `trace: checkpoint <name>`.

### Fewer states

`check` leaves out what does not change the result. Only the number of states is smaller.

- It starts without the counters of `limit`, and brings back the ones that matter (counterexample-guided abstraction refinement).
- It forgets a variable once nothing later can read it.
- It settles beforehand what never changes: such conditions and variables, and rules that can never apply.

## Reference

Every keyword, the built-in modules, what each block holds, and the grammar.

### Keywords

These words are reserved and cannot be names: `true`, `false`, `import`, `export`, `enum`, `bool`, `int`, `const`, `clamp`, `start`, `ending`, `assert`, `checkpoint`, `rule`, `fallback`, `optional`, `limit`, `total`, `when`, `if`, `else`, `foreach`, `return`, `print`, `invariably`, `possibly`, `inevitably`, `ends`, `fires`.
`stage` is reserved too: it is a built-in value, the stage the play is in.

| Keyword | Where | Meaning |
| --- | --- | --- |
| `import` | directive | makes the exported names of another file, or a built-in module, visible in this one |
| `export` | before a declaration | other files can use the name; without it only this file can |
| `enum` | declaration | a finite set of constants; its name is also a variable type |
| `bool` | declaration | a true or false variable, optionally one per constant; with `( )` after the name, a function that gives a condition |
| `int` | declaration, before `[min, max]` | an integer variable with a range, optionally one per constant |
| `int` | declaration, before `name(` | a function that gives an integer |
| the name of an enum | declaration, before `name(` | a function that gives a constant of the enum |
| `const` | declaration and statement, before a type | a named `bool`, `int` or enum value that never changes, set before the play, or at its line in a block; with `[ ]`, outside a block only, a table, one value per constant |
| `bool`, `int`, the name of an enum | statement | a value of the block, without a range, that can change until the block ends |
| `start` | directive | the first stage of the main play |
| `stage` | declaration | a group of rules; only the current stage's rules can fire |
| `ending` | declaration | an end of play, reached where nothing applies and its condition holds |
| `assert` | declaration | claims about the search results, checked after the search |
| `checkpoint` | declaration | an extra starting state, made by statements on the `start` state |
| `rule` | stage body | a choice: an optional condition and a block of statements |
| `fallback` | before `rule` | fires only when no ordinary rule of the stage applies |
| `fallback` | before `ending` | the ending where no other ending holds; one at most, without a condition |
| `optional` | before `rule` | a choice the player can accept or decline, decided once; `fallback optional rule` offers it only when no ordinary rule of the stage applies |
| `limit` | rule head | each instance fires at most N times |
| `total` | rule head | all instances together fire at most N times |
| `when` | rule head, ending | the condition under which the rule fires or the ending matches |
| `clamp` | declaration, before `int` | out-of-range results stop at the bound instead of failing |
| `true`, `false` | `bool` value | the two bool values |
| `stage` | condition, on either side of `==` or `!=` | compares the current stage with a stage name |
| `invariably` | assert, before `(` | the condition holds in every state reached from here: `start`, or the state a claim around it is in |
| `possibly` | assert, before `(` | some state reached from here satisfies the condition |
| `inevitably` | assert, before `(` | every play from here comes to a state where the condition holds |
| `ends` | inside a claim | the play has ended here; with `(ending)`, in that ending |
| `fires` | inside a claim, before `(` | the rule, or with `[ ]` that one instance, can fire here; `fires(rule, condition)`: some firing of it here leads to a state where the condition holds |
| `stage` | statement, before `=` | goes on in another stage; the statements after it still run |
| `if`, `else` | statement | runs one block or the other |
| `foreach` | statement, before `(T x)` | runs a block once per constant |
| `return` | statement in a function | ends the function with a value |
| `print` | statement, before `(` | shows a line of text; `$"..."` puts values in it |

### Built-in modules

`math` and `fold` are modules that come with Tapestry. Their names are not reserved, but no file can have them, and each file that calls them needs `import math;` or `import fold;`.

| Function | Gives | Meaning |
| --- | --- | --- |
| `math.min(a, b)`, `math.max(a, b)` | `int` | the lesser or greater of two integers |
| `math.clamp(value, low, high)` | `int` | the value, kept between two bounds |
| `math.wrap(value, low, high)` | `int` | the value on a ring of the integers from `low` to `high`, as in `math.wrap(day + 1, 0, 6)` |
| `math.abs(a)`, `math.sign(a)` | `int` | the size of an integer, and -1, 0 or 1 by its sign |
| `math.divide_and_round_up(a, b)`, `math.divide_and_round_down(a, b)`, `math.divide_and_round_nearest(a, b)` | `int` | `a / b` rounded up, down or to the nearest integer, whatever the signs; halves go away from zero |
| `fold.all(T x, c)`, `fold.any(T x, c)` | `bool` | `c` holds for every constant of the enum `T`, or for some |
| `fold.count(T x, c)` | `int` | how many constants make `c` hold |
| `fold.sum(T x, n)`, `fold.min(T x, n)`, `fold.max(T x, n)` | `int` | the sum, least or most of `n` over the constants |

### Blocks

| Block | Holds |
| --- | --- |
| `enum` | names |
| `stage` | rules |
| `rule`, `checkpoint` | every statement but `return` |
| `ending` | statements that change only its own values: `print`, `if`, `else`, `foreach`, `const`, its values |
| a function | statements that work out a value and change only its own values: `return`, `if`, `else`, `foreach`, `const`, its values |
| `if`, `else`, `foreach` | what the block around it holds |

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
            | [ "export" ] [ "fallback" ] "ending" name [ "when" "(" expression ")" ] ( block | ";" )    (* no condition after "fallback" *)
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
            | [ "const" ] type name "=" expression ";" ;    (* without "const", a value of the block that can change *)
if          = "if" "(" expression ")" block [ "else" ( block | if ) ] ;
text        = quoted | "$" quoted ;    (* "{" expression "}" in the second shows a value, "{{" and "}}" are braces *)

expression  = conjunction { "||" conjunction } ;
conjunction = equality { "&&" equality } ;
equality    = sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) sum ] ;    (* one comparison; two in a row need ( ) *)
sum         = product { ( "+" | "-" ) product } ;
product     = prefix { ( "*" | "/" | "%" ) prefix } ;
prefix      = { "!" | "-" } operand ;
fold        = "all" | "any" | "count" | "sum" | "min" | "max" ;    (* functions of the built-in module `fold` *)
operand     = integer
            | "true" | "false"
            | "stage"
            | reference
            | "(" expression ")"
            | "fold" "." fold "(" path name "," expression ")"
            | "math" "." ( "abs" | "sign" ) "(" expression ")"
            | "math" "." ( "min" | "max" | "divide_and_round_up" | "divide_and_round_down" | "divide_and_round_nearest" ) "(" expression "," expression ")"
            | "math" "." ( "clamp" | "wrap" ) "(" expression "," expression "," expression ")"
            | quantified    (* only in an assert, inside a claim *)
            | "ends" [ "(" path ")" ]
            | "fires" "(" path [ "[" expression { "," expression } "]" ] [ "," expression ] ")" ;
reference   = path [ "[" expression { "," expression } "]" | "(" [ expression { "," expression } ] ")" ] ;
variable    = path [ "[" expression { "," expression } "]" ] ;
path        = name { "." name } ;

claim       = claim_and { "||" claim_and } ;
claim_and   = claim_not { "&&" claim_not } ;
claim_not   = "!" claim_not
            | "(" claim ")"
            | quantified ;
quantified  = ( "invariably" | "possibly" | "inevitably" ) "(" expression ")" ;
```

## Performance

Time and peak memory of `tapestry check` for stories of 10^5, 10^6 and 10^7 states.

| Threads \ states | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.06 s / 14 MB | 0.74 s / 74 MB | 8.71 s / 496 MB |
| 2 | 0.04 s / 14 MB | 0.43 s / 78 MB | 4.92 s / 516 MB |
| 4 | 0.03 s / 15 MB | 0.26 s / 80 MB | 2.93 s / 520 MB |
| 8 | 0.03 s / 16 MB | 0.19 s / 94 MB | 2.05 s / 541 MB |
| 16 | 0.03 s / 17 MB | 0.18 s / 98 MB | 1.95 s / 583 MB |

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
code --install-extension tapestry-0.6.1.vsix
```

Put `target/release/tapestry` on `PATH`, or set `tapestry.serverPath`.

In a folder, every `.tap` file with a `start` is checked as its own story.

## License

[PolyForm Shield 1.0.0](LICENSE.md): free to use, change and share, including for commercial games.
You may not offer a product that competes with Tapestry itself.
