# Tapestry

[English](README.md)

Lane Thomas Holloway의 [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455)(텍사스 대학교 오스틴 박사 학위 논문, 2016)와 Chris Martens의 [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784)(AIIDE 2015)를 기반으로 만들었습니다.

게임의 이야기 흐름을 컴파일러처럼 검사합니다. 가능한 모든 플레이를 탐색해서 도달할 수 없는 엔딩, 막다른 길, 끝나지 않는 순환, 실패한 assert, 범위를 벗어난 값을 찾고, 각 문제를 재현하는 가장 짧은 경로를 함께 보여 줍니다.

Holloway에서는 모델과 검사 방식을 가져왔습니다. 이야기를 고정된 변수들 위의 상태 기계로 보고, Holloway의 도구가 SPIN 모델 체커로 했던 것처럼 모든 플레이를 탐색합니다.
Ceptre에서는 구조를 가져왔습니다. 적용할 규칙이 없으면 끝나는 스테이지, 플레이어의 선택지로서의 규칙, 파라미터가 있는 규칙이 여기서 왔습니다.
Ceptre의 선형 논리는 쓰지 않습니다. 자원은 범위가 있는 `int`로 나타내서, 탐색할 상태 수가 유한하게 유지됩니다.
문법은 C 스타일입니다. `int[0, 30]` 같은 정수 범위와 `sum(T x)` 같은 묶음 연산자는 UPPAAL에서 가져왔고, 모듈은 Rust 형식입니다.

```
tapestry [check] story.tap [--threads N]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
```

- `check`: 모든 플레이를 빠짐없이 탐색합니다. 명령을 생략하면 이 명령이 실행됩니다. 도달한 엔딩마다, `start`에서 시작한 플레이가 그 엔딩으로 끝나는 서로 다른 끝 상태가 몇 개인지 함께 출력합니다. 엔딩이 읽는 변수의 값이 다를 때만 다른 끝 상태로 셉니다. 엔딩이 출력하는 값의 범위도 보여 줍니다. 모든 코어를 쓰며, `--threads N`으로 스레드 수를 정할 수 있습니다. 몇 개로 돌려도 결과는 같습니다.
- `run`: 규칙의 `weight`에 따라 선택지를 골라 무작위로 플레이합니다. 플레이가 어떻게 끝났는지, 엔딩이 출력한 값, 각 `int`의 마지막 값 범위를 출력합니다.
- `play`: 직접 한 단계씩 진행합니다. 선택지 번호를 입력하고, `u`로 되돌리고, `0`으로 끝냅니다.
- `dot`: 전체 상태 그래프를 GraphViz 형식으로 출력합니다. 엔딩은 이중 원으로, 막다른 길은 빨간색으로 표시합니다.
- `lsp`: 표준 입출력으로 통신하는 언어 서버입니다. 편집기 확장이 이 명령을 실행합니다.

## 예시

Holloway의 논문(2016, 6.1절)은 폴아웃 3의 두 퀘스트, Tenpenny Tower와 You Gotta Shoot 'em in the Head가 한 인물을 공유한다는 사실을 찾아냈습니다. 이를 단순하게 옮기면 다음과 같습니다.

```
bool 텐페니_사망 = false;
bool 타워_완료 = false;
bool 계약_완료 = false;

start 텐페니_타워;

stage 텐페니_타워 {
    rule 구울_입주_협상 when !텐페니_사망 && !타워_완료 { 타워_완료 = true; }
    rule 텐페니_처형 when !텐페니_사망 && !계약_완료 {
        텐페니_사망 = true;
        계약_완료 = true;
    }
}

ending 둘_다_완료 when 타워_완료 && 계약_완료;
```

```
$ tapestry 텐페니.tap
error: dead end: no rule applies and no ending matches
 --> 텐페니.tap:7:7
  |
7 | stage 텐페니_타워 {
  |       ^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `텐페니_타워` -> 텐페니_타워.텐페니_처형
  = state: stage `텐페니_타워`, 텐페니_사망 = true, 타워_완료 = false, 계약_완료 = true

4 states, endings reached: 둘_다_완료 (1)
```

텐페니를 먼저 처형하면 타워 퀘스트의 평화로운 분기가 닫힙니다.

## 언어 (`.tap`, UTF-8)

타입을 앞에 쓰고, 문장과 선언은 `;`로 끝나며, 블록은 `{ }`로 씁니다.
이름에는 한글을 포함한 모든 유니코드 식별자를 쓸 수 있습니다. `//`부터 줄 끝까지, 그리고 `/* */` 사이는 주석입니다.

타입은 `bool`, 양 끝을 포함하는 `int[min, max]`, 그리고 각 `enum`의 세 종류입니다.
타입은 암묵적으로 변환되지 않습니다. 조건은 `bool`이어야 하고, 산술에는 `int`만 쓸 수 있으며, enum은 같은 enum끼리만 비교합니다.
연산자는 먼저 묶이는 것부터 값 앞의 `!`와 `-`, `*` `/` `%`, `+` `-`, `<` `<=` `>` `>=`, `==` `!=`, `&&`, `||` 순서이고, 어디서든 `( )`로 묶을 수 있습니다.
`int`는 32비트 `int`와 같은 범위의 정수이고, 평범한 십진수로 씁니다. 계산 중간의 값은 64비트입니다.
`float`는 없습니다. 비율은 `int[0, 100] 확률 = 50;`처럼 정수로 씁니다. `++`, `--`, `?:`, `switch`도 없습니다.

모든 기능을 한 번씩 쓰는 예시입니다. 파일은 두 개입니다.

```
// 동료들.tap
export enum 동료 { 도그미트, 파우크스 }            // 상수의 유한한 집합
export clamp int[0, 2] 호감[동료] = 0;         // 범위를 넘으면 오류 대신 경계에서 멈춥니다
export bool 친함(동료 x) { return 호감[x] >= 충분; }    // 조건을 돌려주는 함수, ( )로 부릅니다
const int 충분 = 2;                          // `export`가 없으면 이 파일에서만 보입니다
```

```
// main.tap
import 동료들;                                 // 같은 폴더의 동료들.tap
import math;                                 // 내장 모듈

const int 월세 = 3;                          // 이름 붙인 정수, 바뀌지 않습니다
const int 캡_상한 = 30;
int 이자_포함(int 원금) { return 원금 + 원금 / 2; }    // 정수를 받아 정수를 돌려주는 함수

bool 텐페니_생존 = true;                       // 모든 변수에는 시작값이 필요합니다
bool 타워_완료 = false;
bool 계약_완료 = false;
int[0, 캡_상한] 캡 = 5;                        // 0부터 30까지, 양 끝을 포함하는 정수
int[0, 10] 빚 = 0;
bool 떠남[동료] = false;                      // 상수마다 bool 하나, [ ]로 인덱스합니다
동료 동행 = 도그미트;                           // enum의 상수 하나를 담습니다

start 메가톤;                                 // 메인 플레이의 첫 스테이지

stage 메가톤 {
    rule 약탈 limit 3 weight 2 { 캡 += 3; }     // 최대 3번, `run`에서 두 배로 자주 고름
    rule 돕기(동료 x) when !떠남[x] && 호감[x] < 2 { 호감[x] += 1; }

    rule 내보내기(동료 x, 동료 y) limit 1 when x != y && 친함(y) && !떠남[x] {
        떠남[x] = true;
        동행 = y;
        foreach (동료 z) { 호감[z] = 0; }
    }

    offer rule 노예상과_거래 { 캡 *= 2; }        // 받거나 거절하거나, 한 번만

    default rule 월세_내기 {                    // 같은 스테이지의 다른 규칙이 하나도 맞지 않을 때만
        const int 낸_돈 = math.min(캡, 월세);    // 이 줄에서 정해져서 블록이 끝날 때까지 그대로입니다
        캡 -= 낸_돈;
        빚 = 이자_포함(월세 - 낸_돈);
        print($"{낸_돈} 냄, 남은 캡 {캡}");
        stage = 텐페니_타워;
    }
}

stage 텐페니_타워 {
    rule 구울_입주_협상 when 텐페니_생존 && !타워_완료 { 타워_완료 = true; }
    rule 텐페니_처형 when 텐페니_생존 && !계약_완료 {
        텐페니_생존 = false;
        계약_완료 = true;
    }
}

assert 빚지면_가난 always(빚 == 0 || 캡 == 0);
assert 호감_예산 always(sum(동료 x) 호감[x] <= 4);
assert 타워_이야기 reachable(둘_다_완료) && fires(텐페니_처형);

checkpoint 부자로_시작 { 캡 = 25; stage = 텐페니_타워; }    // 추가 시작 상태, 이것도 검사합니다

ending 둘_다_완료 when 타워_완료 && 계약_완료 {
    print($"캡 {캡}, 동행 {동행}");              // 이 엔딩에서 보여 줄 값
}

ending 파우크스와_함께 when 타워_완료 && 동행 == 파우크스 && count(동료 x) 친함(x) >= 1;
ending 그_외;                                 // 조건 없음: 항상 맞습니다
```

이 파일을 `check`하면 `ending 파우크스와_함께 is unreachable`과 함께 힌트가 나옵니다. 플레이가 끝나기 전에 `텐페니_처형`이 항상 발동하기 때문에 `둘_다_완료`가 항상 먼저 맞아떨어진다는 힌트입니다. 엔딩은 적힌 순서대로 확인합니다.

### 문법 요소

언어를 이루는 요소입니다.

| | 요소 | 단어 |
| --- | --- | --- |
| 선언 | 파일 | `import`, `start` |
| | 타입과 값 | `enum`, `bool`, `int`, enum 타입의 변수, `const` |
| | 함수 | `bool 이름(...)`, `int 이름(...)` |
| | 흐름 | `stage`, `rule`, `ending`, `checkpoint` |
| | 검사 | `assert` |
| 한정자 | 선언 앞 | `export`, `clamp`, `default`, `offer` |
| 절 | 규칙이나 엔딩의 이름 뒤 | `when`, `limit`, `weight` |
| 문장 | 변경 | `x = ...;`, `x += ...;` 등, `stage = ...;` |
| | 흐름 | `if`, `else`, `foreach`, `return` |
| | 블록 안의 선언 | `const` |
| | 출력 | `print` |
| 표현식 | 값 | 정수, `true`, `false`, 이름 |
| | 연산자 | 논리, 비교, 산술, 그리고 묶음 연산자 `all`, `any`, `count`, `sum`, `min`, `max` |
| | 함수 | `math.min`, `math.max`, `math.clamp`, `times`, 직접 선언한 함수 |
| | 주장 | `always`, `sometimes`, `reachable`, `fires` |

블록마다 넣을 수 있는 것이 다릅니다.

| 블록 | 넣을 수 있는 것 |
| --- | --- |
| `enum` | 이름 |
| `stage` | 규칙 |
| `rule`, `checkpoint` | `return`을 뺀 모든 문장 |
| `ending` | 아무것도 바꾸지 않는 문장: `print`, `if`, `else`, `foreach`, `const` |
| 함수 | 값을 계산하는 문장: `return`, `if`, `else`, `foreach`, `const` |
| `if`, `else`, `foreach` | 바깥 블록에 넣을 수 있는 것 |

### 키워드

키워드는 문맥 키워드입니다. 문법상 키워드가 와야 하는 자리에서만 키워드로 읽기 때문에, 이름으로도 쓸 수 있습니다.
예외는 `stage` 하나입니다. 어디서나 쓸 수 있는 내장 값이고, 플레이가 있는 현재 스테이지를 뜻합니다. 그래서 다른 것에 `stage`라는 이름을 붙일 수 없습니다.

| 키워드 | 위치 | 뜻 |
| --- | --- | --- |
| `import` | 선언 | 다른 파일이 내보낸 이름이나 내장 모듈 `math`를 이 파일에서 쓸 수 있게 합니다 |
| `export` | 선언 앞 | 이름을 내보내서 다른 파일에서도 쓸 수 있게 합니다. 없으면 이 파일에서만 씁니다 |
| `enum` | 선언 | 상수의 유한한 집합. 이름은 변수 타입으로도 씁니다 |
| `bool` | 선언 | 참 또는 거짓인 변수. 상수마다 하나씩 둘 수도 있습니다. 이름 뒤에 `( )`가 있으면 조건을 돌려주는 함수입니다 |
| `int` | 선언, `[min, max]` 앞 | 범위가 있는 정수 변수. 상수마다 하나씩 둘 수도 있습니다 |
| `int` | 선언, `이름(` 앞 | 정수를 돌려주는 함수 |
| `const` | 선언, 문장 | 이름 붙인 `bool`이나 `int` 값. 블록 밖에서는 플레이 전에, 블록 안에서는 그 줄에서 정해지고 바뀌지 않습니다 |
| `start` | 선언 | 메인 플레이의 첫 스테이지 |
| `stage` | 선언 | 규칙의 묶음. 현재 스테이지의 규칙만 발동합니다 |
| `ending` | 선언 | 플레이의 끝. 적용할 규칙이 없을 때 적힌 순서대로 맞춰 봅니다 |
| `assert` | 선언 | 탐색 결과에 대한 주장. 탐색이 끝난 뒤 확인합니다 |
| `checkpoint` | 선언 | `start` 상태에 문장을 적용해 만든 추가 시작 상태 |
| `rule` | 스테이지 본문 | 선택지: 생략할 수 있는 조건과 문장 블록 |
| `default` | `rule` 앞 | 같은 스테이지의 일반 규칙이 하나도 적용되지 않을 때만 발동합니다 |
| `offer` | `rule` 앞 | 받거나 거절할 수 있는 선택지. 한 번만 결정합니다 |
| `limit` | 규칙 머리 | 최대 N번까지만 발동합니다 |
| `weight` | 규칙 머리 | `run`이 이 규칙을 고를 가능성 (기본 1) |
| `when` | 규칙 머리, 엔딩 | 규칙이 발동하거나 엔딩이 맞는 조건 |
| `clamp` | 선언, `int` 앞 | 범위를 넘으면 오류 대신 경계에서 멈춥니다 |
| `true`, `false` | `bool` 값 | bool의 두 값 |
| `all`, `any` | 조건, `(T x)` 앞 | 모든 상수 또는 어떤 상수에 대해 성립합니다 |
| `count` | 정수, `(T x)` 앞 | 조건을 만족하는 상수의 개수 |
| `sum`, `min`, `max` | 정수, `(T x)` 앞 | 모든 상수에 걸친 정수의 합, 최솟값, 최댓값 |
| `math.min`, `math.max` | 정수, `(` 앞 | 두 정수 중 작은 값, 큰 값 |
| `math.clamp` | 정수, `(` 앞 | `math.clamp(값, 하한, 상한)`: 두 경계 사이로 맞춘 값 |
| `times` | 정수, `(` 앞 | `limit`가 있는 규칙이나 `offer`가 발동한 횟수 |
| `stage` | 조건, `==`나 `!=`의 어느 쪽이든 | 현재 스테이지를 스테이지 이름과 비교합니다 |
| `always` | assert, `(` 앞 | `start`에서 도달할 수 있는 모든 상태에서 조건이 참입니다 |
| `sometimes` | assert, `(` 앞 | `start`에서 도달할 수 있는 어떤 상태에서 조건이 참입니다 |
| `reachable` | assert, `(` 앞 | `start`에서 시작한 어떤 플레이가 그 엔딩으로 끝납니다 |
| `fires` | assert, `(` 앞 | `start`에서 시작한 어떤 플레이에서 그 규칙이 발동합니다 |
| `stage` | 문장, `=` 앞 | 다른 스테이지로 옮깁니다. 뒤의 문장도 그대로 실행됩니다 |
| `if`, `else` | 문장 | 조건에 따라 한쪽 블록만 실행합니다 |
| `foreach` | 문장, `(T x)` 앞 | 상수마다 블록을 한 번씩 실행합니다 |
| `return` | 함수의 문장 | 함수를 끝내고 값을 돌려줍니다 |
| `print` | 문장, `(` 앞 | 글 한 줄을 보여 줍니다. `$"..."`에는 값을 넣을 수 있습니다 |

### 문법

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

참고:
- `동료 동행 = 도그미트;`는 enum 타입의 변수를 선언합니다. 첫 이름이 enum이고, 시작값은 그 enum의 상수 하나입니다.
- 파라미터와 묶음 연산자, `foreach`의 변수는 타입을 앞에 씁니다: `(동료 x)`.
- 파라미터와 블록 안의 `const`는 바깥의 같은 이름을 가립니다. 값은 바꿀 수 없습니다. 블록 안의 `const`에는 그것을 둘러싼 파라미터나 `const`와 같은 이름을 붙일 수 없습니다.
- 함수는 부를 때마다 계산합니다. 그래서 변수를 읽으면 항상 지금 값이 나옵니다. 상태를 바꾸거나 출력할 수 없고, 자기 자신을 다시 부를 수 없으며, 어느 길로 가도 `return`에 닿아야 합니다. 파라미터는 enum과 `int`이고, 없어도 됩니다.
- 블록 밖의 `const`는 플레이 전에 정해지므로 변수를 읽을 수 없습니다. 변수를 따라가는 값은 함수로 씁니다.
- 인덱스가 있는 변수는 `[ ]`로 읽고 씁니다. 함수는 파라미터가 없어도 `( )`로 부르고, `times` 안의 규칙 인스턴스도 `( )`로 씁니다.
- `==`와 `!=`는 `int` 둘이나 같은 enum의 값 둘을 비교합니다. `<`, `<=`, `>`, `>=`는 `int`만 비교합니다. `bool`은 비교하지 않습니다.
- `x = 값;`은 어떤 변수든 바꿉니다. `bool`에는 조건을 대입할 수도 있습니다(`가난 = 캡 < 3;`). `+=`, `-=`, `*=`, `/=`, `%=`는 `int`를 바꿉니다.
- `/`는 소수점 아래를 0 쪽으로 버리고, `%`의 결과는 왼쪽 값의 부호를 따릅니다. `-7 / 2`는 `-3`이고 `-7 % 2`는 `-1`입니다.
- `&&`와 `||`는 답이 정해지면 바로 멈춥니다. 그래서 `사람 != 0 && 캡 / 사람 > 2`는 0으로 나누지 않습니다.
- 묶음 연산자는 `!`만큼 먼저 묶여서, 바로 뒤의 이름 하나나 `( )`에만 적용됩니다. 그래서 `count(T x) a[x] >= 2`는 개수를 비교합니다. 안에서 비교하려면 `all(T x) (v[x] >= 2)`, `!(캡 >= 2)`처럼 괄호로 씁니다.
- `math.max(a, b)`는 두 정수를 비교하고, `max(T x) a[x]`는 enum의 상수를 모두 훑습니다.
- 규칙의 파라미터는 enum입니다. 상수마다 선택지가 하나씩 생기기 때문입니다. `int` 파라미터는 함수만 받습니다.
- 범위의 경계, `limit`, `weight`, 시작값은 플레이 전에 계산하므로 변수를 읽을 수 없습니다.
- `always`, `sometimes`, `reachable`, `fires`는 `assert`에서만 쓰고, `!`, `&&`, `||`로 잇습니다. 게임 변수는 그중 `always(...)`와 `sometimes(...)` 안에서만 쓸 수 있습니다.
- 같은 이름의 규칙이 여러 스테이지에 있으면 `times`와 `fires` 안에서 `stage.rule`로 한 스테이지의 규칙을 가리킵니다.

### 모듈

파일 하나가 모듈 하나이고, 파일 이름이 모듈 이름입니다.

- `import 상태;`는 `상태.tap`이 내보낸 이름을 이 파일에서 쓸 수 있게 합니다. `import 공용.상태;`는 `공용/상태.tap`을 가리킵니다.
- 경로는 어느 파일에 적든 검사하는 파일의 폴더에서 시작합니다. 그래서 `공용/상태.tap`에서도 `import 공용.돈;`으로 `공용/돈.tap`을 가리킵니다.
- 선언 앞에 `export`가 없는 이름은 그 파일에서만 보입니다. `enum`을 내보내면 그 상수도, `stage`를 내보내면 그 규칙도 함께 내보냅니다.
- 파일에서 보이는 이름은 자기 이름과, `import`한 파일이 내보낸 이름뿐입니다. 그 파일이 다시 `import`한 이름은 전달되지 않습니다.
- 자기 파일의 이름이 먼저입니다. `import`한 두 파일이 같은 이름을 내보내면 `상태.캡`처럼 어느 쪽인지 적습니다.
- 파일끼리 서로 `import`해도 되고, 각 파일은 한 번만 읽습니다.
- `start`는 검사하는 파일에만 씁니다. `import`한 파일의 assert와 체크포인트도 함께 검사합니다.
- 엔딩은 `import`한 파일의 것을 `import` 순서대로 먼저 맞춰 보고, 자기 파일의 것을 마지막에 맞춰 봅니다.
- `math`는 내장 모듈입니다. 쓰는 파일마다 `import math;`를 적고, 함수는 항상 앞에 `math.`을 붙여 씁니다. 다른 파일에 이 이름을 붙일 수는 없습니다.
- `start`가 없는 파일을 `check`하면 이름과 타입만 검사합니다.

### 출력

`print`는 이야기를 바꾸지 않고 값을 보여 줍니다.
`print`는 특수한 경우입니다. 함수 호출처럼 쓰지만 값을 돌려주지 않는 문장이고, 문자열은 여기에만 쓸 수 있습니다.

- 규칙이나 체크포인트에 쓰면, `play`는 그 규칙을 고를 때 보여 주고 `check`는 재현 경로에서 그 규칙 옆에 보여 줍니다.
- 엔딩에 쓰면, `play`는 플레이가 끝날 때 보여 주고, `check`는 그 엔딩에 도달하는 모든 플레이에서 각 값의 범위를, `run`은 최솟값, 평균, 최댓값을 보여 줍니다.

```
314 states, endings reached: 둘_다_완료 (2), 그_외 (2)
ending `둘_다_완료` prints:
  캡 [11, 25], 동행 {도그미트, 파우크스}
```

규칙에서 출력하는 값은 상태 수를 늘리지 않습니다. 엔딩에서 출력하는 값은 끝까지 구별해야 해서 상태 수가 늘 수 있습니다.

## 의미

문법은 C처럼 생겼지만, 규칙은 누군가 호출하는 함수가 아니라 플레이어가 고를 수 있는 선택지입니다.

- 상태는 현재 스테이지와 모든 변수, 규칙 카운터로 이루어집니다.
- 각 상태에서는 현재 스테이지의 규칙 중 조건이 맞는 규칙이 모두 플레이어의 선택지입니다. 맞는 규칙이 없으면 `default` 규칙이 선택지가 됩니다.
- `offer rule`은 거절하는 선택지를 하나 더 만듭니다. 둘 중 어느 쪽을 고르든 그 제안은 결정된 것으로 남습니다.
- 문장은 적힌 순서대로 실행되고, 각 문장은 앞의 문장이 남긴 상태를 봅니다.
- 아무 규칙도 적용되지 않으면 플레이가 끝나고, 조건이 맞는 첫 번째 엔딩에 도달합니다.
- `int`를 범위 밖으로 보내는 문장은 오류입니다. 단, `clamp`인 `int`는 경계에서 멈춥니다.
- 스테이지는 Holloway의 atomic section 역할도 합니다. 현재 스테이지의 규칙만 발동할 수 있기 때문입니다.
- 사이드 퀘스트 게이트("A 이후에 열리고 B 이후에 닫힌다")는 bool이나 `times`에 대한 조건으로 씁니다.
- 이야기에 대한 판정은 모두 `start`에서 시작한 플레이만 봅니다. `always`, `sometimes`, `reachable`, `fires`와 "도달 불가", "발동하지 않음" 진단이 여기에 해당합니다. 그래서 `always(x)`는 `!sometimes(!x)`와 같습니다.
- `offer rule`을 거절한 것은 발동으로 치지 않습니다. `fires`와 `times` 모두 그렇습니다.
- `assert`에 이름이 나온 규칙과 엔딩은 assert가 판정합니다. 그래서 "발동하지 않음"이나 "도달 불가" 진단을 따로 내지 않습니다.

## 검사 항목

진단은 Language Server Protocol의 네 단계를 씁니다.

- error: `start`에서 도달할 수 없는 엔딩
- error: 막다른 길 (적용할 규칙이 없고 맞는 엔딩도 없음)
- error: 끝나지 않는 순환 (규칙은 계속 적용되지만 엔딩에도 막다른 길에도 도달할 수 없음)
- error: 실패한 assert. 각 부분의 결과와, 있으면 재현 경로를 함께 보여 줍니다
- error: 범위를 벗어난 `int`
- error: 0으로 나누기, 64비트를 넘는 정수, 하한이 상한보다 큰 `math.clamp`. 재현 경로를 함께 보여 줍니다
- error: 이름, 타입, 인자 개수, 빠진 시작값, 자기 자신을 참조하는 const, 내보내지 않은 이름
- warning: 한 번도 발동하지 않는 규칙
- warning: 어디에서도 읽히지 않는 변수 (표시용이라면 `assert`에서 읽으면 됩니다)
- information: 엔딩에 도달할 수 없는 이유 (플레이가 끝날 때 한 번도 참이 되지 않는 조건 부분, 또는 동시에 참이 되지 않는 부분들)
- hint: 앞선 엔딩이 항상 먼저 맞아떨어짐
- hint: 규칙 카운터가 상태 수를 크게 늘림 (탐색한 상태가 100만 개 이상이고 4배 이상 늘어난 경우). 가장 많이 늘리는 규칙을 함께 보여 줍니다

다른 곳에서 읽지 않는 `limit`은 상태 수만 늘리고 결과는 바꾸지 않는 경우가 많습니다.
그래서 처음에는 그런 카운터를 빼고 탐색하고, 결과에 영향을 주는 카운터만 되살려 다시 탐색합니다(counterexample-guided abstraction refinement).
결과는 모든 카운터를 넣고 탐색했을 때와 같고, 출력되는 상태 수만 줄어듭니다.
뒤에서 아무도 읽지 않게 된 변수도 잊습니다. 그래서 지난 일만 다른 플레이는 하나로 합쳐서 탐색합니다.

체크포인트도 함께 탐색해서, 플레이를 망가뜨리는 문제를 찾습니다. 체크포인트에서 나온 막다른 길, 순환, 범위 오류에는 `trace: checkpoint <이름>`이 붙습니다.
100단계를 넘는 재현 경로는 앞뒤 50단계만 보여 줍니다.

## 성능

Windows 11, Ryzen 7 5800H(8코어 16스레드), 메모리 32GB인 PC에서 `tapestry check`로 쟀습니다.
서로 독립된 `int[0, 9]` 변수가 5, 6, 7개 있고 변수마다 값을 올리는 규칙이 하나씩 있는 스토리라서, 상태 수가 10^5, 10^6, 10^7개입니다.
시간은 다섯 번 이상 잰 값의 중앙값이고, 프로그램이 시작하는 시간도 들어 있습니다.

| 스레드 \ 상태 수 | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.06초 | 0.81초 | 10.63초 |
| 2 | 0.06초 | 0.51초 | 6.67초 |
| 4 | 0.06초 | 0.38초 | 4.54초 |
| 8 | 0.07초 | 0.32초 | 3.21초 |
| 16 | 0.08초 | 0.34초 | 3.24초 |
| 최대 메모리 (모든 스레드 수 중) | 16MB | 83MB | 516MB |

`check`는 남은 메모리가 부족해지거나 상태가 2^31 - 1개(2,147,483,647개)를 넘으면 에러를 내고 멈춥니다.
상태 사이의 이동은 2^61 - 1개까지 셀 수 있어서, 항상 메모리가 먼저 부족해집니다.
언어 서버는 저장할 때마다 오래 기다리지 않도록 상태 10,000,000개에서 멈춥니다.
서로 독립된 플래그는 하나 늘 때마다 상태 수를 두 배로 만들고, 시간과 메모리도 두 배로 늘립니다.

파라미터를 모두 채운 스토리가 남은 메모리의 절반을 넘게 쓸 것으로 예상되면 탐색을 시작하기 전에 에러로 알려 줍니다.

## 편집기 지원

`editors/vscode`에는 `tapestry lsp`를 실행하는 VS Code 확장이 있습니다.

- 입력하는 동안 이름과 타입 오류를 보여 주고, 저장하면 바뀐 이야기만 백그라운드에서 전체 탐색을 실행합니다
- 정의로 이동, 참조 찾기, 이름 바꾸기를 지원합니다. 다른 파일까지 포함하고, 여러 이야기가 함께 쓰는 파일도 한 번에 바꿉니다
- 개요, 자동 완성, 호버를 지원합니다
- 문맥 키워드를 따르는 강조 표시를 지원합니다

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.4.0.vsix
```

`target/release/tapestry`를 `PATH`에 넣거나 `tapestry.serverPath`를 설정하세요. 폴더를 열면 `start`가 있는 `.tap` 파일마다 각각 하나의 이야기로 검사하고, 어느 이야기도 쓰지 않는 파일은 이름과 타입만 따로 검사합니다.

## 라이선스

[PolyForm Shield 1.0.0](LICENSE.md): 상업용 게임을 포함해 자유롭게 쓰고, 고치고, 공유할 수 있습니다. 다만 Tapestry와 경쟁하는 제품을 제공해서는 안 됩니다.
