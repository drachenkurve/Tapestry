# Tapestry

[English](README.md)

Lane Thomas Holloway의 [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455)(텍사스 대학교 오스틴 박사 학위 논문, 2016)와 Chris Martens의 [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784)(AIIDE 2015)를 기반으로 만들었습니다.

게임의 이야기 흐름을 컴파일러처럼 검사합니다. 가능한 모든 플레이를 탐색해서 도달할 수 없는 엔딩, 막다른 길, 끝나지 않는 순환, 실패한 assert, 범위를 벗어난 값을 찾고, 각 문제를 재현하는 가장 짧은 경로를 함께 보여 줍니다.

Holloway에서는 모델과 검사 방식을 가져왔습니다. 이야기를 고정된 변수들 위의 상태 기계로 보고, Holloway의 도구가 SPIN 모델 체커로 했던 것처럼 모든 플레이를 탐색합니다.
Ceptre에서는 구조를 가져왔습니다. 적용할 규칙이 없으면 끝나는 스테이지, 플레이어의 선택지로서의 규칙, 파라미터가 있는 규칙이 여기서 왔습니다.
Ceptre의 선형 논리는 쓰지 않습니다. 자원은 범위가 있는 `int`로 나타내서, 탐색할 상태 수가 유한하게 유지됩니다.

```
tapestry [check] story.tap [--threads N]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
```

- `check`: 모든 플레이를 빠짐없이 탐색합니다. 명령을 생략하면 이 명령이 실행됩니다. 도달한 엔딩마다, `start`에서 시작한 플레이가 그 엔딩으로 끝나는 서로 다른 끝 상태가 몇 개인지 함께 출력합니다. 엔딩이 읽는 변수의 값이 다를 때만 다른 끝 상태로 셉니다. 모든 코어를 쓰며, `--threads N`으로 스레드 수를 정할 수 있습니다. 몇 개로 돌려도 결과는 같습니다.
- `run`: 규칙의 `weight`에 따라 선택지를 골라 무작위로 플레이합니다. 플레이가 어떻게 끝났는지와 각 `int`의 마지막 값 범위를 출력합니다.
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
    rule 구울_입주_협상 requires !텐페니_사망 && !타워_완료 { 타워_완료 = true; }
    rule 텐페니_처형 requires !텐페니_사망 && !계약_완료 {
        텐페니_사망 = true;
        계약_완료 = true;
    }
}

ending 둘_다_완료 requires 타워_완료 && 계약_완료;
```

```
$ tapestry 텐페니.tap
error: dead end: no rule applies and no ending matches
 --> 텐페니.tap:7:7
  |
7 | stage 텐페니_타워 {
  |       ^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `텐페니_타워` -> 텐페니_타워::텐페니_처형
  = state: stage `텐페니_타워`, 텐페니_사망 = true, 타워_완료 = false, 계약_완료 = true

4 states, endings reached: 둘_다_완료 (1)
```

텐페니를 먼저 처형하면 타워 퀘스트의 평화로운 분기가 닫힙니다.

## 언어 (`.tap`, UTF-8)

문법은 C++ 스타일입니다. 타입을 앞에 쓰고, 문장과 선언은 `;`로 끝나며, 블록은 `{ }`로 씁니다.
이름에는 한글을 포함한 모든 유니코드 식별자를 쓸 수 있습니다. `//`부터 줄 끝까지, 그리고 `/* */` 사이는 주석입니다.

타입은 `bool`, `int(min..max)`, 그리고 각 `enum`의 세 종류입니다.
타입은 암묵적으로 변환되지 않습니다. 조건은 `bool`이어야 하고, 산술에는 `int`만 쓸 수 있으며, enum은 같은 enum끼리만 비교합니다.
연산자도 C 스타일입니다. 논리 연산은 `!`, `&&`, `||`, 비교는 `==`, `!=`, `<`, `<=`, `>`, `>=`, 산술은 `+`, `-`를 씁니다.
묶이는 순서도 C++과 같습니다. 먼저 묶이는 것부터 `!`, `+`와 `-`, 비교, `&&`, `||` 순서이고, 어디서든 `( )`로 묶을 수 있습니다.
`int`는 32비트 C++ `int`와 같은 범위의 정수이고, 평범한 십진수로 씁니다. `++`, `--`, `*`, `/`는 없습니다.
`float`는 없습니다. 비율은 `int(0..100) 확률 = 50;`처럼 정수로 씁니다.

모든 기능을 한 번씩 쓰는 예시입니다.

```
import "동료.tap";                           // 다른 파일을 한 번 읽습니다. 경로는 이 파일 기준입니다.

enum 동료 { 도그미트, 파우크스 }                // 상수의 유한한 집합

const int 월세 = 3;                          // 이름 붙인 숫자
const int 캡_상한 = 30;
const bool 친함(동료 x) = 호감[x] >= 2;        // 이름 붙인 조건, ( )로 부릅니다

bool 텐페니_생존 = true;                       // 모든 변수에는 시작값이 필요합니다
bool 타워_완료 = false;
bool 계약_완료 = false;
bool 빚짐 = false;
bool 떠남[동료] = false;                      // 상수마다 bool 하나, [ ]로 인덱스합니다
int(0..캡_상한) 캡 = 5;                        // 범위가 있는 정수
clamp int(0..2) 호감[동료] = 0;               // 범위를 넘으면 오류 대신 경계에서 멈춥니다
동료 동행 = 도그미트;                           // enum의 상수 하나를 담습니다

start 메가톤;                                 // 메인 플레이의 첫 스테이지

stage 메가톤 {
    rule 약탈 limit 3 weight 2 { 캡 += 3; }     // 최대 3번, `run`에서 두 배로 자주 고름
    rule 돕기(동료 x) requires !떠남[x] && 호감[x] < 2 { 호감[x] += 1; }

    rule 내보내기(동료 x, 동료 y) limit 1
        requires x != y && 친함(y) && !떠남[x]
    {
        떠남[x] = true;
        동행 = y;
        for (동료 z) { 호감[z] = 0; }
    }

    offer rule 노예상과_거래 { 캡 += 5; }        // 받거나 거절하거나, 한 번만

    default rule 월세_내기 {                    // 같은 스테이지의 다른 규칙이 하나도 맞지 않을 때만
        if (캡 >= 월세) { 캡 -= 월세; } else { 빚짐 = true; }
        stage = 텐페니_타워;
    }
}

stage 텐페니_타워 {
    rule 구울_입주_협상 requires 텐페니_생존 && !타워_완료 { 타워_완료 = true; }
    rule 텐페니_처형 requires 텐페니_생존 && !계약_완료 {
        텐페니_생존 = false;
        계약_완료 = true;
    }
}

assert 빚지면_가난: always(!빚짐 || 캡 < 월세);
assert 호감_예산: always(sum(동료 x) 호감[x] <= 4);
assert 타워_이야기: reachable(둘_다_완료) && fires(텐페니_처형);

checkpoint 부자로_시작 { 캡 = 25; stage = 텐페니_타워; }    // 추가 시작 상태, 이것도 검사합니다

ending 둘_다_완료 requires 타워_완료 && 계약_완료;
ending 파우크스와_함께 requires 타워_완료 && 동행 == 파우크스 && count(동료 x) 친함(x) >= 1;
ending 그_외;                                 // 조건 없음: 항상 맞습니다
```

이 파일을 `check`하면 `ending 파우크스와_함께 is unreachable`과 함께 힌트가 나옵니다. 플레이가 끝나기 전에 `텐페니_처형`이 항상 발동하기 때문에 `둘_다_완료`가 항상 먼저 맞아떨어진다는 힌트입니다. 엔딩은 적힌 순서대로 확인합니다.

### 키워드

키워드는 문맥 키워드입니다. 문법상 키워드가 와야 하는 자리에서만 키워드로 읽기 때문에, 이름으로도 쓸 수 있습니다.
예외는 `stage` 하나입니다. C++의 `this`처럼 어디서나 쓸 수 있는 내장 값이고, 플레이가 있는 현재 스테이지를 뜻합니다. 그래서 다른 것에 `stage`라는 이름을 붙일 수 없습니다.

| 키워드 | 위치 | 뜻 |
| --- | --- | --- |
| `import` | 선언 | 다른 파일을 이 자리에서 한 번 읽습니다 |
| `enum` | 선언 | 상수의 유한한 집합. 이름은 변수 타입으로도 씁니다 |
| `bool` | 선언 | 참 또는 거짓인 변수. 상수마다 하나씩 둘 수도 있습니다 |
| `int` | 선언, `(min..max)` 앞 | 범위가 있는 정수 변수. 상수마다 하나씩 둘 수도 있습니다 |
| `const` | 선언, `bool`이나 `int` 앞 | 이름 붙인 조건이나 숫자. 파라미터를 받을 수 있습니다 |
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
| `requires` | 규칙 머리, 엔딩 | 규칙이 발동하거나 엔딩이 맞는 조건 |
| `clamp` | 선언, `int` 앞 | 범위를 넘으면 오류 대신 경계에서 멈춥니다 |
| `true`, `false` | `bool` 값 | bool의 두 값 |
| `all`, `any` | 조건, `(T x)` 앞 | 모든 상수 또는 어떤 상수에 대해 성립합니다 |
| `count` | 숫자, `(T x)` 앞 | 조건을 만족하는 상수의 개수 |
| `sum` | 숫자, `(T x)` 앞 | 인덱스가 있는 `int`의 합 |
| `times` | 숫자, `(` 앞 | `limit`가 있는 규칙이나 `offer`가 발동한 횟수 |
| `stage` | 조건, `==`나 `!=`의 어느 쪽이든 | 현재 스테이지를 스테이지 이름과 비교합니다 |
| `always` | assert, `(` 앞 | `start`에서 도달할 수 있는 모든 상태에서 조건이 참입니다 |
| `sometimes` | assert, `(` 앞 | `start`에서 도달할 수 있는 어떤 상태에서 조건이 참입니다 |
| `reachable` | assert, `(` 앞 | `start`에서 시작한 어떤 플레이가 그 엔딩으로 끝납니다 |
| `fires` | assert, `(` 앞 | `start`에서 시작한 어떤 플레이에서 그 규칙이 발동합니다 |
| `stage` | 문장, `=` 앞 | 다른 스테이지로 옮깁니다. 뒤의 문장도 그대로 실행됩니다 |
| `if`, `else` | 문장 | 조건에 따라 한쪽 블록만 실행합니다 |
| `for` | 문장, `(T x)` 앞 | 상수마다 블록을 한 번씩 실행합니다 |

### 문법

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

참고:
- `name name = name;`은 enum 타입의 변수를 선언합니다. 첫 이름이 enum이고, 시작값은 그 enum의 상수 하나입니다.
- 파라미터와 `all`, `any`, `count`, `sum`, `for`의 변수는 타입을 앞에 씁니다: `(동료 x)`.
- 파라미터는 같은 이름의 변수, const, 상수를 가립니다. C++의 안쪽 스코프와 같습니다. 파라미터의 값은 바꿀 수 없습니다.
- 인덱스가 있는 변수는 `[ ]`로 읽고 씁니다. 파라미터가 있는 `const`는 `( )`로 부르고, `times` 안의 규칙 인스턴스도 `( )`로 씁니다.
- 조건 자리에 이름만 쓰면 `bool`이나 `const bool`입니다. 숫자 자리에 이름만 쓰면 `int`나 `const int`입니다.
- `==`와 `!=`는 `int` 둘이나 같은 enum의 값 둘을 비교합니다. `<`, `<=`, `>`, `>=`는 `int`만 비교합니다. `bool`은 비교하지 않습니다.
- `x = 값;`은 어떤 변수든 바꿉니다. `bool`에는 조건을 대입할 수도 있습니다(`가난 = 캡 < 3;`). `x += n;`과 `x -= n;`은 `int`를 바꿉니다.
- `all(T x)`, `any(T x)`, `count(T x)`, `sum(T x)`는 `!`만큼 먼저 묶여서, 바로 뒤의 이름 하나나 `( )`에만 적용됩니다. 그래서 `count(T x) a[x] >= 2`는 개수를 비교합니다. 안에서 비교하려면 `all(T x) (v[x] >= 2)`, `!(캡 >= 2)`처럼 괄호로 씁니다.
- 범위의 경계, `limit`, `weight`, 그리고 `int`와 `bool`의 시작값은 상수여야 합니다. 숫자, `true`, `false`, 파라미터가 없는 `const` 이름만 쓸 수 있습니다.
- 같은 이름의 규칙이 여러 스테이지에 있으면 `times`와 `fires` 안에서 `stage::rule`로 한 스테이지의 규칙을 가리킵니다.
- `assert`에서 게임 변수는 `always(...)`와 `sometimes(...)` 안에서만 쓸 수 있습니다.

## 의미

문법은 C++처럼 생겼지만, 규칙은 누군가 호출하는 함수가 아니라 플레이어가 고를 수 있는 선택지입니다.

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
- error: 이름, 타입, 인자 개수, 빠진 시작값, 자기 자신을 참조하는 const, import 순환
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
서로 독립된 `int(0..9)` 변수가 5, 6, 7개 있고 변수마다 값을 올리는 규칙이 하나씩 있는 스토리라서, 상태 수가 10^5, 10^6, 10^7개입니다.
시간은 다섯 번 이상 잰 값의 중앙값이고, 프로그램이 시작하는 시간도 들어 있습니다.

| 스레드 \ 상태 수 | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.09초 | 1.02초 | 12.91초 |
| 2 | 0.08초 | 0.63초 | 8.81초 |
| 4 | 0.07초 | 0.54초 | 5.64초 |
| 8 | 0.08초 | 0.45초 | 4.45초 |
| 16 | 0.09초 | 0.49초 | 4.40초 |
| 최대 메모리 (모든 스레드 수 중) | 17MB | 88MB | 522MB |

`check`는 남은 메모리가 부족해지거나 상태가 2,000,000,000개를 넘으면 에러를 내고 멈춥니다.
언어 서버는 저장할 때마다 오래 기다리지 않도록 상태 10,000,000개에서 멈춥니다.
서로 독립된 플래그는 하나 늘 때마다 상태 수를 두 배로 만들고, 시간과 메모리도 두 배로 늘립니다.

스토리 하나는 파라미터를 모두 채웠을 때 변수 100,000개, 규칙 인스턴스와 조건과 효과를 합쳐 20,000,000개까지 가질 수 있습니다.

## 편집기 지원

`editors/vscode`에는 `tapestry lsp`를 실행하는 VS Code 확장이 있습니다.

- 입력하는 동안 이름과 타입 오류를 보여 주고, 저장하면 바뀐 이야기만 백그라운드에서 전체 탐색을 실행합니다
- `import`한 파일까지 포함해서 정의로 이동, 참조 찾기, 이름 바꾸기를 지원합니다
- 개요, 자동 완성, 호버를 지원합니다
- 문맥 키워드를 따르는 강조 표시를 지원합니다

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.3.3.vsix
```

`target/release/tapestry`를 `PATH`에 넣거나 `tapestry.serverPath`를 설정하세요. 폴더를 열면 다른 파일이 import하지 않는 `.tap` 파일마다 각각 하나의 이야기로 검사합니다.

## 라이선스

[PolyForm Shield 1.0.0](LICENSE.md): 상업용 게임을 포함해 자유롭게 쓰고, 고치고, 공유할 수 있습니다. 다만 Tapestry와 경쟁하는 제품을 제공해서는 안 됩니다.
