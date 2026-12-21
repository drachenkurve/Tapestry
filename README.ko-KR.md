# Tapestry

[English](README.md)

Lane Thomas Holloway의 [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455)(텍사스 대학교 오스틴 박사 학위 논문, 2016)와 Chris Martens의 [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784)(AIIDE 2015)를 기반으로 만들었습니다.

게임의 이야기 흐름을 컴파일러처럼 검사합니다. 가능한 모든 플레이를 탐색해서 도달할 수 없는 엔딩, 막다른 길, 끝나지 않는 순환, 깨진 불변식, 범위를 벗어난 값을 찾고, 각 문제를 재현하는 가장 짧은 경로를 함께 보여 줍니다.

모델은 두 연구 언어를 따릅니다. Holloway의 스토리라인 검사기에서는 플롯 포인트, 불리언 플롯 오브젝트, 게이트, 모델 체커를 이용한 검증을 가져왔습니다. Martens의 Ceptre에서는 규칙이 자원을 소비하고 생산하는 방식과, 더 적용할 규칙이 없으면 끝나는 스테이지를 가져왔습니다.

```
tapestry [check] story.tap
tapestry run story.tap [--runs N] [--seed SEED] [--scenario NAME]
tapestry play story.tap [--scenario NAME]
tapestry dot story.tap [--limit STATES] > graph.dot
tapestry lsp
```

- `check`: 모든 플레이를 빠짐없이 탐색합니다. 명령을 생략하면 이 명령이 실행됩니다.
- `run`: 규칙의 `weight`에 따라 선택지를 골라 무작위로 플레이합니다. 플레이가 어떻게 끝났는지와 마지막 값의 범위를 출력합니다.
- `play`: 직접 한 단계씩 진행합니다. 선택지 번호를 입력하고, `u`로 되돌리고, `0`으로 끝냅니다.
- `dot`: 전체 상태 그래프를 GraphViz 형식으로 출력합니다. 엔딩은 이중 원으로, 막다른 길은 빨간색으로 표시합니다.
- `lsp`: 표준 입출력으로 통신하는 언어 서버입니다. 편집기 확장이 이 명령을 실행합니다.

## 예시

Holloway의 논문(2016, 6.1절)은 폴아웃 3의 두 퀘스트, Tenpenny Tower와 You Gotta Shoot 'em in the Head가 한 인물을 공유한다는 사실을 찾아냈습니다. 이를 단순하게 옮기면 다음과 같습니다.

```
flag 텐페니사망 = false, 타워완료 = false, 계약완료 = false

start 텐페니타워

stage 텐페니타워 {
    rule 구울입주협상: not 텐페니사망, not 타워완료 -> 타워완료
    rule 텐페니처형: not 텐페니사망, not 계약완료 -> 텐페니사망, 계약완료
}

ending 둘다완료: 타워완료, 계약완료
```

```
$ tapestry 텐페니.tap
error: dead end: no rule applies and no ending matches
 --> 텐페니.tap:5:7
  |
5 | stage 텐페니타워 {
  |       ^^^^^^^^^^ play gets stuck in this stage
  = trace: start `텐페니타워` -> 텐페니타워.텐페니처형
  = state: stage `텐페니타워`, 텐페니사망 = true, 타워완료 = false, 계약완료 = true

4 states, endings reached: 둘다완료
```

텐페니를 먼저 처형하면 타워 퀘스트의 평화로운 분기가 닫힙니다.

## 언어 (`.tap`, UTF-8)

이름에는 한글을 포함한 모든 유니코드 식별자를 쓸 수 있습니다. `#`부터 줄 끝까지는 주석입니다.

모든 기능을 한 번씩 쓰는 예시입니다.

```
include "동료.tap"                           # 다른 파일을 이 자리에 넣습니다. 경로는 이 파일 기준입니다.

type 동료 = 도그미트, 파우크스                  # 상수의 유한한 집합

number 월세 = 3                              # 이름 붙인 숫자
number 캡상한 = 30

flag 텐페니생존 = true                        # 모든 선언에는 시작값이 필요합니다
flag 타워완료 = false, 계약완료 = false, 빚짐 = false
flag 떠남(동료) = false                       # 상수마다 플래그 하나
value 캡 0..캡상한 = 5                        # 범위와 시작값이 있는 정수
value 호감(동료) 0..2 = 0 clamp               # 범위를 넘으면 오류 대신 경계에서 멈춥니다

define 친함(x: 동료): 호감(x) >= 2

start 메가톤                                 # 메인 플레이의 첫 스테이지

stage 메가톤 {
    rule 약탈 max 3 weight 2: -> 캡 + 3                         # 최대 3번, `run`에서 두 배로 자주 고름
    rule 돕기(x: 동료): not 떠남(x), 호감(x) < 2 -> 호감(x) + 1
    rule 내보내기(x: 동료, y: 동료) max 1: x != y, 친함(y), not 떠남(x) -> 떠남(x), all(z: 동료) 호감(z) = 0
    offer rule 노예상과거래: -> 캡 + 5                          # 받거나 거절하거나, 한 번만
    fallback rule 월세내기: -> if 캡 >= 월세 { 캡 - 월세 } else { 빚짐 }, goto 텐페니타워
}

stage 텐페니타워 {
    rule 구울입주협상: 텐페니생존, not 타워완료 -> 타워완료
    rule 텐페니처형: 텐페니생존, not 계약완료 -> not 텐페니생존, 계약완료
}

invariant 빚지면_가난: not 빚짐 or 캡 < 월세
invariant 호감_예산: sum(x: 동료) 호감(x) <= 4

scenario 부자로시작: 캡 = 25, goto 텐페니타워     # 추가 시작 상태, 이것도 검사합니다

ending 둘다완료: 타워완료, 계약완료
ending 동료와함께: 타워완료, count(x: 동료) 친함(x) >= 1
ending 그외:                                 # 조건 없음: 항상 맞습니다
```

이 파일을 `check`하면 `ending 동료와함께 is unreachable`과 함께 힌트가 나옵니다. 플레이가 끝나기 전에 `텐페니처형`이 항상 발동하기 때문에 `둘다완료`가 항상 먼저 맞아떨어진다는 힌트입니다. 엔딩은 적힌 순서대로 확인합니다.

### 키워드

키워드는 문맥 키워드입니다. 문법상 키워드가 와야 하는 자리에서만 키워드로 읽기 때문에, 모든 키워드를 이름으로도 쓸 수 있습니다.
기억할 규칙은 하나뿐입니다. `ending 이름:` 뒤의 조건은 같은 줄에서 시작해야 합니다. 선언으로 시작하는 줄은 다음 항목의 시작으로 읽습니다.

| 키워드 | 위치 | 뜻 |
| --- | --- | --- |
| `type` | 선언 | 상수의 유한한 집합 |
| `flag` | 선언 | 불리언. 상수마다 하나씩 둘 수도 있습니다 |
| `value` | 선언 | 범위가 있는 정수. 상수마다 하나씩 둘 수도 있습니다 |
| `number` | 선언 | 이름 붙인 상수 숫자 |
| `define` | 선언 | 이름 붙인 조건. 파라미터를 받을 수 있습니다 |
| `start` | 선언 | 메인 플레이의 첫 스테이지 |
| `stage` | 선언 | 규칙의 묶음. 현재 스테이지의 규칙만 발동합니다 |
| `ending` | 선언 | 플레이의 끝. 적용할 규칙이 없을 때 적힌 순서대로 맞춰 봅니다 |
| `invariant` | 선언 | 도달할 수 있는 모든 상태에서 지켜져야 하는 조건 |
| `scenario` | 선언 | `start` 상태에 효과를 적용해 만든 추가 시작 상태 |
| `include` | 선언 | 다른 파일을 이 자리에 넣습니다 |
| `rule` | 스테이지 본문 | 선택지: 조건 `->` 효과 |
| `fallback` | `rule` 앞 | 같은 스테이지의 일반 규칙이 하나도 적용되지 않을 때만 발동합니다 |
| `offer` | `rule` 앞 | 받거나 거절할 수 있는 선택지. 한 번만 결정합니다 |
| `max` | 규칙 머리 | 최대 N번까지만 발동합니다 |
| `weight` | 규칙 머리 | `run`이 이 규칙을 고를 가능성 (기본 1) |
| `clamp` | 값의 시작값 뒤 | 범위를 넘으면 오류 대신 경계에서 멈춥니다 |
| `true`, `false` | 플래그의 시작값 | 플래그의 시작값 |
| `not`, `and`, `or` | 조건 | 논리 연산. `,`도 and입니다 |
| `all`, `any` | 조건, `(x: T)` 앞 | 모든 상수 또는 어떤 상수에 대해 성립합니다 |
| `count` | 숫자, `(x: T)` 앞 | 조건을 만족하는 상수의 개수 |
| `sum` | 숫자, `(x: T)` 앞 | 인덱스가 있는 값의 합 |
| `fired` | 숫자, `(` 앞 | `max`가 있는 규칙이나 `offer`가 발동한 횟수 |
| `stage` | 조건, `==`나 `!=` 앞 | 현재 스테이지를 확인합니다 |
| `goto` | 효과 | 다른 스테이지로 이동합니다 |
| `if`, `else` | 효과 | 조건에 따라 한쪽 블록만 적용합니다 |

### 문법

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

참고:
- 조건 자리에 이름만 쓰면 플래그나 `define` 이름입니다. 숫자 자리에 이름만 쓰면 값, 플래그(0 또는 1), `number` 중 하나입니다.
- 파라미터나 상수 사이의 `x == y`와 `x != y`는 상수끼리 비교합니다.
- `값 + n`, `값 - n`, `값 = n`에는 어떤 숫자식이든 쓸 수 있습니다. `값 - a - b`는 둘 다 뺍니다.
- `count(x: T)` 뒤에는 단순 조건만 옵니다. 그래서 `count(x: T) a(x) >= 2`는 개수를 비교합니다. 안에서 비교하려면 `count(x: T) (v(x) >= 2)`처럼 괄호로 씁니다.
- 범위의 경계, 시작값, `number`는 상수여야 합니다. 정수와 `number` 이름만 쓸 수 있습니다.

## 의미

- 상태는 현재 스테이지와 모든 플래그, 값, 규칙 카운터로 이루어집니다.
- 각 상태에서는 현재 스테이지의 규칙 중 조건이 맞는 규칙이 모두 플레이어의 선택지입니다. 맞는 규칙이 없으면 fallback 규칙이 선택지가 됩니다.
- `offer rule`은 거절하는 선택지를 하나 더 만듭니다. 둘 중 어느 쪽을 고르든 그 제안은 결정된 것으로 남습니다.
- 효과는 적힌 순서대로 적용되고, 각 효과는 앞의 효과가 남긴 상태를 봅니다.
- 아무 규칙도 적용되지 않으면 플레이가 끝나고, 조건이 맞는 첫 번째 엔딩에 도달합니다.
- 값을 범위 밖으로 보내는 효과는 오류입니다. 단, `clamp`인 값은 경계에서 멈춥니다.
- 스테이지는 Holloway의 atomic section 역할도 합니다. 현재 스테이지의 규칙만 발동할 수 있기 때문입니다.
- 사이드 퀘스트 게이트("A 이후에 열리고 B 이후에 닫힌다")는 플래그나 `fired`에 대한 조건으로 씁니다.

## 검사 항목

진단은 Language Server Protocol의 네 단계를 씁니다.

- error: `start`에서 도달할 수 없는 엔딩
- error: 막다른 길 (적용할 규칙이 없고 맞는 엔딩도 없음)
- error: 끝나지 않는 순환 (규칙은 계속 적용되지만 엔딩에도 막다른 길에도 도달할 수 없음)
- error: 불변식 위반
- error: 범위를 벗어난 값
- error: 이름, 타입, 인자 개수, 빠진 시작값, 자기 자신을 참조하는 정의나 숫자, include 순환
- warning: 한 번도 발동하지 않는 규칙
- information: 엔딩에 도달할 수 없는 이유 (플레이가 끝날 때 한 번도 참이 되지 않는 조건 부분, 또는 동시에 참이 되지 않는 부분들)
- hint: 앞선 엔딩이 항상 먼저 맞아떨어짐

시나리오도 함께 탐색합니다. 시나리오에서 나온 막다른 길, 순환, 불변식 위반, 범위 오류에는 `trace: scenario <이름>`이 붙습니다. 다만 엔딩에 도달할 수 있는지는 `start`에서 시작한 플레이로만 판단합니다.

## 편집기 지원

`editors/vscode`에는 `tapestry lsp`를 실행하는 VS Code 확장이 있습니다.

- 입력하는 동안에는 이름과 타입 오류를 보여 주고, 저장하면 전체 탐색을 돌립니다.
- 정의로 이동, 참조 찾기, 이름 바꾸기가 `include`로 나뉜 파일 사이에서도 됩니다.
- 개요, 자동 완성, 호버를 지원합니다.
- 문맥 키워드를 따르는 강조를 지원합니다.

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.1.1.vsix
```

`target/release/tapestry`를 PATH에 두거나, 설정의 `tapestry.serverPath`에 경로를 지정하세요. 폴더 안에서 다른 파일이 `include`하지 않는 `.tap` 파일은 각각 하나의 이야기로 검사합니다.

## 라이선스

[PolyForm Shield 1.0.0](LICENSE.md): 상업 게임 개발을 포함해 자유롭게 사용하고, 고치고, 공유할 수 있습니다. 다만 Tapestry 자체와 경쟁하는 제품은 제공할 수 없습니다.