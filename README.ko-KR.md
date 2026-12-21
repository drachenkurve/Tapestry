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
- `run`: 선택지를 균등한 확률로 골라 무작위로 플레이합니다. 플레이가 어떻게 끝났는지와 마지막 값의 범위를 출력합니다.
- `play`: 직접 한 단계씩 진행합니다. 선택지 번호를 입력하고, `u`로 되돌리고, `0`으로 끝냅니다.
- `dot`: 전체 상태 그래프를 GraphViz 형식으로 출력합니다. 엔딩은 이중 원으로, 막다른 길은 빨간색으로 표시합니다.
- `lsp`: 표준 입출력으로 통신하는 언어 서버입니다. 편집기 확장이 이 명령을 실행합니다.

## 예시

Holloway의 논문(2016, 6.1절)은 폴아웃 3의 두 퀘스트, Tenpenny Tower와 You Gotta Shoot 'em in the Head가 한 인물을 공유한다는 사실을 찾아냈습니다. 이를 단순하게 옮기면 다음과 같습니다.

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

텐페니를 먼저 처형하면 타워 퀘스트의 평화로운 분기가 닫힙니다.

## 언어 (`.tap`, UTF-8)

이름에는 한글을 포함한 모든 유니코드 식별자를 쓸 수 있습니다. `#`부터 줄 끝까지는 주석입니다.

키워드는 문맥 키워드입니다. 문법상 키워드가 와야 하는 자리에서만 키워드로 읽기 때문에, 모든 키워드를 이름으로도 쓸 수 있습니다.
기억할 규칙은 하나뿐입니다. `ending 이름:` 뒤의 조건은 같은 줄에서 시작해야 합니다. 선언으로 시작하는 줄은 다음 항목의 시작으로 읽습니다.

```
include "companions.tap"                 # 다른 파일을 이 자리에 넣습니다. 경로는 이 파일 기준입니다.

type 동료 = 도그미트, 파우크스               # 상수의 유한한 집합

flag 텐페니사망, 타워완료, 계약완료           # 불리언, 거짓으로 시작
flag 떠남(동료)                            # 상수마다 플래그 하나
value 캡 0..30 = 5                        # 범위와 시작값이 있는 정수 (시작값 기본: 최솟값)
value 호감(동료) 0..2

define 친함(x: 동료): 호감(x) >= 2           # 파라미터가 있는 이름 붙인 조건

start 메가톤                               # 메인 플레이의 첫 스테이지

stage 메가톤 {
    rule 약탈 max 3: -> 캡 +3              # 최대 3번까지 발동
    rule 돕기(x: 동료): not 떠남(x), 호감(x) < 2 -> 호감(x) +1
    rule 내보내기(x: 동료, y: 동료) max 1: x != y, 친함(y), not 떠남(x) -> 떠남(x), all(z: 동료) 호감(z) = 0
    fallback rule 출발: -> goto 텐페니타워   # 스테이지의 다른 규칙이 하나도 적용되지 않을 때만
}

stage 텐페니타워 {
    rule 구울입주협상: not 텐페니사망, not 타워완료 -> 타워완료
    rule 텐페니처형: not 텐페니사망, not 계약완료 -> 텐페니사망, 계약완료
}

invariant 약탈하면_캡있음: fired(약탈) == 0 or 캡 >= 8

scenario 타워에서시작: goto 텐페니타워      # 추가 시작 상태, 이것도 검사합니다

ending 둘다완료: 타워완료, 계약완료
ending 동료와함께: 타워완료 and any(x: 동료) 친함(x)
ending 그외:                               # 조건 없음: 항상 맞습니다
```

이 파일을 `check`하면 `ending 동료와함께 is unreachable`이 나옵니다. 플레이가 끝나기 전에 `텐페니처형`이 항상 발동하기 때문에, `둘다완료`나 `그외`가 항상 먼저 맞아떨어집니다.
엔딩은 적힌 순서대로 확인합니다.

선언: `type`, `flag`, `value`, `define`, `start`, `stage`, `ending`, `invariant`, `scenario`, `include`

조건:
- `flag`, `flag(인자)`, `value OP n`(`== != >= <= > <`), `define`으로 정의한 이름, `fired(rule) OP n`, 파라미터나 상수 사이의 `x == y` / `x != y`
- `not c`, `a, b` 또는 `a and b`, `a or b`, `(c)`, `all(x: T) c`, `any(x: T) c`

효과: `flag`(켜기), `not flag`(끄기), `value +n`, `value -n`, `value = n`, `goto stage`, `all(x: T) 효과`

규칙:
- `rule 이름(파라미터) max N: 조건 -> 효과`. 파라미터는 해당 타입의 모든 상수로 전개됩니다.
- `max N`은 규칙이 최대 N번까지만 발동하게 합니다. `fired(이름)`은 그 규칙이 몇 번 발동했는지 읽습니다. 같은 이름이 여러 스테이지에 있으면 `fired(스테이지.이름)`으로 씁니다.
- `fallback rule`은 같은 스테이지의 일반 규칙이 하나도 적용되지 않을 때만 발동합니다.

## 의미

- 상태는 현재 스테이지와 모든 플래그, 값, 규칙 카운터로 이루어집니다.
- 각 상태에서는 현재 스테이지의 규칙 중 조건이 맞는 규칙이 모두 플레이어의 선택지입니다. 맞는 규칙이 없으면 fallback 규칙이 선택지가 됩니다.
- 아무 규칙도 적용되지 않으면 플레이가 끝나고, 조건이 맞는 첫 번째 엔딩에 도달합니다.
- 값을 범위 밖으로 보내는 효과는 오류입니다.
- 스테이지는 Holloway의 atomic section 역할도 합니다. 현재 스테이지의 규칙만 발동할 수 있기 때문입니다.
- 사이드 퀘스트 게이트("A 이후에 열리고 B 이후에 닫힌다")는 플래그나 `fired`에 대한 조건으로 씁니다.

## 검사 항목

- 오류: `start`에서 도달할 수 없는 엔딩
- 오류: 막다른 길 (적용할 규칙이 없고 맞는 엔딩도 없음)
- 오류: 끝나지 않는 순환 (규칙은 계속 적용되지만 엔딩에도 막다른 길에도 도달할 수 없음)
- 오류: 불변식 위반
- 오류: 범위를 벗어난 값
- 오류: 이름, 타입, 인자 개수, 자기 자신을 참조하는 정의, include 순환
- 경고: 한 번도 발동하지 않는 규칙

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
code --install-extension tapestry-0.1.0.vsix
```

`target/release/tapestry`를 PATH에 두거나, 설정의 `tapestry.serverPath`에 경로를 지정하세요. 폴더 안에서 다른 파일이 `include`하지 않는 `.tap` 파일은 각각 하나의 이야기로 검사합니다.
## 라이선스

[PolyForm Shield 1.0.0](LICENSE.md): 상업 게임 개발을 포함해 자유롭게 사용하고, 고치고, 공유할 수 있습니다. 다만 Tapestry 자체와 경쟁하는 제품은 제공할 수 없습니다.
