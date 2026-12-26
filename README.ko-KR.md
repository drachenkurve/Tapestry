# Tapestry

[English](README.md)

게임의 이야기 흐름을 컴파일러처럼 검사하는 도구입니다.

가능한 모든 플레이를 탐색해서 도달할 수 없는 엔딩, 막다른 길, 끝나지 않는 순환, 실패한 assert, 범위를 벗어난 값을 찾습니다.
문제마다 그 문제를 재현하는 가장 짧은 경로를 보여 줍니다.

- 모델과 검사 방식: Lane Thomas Holloway, [*Modeling and Formal Verification of Gaming Storylines*](https://hdl.handle.net/2152/41455) (텍사스 대학교 오스틴 박사 학위 논문, 2016)
- 스테이지와 규칙의 구조: Chris Martens, [*Ceptre: A Language for Modeling Generative Interactive Systems*](https://ojs.aaai.org/index.php/AIIDE/article/view/12784) (AIIDE 2015)
- 문법: C 스타일입니다. 정수 범위와 묶음 연산자는 UPPAAL에서 가져왔고, 모듈은 Rust 형식입니다.

## 예시

Holloway의 논문(6.1절)은 폴아웃 3의 두 퀘스트가 한 인물을 공유한다는 사실을 찾아냈습니다. 단순하게 옮기면 다음과 같습니다.

```
bool 텐페니_사망 = false;
bool 타워_완료 = false;
bool 계약_완료 = false;

start 텐페니_타워;

stage 텐페니_타워
{
    rule 구울_입주_협상 when(!텐페니_사망 && !타워_완료)
    {
        타워_완료 = true;
    }

    rule 텐페니_처형 when(!텐페니_사망 && !계약_완료)
    {
        텐페니_사망 = true;
        계약_완료 = true;
    }
}

ending 둘_다_완료 when(타워_완료 && 계약_완료);
```

```
$ tapestry 텐페니.tap
error: dead end: no rule applies and no ending matches
 --> 텐페니.tap:7:7
  |
7 | stage 텐페니_타워
  |       ^^^^^^^^^^^ play gets stuck in this stage
  = trace: start `텐페니_타워` -> 텐페니_타워.텐페니_처형
  = state: stage `텐페니_타워`, 텐페니_사망 = true, 계약_완료 = true (the rest as at the start)

4 states, endings reached: 둘_다_완료 (1)
```

텐페니를 먼저 처형하면 타워 퀘스트의 평화로운 분기가 닫힙니다.
플레이는 적용되는 규칙이 없을 때 끝나고, 그때 조건이 맞는 엔딩에 도달합니다. 처형한 뒤에는 적용되는 규칙이 없고 `둘_다_완료`의 조건도 맞지 않아서 플레이가 막힙니다.

## 명령

```
tapestry [check] story.tap [--threads N] [--profile]
tapestry run story.tap [--runs N] [--seed SEED] [--checkpoint NAME]
tapestry play story.tap [--checkpoint NAME]
tapestry lsp
tapestry --help | --version
```

| 명령 | 하는 일 |
| --- | --- |
| `check` | 모든 플레이를 탐색합니다. 명령을 생략하면 실행됩니다 |
| `run` | 무작위로 플레이하고 통계를 냅니다. 모든 선택지를 같은 확률로 고릅니다 |
| `play` | 직접 한 단계씩 진행합니다. 번호로 고르고, `s`로 전체 상태를 보고, `u`로 되돌리고, `0`으로 끝냅니다 |
| `lsp` | 편집기 확장이 실행하는 언어 서버입니다 |

`check`는 모든 코어를 쓰고, 터미널에서는 탐색이 길어지면 지금까지 찾은 상태 수를 1초마다 보여 줍니다. 스레드 수를 바꿔도 결과는 같습니다.
`--threads N`으로 쓸 스레드 수를 정할 수 있고, 프로세서 수보다 크게 주면 프로세서 수만큼만 씁니다.
`--profile`을 붙이면 탐색 단계별 시간과 가장 오래 걸리는 규칙, assert, 그리고 프로세스가 쓴 최대 메모리와 함께 탐색이 끝날 때 잡고 있는 양과 한 배치의 작업이 쓴 최대량을 stderr에 함께 보여 줍니다.
단계별 시간은 직접 잰 값이고, 그 안의 세부 시간은 탐색이 끝난 뒤 일부 상태로 추정한 값입니다.

`run`은 플레이가 멈출 때까지 진행합니다. 엔딩에도 막다른 길에도 더는 도달할 수 없을 때만 끝나지 않는 플레이로 셉니다.
오래 걸리는 플레이는 1초마다 stderr에 알리고, Ctrl+C로 멈출 수 있습니다.

엔딩 이름 옆의 숫자는 그 엔딩으로 끝나는 서로 다른 끝 상태의 수입니다. 끝난 스테이지나 엔딩이 읽는 값이 다를 때 다른 상태로 셉니다.

## 플레이가 진행되는 방식

규칙은 누군가 호출하는 함수가 아니라 플레이어가 고를 수 있는 선택지입니다.

1. 현재 스테이지에서 조건이 맞고 `limit`과 `total`이 허락하는 일반 규칙이 모두 선택지가 됩니다. `optional rule`은 결정하기 전까지만 선택지입니다.
2. 맞는 규칙이 없으면 `fallback` 규칙이 선택지가 됩니다.
3. 그것도 없으면 플레이가 끝나고, 조건이 맞는 엔딩에 도달합니다. 맞는 엔딩이 없으면 `fallback ending`에 도달합니다.
   엔딩에는 순서가 없습니다. 두 엔딩이 함께 맞으면 오류입니다.

- 상태는 현재 스테이지, 모든 변수, 규칙 카운터로 이루어집니다.
- 문장은 적힌 순서대로 실행됩니다. `stage = ...;` 뒤의 문장도 실행됩니다.
- `optional rule`을 거절한 것은 `fires`에서 발동으로 치지 않습니다.
- 파라미터가 있는 규칙은 상수 조합마다 인스턴스가 하나씩입니다. `limit`은 인스턴스마다 따로 세고, `total`은 모두 합쳐 셉니다: `rule 고용[동료 x] total(1)`은 동료 한 명만 고용하고, `limit(1)`은 동료마다 한 번씩 고용합니다.
- `limit`과 `total`은 규칙을 막기만 하고 횟수를 읽을 수는 없습니다. 횟수를 세려면 규칙에서 변수를 바꿉니다: `int[0, 4] 상자_수 = 0;`과 `상자_수 += 1;`. 다섯 번째 발동이 가능하면 규칙이 조용히 멈추지 않고 재현 경로와 함께 오류가 납니다.
- `int`가 범위를 벗어나면 오류입니다. `clamp`인 `int`는 경계에서 멈춥니다.

## 언어

파일은 UTF-8로 쓴 `.tap`입니다. 모든 기능을 한 번씩 쓰는 예시입니다.

```
// 동료들.tap
export enum 동료                              // 상수의 유한한 집합
{
    도그미트,
    파우크스,
}

export clamp int[0, 2] 호감[동료] = 0;         // 범위를 넘으면 오류 대신 경계에서 멈춥니다

export bool 친함(동료 x)                       // 조건을 돌려주는 함수, ( )로 부릅니다
{
    return 호감[x] >= 충분;
}

const int 충분 = 2;                          // `export`가 없으면 이 파일에서만 보입니다
```

```
// main.tap
import 동료들;                                 // 같은 폴더의 동료들.tap
import math;                                 // 내장 모듈
import fold;                                 // 또 하나의 내장 모듈

const int 월세 = 3;                          // 이름 붙인 정수, 바뀌지 않습니다
const int 캡_상한 = 30;
const int 몸값[동료] = { [도그미트] = 2, [파우크스] = 4 };    // 표: 모든 상수에 값을 하나씩

int 이자_포함(int 원금)                        // 정수를 받아 정수를 돌려주는 함수
{
    return 원금 + 원금 / 2;
}

동료 다른_동료(동료 x)                          // 상수를 돌려주는 함수
{
    if (x == 도그미트)
    {
        return 파우크스;
    }

    return 도그미트;
}

bool 텐페니_생존 = true;                       // 모든 변수에는 시작값이 필요합니다
bool 타워_완료 = false;
bool 계약_완료 = false;
int[0, 캡_상한] 캡 = 5;                        // 0부터 30까지, 양 끝을 포함하는 정수
int[0, 10] 빚 = 0;
bool 떠남[동료] = false;                      // 상수마다 bool 하나, [ ]로 인덱스합니다
동료 동행 = 도그미트;                           // enum의 상수 하나를 담습니다

start 메가톤;                                 // 메인 플레이의 첫 스테이지

stage 메가톤
{
    rule 약탈 limit(3)                         // 최대 3번
    {
        캡 += 3;
    }

    rule 돕기[동료 x] when(!떠남[x] && 호감[x] < 2)
    {
        호감[x] += 1;
    }

    rule 내보내기[동료 x, 동료 y] limit(1) when(x != y && 친함(y) && !떠남[x])
    {
        떠남[x] = true;
        동행 = y;
        foreach (동료 z)
        {
            호감[z] = 0;
        }
    }

    optional rule 노예상과_거래                  // 받거나 거절하거나, 한 번만
    {
        캡 *= 2;
    }

    rule 고용 limit(1) when(캡 >= 몸값[동행])      // enum 값을 인덱스와 인자로 씁니다
    {
        캡 -= 몸값[동행];
        동행 = 다른_동료(동행);
    }

    fallback rule 월세_내기                     // 같은 스테이지의 다른 규칙이 하나도 맞지 않을 때만
    {
        const int 낸_돈 = math.min(캡, 월세);    // 이 줄에서 정해져서 블록이 끝날 때까지 그대로입니다
        int 남은_돈 = 월세 - 낸_돈;               // 블록의 값이고, 바꿀 수 있습니다
        남은_돈 = 이자_포함(남은_돈);
        캡 -= 낸_돈;
        빚 = 남은_돈;
        print($"{낸_돈} 냄, 남은 캡 {캡}");
        stage = 텐페니_타워;
    }
}

stage 텐페니_타워
{
    rule 구울_입주_협상 when(텐페니_생존 && !타워_완료)
    {
        타워_완료 = true;
    }

    rule 텐페니_처형 when(텐페니_생존 && !계약_완료)
    {
        텐페니_생존 = false;
        계약_완료 = true;
    }
}

assert 빚지면_가난 invariably(빚 == 0 || 캡 == 0);
assert 호감_예산 invariably(fold.sum(동료 x, 호감[x]) <= 4);
assert 타워_이야기 possibly(ends(둘_다_완료)) && possibly(fires(텐페니_처형));
assert 적은_빚 invariably(!ends(둘_다_완료) || 빚 <= 3);    // 둘_다_완료로 끝나는 플레이는 모두 이 조건으로 끝납니다

checkpoint 부자로_시작                        // 추가 시작 상태, 이것도 검사합니다
{
    캡 = 25;
    stage = 텐페니_타워;
}

ending 둘_다_완료 when(타워_완료 && 계약_완료)
{
    print($"캡 {캡}, 동행 {동행}");              // 이 엔딩에서 보여 줄 값
}

ending 파우크스와_함께 when(!계약_완료 && 동행 == 파우크스 && fold.count(동료 x, 친함(x)) >= 1);
fallback ending 그_외;                        // 다른 엔딩이 하나도 맞지 않을 때
```

이 파일을 `check`하면 `ending 파우크스와_함께 is unreachable`이 나옵니다.
플레이가 끝나기 전에 `텐페니_처형`이 항상 발동해서, 끝난 상태에서는 `!계약_완료`가 맞지 않기 때문입니다.

`ending 그_외;`는 `ending 그_외 {}`와 같습니다. 아무것도 출력하지 않는 엔딩입니다.

### 값과 타입

- 타입은 `bool`, `int`, `enum` 세 종류이고, 서로 변환되지 않습니다.
- `int` 변수는 양 끝을 포함하는 범위 `int[min, max]` 안에 저장합니다. `const`, 파라미터, 함수가 돌려주는 값에는 범위가 없습니다.
  `clamp`는 범위를 벗어난 값을 저장할 때 오류 대신 경계에서 멈추게 합니다. 그래도 시작값은 범위 안이어야 합니다. `math.clamp(...)`는 쓴 자리의 값 하나만 범위 안에 넣습니다.
- `[ ]`가 있는 선언은 상수마다 값이 하나씩 있습니다. `= 0`은 모두 같은 값으로, `{ }`는 상수마다 다른 값으로 시작합니다: `int[0, 2] 호감[동료] = { [도그미트] = 2, [파우크스] = 0 };`. 빠뜨린 상수가 있으면 오류입니다.
- `[ ]`가 있는 `const`는 그런 값의 표입니다. 변수처럼 `몸값[파우크스]`로 읽습니다.
- enum 값은 인덱스나 인자로 쓸 수 있습니다. `호감[동행]`은 지금 동행하는 동료의 호감입니다.
- `int`는 32비트 범위이고, 계산 중간의 값은 64비트입니다.
  덧셈, 뺄셈, 비교는 정확하게 계산합니다. 곱셈, 나눗셈, 나머지, `math` 함수의 값과 변수에 담거나 출력하는 값은 64비트 안에 들어가야 합니다.
- `float`, `++`, `--`, `?:`, `switch`는 없습니다. 비율은 `int[0, 100] 확률 = 50;`처럼 씁니다.
- 이름에는 한글을 포함한 유니코드 식별자를 쓸 수 있습니다.

범위의 경계, `limit`, `total`, 시작값, 블록 밖의 `const`는 플레이 전에 정해지므로 변수를 읽을 수 없습니다.

### 연산자

먼저 묶이는 순서는 다음과 같습니다. 어디서든 `( )`로 묶을 수 있습니다.

1. 값 앞의 `!`와 `-`
2. `*` `/` `%`
3. `+` `-`
4. `<` `<=` `>` `>=` `==` `!=`: 비교는 하나만 쓰고, 둘을 이으려면 `(x < 10) == 준비됨`처럼 `( )`로 묶습니다
5. `&&`
6. `||`

- 묶음 연산자는 본문을 자기 괄호 안, 쉼표 뒤에 받습니다. `fold.sum(T x, 값[x] * 2 + 수수료)`는 상수마다 수수료를 더하고, `fold.sum(T x, 값[x] * 2) + 수수료`는 한 번만 더합니다.
- `math.max(a, b)`는 두 정수를 비교하고, `fold.max(T x, a[x])`는 enum의 상수를 모두 훑습니다.
- `==`와 `!=`는 `int`끼리, `bool`끼리, 같은 enum끼리 되고, 크기 비교는 `int`끼리만 됩니다.
- `/`는 0 쪽으로 버리고, `%`는 왼쪽 값의 부호를 따릅니다. `-7 / 2`는 `-3`, `-7 % 2`는 `-1`입니다.
- `&&`와 `||`는 답이 정해지면 멈춥니다. 그래서 `사람 != 0 && 캡 / 사람 > 2`는 0으로 나누지 않습니다.

### 함수와 규칙

- 함수는 부를 때마다 계산합니다. 파라미터가 없어도 `( )`로 부릅니다. 인자는 부르는 자리에서 한 번 계산합니다. 함수가 읽지 않는 인자도 계산합니다.
- 함수는 파라미터가 어떤 값이든 쓸 수 있도록 한 번만 컴파일합니다. enum의 상수처럼 탐색 전에 인자가 정해지는 호출은 그때 계산하고, 짧은 함수는 부르는 자리에 펼쳐 넣습니다. 그래서 조건을 함수로 나눠도 느려지지 않습니다.
- 함수는 이름 앞의 타입에 따라 `bool`, `int`, enum의 상수 중 하나를 돌려줍니다.
- 함수는 C++의 `const` 메서드처럼 상태를 읽기만 하고 바꾸지 않습니다. 출력하거나 자기 자신을 부를 수 없고, 어느 길로 가도 `return`에 닿아야 합니다.
  `if`는 두 블록이 모두 닿을 때, `foreach`는 블록이 닿을 때 닿은 것으로 칩니다. 모든 enum에는 상수가 있기 때문입니다.
- 함수의 파라미터는 enum, `int`, `bool`이고, 규칙의 인스턴스는 enum으로만 나눕니다.
- 함수의 블록을 포함한 모든 블록은 자기 값을 선언할 수 있습니다: `int 남은_돈 = 0;`, `bool`, enum 값. 범위가 없고, 블록이 끝날 때까지 바꿀 수 있습니다.
- 파라미터와 `const`는 바꿀 수 없습니다. 블록 안의 이름은 바깥의 변수를 가릴 수 있지만, 자신을 둘러싼 파라미터나 값과는 이름이 달라야 합니다.
- 규칙은 부르는 것이 아니라서 `( )`를 쓰지 않습니다. 상수마다 값이 있는 변수처럼, 상수마다 인스턴스가 있습니다: `rule 돕기[동료 x]`. `rule 쉬기`는 인스턴스가 하나입니다.
  주장에서 `fires(돕기)`는 어떤 인스턴스든, `fires(돕기[도그미트])`는 그중 하나를 묻습니다. `fires(돕기[동행])`은 그 상태에서 `동행`이 가리키는 인스턴스를 묻습니다.

### 모듈

파일 하나가 모듈 하나입니다. `import 공용.상태;`는 `공용/상태.tap`을 가리킵니다.

- 경로는 어느 파일에 적든 검사하는 파일의 폴더에서 시작합니다.
- 다른 파일에서는 `export`한 이름만 보입니다. `enum`의 상수와 `stage`의 규칙은 함께 내보냅니다.
- `import`한 이름은 다시 전달되지 않습니다. 파일끼리 서로 `import`해도 됩니다.
- 자기 파일의 이름이 먼저입니다. 두 파일이 같은 이름을 내보내면 `상태.캡`처럼 씁니다.
- `마을.돕기`는 스테이지 `마을`의 규칙입니다. 그 스테이지에 없으면 모듈 `마을`의 규칙입니다. 둘 다 있으면 `마을.<스테이지>.돕기`로 씁니다.

`start`는 검사하는 파일에만 씁니다. `start`가 없는 파일은 이름과 타입만 검사합니다.

`import`한 파일(다른 파일을 거쳐 불러온 파일 포함)의 엔딩, assert, 체크포인트는 모두 스토리에 들어갑니다. 일부만 검사하려면 그것들을 따로 파일로 나누고 그 파일만 `import`합니다.

`math`와 `fold`는 내장 모듈입니다. 쓰는 파일마다 `import math;`, `import fold;`처럼 적습니다.

### 출력

`print`는 이야기를 바꾸지 않고 값을 보여 줍니다. 문자열은 여기에만 쓸 수 있습니다.

- 규칙이나 체크포인트에 쓰면 `play`와 `check`의 재현 경로에 나옵니다.
- `{stage}`는 현재 스테이지의 이름을 보여 줍니다.
- 엔딩에 쓰면 `play`는 그 값을, `check`는 모든 플레이에서의 범위를, `run`은 최솟값, 평균, 최댓값을 보여 줍니다.

```
1006 states, endings reached: 둘_다_완료 (4), 그_외 (4)
ending `둘_다_완료` prints:
  캡 [7, 23], 동행 {도그미트, 파우크스}
```

엔딩에서 출력하는 값은 끝까지 구별해야 해서 상태 수가 늘 수 있습니다. 규칙에서 출력하는 값은 늘리지 않습니다.

## assert

assert는 주장을 `!`, `&&`, `||`로 묶은 것입니다. 조건, 함수, fold는 주장 안에 둡니다. 주장은 모두 그것을 묻는 상태에 대한 것입니다. assert에서는 시작 상태이고, 다른 주장 안에서는 그 주장이 지나가는 각 상태입니다.

| | 지나가는 모든 상태에서 | 지나가는 어떤 상태에서 |
| --- | --- | --- |
| 모든 플레이 | `invariably(c)` | `inevitably(c)` |
| 어떤 플레이 | | `possibly(c)` |

주장 안의 조건은 이것도 물을 수 있습니다.

| | 참인 상태 |
| --- | --- |
| `ends(e)` | 플레이가 엔딩 `e`로 끝난 상태. `ends`만 쓰면 어느 엔딩이든 끝난 상태 |
| `fires(r)` | 규칙 `r`이 오류 없이 발동할 수 있는 상태. `[ ]`를 쓰면 그 인스턴스 하나이고, 인덱스는 상태에 따라 고를 수도 있습니다 |
| `fires(r, c)` | `r`이 발동해서 `c`가 참인 상태로 가는 길이 있는 상태 |

주장은 자유롭게 겹쳐 쓸 수 있습니다. 엔딩 `평화`와 마지막 스테이지 `결말`이 있는 스토리라면 이렇게 씁니다.

```
assert 가능 possibly(ends(평화));                                                  // 평화로 끝나는 플레이가 있다
assert 닫히지_않음 invariably(possibly(ends(평화)));                               // 어느 상태에서든 평화로 갈 수 있다
assert 처형만_닫음 invariably(텐페니_사망 || stage == 결말 || possibly(ends(평화)));    // 다른 것은 평화를 닫지 않는다
assert 놓칠_수_있음 possibly(!possibly(ends(평화)));                               // 평화가 닫힐 수도 있다
assert 평화면_용서 invariably(!ends(평화) || 용서함);                               // 평화로 끝나는 플레이는 모두 용서한 채로 끝난다
assert 반드시_끝남 inevitably(ends);                                               // 모든 플레이가 끝나고, 영원히 도는 플레이가 없다
assert 쏘고도_평화 possibly(fires(쏘기, possibly(ends(평화))));                      // 쏘고도 평화로 끝나는 플레이가 있다
assert 쏘면_평화가_닫힘 !possibly(fires(쏘기, possibly(ends(평화))));                // 그런 플레이가 없다
```

`닫히지_않음`이 실패하면 재현 경로는 엔딩을 닫은 선택에서 끝납니다.
`inevitably(c)`는 `c`가 참이 되기 전에 끝나거나 영원히 돌 수 있는 플레이가 있으면 실패합니다. 재현 경로가 그 플레이입니다.
`invariably(possibly(ends(평화)))`는 평화에 아직 닿을 수 있다는 뜻일 뿐입니다. 그 선택을 끝내 하지 않는 플레이까지 반드시 닿는지는 `inevitably(ends(평화))`로 묻습니다.
"빚을 지면 반드시 갚는다"는 이렇게 씁니다.

```
assert 빚은_갚는다 invariably(!빚짐 || inevitably(빚_갚음));
```

- `&&`로 묶은 주장은 저마다 자기 플레이에 대해 말합니다: `possibly(ends(둘_다_완료)) && possibly(fires(텐페니_처형))`은 한 플레이가 엔딩에 닿고 다른 플레이가 규칙을 발동하면 성립합니다. 한 플레이를 물으려면 `fires(r, c)`를 씁니다.
- `fires(r)`는 그 상태에서 규칙을 골라 오류 없이 발동할 수 있다는 뜻입니다. 바꾸는 값이 범위를 넘는 선택은 그 오류로 보고됩니다. 그래서 `inevitably(fires(r))`는 "모든 플레이가 발동한다"가 아닙니다. 발동할 수 있는 자리에 와서 다른 것을 고를 수 있기 때문입니다. 그것을 물으려면 규칙이 플래그를 켜게 하고 `inevitably(플래그)`로 묻습니다.
- 조건을 한 번도 잃지 않는 플레이가 있다는 것은 `!inevitably(!c)`로 씁니다.
- 주장 안의 오류(예: 0으로 나누기)는 조건이 그 주장을 실제로 읽는 자리에서만 보고됩니다. `invariably(true || possibly(1 / n > 0))`는 아무것도 보고하지 않습니다. 참인 상태에 닿는 플레이가 있으면, 다른 곳의 오류와 상관없이 참입니다.
- assert의 주장과 "도달 불가", "발동하지 않음" 진단은 `start`에서 시작한 플레이만 봅니다.

## 검사 항목

| 단계 | 내용 |
| --- | --- |
| error | 도달할 수 없는 엔딩 |
| error | 막다른 길: 적용할 규칙도, 맞는 엔딩도 없음 |
| error | 끝난 상태 하나에 두 엔딩이 함께 맞음 |
| error | 끝나지 않는 순환: 엔딩에도 막다른 길에도 도달할 수 없음 |
| error | 실패한 assert |
| error | 범위를 벗어난 `int`, 0으로 나누기, 64비트를 넘는 곱셈이나 담는 값, 하한이 상한보다 큰 `math.clamp`나 `math.wrap` |
| error | 이름, 타입, 인자 개수 같은 문법 오류 |
| warning | 한 번도 발동하지 않는 규칙 |
| warning | 어디에서도 읽히지 않거나, 값이 결과에 영향을 주지 않는 변수. 표시용이라면 `assert`에서 읽으면 됩니다 |
| information | 엔딩에 도달할 수 없는 이유 |
| hint | 규칙 카운터 때문에 상태가 100만 개 이상 늘어남 |

체크포인트에서 시작한 플레이에서는 막다른 길, 순환, 범위 오류를 찾습니다. 경로는 `trace: checkpoint <이름>`으로 시작합니다.

### 상태 수 줄이기

`check`는 결과에 영향을 주지 않는 것을 빼고 탐색합니다. 결과는 같고 상태 수만 줄어듭니다.

- `limit`의 카운터는 빼고 시작해서, 필요한 것만 되살립니다(counterexample-guided abstraction refinement).
- 뒤에서 아무도 읽지 않는 변수는 잊습니다.
- 값이 바뀌지 않는 조건과 변수, 절대 발동할 수 없는 규칙은 탐색 전에 정리합니다.

## 레퍼런스

모든 키워드, 내장 모듈, 블록마다 담을 수 있는 것, 문법입니다.

### 키워드

다음 단어는 예약어라서 이름으로 쓸 수 없습니다: `true`, `false`, `import`, `export`, `enum`, `bool`, `int`, `const`, `clamp`, `start`, `ending`, `assert`, `checkpoint`, `rule`, `fallback`, `optional`, `limit`, `total`, `when`, `if`, `else`, `foreach`, `return`, `print`, `invariably`, `possibly`, `inevitably`, `ends`, `fires`.
`stage`도 예약어입니다. 현재 스테이지를 뜻하는 내장 값입니다.

| 키워드 | 위치 | 뜻 |
| --- | --- | --- |
| `import` | 지시 | 다른 파일이 내보낸 이름이나 내장 모듈을 이 파일에서 쓸 수 있게 합니다 |
| `export` | 선언 앞 | 이름을 내보내서 다른 파일에서도 쓸 수 있게 합니다. 없으면 이 파일에서만 씁니다 |
| `enum` | 선언 | 상수의 유한한 집합. 이름은 변수 타입으로도 씁니다 |
| `bool` | 선언 | 참 또는 거짓인 변수. 상수마다 하나씩 둘 수도 있습니다. 이름 뒤에 `( )`가 있으면 조건을 돌려주는 함수입니다 |
| `int` | 선언, `[min, max]` 앞 | 범위가 있는 정수 변수. 상수마다 하나씩 둘 수도 있습니다 |
| `int` | 선언, `이름(` 앞 | 정수를 돌려주는 함수 |
| enum 이름 | 선언, `이름(` 앞 | 그 enum의 상수를 돌려주는 함수 |
| `const` | 선언과 문장, 타입 앞 | 이름 붙인 `bool`, `int`, enum 값. 블록 밖에서는 플레이 전에, 블록 안에서는 그 줄에서 정해지고 바뀌지 않습니다. 블록 밖에서 `[ ]`가 있으면 상수마다 값이 하나씩 있는 표입니다 |
| `bool`, `int`, enum 이름 | 문장 | 범위가 없는 블록의 값. 블록이 끝날 때까지 바꿀 수 있습니다 |
| `start` | 지시 | 메인 플레이의 첫 스테이지 |
| `stage` | 선언 | 규칙의 묶음. 현재 스테이지의 규칙만 발동합니다 |
| `ending` | 선언 | 플레이의 끝. 적용할 규칙이 없고 조건이 맞을 때 도달합니다 |
| `assert` | 선언 | 탐색 결과에 대한 주장. 탐색이 끝난 뒤 확인합니다 |
| `checkpoint` | 선언 | `start` 상태에 문장을 적용해 만든 추가 시작 상태 |
| `rule` | 스테이지 본문 | 선택지: 생략할 수 있는 조건과 문장 블록 |
| `fallback` | `rule` 앞 | 같은 스테이지의 일반 규칙이 하나도 적용되지 않을 때만 발동합니다 |
| `fallback` | `ending` 앞 | 다른 엔딩이 하나도 맞지 않을 때 도달하는 엔딩. 하나까지만 쓸 수 있고, 조건이 없습니다 |
| `optional` | `rule` 앞 | 받거나 거절할 수 있는 선택지. 한 번만 결정합니다. `fallback optional rule`은 스테이지의 일반 규칙이 하나도 적용되지 않을 때만 제안합니다 |
| `limit` | 규칙 머리 | 인스턴스마다 최대 N번까지만 발동합니다 |
| `total` | 규칙 머리 | 모든 인스턴스를 합쳐 최대 N번까지만 발동합니다 |
| `when` | 규칙 머리, 엔딩 | 규칙이 발동하거나 엔딩이 맞는 조건 |
| `clamp` | 선언, `int` 앞 | 범위를 넘으면 오류 대신 경계에서 멈춥니다 |
| `true`, `false` | `bool` 값 | bool의 두 값 |
| `stage` | 조건, `==`나 `!=`의 어느 쪽이든 | 현재 스테이지를 스테이지 이름과 비교합니다 |
| `invariably` | assert, `(` 앞 | 여기서 도달할 수 있는 모든 상태에서 조건이 참입니다. 여기는 `start`이거나, 바깥 주장이 묻는 상태입니다 |
| `possibly` | assert, `(` 앞 | 여기서 도달할 수 있는 어떤 상태에서 조건이 참입니다 |
| `inevitably` | assert, `(` 앞 | 여기서 시작한 모든 플레이가 조건이 참인 상태에 닿습니다 |
| `ends` | 주장 안 | 플레이가 여기서 끝났습니다. `(엔딩)`을 쓰면 그 엔딩으로 끝났습니다 |
| `fires` | 주장 안, `(` 앞 | 그 규칙이, `[ ]`를 쓰면 그 인스턴스 하나가 여기서 발동할 수 있습니다. `fires(규칙, 조건)`: 그 규칙이 여기서 발동해서 조건이 참인 상태로 가는 길이 있습니다 |
| `stage` | 문장, `=` 앞 | 다른 스테이지로 옮깁니다. 뒤의 문장도 그대로 실행됩니다 |
| `if`, `else` | 문장 | 조건에 따라 한쪽 블록만 실행합니다 |
| `foreach` | 문장, `(T x)` 앞 | 상수마다 블록을 한 번씩 실행합니다 |
| `return` | 함수의 문장 | 함수를 끝내고 값을 돌려줍니다 |
| `print` | 문장, `(` 앞 | 글 한 줄을 보여 줍니다. `$"..."`에는 값을 넣을 수 있습니다 |

### 내장 모듈

`math`와 `fold`는 Tapestry에 들어 있는 모듈입니다. 이름이 예약어는 아니지만 어떤 파일도 이 이름을 가질 수 없고, 함수를 부르는 파일마다 `import math;`나 `import fold;`가 필요합니다.

| 함수 | 결과 | 뜻 |
| --- | --- | --- |
| `math.min(a, b)`, `math.max(a, b)` | `int` | 두 정수 중 작은 값, 큰 값 |
| `math.clamp(값, 하한, 상한)` | `int` | 두 경계 사이로 맞춘 값 |
| `math.wrap(값, 하한, 상한)` | `int` | 하한부터 상한까지의 정수가 이루는 고리 위의 값. 예: `math.wrap(요일 + 1, 0, 6)` |
| `math.abs(a)`, `math.sign(a)` | `int` | 정수의 크기, 그리고 부호에 따라 -1, 0, 1 |
| `math.divide_and_round_up(a, b)`, `math.divide_and_round_down(a, b)`, `math.divide_and_round_nearest(a, b)` | `int` | 부호와 상관없이 `a / b`를 올림, 내림, 반올림한 정수. 반은 0에서 먼 쪽으로 |
| `fold.all(T x, c)`, `fold.any(T x, c)` | `bool` | enum `T`의 모든 상수에서, 또는 어떤 상수에서 `c`가 참 |
| `fold.count(T x, c)` | `int` | `c`를 참으로 만드는 상수의 개수 |
| `fold.sum(T x, n)`, `fold.min(T x, n)`, `fold.max(T x, n)` | `int` | 모든 상수에 걸친 `n`의 합, 최솟값, 최댓값 |

### 블록

| 블록 | 넣을 수 있는 것 |
| --- | --- |
| `enum` | 이름 |
| `stage` | 규칙 |
| `rule`, `checkpoint` | `return`을 뺀 모든 문장 |
| `ending` | 자기 값만 바꾸는 문장: `print`, `if`, `else`, `foreach`, `const`, 자기 값 |
| 함수 | 값을 계산하고 자기 값만 바꾸는 문장: `return`, `if`, `else`, `foreach`, `const`, 자기 값 |
| `if`, `else`, `foreach` | 바깥 블록에 넣을 수 있는 것 |

### 문법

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
            | [ "export" ] [ "fallback" ] "ending" name [ "when" "(" expression ")" ] ( block | ";" )    (* "fallback" 뒤에는 조건이 없음 *)
            | "checkpoint" name block
            | "assert" name claim ";" ;
type        = "bool" | "int" | path ;
indices     = "[" path { "," path } "]" ;
initial     = expression | "{" entry { "," entry } [ "," ] "}" ;    (* 두 번째는 indices 뒤에만 *)
entry       = "[" path { "," path } "]" "=" expression ;
parameters  = "[" path name { "," path name } "]" ;    (* 상수 조합마다 인스턴스가 하나씩 *)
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
            | [ "const" ] type name "=" expression ";" ;    (* "const"가 없으면 바꿀 수 있는 블록의 값 *)
if          = "if" "(" expression ")" block [ "else" ( block | if ) ] ;
text        = quoted | "$" quoted ;    (* "{" expression "}" in the second shows a value, "{{" and "}}" are braces *)

expression  = conjunction { "||" conjunction } ;
conjunction = equality { "&&" equality } ;
equality    = sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) sum ] ;    (* 비교는 하나만, 둘을 이으려면 ( ) *)
sum         = product { ( "+" | "-" ) product } ;
product     = prefix { ( "*" | "/" | "%" ) prefix } ;
prefix      = { "!" | "-" } operand ;
fold        = "all" | "any" | "count" | "sum" | "min" | "max" ;    (* 내장 모듈 `fold`의 함수 *)
operand     = integer
            | "true" | "false"
            | "stage"
            | reference
            | "(" expression ")"
            | "fold" "." fold "(" path name "," expression ")"
            | "math" "." ( "abs" | "sign" ) "(" expression ")"
            | "math" "." ( "min" | "max" | "divide_and_round_up" | "divide_and_round_down" | "divide_and_round_nearest" ) "(" expression "," expression ")"
            | "math" "." ( "clamp" | "wrap" ) "(" expression "," expression "," expression ")"
            | quantified    (* assert의 주장 안에서만 *)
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

## 성능

상태 10^5, 10^6, 10^7개짜리 스토리를 `tapestry check`로 잰 시간과 최대 메모리입니다.

| 스레드 \ 상태 수 | 100,000 | 1,000,000 | 10,000,000 |
| ---: | ---: | ---: | ---: |
| 1 | 0.06초 / 14MB | 0.74초 / 74MB | 8.71초 / 496MB |
| 2 | 0.04초 / 14MB | 0.43초 / 78MB | 4.92초 / 516MB |
| 4 | 0.03초 / 15MB | 0.26초 / 80MB | 2.93초 / 520MB |
| 8 | 0.03초 / 16MB | 0.19초 / 94MB | 2.05초 / 541MB |
| 16 | 0.03초 / 17MB | 0.18초 / 98MB | 1.95초 / 583MB |

- PC: Windows 11, Ryzen 7 5800H(8코어 16스레드), 메모리 32GB
- 스토리: 서로 독립된 `int[0, 9]` 변수 5, 6, 7개와, 변수마다 값을 올리는 규칙 하나
- 시간: 프로그램 시작을 포함해 다섯 번 이상 잰 값의 중앙값
- 메모리: 그 실행들에서 프로세스가 가장 많이 쓴 양

서로 독립된 플래그는 하나 늘 때마다 상태 수, 시간, 메모리를 두 배로 늘립니다.

### 상한

| | 상한 |
| --- | --- |
| 상태 | 2^31 - 1개 |
| 상태 사이의 이동 | 2^61 - 1개 |
| 메모리 | 남은 메모리가 부족해지면 멈춥니다 |

대부분의 PC에서는 두 상한에 닿기 전에 메모리가 부족해집니다.

파라미터가 너무 많아 메모리에 담을 수 없는 스토리는 탐색하기 전에 오류로 알려 줍니다.

## 편집기 지원

`editors/vscode`에 VS Code 확장이 있습니다.

- 입력하는 동안 문법, 이름, 타입 오류를 보여 줍니다. 문법 오류가 있어도 나머지 기능은 계속 동작합니다.
- 저장하면 바뀐 이야기를 백그라운드에서 전부 탐색합니다. 고쳐서 다시 저장하면 이전 탐색은 취소합니다.
- 정의로 이동, 참조 찾기, 이름 바꾸기, 개요, 자동 완성, 호버, 강조 표시를 지원합니다.

```
cargo build --release
cd editors/vscode
npm install
npm run package
code --install-extension tapestry-0.6.1.vsix
```

`target/release/tapestry`를 `PATH`에 넣거나 `tapestry.serverPath`를 설정하세요.

폴더를 열면 `start`가 있는 `.tap` 파일마다 하나의 이야기로 검사합니다.

## 라이선스

[PolyForm Shield 1.0.0](LICENSE.md): 상업용 게임을 포함해 자유롭게 쓰고, 고치고, 공유할 수 있습니다.
다만 Tapestry와 경쟁하는 제품을 제공해서는 안 됩니다.
