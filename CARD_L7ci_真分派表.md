# CARD L7ci · 真分派表：`stepDirDecide`（49 / 58 / 75，全部真停机）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 **15 分钟硬限**｜新文件 `PvsNP/StepDirDecide.lean`

## 🔴 旧数字作废（今天两条独立订正）
| 方向 | 旧（只算到出口） | 新（到真停机） |
|---|---|---|
| d=0 | 48 | **49**（`4674f74`） |
| d=1 | 57 | **58**（`575a4ae`） |
| d=−1 | 71（57+14） | **75**（48+9+3+14+1，多一条 3 步回首页腿，`bef7c54`） |

**75 的原因**：翻带腿走完读头停在 `sep`，而 `ShiftLeftV3TM.go` 要求读头在 `start` ⇒ 必须插 3 步 `RewindV3TM`。

## 任务（120–200 行）
1. `stepDirDecide`：按 `d ∈ Fin 3` 选 49 / 58 / 75 的真停机段
2. `stepDirDecide_run`：三条分支各证一次，落「停机」构型（用上一线的口径，别新造）
3. `stepDirDecide_steps`：给出按方向取值的步数函数
4. **写清三条出口在「统一层」上的关系**（`ExitView` 那条线在跑，能引用就引用，不能就写「待 L7ch」）

### 硬要求
- **别重证 49/58/75**，直接引用
- 三分支的状态类型本就不同（`411e6b9` 已证），**别试图写成同一个类型**
- 做不完交第 1、3 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepDirDecide` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`stepDirDecide` 成没成（首句）、三条步数、出口关系怎么处理、commit、行数、EXIT、公理表。
