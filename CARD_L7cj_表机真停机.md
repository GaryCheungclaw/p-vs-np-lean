# CARD L7cj · 表机也要真停机（reject 之后必须 `halted`）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/ScanHalt.lean`

## 背景（今天已经三次同类病）
- `stepV2`：`accept = reject`（`f90dbee`）→ 已修（49/58/75 全真停）
- `read3Fixed`：accept 三槽恒 0，末态不停（`f15febd`）→ 已修（`10e7326`，`7k+11`）
- **本卡**：表机 reject 之后停不停？`ScanLoopCounted` 的 `(Sum.inr 0, m)` 是不是 `TM.halted`？

## 任务（120–200 行）
1. **先查**：`scanLoopDone_counted` 的出口构型，`TM.halted` 成立吗？（直接 `decide` 或用现成 `halt_fixed` 判）
2. 若不成立：加一个终结相位，让 reject 之后**一步进停**，给出新步数 `m*(N+1)+1`
3. `scan_reject_halted`：m 轮全不符 ⇒ 恰 `m*(N+1)+1` 步且 `halted`
4. 若成立：证明它，并说明为什么不需改

### 硬要求
- **第 1 条是判断，先答再动手**
- 跟读机保持同一口径（`Sum.inr true`/`IsReadDone` 那种「独立终结标签」）
- 做不完交第 1、2 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.ScanHalt` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
原来停不停（首句 + 证据）、改了没、新步数、commit、行数、EXIT、公理表。
