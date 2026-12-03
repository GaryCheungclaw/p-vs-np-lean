# CARD L7y · 三连左向 `writeRewindShiftL`（写头 → 回首页 → 左挪头）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteRewindShiftL.lean`

## 1. 上一轮成果（`3e0d4ee`）
右向三连已成：
```lean
seqTM (seqTM (writeHeadV3TM k v) rewindV3TM) (shiftRightV3TM k)
```
`writeRewindShift_run`：恰 `d+1+k+1+(|xs|+2)+1+(|L|(k+1)+4k+5)` 步，带面 = 头值 v + 头位右移一格。
四条前提逐条核过；`inp` 不等故全程走显式配置。
**卡点记录：右挪头定理只接受纯 `encode` 带面（无 tail），端到端 tail 固定 `[]`。**

## 2. 任务（200–300 行）
```lean
def writeRewindShiftL (k v : ℕ) :=
  seqTM (seqTM (writeHeadV3TM k v) rewindV3TM) (shiftLeftV3TM k)
```
**几乎可以照抄 `WriteRewindShift.lean` 的结构**，只把最后一段换掉。重点验：
1. 左挪头机的入口要求是否与回首页机出口一致（`shiftLeftV3TM` 的入口在 `ShiftLeftV3TM.lean` 头注里）
2. 左挪头撞 `start` 时 reject（左端到头），三连整体表现为 reject 而不是崩
3. 步数换成左移公式 `|pre|+4k+8`

### 2.1 定理
1. `writeRewindShiftL_run`：步数精确 + 带面 = 头值 v + 头位左移一格
2. `writeRewindShiftL_cells_eq`
3. `writeRewindShiftL_reject`（已在带首、无法再左移）
4. `decide` 小测：k=1, v=1

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `WriteRewindShift.lean` / `ShiftLeftV3TM.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteRewindShiftL` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
入口对不对得上（首句必答）、run 成没成、步数、commit、行数、EXIT、公理表。
