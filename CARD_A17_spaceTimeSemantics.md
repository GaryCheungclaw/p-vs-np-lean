# CARD A17 · 语义半边：把时空图的转移接回真的 `TM.step`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeSemantics.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeSemantics.lean`｜**25 分钟**

## 背景（这是 A12 自己点出来的缺口）
- A12 已证 `evalDag stepDag (encFun c) = some (enc (wstep c))`，但 `wstep` 是**自己写的**，不是从 `TM.step` 导出。
- A15/A16 把规模半边做干净了（每格 9 门、`1 + 9t`），现在只剩这条语义链没接上。
- 本卡：证 `wstep` 与 `TM.step` 在**同一类配置上逐字相等**，或证明差在哪一类配置。

## 只读这几个
- `PvsNP/SpaceTime.lean`（`cellAt` / `headAt` / `cellAbs_step` / 8 种情况）
- `PvsNP/DagSemantics.lean`（`stepDag` / `wstep` / `enc` / `evalDag`）
- TM 定义所在文件（`TM.step` / `Cfg`，先 `ls` 找）

## 任务（110–160 行）

1. **转移对齐（验收 1，核心）**：
   ```lean
   theorem cell_step_eq_TM (c) : cellAt 1 (头位置) = (TM.step c 头位置) 的对应格
   ```
   实际写成「时空图走一步后的每个格子 == `TM.step` 后对应格子」。头位置、左带、右带的编码差异**逐项列清**。
2. **全带一致（验收 2）**：
   ```lean
   theorem band_step_eq (c) : enc (fromSpaceTime (cellAt 1)) = enc (TM.step c)
   ```
   用 `enc` 单射落地。做成不了就给「一致的定义域 + 反例」两件套。
3. **门数不变（验收 3）**：语义对齐后每格仍 **9 门**，证 `9 ≠ 10`（防止接语义时偷偷加门）。
4. **数字**：`#eval`：一组具体配置走一步后的带子；证 `(9:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 两种语义真不一样就报「差在哪个方向/哪种边界」，并给反例；**不许改 `TM.step` 或 `cellAt` 去迁就**

## 判据
两条命令 EXIT=0；`band_step_eq`（或「定义域 + 反例」两件套）；`9 ≠ 19`

## 报告（≤ 9 行）
语义接上没有（首句）｜差在哪（若没接上）｜每格门数｜数字｜
commit｜行数｜EXIT｜公理表
