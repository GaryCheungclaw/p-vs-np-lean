# CARD L7co · 保信息视图：`ExitView` 加「方向 + 状态」，证它能反推入口

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**不许 `git add -A`／`git add .`**，上一条线把别人的文件扫进 commit 了）
- 🔴 15 分钟硬限｜新文件 `PvsNP/ExitViewFull.lean`
- 🔴 改 `.lean` 用整文件 `write`（`edit` 会把 `ℕ` 变 `N`）

## 上一线的硬结论（`face784`，230 行）
> `no_dir_recovery`：d=0 与 d=−1 视图同形 ⇒ **无法反推方向**
> `viewOfCfg_forgets_state`：换状态视图不变 ⇒ **入口 `St` 状态不可恢复**

⇒ 现有 `ExitView = {tape, haltLabel, headPos}` **信息不足**，回不到下一轮入口。
这不是缺陷，是设计问题：视图丢了两样东西。

## 任务（150–250 行）
1. 定义 `ExitViewFull`：在 `tape / haltLabel / headPos` 上补
   - `dir : Fin 3`（本步的方向）
   - `entryShape : …`（能重建入口 `St` 的最小信息，比如状态构造子 + 计数器）
2. `viewFull_of_dir : …`：d=0/d=1/d=−1 三条腿的 full 视图**互不相同**（`≠` 三条，证明补的信息真起作用）
3. `recover : ExitViewFull → 入口构型`（只到能写的程度，不必证完整往返）
4. 若第 3 条做不到，**说明还缺什么**

### 硬要求
- **第 2 条是本卡核心**：必须证「补了信息之后三者可分」
- 别改 `ExitView.lean`，新文件独立定义
- 做不完交第 1、2 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.ExitViewFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`ExitViewFull` 字段（首句）、三条 `≠` 成没成、`recover` 成没成、还缺什么、commit、行数、EXIT、公理表。
