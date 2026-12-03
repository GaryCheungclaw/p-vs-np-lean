# CARD L7cr · 真正接第二轮：`recover` 把出口送回入口，证迭代 `n` 次

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/TStepLoop.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`84dafe2`，179 行）
- ✅ `ExitViewFull {dir, view, entryShape{kind,v,s'}}`
- ✅ `viewFull_of_dir` 三个 `≠` 全成；`viewFull_shape_of_dir` 丢掉 `dir` 只靠 `entryShape` 也三分
- ✅ `viewFull_inj`：等视图 ⇒ `d = d' ∧ v = v' ∧ s' = s'`
- ✅ `recover : ExitViewFull → EntryPoint{d,v,s'}`，`recover_viewFull` 往返 `rfl`
- ⬜ **缺口（原文）**：真正的入口 `St (…)` 相位值三条腿类型互异，必须由分派表按 `d` 重建，`recover` 只给参数三元组

## 任务（150–250 行）
1. `step2`：给定 `ExitViewFull`，用 `recover` 拿参数，**按 `d` 调 `stepDirDecide`**，产出下一个 `ExitViewFull`
2. `step2_run`：跑得通（步数按 `d` 取）
3. `TStepLoop n`：迭代 `n` 次（`Nat.rec` 或 `List.replicate` 折叠）
4. 只证一条：`step2_run_zero`（一步的视图与 `stepDirView` 一致）

### 硬要求
- **别试图证 `TStepLoop` 与真实 `TM.run` 相等** —— 那是下一阶段的事
- 第 1 条是核心：把「按 `d` 重建 `St`」这一步**显式写出来**，别藏在隐式参数里
- 做不完交第 1、2 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepLoop` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`step2` 成没成（首句）、`St` 重建怎么写、`TStepLoop` 定义形态、commit、行数、EXIT、公理表。
