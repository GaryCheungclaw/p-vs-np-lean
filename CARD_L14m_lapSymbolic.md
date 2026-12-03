# CARD L14m · 符号化圈模拟：任意 `w` 的 `run` 论证（不是 `decide`）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapSymbolic.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapSymbolic.lean`｜**25 分钟**
- 背景：L14l 证了「δ 宽度无关」（`delta_ignores_width` 三条全是 `rfl`），
  并且 `same_delta_covers_n1to6` 只覆盖 `n ≤ 6`。卡点是：
  机器级圈模拟只能 `decide` 到 `w ≤ 4`，**任意 `w` 的 `run` 论证没人做**。本卡就做它。

## 只读这几个
- `PvsNP/SavitchWidthAgnostic.lean`（`delta_ignores_width` / `lap_steps_param` / `rewindSteps` / `not_all_widths`）
- `PvsNP/SavitchParamWidth.lean`（`lap_exact_w2/w3/w4` 三条 `decide`，看它们覆盖了什么）
- `PvsNP/SavitchLapGeneral.lean`（`lapCost` / `trailOnesW` 符号式）

## 任务（110–160 行）

1. **先做小宽度符号化（验收 1）**：对 `w = 5` 做一次**手推**（不用 `decide`，或只 `decide` 局部），
   给出一条真定理证明 `w = 5, k = 0..3` 的圈闭合与圈长。
   这直接越过 `not_all_widths` 的边界（`W 8 = 5`）。
2. **一般化（验收 2）**：
   ```lean
   theorem lap_symbolic (w k) (hk : k + 1 < 2^w) : ∃ N ≤ 2*w + 12, …
   ```
   推法建议：把 δ 的 5 条依赖边拆成 5 个小引理（每条给「走完这条边后四字段如何变」），
   再用 `run_add` 拼。**别想一把 `cases` 到底**。
3. **卡点如实报（验收 3）**：哪条小引理推不动、卡在什么上（例如「进位时要跨越多位，需要一条折叠引理」）。
4. **数字**：`#eval`：`w = 5` 的圈长列表、`2*w+12 = 22`；证 `(22:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit（**先 commit 再写报告**，最近有断线丢活）
- 🔴 `w = 5` 一个宽度不算「任意 `w`」，报告里必须分开写

## 判据
两条命令 EXIT=0；`w = 5` 的真定理 或 一般 `lap_symbolic`；`22 ≠ 16`

## 报告（≤ 9 行）
做到哪（首句）｜五条小引理几条成｜卡在哪｜数字｜
commit｜行数｜EXIT｜公理表
