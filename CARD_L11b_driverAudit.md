# CARD L11b · 审计：`realTM13` 的入口三处断点（test/descend 固定点 + postPush 旧口径）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDriverAudit.lean`，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchDriverAudit.lean`｜**20 分钟**
- 先读 `PRESTUDY_20261203_driver.md`（3 分钟）

## 只读这几个
- `PvsNP/SavitchBackMerge.lean`（`delta13` / `phOf13` / `st13` / `st13_val` / `phOf13_st` / `carryOf13_st`）
- `PvsNP/SavitchDepth2.lean`（`delta12_test` / `delta12_descend` / `delta12_postPush` 的正确支——只 `#check`，不重证）
- `PvsNP/SavitchInitAudit.lean` 的定理名（`init_halts_by_three` / `init_not_driver`——只 `#check`）

## 任务（100–170 行）

把「realTM13 从输入端走不到 `pushRd`」的三处断点机检钉死：

1. **`delta13_test_fixed`**：`delta13` 在 `.test` 相上是固定点——
   状态、符号、方向都原样（`_ => (q, g, .stay)` 吃掉了它）
2. **`delta13_descend_fixed`**：同上，`.descend` 也是固定点
3. **`realTM13_test_stuck`**：从 `⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩` 出发，
   **任意** `k` 步后构型逐字不变（`run k c = c`）
4. **`delta13_postPush_test`**：`postPush` 一步转 `.test`（旧口径；delta12 是 `→ popTst`）
5. **`delta13_pushRd_blank`**：`pushRd` 读空白 → `postPush`（这条本身是对的，作为链条证据）
6. **对照 `#check`**：`delta12_test` / `delta12_descend` / `delta12_postPush`（证明正确口径早在 delta12 就有）
7. **引用**：`#check SavitchInitAudit.init_halts_by_three`、`#check SavitchInitAudit.init_not_driver`
8. **结论定理** `realTM13_entry_broken`：把 1+2+4 三处写进一个 ∧ 定理
   （`delta13_test_fixed ∧ delta13_descend_fixed ∧ delta13_postPush_test`），
   文件头写清：**realTM13 的入口链三处断，修法见 L11a 的 realTM14**

## 具体数字（必须有 `≠` / 数值）
`#eval` 状态字：`init = 0`、`test = 4+c`、`pushRd = 8+c`、`descend = 16+c`、`popTst = 64+c`、`postPush = 96+c`
（c = carryIdx，默认 .bl 时 c=0）。至少写一条定理：`st13 (.p11 (.p10 .test)) .bl ≠ st13 (.p11 (.p10 .descend)) .bl`（4 ≠ 16）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` 关键定理 ⊆ `[propext, Classical.choice, Quot.sound]`
- `lake env lean PvsNP/SavitchDriverAudit.lean` 与 `lake build PvsNP.SavitchDriverAudit` 均 EXIT=0，零 error / 零 warning
- 不新增 `import` 循环；只 import `PvsNP.SavitchBackMerge`（它已带 Depth2）和 `PvsNP.SavitchInitAudit`

## 判据
两条命令 EXIT=0；`realTM13_test_stuck` 对任意 k 真证；至少 2 处数值/`≠`

## 报告（≤ 10 行）
三处断点是否全机检（首句）｜`test_stuck` 任意 k 成没成｜数字表（0/4/8/16/64/96）｜
`≠` 证据｜commit｜行数｜EXIT｜公理表｜发现与 prestudy 不符处
