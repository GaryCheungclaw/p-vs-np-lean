# CARD L11g · `init` 全覆盖：任何长度输入都是 3 步 halt（0/1/2/≥3 四案）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchInitAllLengths.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchInitAllLengths.lean`｜**15 分钟**
- 背景：L10m 只证了 `|x| ≥ 3` 的 `init_halts_by_three`；本卡补 0/1/2，给「init 不是驱动」一个全称版本

## 只读这几个
- `PvsNP/SavitchInitAudit.lean`（`delta13_init/eval1/eval2` 三条 + `step_init13` 等单步定理，**能引用就引用**）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `init/eval1/eval2` 三支，117–120 行）

## 任务（80–140 行）

1. **四案 halt 定理**（各自给终点构型逐字）：
   - `init_halts_len0`：`realTM13.run 3 (init [])` 已 halted，终点 carry = `SG.bl`
   - `init_halts_len1 (b0)`：终点 carry = `sgOf (inp b0)`
   - `init_halts_len2 (b0 b1)`：终点 carry = `orSG (sgOf (inp b0)) (sgOf (inp b1))`
   - `init_halts_len3plus`：**引用** `SavitchInitAudit.init_halts_by_three`（不要重证）
2. **全称结论**：
   ```lean
   theorem init_always_halts_by_three (x : List Bool) :
       realTM13.halted (realTM13.run 3 (realTM13.init x)) := by
     -- 按 x.length 分四案（cases x with | nil | cons b0 ... 再分）
   ```
   再写 `init_never_reaches_pushRd`：任意 `k`，`run k (init x)` 的状态都不是 `pushRd`（用 halted 后不变）。
3. **数字（必须有）**：`#eval` 四个例子的 `(run 3 (init …)).state.val`（均为 `halt .z1/.z0` 的字面值），
   并证一条 `≠`：`init .bl ≠ st13 (.p11 (.p10 .pushRd)) .bl`（`0 ≠ 8`）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchInitAudit`
- 不 import `SavitchDriverEntry` / `SavitchDriverBackFix` / `SavitchEnc13Shapes`

## 判据
两条命令 EXIT=0；`init_always_halts_by_three` 对任意 x 真证；`0 ≠ 8`

## 报告（≤ 8 行）
全称版本成没成（首句）｜四案逐条（0/1/2/≥3）｜`0≠8`｜commit｜行数｜EXIT｜公理表｜发现
