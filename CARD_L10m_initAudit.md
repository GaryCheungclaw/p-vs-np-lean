# CARD L10m · `realTM13` 的 `init` 到底做了什么（入口语义审计）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchInitAudit.lean`｜**25 分钟**
- 🔴 只读下面 3 个

## 只读这三个
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `init/eval1/eval2` 三条，117–125 行）
- `PvsNP/SavitchPushExit.lean`（`realTM11` / `delta11` 委托）
- `PvsNP/SavitchBackMerge.lean`（`realTM13` / `st13` / `delta13`）

## 任务（120–200 行）
查清 `realTM13.init x` 的真实语义，**不假设它是完整 Savitch 驱动**。

1. 先 `#eval` 或小定理确认：`init` 相 → `eval1` → `eval2` → `halt`，**只读 3 个输入符号**
2. **`run_init_three`（验收）**：对 `x = b0 :: b1 :: b2 :: rest`，
   `realTM13.run 3 (realTM13.init x)` 的状态 = `halt`（`st13` 值写出来），
   带面/头部逐字；给出最终进位 = `andSG (orSG … b1) b2` 的具体形态
3. **`init_halts_by_three`**：`realTM13.run 3 (init x)` 已 halted；`run 4 = run 3`
4. **`init_ignores_tail`**：前 3 个符号相同、尾巴不同的两条输入，3 步后到**同一个**带面
   （证明尾巴没被读）
5. **`init_not_driver`（结论定理）**：把「3 步就 halt」写成定理；
   文件头明确写：`init` 是**三符号基例求值器**，不是完整 Savitch 驱动；
   真正驱动需要 `test/pushRd/descend/pop*` 那条循环，目前没有从 `init` 接进去的入口

## 硬要求
- 第 2、4 条必须真证
- 如果发现 `init` 实际不止 3 步，以实测为准，报告里纠正
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchInitAudit.lean` 与
`lake build PvsNP.SavitchInitAudit` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`init` 到底几步 halt（首句）｜读几个符号｜`init_ignores_tail` 成没成｜是否发现「没有完整驱动入口」｜commit｜行数｜EXIT｜公理表｜卡点
