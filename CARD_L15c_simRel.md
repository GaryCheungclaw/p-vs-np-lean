# CARD L15c · 剪带死了，改用模拟关系

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSimRel.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSimRel.lean`｜**25 分钟**

## 背景（L15a 的判决：剪带这条路死了）
- `trim_spec` 成（任意 `k`，17 格剪成 `startKw 4 k` 带面）。
- **但 δ 与剪带不交换**：第 2 步（`128`，`Dir.right`）就断，左带右长 `4` vs 右带 `3`。
- 被破坏的臂：所有 `Dir.right` / `Dir.left` 臂（`128/129/133/134遇z1/137遇非空白`）；纯 stay 臂交换。
- 结论：真机 `12` 步后剪出的 4 位块仍是 `4`，`lap_closed 4 4` 要 `5` → `lap_via_startKw_fails`（`some 4` vs `some 5`）。
- **下一步不是再剪，是换工具**：相等接不上，就用**向前模拟关系**。长度不同没关系，投影一致就行。

## 只读这几个
- `PvsNP/SavitchAlignB.lean`（`trim_spec` / `commute_vector` / `lap_via_startKw_fails`）
- `PvsNP/SavitchLapClosed.lean`（`startKw` / `lap_closed`）
- `PvsNP/SavitchLapEndToEnd.lean`（`realTM22` / `127` 处带面）

## 任务（120–170 行）

1. **定义模拟关系（验收 1）**：
   ```lean
   def R (c : Cfg) (s : Cfg) (k : Nat) : Prop :=
     状态位对应 ∧ 头位置对应 ∧ (c 的 4 位计数器块 = s 的 4 位计数器块) ∧
     （其余字段不参与：前缀、尾巴、零块一律不管）
   ```
   写成能判定的形式（`Bool` 或 `Decidable`），方便 `#eval`。
2. **前向模拟（验收 2，核心）**：
   ```lean
   theorem R_preserved (c s) (h : R c s k) : R (step c) (step s) (k+1)
   ```
   或弱化到「在 `127` 这一类配置上走 12 步保持」。这是替代剪带交换律的正确形态：**长度可以变，投影不变**。
3. **圈数传递（验收 3）**：用 1+2 给出
   ```lean
   theorem laps_agree (k) : 真机 n 圈后计数器 = lap 链 k 圈后计数器
   ```
   或明确报「`R` 在哪个臂不保持」。
4. **数字**：`#eval`：`some 4` vs `some 5`（L15a 的见证）、12 步；证 `(4:ℕ) ≠ 5`、`(18:ℕ) ≠ 5`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 **不许把「投影相等」写成「配置相等」**；不许为了让 `R` 保持而把 `R` 改到显然成立（比如只对状态位）
- 🔴 `R` 在某个臂不保持就如实报「哪个臂、差什么字段」

## 判据
两条命令 EXIT=0；`R_preserved`（或精确破坏清单）+ `laps_agree`；`4 ≠ 5`

## 报告（≤ 9 行）
模拟关系成没成（首句）｜`R` 保不保持、哪个臂断｜圈数能不能传｜数字｜
commit｜行数｜EXIT｜公理表
