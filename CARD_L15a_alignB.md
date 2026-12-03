# CARD L15a · 按方案 (b) 落地：读窗口对齐 + δ 级剪带

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAlignB.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAlignB.lean`｜**25 分钟**

## 背景（L14z 的判决）
- **方案 (b) 通**：17 格不动，跳过标记 + 零块，宽 4 → 读回 `some 4`（整带 `drop 6`）。
- 方案 (a) 加宽 21 格**不通**：按 lap 原口径读到的是零块（`some 0`）。
- 但两条的**整带都不逐字相等**：(b) 整带 18 格 vs `startKw 4 4` 的 5 格，**差 13**（前缀 5 + 尾巴 8）。
- 要真接 `lap_closed`，还差一步 **δ 级剪带**（把前缀和尾巴剪掉）。

## 只读这几个
- `PvsNP/SavitchAlignTrial.lean`（`align_b` / `drop 6` / 18 格 / 差 13）
- `PvsNP/SavitchLapClosed.lean`（`startKw` / `lap_closed` 的前提形态）
- `PvsNP/SavitchLapEndToEnd.lean`（`realTM22` / 212 步 / `127` 处带面 `z0 :: tape16`）

## 任务（120–170 行）

1. **剪带函数（验收 1）**：定义 `trimToStart (T : Tape) : Tape`，把 18 格剪成 `startKw 4 k` 的形状（前缀 5 格、尾巴 8 格按实际位置剪）。
   ```lean
   theorem trim_spec (k) : trimToStart (带面 of 底座) = startKw 4 k
   ```
   `k = 1` 实例优先（一圈后）。
2. **剪带不破坏 δ（验收 2，核心）**：
   ```lean
   theorem trim_commutes (c) : trimToStart (step (c)) = step (trimToStart c)
   ```
   或弱化版：只对 `127` 处那一类配置成立（写成「在这类配置上 δ 与剪带交换」）。**这条过了，剪带才算合法**，否则剪完就跑不了。
3. **接上 lap_closed（验收 3）**：用 1+2 把 `realTM22` 的一圈结果接到 `lap_closed 4 k`，给
   `theorem lap_via_startKw (k) : run (lapCostW 4 k) (trimToStart (底座)) = trimToStart (下一圈底座)`。
4. **数字**：`#eval`：18 格、5 格、差 13；证 `(18:ℕ) ≠ 5`、`(13:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（新建剪带，别动 `realTM21/22`）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 δ 与剪带不交换就**明确报「哪些 δ 臂被剪带破坏」**，不许把「读窗口对上」写成「模型接上了」

## 判据
两条命令 EXIT=0；`trim_spec`（k=1）+ `trim_commutes`（或其精确破坏清单）；`18 ≠ 5`

## 报告（≤ 9 行）
剪带成没成（首句）｜δ 与剪带交换成没成｜差几格｜哪些臂被破坏（若有）｜数字｜
commit｜行数｜EXIT｜公理表
