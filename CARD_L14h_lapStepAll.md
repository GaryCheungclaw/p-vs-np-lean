# CARD L14h · 把 `LapStepAll` 变真定理：圈长随进位链变化的一般引理

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapStepAll.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapStepAll.lean`｜**25 分钟**
- 背景：L14f 把多圈归纳接上了（`reach_of_steps` 一般 `m ≤ 15`），但唯一前提 `LapStepAll` 未证 ——
  它要的是「一圈从 `k` 到 `k+1`，四字段复原」，而**圈长随进位链变**（`k=0` 12 步、`k=2` 14 步）。
  本卡只攻这一条。

## 只读这几个
- `PvsNP/SavitchMultiLap.lean`（`LapStepAll` 的精确陈述 / `lap0_four_fields` / `lap2_four_fields` / `multi_lap_of_steps`）
- `PvsNP/SavitchIncrW.lean`（进位链：进位到第 j 位就要多走几步）
- `PvsNP/SavitchRewind.lean`（rewind 4 步）

## 任务（120–170 行）

1. **拆开圈长（第一步，最有价值）**：把一圈的步数写成 `f k`，并证出闭式或上界：
   ```lean
   def lapCost (k : ℕ) : ℕ := …          -- 按实测构造
   theorem lapCost_le (k) : lapCost k ≤ 2 * W n + 12   -- 上界，常数按实测定
   ```
   卡面写的常数只是占位，**以实测为准**并写清怎么来的。
2. **一般 step（验收 1、2）**：
   ```lean
   theorem one_lap_all (k) (hk : k + 1 < 2^(W n)) :
       ∃ N ≤ lapCost k, (run delta18' N (start k)).state.val = 127 ∧ 读回 = some (k+1)
   ```
   归纳不上去就退到「对每个固定的 `k < 2^(W n)` 有符号化跑程」，并**明确报哪一步卡住**。
3. **接回归纳（验收 3）**：把 `multi_lap_of_steps` 的前提换成新定理，证出**无条件**的多圈版（`m ≤ 2^(W n) - 1`）。
4. **数字**：`#eval`：`lapCost 0..4`、上界值；证 `(14:ℕ) ≠ 12`、`(2*(4)+12:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 证不出一般 `k` 就给上界 + 实例，**不许把上界说成等号**

## 判据
两条命令 EXIT=0；`lapCost_le` 真证；`14 ≠ 12`

## 报告（≤ 9 行）
一般 step 成没成（首句）｜圈长公式/上界｜归纳接到没｜数字｜
commit｜行数｜EXIT｜公理表
