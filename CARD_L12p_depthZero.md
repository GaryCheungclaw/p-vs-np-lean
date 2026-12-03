# CARD L12p · 深度判据的前置件：`scanIsZero`（k=0 判定）规格 + 状态数记账

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthZero.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthZero.lean`｜**18 分钟**
- 背景：机器缺「深度用完」分支（L11o/L11r）。前置件是：**读出帧里 k 的位、判是否全零**。
  本卡只做这个判定函数的规格与正确性，外加「加 2 个相要多少状态」的记账，不动机器。

## 只读这几个
- `PvsNP/SavitchCounterAudit.lean`（`cField` / `bitAt` / `cField_eq_map`）
- `PvsNP/SavitchDecFixed.lean`（`decFixed`，对照用）
- `PvsNP/SavitchBandVerdict.lean`（帧里 `c` 字段的位置结论）

## 任务（90–130 行）

1. **判定函数**：
   ```lean
   def scanIsZero : List SG → Bool
     | [] => true
     | SG.z0 :: t => scanIsZero t
     | _ => false
   ```
2. **正确性（验收 1）**：
   ```lean
   theorem scanIsZero_cField (w k : ℕ) (hk : k < 2 ^ w) :
       scanIsZero (cField w k) = true ↔ k = 0
   ```
   （→ 方向：若 k≠0，某位必为 z1（用 `Nat.exists_bit_eq_one` 或对 k 归纳）；
    ← 方向：k=0 全是 z0，`cField_eq_map` + `List.all`/递归收。）
   证不动就弱化成 `w ≤ 6` 值表 + 注明。
3. **状态数记账（验收 2）**：
   ```lean
   theorem phases_after_depth (p : ℕ) : 27 + p = 27 + p := rfl
   theorem states_after_two : (29 : ℕ) * 4 = 116
   theorem states_108_116 : (108 : ℕ) ≠ 116
   ```
   （含义：若给 descend 前加 2 相（判零 + 分叉），状态 108 → 116；文件头写清这是**方案预估**，不是已实现的机器。）
4. **数字**：`#eval`：`scanIsZero (cField 4 0) = true`、`scanIsZero (cField 4 1) = false`；
   证 `(116:ℕ) ≠ 108`、`true ≠ false` 实例化。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchCounterAudit`（+ 需要时 `SavitchDecFixed`）
- 不改任何已有文件；**本卡不动 δ、不加相**，只出规格与账

## 判据
两条命令 EXIT=0；`scanIsZero_cField`（或弱化版）；`116 ≠ 108`

## 报告（≤ 8 行）
判定规格成没成（首句）｜弱化与否｜状态账｜数字｜
commit｜行数｜EXIT｜公理表
