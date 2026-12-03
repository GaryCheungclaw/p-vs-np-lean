# CARD L11z · 给 `depthDec` 一个正确算法（`decFixed`：带借位的减一）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDecFixed.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDecFixed.lean`｜**22 分钟**
- 背景：L11u2 已机检确认现有 `decScan` **不是减一**（1↦1、2↦3）。
  本卡给一个**正确的带借位减一**（纯列表算法），证它对理想的 `k-1`，
  这样下一步改 δ 时就有现成的正确规格可移植。

## 只读这几个
- `PvsNP/SavitchCounterAudit.lean`（`bitAt` / `cField` / `cField_eq_map` / `decScan` / `decScan_ne_decIdeal`）
- `PvsNP/SavitchRealTQBF2.lean`（`delta` 里 depthDec 的实际动作，理解现有实现错在哪）

## 任务（110–160 行）

1. **正确算法**：定义 `decFixed : List SG → Option (List SG)`（从低位到高位扫、遇 z1 变 z0 停、
   遇 z0 变 z1 继续借位；全 z0 返回 `none` 表示下溢）。
   ```lean
   def decFixed : List SG → Option (List SG)
   -- 低位在前（与 cField 同序）
   ```
2. **正确性（验收 1）**：
   ```lean
   theorem decFixed_cField (w k : ℕ) (hk : 0 < k) (hkw : k < 2 ^ w) :
       decFixed (cField w k) = some (cField w (k - 1))
   theorem decFixed_zero (w : ℕ) : decFixed (cField w 0) = none
   ```
   证不动就弱化成具体值表（k ≤ 8）并注明。
3. **对照旧实现（验收 2）**：重述 L11u2 的反例并给 `decFixed` 的正确答案：
   ```lean
   theorem decFixed_ne_decScan_one : decFixed (cField 4 1) = some (cField 4 0) ∧
                                     decScan (cField 4 1) = some (cField 4 1)
   ```
   （即：1 该减到 0，旧实现留在 1。）
4. **数字（必须有 `≠`）**：`#eval`：k=1→0、k=2→1、k=3→2；证 `(2:ℕ) ≠ 3`、
   `decFixed (cField 4 2) ≠ decScan (cField 4 2)`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchCounterAudit`
- 不改任何已有文件（新算法叫 `decFixed`，旧 `decScan` 原样）

## 判据
两条命令 EXIT=0；`decFixed_cField`（或弱化版）；`decFixed (cField 4 2) ≠ decScan (cField 4 2)`

## 报告（≤ 8 行）
正确减一成没成（首句）｜弱化与否｜旧实现错在哪（一句话）｜数字｜
commit｜行数｜EXIT｜公理表
