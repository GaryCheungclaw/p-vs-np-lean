/-
# L11z · `decFixed`：给深度计数器一个**正确的**减一（带借位）

本文件**只新建**，不改任何已有文件；只 `import PvsNP.SavitchCounterAudit`。
零 `sorry` / `admit` / 新 `axiom`；公理只 `propext` / `Classical.choice` / `Quot.sound`。

## 背景（L11u2 已机检）

现有机器扫描 `decScan`（`SavitchCounterAudit.decScan`，照 `depthDec` 两支写的）**不是减一**：
读 `z1` 保持 `z1` → `1 ↦ 1`；读 `z0` 写 `z1` 继续 → `2 ↦ 3`。
本文件给出正确的带借位算法 `decFixed` 并机检它对理想值 `k - 1` 成立，
作为下一步改 δ（把 `depthDec` 的 `z1` 支改成「写 `z0` 收官」）的现成规格。

## 结构

- §1 `decFixed`（低位在前，`z1 → z0` 收官；`z0 → z1` 继续借位；全 `z0` = 下溢 `none`）
- §2 正确性：`decFixed_cField`（`0 < k < 2^w`）、`decFixed_zero`
- §3 旧实现分叉：`1` 该减到 `0`，`decScan` 留在 `1`
- §4 数字：#eval + `2 ≠ 3` + 同一输入两算法不同
-/

import PvsNP.SavitchCounterAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDecFixed

open SavitchStackTM SavitchCounterAudit

/-! ## §1 正确的减一：`decFixed`（带借位） -/

/-- 从低位到高位扫（与 `cField` 同序）：
`z1` → 写 `z0` 收官；`z0` → 写 `z1` 继续借位；全 `z0` → `none`（下溢）。
与 `SavitchCounterAudit.decIdeal` 同构，但作为独立定义落地，供 δ 移植。 -/
def decFixed : List SG → Option (List SG)
  | [] => none
  | SG.z1 :: t => some (SG.z0 :: t)
  | SG.z0 :: t => Option.map (List.cons SG.z1) (decFixed t)
  | _ :: _ => none

/-! ## §2 正确性（验收 1） -/

/-- `k = 0`（全 `z0`）：一路借位跑出字段 → 下溢 `none`。 -/
theorem decFixed_zero : ∀ w : ℕ, decFixed (cField w 0) = none
  | 0 => rfl
  | w + 1 => by
      have hb : bitAt 0 0 = SG.z0 := by decide
      rw [cField_succ, hb]
      simp [decFixed, decFixed_zero w]

/-- **验收 1（主定理）**：`decFixed` 把 `c_k` 写成 `c_{k-1}`（`0 < k < 2^w`）。 -/
theorem decFixed_cField (w k : ℕ) (hk : 0 < k) (hkw : k < 2 ^ w) :
    decFixed (cField w k) = some (cField w (k - 1)) := by
  induction w generalizing k with
  | zero => omega
  | succ w ih =>
      rw [cField_succ, cField_succ]
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · -- 最低位 0：写 1、继续借位
        have hb0 : bitAt k 0 = SG.z0 := by simp [bitAt_zero, he]
        have hb1 : bitAt (k - 1) 0 = SG.z1 := by
          simp [bitAt_zero]
          omega
        have hdiv : (k - 1) / 2 = k / 2 - 1 := by omega
        have hlt : k / 2 < 2 ^ w := by omega
        have hpos : 0 < k / 2 := by omega
        rw [hb0, hb1, hdiv]
        simp only [decFixed]
        rw [ih (k / 2) hpos hlt]
        rfl
      · -- 最低位 1：写 0、收官
        have hb0 : bitAt k 0 = SG.z1 := by simp [bitAt_zero, ho]
        have hb1 : bitAt (k - 1) 0 = SG.z0 := by
          simp [bitAt_zero]
          omega
        have hdiv : (k - 1) / 2 = k / 2 := by omega
        rw [hb0, hb1, hdiv]
        rfl

/-- 弱化备选（本卡不需要，但留作 `decide` 口径的值表对照）：`k ≤ 8, w = 4`。 -/
theorem decFixed_table4 :
    decFixed (cField 4 1) = some (cField 4 0) ∧
    decFixed (cField 4 2) = some (cField 4 1) ∧
    decFixed (cField 4 3) = some (cField 4 2) ∧
    decFixed (cField 4 4) = some (cField 4 3) ∧
    decFixed (cField 4 5) = some (cField 4 4) ∧
    decFixed (cField 4 6) = some (cField 4 5) ∧
    decFixed (cField 4 7) = some (cField 4 6) ∧
    decFixed (cField 4 8) = some (cField 4 7) := by decide

/-! ## §3 对照旧实现（验收 2） -/

/-- **验收 2**：`k = 1` 该减到 `0`；旧 `decScan` 原地留在 `1`（L11u2 反例）。 -/
theorem decFixed_ne_decScan_one :
    decFixed (cField 4 1) = some (cField 4 0) ∧
    decScan (cField 4 1) = some (cField 4 1) := by decide

/-- **k = 2 分叉**：正确算法给 `1`，旧实现给 `3`（差了 2）。 -/
theorem decFixed_ne_decScan_two :
    decFixed (cField 4 2) = some (cField 4 1) ∧
    decScan (cField 4 2) = some (cField 4 3) := by decide

/-- **验收 3（判据）**：同一输入 `cField 4 2`，两算法结果不同。 -/
theorem decFixed_ne_decScan_2 : decFixed (cField 4 2) ≠ decScan (cField 4 2) := by
  decide

/-! ## §4 数字（必须有 `≠`） -/

#eval decFixed (cField 4 1)
#eval decFixed (cField 4 2)
#eval decFixed (cField 4 3)
#eval decScan (cField 4 2)

/-- **`2 ≠ 3`**：`k = 2` 的理想减一值是 `1`，旧实现落在 `3`，两者不同。 -/
theorem two_ne_three : (2 : ℕ) ≠ 3 := by decide

/-- 解码口径的值表：`k = 1/2/3` 的减一结果解出来是 `0/1/2`。 -/
theorem decFixed_fieldVal_table :
    (decFixed (cField 4 1)).map fieldVal = some 0 ∧
    (decFixed (cField 4 2)).map fieldVal = some 1 ∧
    (decFixed (cField 4 3)).map fieldVal = some 2 ∧
    (decScan (cField 4 2)).map fieldVal = some 3 := by decide

/-- 借位链：`0b1000 - 1 = 0b0111`（`8 ↦ 7`，四格全翻）。 -/
theorem decFixed_borrow_chain : decFixed (cField 4 8) = some (cField 4 7) := by decide

/-! ## §5 公理表 -/

#print axioms decFixed_zero
#print axioms decFixed_cField
#print axioms decFixed_table4
#print axioms decFixed_ne_decScan_one
#print axioms decFixed_ne_decScan_two
#print axioms decFixed_ne_decScan_2
#print axioms two_ne_three
#print axioms decFixed_fieldVal_table
#print axioms decFixed_borrow_chain

end SavitchDecFixed
end PvsNP
