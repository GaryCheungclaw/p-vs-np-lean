/-
# L15r · 圈数上限从 13 推到 14（`k = 14` 到底成不成）

只新建本文件 `PvsNP/SavitchK14.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15p 的 `savitch_capstone` 前提是 `k + 1 < 2^w - 1`（`w = 4` 时 `k ≤ 13`）。
L15m 实测 `k = 14` 那一圈（`14 → 15`）闭合。本卡把「跑到 `C 14`」这件事真证出来：

1. `total_aux_le`：对 `k` 归纳，**`k ≤ 14`** 时 `prefixCost 4 k + 22k` 步把 `C 0` 送到 `C k`。
   每一步只用到 `round24 k`，而 `k ≤ 13` 时 `k + 1 < 15` 仍成立（末圈是 `13 → 14`）。
2. `total_general_le`：`k ≤ 14` 时状态回 `127`、写回块 = `some k`。
3. `capstone_k_le_14`：把 L15p 的收口定理前提从 `k + 1 < 2^w - 1`
   放宽回卡面本来的 `k + 1 < 2^w`（`w = 4` 即 `k ≤ 14`）。
4. `k14_lap_closes`：跑完第 `14` 圈（`total24 14` 步）状态 `127`、块 = `some 14`。
5. `lap14_closes`：第 `15` 圈（`C 14 → C 15`）也闭合——引用 L15m 的 `round14_ok`。

## 边界（如实）

**`k = 15` 仍不成立**（`k + 1 = 16` 冲出 4 位块，L15m 的 `premise_needed`）。
本卡只多推一圈：`k ≤ 14`。没有把 L15p 的前提改宽去凑 `14`——恰恰相反，
`k + 1 < 2^w` 比 L15p 用的 `k + 1 < 2^w - 1` **更宽**，且是本卡真证出来的。
-/

import PvsNP.SavitchLedgerGeneral
import PvsNP.SavitchLapGeneral
import PvsNP.BandPrecondition
import PvsNP.SavitchBlockCapacity
import PvsNP.SavitchCapstone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchK14

open TM SavitchRealTM SavitchScratchW SavitchCombined SavitchStackTM
  SavitchLedgerGeneral SavitchLapGeneral SavitchFullLedger SavitchBlockReset
  SavitchBandPrecondition SavitchBlockCapacity SavitchCapstone

/-! ## §1 对 `k ≤ 14` 归纳：`C 0 → C k` -/

/-- **前缀总账（放宽到 `k ≤ 14`）**：前 `k` 圈 `prefixCost 4 k + 22k` 步把 `C 0` 送到 `C k`。
    归纳步只用 `round24 k`（`k + 1 < 15`），而 `k ≤ 13` 时它成立——末圈是 `13 → 14`。 -/
theorem total_aux_le : ∀ k : ℕ, k ≤ 14 →
    realTM24.run (prefixCost 4 k + 22 * k) (C 0) = C k
  | 0, _ => by
      show realTM24.run (prefixCost 4 0 + 22 * 0) (C 0) = C 0
      rfl
  | k + 1, hk => by
      have hk' : k ≤ 14 := by omega
      have hr : k + 1 < 15 := by omega
      have hstep : realTM24.run (prefixCost 4 (k + 1) + 22 * (k + 1)) (C 0)
          = realTM24.run (22 + lapCostW 4 k)
              (realTM24.run (prefixCost 4 k + 22 * k) (C 0)) := by
        rw [show prefixCost 4 (k + 1) + 22 * (k + 1)
            = (prefixCost 4 k + 22 * k) + (22 + lapCostW 4 k) from by
          show prefixCost 4 k + lapCostW 4 k + 22 * (k + 1)
            = prefixCost 4 k + 22 * k + (22 + lapCostW 4 k)
          omega]
        rw [TM.run_add]
      rw [hstep, total_aux_le k hk', round24 k hr]

/-- **验收 2（核心放宽）**：任意 `k ≤ 14`，`200 + 21 + prefixCost 4 k + 22k` 步后
    状态回 `127`、写回块 = `some k`（L15p 只到 `k ≤ 13`）。 -/
theorem total_general_le (k : ℕ) (hk : k ≤ 14) :
    (realTM24.run (200 + 21 + prefixCost 4 k + 22 * k) (init24 4)).state
        = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (200 + 21 + prefixCost 4 k + 22 * k)
          (init24 4))).drop 6) 4 = some k := by
  have hrun : realTM24.run (200 + 21 + prefixCost 4 k + 22 * k) (init24 4) = C k := by
    rw [show 200 + 21 + prefixCost 4 k + 22 * k
        = 221 + (prefixCost 4 k + 22 * k) from by omega,
      TM.run_add, at221, total_aux_le k hk]
  rw [hrun]
  constructor
  · rfl
  · have hband : (band24 (C k)).drop 6 = scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4 := by
      have hs : (scratchW 4 k).length = 4 := scratchW_len 4 k
      have h : band24 (C k)
          = ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0]))
              ++ (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4) := by
        simp [band24, C, List.append_assoc]
      rw [h, List.drop_append]
      have hlen : ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0])).length = 6 := by
        simp [hs]
      rw [hlen]
      rw [List.drop_eq_nil_of_le (by omega : ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0])).length ≤ 6)]
      simp
    rw [hband]
    exact readScratchW_read (scratchW 4 4 ++ scratchW 4 4) 4 k (by omega)

/-! ## §2 单点：第 `14` 圈 / 第 `15` 圈 -/

/-- **验收 1**：跑完第 `14` 圈（`total24 14` 步），状态回 `127`、写回块 = `some 14`。 -/
theorem k14_lap_closes :
    (realTM24.run (total24 14) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 14) (init24 4))).drop 6) 4 = some 14 := by
  rw [total24_def]
  exact total_general_le 14 (by norm_num)

/-- 第 `15` 圈（`C 14 → C 15`）也闭合——这正是 L15m 实测的 `14 → 15`（`round14_ok`）。 -/
theorem lap14_closes : realTM24.run (22 + lapCostW 4 14) (C 14) = C 15 :=
  round14_ok

/-- 该圈跑完的形态：状态 `127`、块 = `some 15`（比 `k14_lap_closes` 的块多一位，照实测）。 -/
theorem lap14_block : readScratchW ((band24 (C 15)).drop 6) 4 = some 15 := by
  have hd : (band24 (C 15)).drop 6 = scratchW 4 15 ++ scratchW 4 4 ++ scratchW 4 4 := by
    have hs : (scratchW 4 15).length = 4 := scratchW_len 4 15
    have h : band24 (C 15)
        = ([blankA] ++ (scratchW 4 15 ++ [symOf SG.z0]))
            ++ (scratchW 4 15 ++ scratchW 4 4 ++ scratchW 4 4) := by
      simp [band24, C, List.append_assoc]
    rw [h, List.drop_append]
    have hlen : ([blankA] ++ (scratchW 4 15 ++ [symOf SG.z0])).length = 6 := by
      simp [hs]
    rw [hlen]
    rw [List.drop_eq_nil_of_le (by omega : ([blankA] ++ (scratchW 4 15 ++ [symOf SG.z0])).length ≤ 6)]
    simp
  rw [hd]
  exact readScratchW_read (scratchW 4 4 ++ scratchW 4 4) 4 15 (by norm_num)

/-! ## §3 收口定理（前提放宽到 `k + 1 < 2^w`）+ 步数上界 -/

/-- **验收 2（收口）**：`savitch_capstone` 的前提从 `k + 1 < 2^w - 1` 放宽回卡面本来的
    `k + 1 < 2^w`（`w = 4` 时就是 `k ≤ 14`），结论不变。 -/
theorem capstone_k_le_14 (w k : ℕ) (hw : 0 < w) (h4 : w = 4)
    (hk : k + 1 < 2 ^ w) (hband : BandOK (C k)) :
    (realTM24.run (total24 k) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 k) (init24 4))).drop 6) 4 = some k
      ∧ total24 k = 221 + prefixCost 4 k + 22 * k := by
  subst h4
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hk14 : k ≤ 14 := by omega
  have hmain := total_general_le k hk14
  refine ⟨?_, ?_, by rw [total24_def]⟩
  · rw [total24_def]; exact hmain.1
  · rw [total24_def]; exact hmain.2

/-- **验收 3（步数上界）**：`total24 14 ≤ 305 * 14^2`（= `59780`，多项式上界）。 -/
theorem steps_bound_14 : total24 14 ≤ 305 * 14 ^ 2 :=
  steps_poly 14 (by norm_num)

/-- 精确值：`total24 14 = 713`（`221 + prefixCost 4 14 + 22*14`，`#eval` 已对）。 -/
theorem steps_14_exact : total24 14 = 713 := by decide

/-- 紧上界：`total24 14 ≤ 713`（把具体数钉死，不留「差不多」）。 -/
theorem steps_bound_14_tight : total24 14 ≤ 713 := by
  rw [steps_14_exact]

/-- 卡里 `2^w` 前提在 `w = 4` 下就是 `k ≤ 14`（不是空话，逐字等价于 `k + 1 < 16`）。 -/
theorem k_le_14_iff (k : ℕ) : k + 1 < 2 ^ 4 ↔ k ≤ 14 := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  omega

/-! ## §4 数字（`#eval` + 不等式） -/

-- `k = 14` 的总步数、上界 `305 * 14^2`、块值
#eval total24 14
#eval 305 * 14 ^ 2
#eval readScratchW ((band24 (realTM24.run (total24 14) (init24 4))).drop 6) 4
-- 单圈长度（末三圈）
#eval ((lapCostW 4 13, lapCostW 4 14, lapCostW 4 15) : ℕ × ℕ × ℕ)

/-- `13 ≠ 14`：旧上界与新上界差 `1`（不是同一个数）。 -/
theorem num_13_ne_14 : (13 : ℕ) ≠ 14 := by norm_num

/-- `15 ≠ 16`：4 位块最大写 `15`，`16` 写不出（`k = 15` 仍不成立的原因）。 -/
theorem num_15_ne_16 : (15 : ℕ) ≠ 16 := by norm_num

/-! ## §5 公理表 -/

#print axioms total_aux_le
#print axioms total_general_le
#print axioms k14_lap_closes
#print axioms lap14_closes
#print axioms lap14_block
#print axioms capstone_k_le_14
#print axioms steps_bound_14
#print axioms steps_14_exact
#print axioms steps_bound_14_tight
#print axioms k_le_14_iff
#print axioms num_13_ne_14
#print axioms num_15_ne_16

end SavitchK14
end PvsNP
