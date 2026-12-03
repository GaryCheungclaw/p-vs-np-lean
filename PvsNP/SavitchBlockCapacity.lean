/-
# L15m · 4 位块够不够：前提 `k + 1 < 15` 的含义

只新建本文件 `PvsNP/SavitchBlockCapacity.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15i 的 `total_general` 前提是 `k + 1 < 15`，但之前没有任何一条定理解释这个数：
块只有 `4` 位（最大 `15`），写回是「带进位的 4 位加一」。本卡把三件事钉住：

1. **容量**：`k + 1 < 15 ⇒ k ≤ 14 ⇒ k < 2^4`——前提范围内 4 位装得下（`block_capacity` /
   `block_holds`），且 `15` 本身还装得下、`16` 装不下（`block_holds_fifteen` /
   `block_not_holds_sixteen`）。
2. **`k = 15` 那一圈的实际行为**（`#eval` + `decide` 实测，不是「大概会丢」）：
   写回前块 = `some 15`；`22` 步写回后整机**逐字**等于 `tapeAt 0`（块 = `some 0`），
   即进位冲出第 4 位被丢掉，**不是饱和在 15**（`wb15_wraps` / `block_after_15`）；
   这一整圈（`22 + lapCostW 4 15 = 40` 步）从 `C 15` 出发**不闭合**（`round15_stuck`）。
3. **前提必要性**：把前提拖到 `k = 16`，`total_general` 的结论形状 `块 = some k` 不成立——
   块读回 `some 0` 而不是 `some 16`（`premise_needed`），而且 `C 16 = C 0`
   （4 位计数器分不出 0 圈和 16 圈）。

## 结论边界（如实）

本卡只证「4 位块在 `k + 1 < 15` 内足够」。**不**声称这个前提最优：实测 `k = 14`
那一圈（`k + 1 = 15`）也能闭合（`round14_ok`），初爆点在 `k = 15 → 16`。
-/

import PvsNP.SavitchLedgerGeneral
import PvsNP.SavitchWriteBack
import PvsNP.SavitchSimR24

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBlockCapacity

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchLapGeneral SavitchLedgerGeneral SavitchWriteBack SavitchSimRel
  SavitchSimRel24 SavitchBlockReset SavitchFullLedger

/-! ## §1 容量：`k + 1 < 15` ⇒ 4 位装得下 -/

/-- **验收 1a**：前提 `k + 1 < 15` 推出 `k ≤ 14`。 -/
theorem block_capacity (k : ℕ) (hk : k + 1 < 15) : k ≤ 14 := by omega

/-- **验收 1b**：前提范围内 `k < 2^4`，即 4 位能表示 `k`。 -/
theorem block_holds (k : ℕ) (hk : k + 1 < 15) : k < 2 ^ 4 := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  omega

/-- `15` 自己还装得下（块的最大值）。 -/
theorem block_holds_fifteen : (15 : ℕ) < 2 ^ 4 := by decide

/-- `16` 就装不下了（`2^4 = 16`）。 -/
theorem block_not_holds_sixteen : ¬ (16 : ℕ) < 2 ^ 4 := by decide

/-- 容量与读回对齐：`k` 装得下时，`4` 位字段读回就是 `k`。 -/
theorem block_reads_back (k : ℕ) (hk : k < 2 ^ 4) (rest : List Alph) :
    readScratchW (scratchW 4 k ++ rest) 4 = some k :=
  readScratchW_read rest 4 k hk

/-! ## §2 `k = 15` 那一圈：实测行为（进位丢出去，块变成 `0`） -/

/-- 写回**前**：第 1 块读回 `some 15`（`15` 在块里是 `[1,1,1,1]`）。 -/
theorem block_before_15 : readScratchW ((tapeAt 15).drop 5) 4 = some 15 := by decide

/-- **核心实测**：`k = 15` 的 `22` 步写回后，整机**逐字**等于 `k = 0` 的入口
    （`tapeAt 0`）——进位冲出第 4 位被丢掉，块变成 `0`，不是饱和在 `15`。 -/
theorem wb15_wraps : to18 (wbTM.run 22 (wbIn 15)) = ⟨z127, [], blankA, tapeAt 0⟩ := by decide

/-- 由此，写回后块读回 `some 0`。 -/
theorem block_after_15 :
    readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 15)))) 4 = some 0 := by decide

/-- 明确否掉「饱和在 `15`」：写回后块 ≠ `some 15`。 -/
theorem block_after_15_ne_15 :
    readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 15)))) 4 ≠ some 15 := by decide

/-- 带面层面的同一事实：`16` 的 `17` 格带面就**是** `0` 的带面。 -/
theorem tapeAt_16_eq_0 : tapeAt 16 = tapeAt 0 := by decide

/-- `k = 15` 那一圈总步数：写回 `22` + 单圈 `lapCostW 4 15 = 18` = `40`。 -/
theorem wb15_steps : 22 + lapCostW 4 15 = 40 := by decide

/-- **实测**：从 `C 15` 跑 `40` 步既不回 `C 15` 也不回 `C 0`（`C 16 = C 0`，见 §3）——
    写回先把块打成 `0`，后面的单圈节奏对不上，这一圈不闭合。 -/
theorem round15_stuck :
    realTM24.run (22 + lapCostW 4 15) (C 15) ≠ C 15
      ∧ realTM24.run (22 + lapCostW 4 15) (C 15) ≠ C 0 := by decide

/-- 也明确不等于期望的下一圈 `C 16`。 -/
theorem round15_not_C16 : realTM24.run (22 + lapCostW 4 15) (C 15) ≠ C 16 := by decide

/-! ## §3 前提必要性：放到 `k = 16` 结论就不成立 -/

/-- 实测对照：`k = 14`（`k + 1 = 15`）那一圈**能**闭合（初爆点在 `15 → 16`）。 -/
theorem round14_ok : realTM24.run (22 + lapCostW 4 14) (C 14) = C 15 := by decide

/-- 4 位计数器分不出 `0` 圈和 `16` 圈：`C 16` 与 `C 0` 逐字相等。 -/
theorem C_16_eq_C_0 : C 16 = C 0 := by decide

/-- **验收 3（前提必要性）**：把前提拖到 `k = 16`（`total_general` 的形状、`16` 圈），
    结论三项同时坏掉：块读回 `some 0`；`some 0 ≠ some 16`（`16` 装不下）；
    且 `C 16 = C 0`（这个计数器根本记不住 `16` 圈）。 -/
theorem premise_needed :
    readScratchW (blkReal24
        (realTM24.run (200 + 21 + prefixCost 4 16 + 22 * 16) (init24 4))) 4 = some 0
      ∧ readScratchW (blkReal24
        (realTM24.run (200 + 21 + prefixCost 4 16 + 22 * 16) (init24 4))) 4 ≠ some 16
      ∧ C 16 = C 0 :=
  ⟨by decide, by decide, by decide⟩

/-- 更直接的形态：不存在一个 `v` 既是 `16` 又装得进 `4` 位。 -/
theorem no_representable_16 : ¬ ∃ v : ℕ, v = 16 ∧ v < 2 ^ 4 := by
  rintro ⟨v, rfl, hv⟩
  exact block_not_holds_sixteen hv

/-! ## §4 数字（`#eval`） -/

-- 写回后三档块值：`k = 13 → 14`、`14 → 15`、`15 → 0`（进位丢）
#eval readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 13)))) 4 -- some 14
#eval readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 14)))) 4 -- some 15
#eval readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 15)))) 4 -- some 0

-- 单圈长度与 `15` 那一圈总步数
#eval lapCostW 4 13 -- 12
#eval lapCostW 4 14 -- 18
#eval lapCostW 4 15 -- 18
#eval 22 + lapCostW 4 15 -- 40

-- 带面长度
#eval (tapeAt 15).length -- 17
#eval (tapeAt 16).length -- 17

/-- `14 ≠ 15`（块的上限是 `15`，不是 `14`）。 -/
theorem fourteen_ne_fifteen : (14 : ℕ) ≠ 15 := by decide

/-- `15 ≠ 16`（块最大写 `15`，写不下 `16`）。 -/
theorem fifteen_ne_sixteen : (15 : ℕ) ≠ 16 := by decide

/-! ## §5 公理表 -/

#print axioms block_capacity
#print axioms block_holds
#print axioms block_holds_fifteen
#print axioms block_not_holds_sixteen
#print axioms block_reads_back
#print axioms block_before_15
#print axioms wb15_wraps
#print axioms block_after_15
#print axioms block_after_15_ne_15
#print axioms tapeAt_16_eq_0
#print axioms wb15_steps
#print axioms round15_stuck
#print axioms round15_not_C16
#print axioms round14_ok
#print axioms C_16_eq_C_0
#print axioms premise_needed
#print axioms no_representable_16
#print axioms fourteen_ne_fifteen
#print axioms fifteen_ne_sixteen

end SavitchBlockCapacity
end PvsNP
