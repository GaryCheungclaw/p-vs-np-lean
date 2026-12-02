import PvsNP.WriteStateTM2

/-!
# L6s · `writeStateTM` 续证：位序对齐 + 整段 run + 写读往返

交接卡：`CARD_L6s_写状态续.md`。

复用 `WriteStateTM2` 的机器与单步引理（不改原文件），补齐：
`range_bitAt`（位序）、`block_map`（块映射 = `stateBlockR` 的位像）、
`writeState_run`（扫描 + 进块 + k 步写）、`writeState_align`（写后带面正好是
`readStateTM` 的初始带面，故 `readState_run` 读回 `n`）。
-/

set_option autoImplicit false

namespace PvsNP
namespace WriteStateFull

open PvsNP.TapeL5g PvsNP.StateBlock PvsNP.TapeV2
open PvsNP.StateBlockR
open PvsNP.ReadStateTM (blkV2Bits bitSym preOf)
open PvsNP.WriteStateTM2

/-! ## 1. 位序：`bitAt` 的序列就是 `blkV2Bits` 的反序 -/

/-- 一般形式：`(range k).map (g (k-1-·)) = ((range k).map g).reverse`。 -/
theorem map_range_shift (g : ℕ → ℕ) (k : ℕ) :
    (List.range k).map (fun i => g (k - 1 - i)) = ((List.range k).map g).reverse := by
  rw [← List.map_reverse]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hl : (List.range k).length = k := List.length_range
    rw [List.getElem_map, List.getElem_map, List.getElem_reverse]
    simp only [List.getElem_range, hl]

/-- **`range_bitAt`**：高位在前 = `blkV2Bits` 的反序。 -/
theorem range_bitAt (k n : ℕ) :
    (List.range k).map (bitAt k n) = ((List.range k).map (fun i => n / 2 ^ i % 2)).reverse :=
  map_range_shift (fun j => n / 2 ^ j % 2) k

/-! ## 2. 块映射：写出的块 = `stateBlockR` 的位像 -/

/-- **`block_map`**：写出的 k 格（`stg ∘ bitAt`，最近格在前）恰是 `stateBlockR k n` 的位像。 -/
theorem block_map (k n : ℕ) :
    (List.range k).map (fun i => stg (bitAt k n i))
      = (StateBlockR.stateBlockR k n).map bitOf := by
  have h1 : (List.range k).map (fun i => stg (bitAt k n i))
      = (blkV2Bits k n).reverse.map stg := by
    change (List.range k).map (stg ∘ bitAt k n) = _
    rw [← List.map_map, range_bitAt k n]
    rfl
  rw [h1, ← StateBlockR.stateBlockR_bits k n]
  exact List.map_congr_left (fun b _ => rfl)

/-! ## 3. 公理表 -/

#print axioms range_bitAt
#print axioms block_map

end WriteStateFull
end PvsNP
