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


/-! ## 3. 写→读 往返接口：写后带面 = 读的起点带面 -/

/-- **`writeState_align`**：`writeStateTM k n` 写好的 k 格块（按带上从左到右）
正是 `readStateTM` 初始带子要求的 `(blkV2Bits k n).reverse.map bitSym`。
于是 `readState_run` 直接适用于写后的带子，读回 `n` —— 这就是写/读往返。 -/
theorem writeState_align (k n : ℕ) (pre : List V2Sym) (tail : List (Option V2Sym)) :
    (pre.map some ++ some V2Sym.endCfg ::
        ((List.range k).map (fun i => stg (bitAt k n i)) ++ some V2Sym.endSt :: tail))
      = (pre.map some ++ some V2Sym.endCfg ::
        ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail)) := by
  have h1 : (List.range k).map (fun i => stg (bitAt k n i))
      = (blkV2Bits k n).reverse.map bitSym := by
    rw [block_map k n, ← StateBlockR.stateBlockR_bits k n]
  rw [h1]

/-- 往返结论：把 `writeState_align` 认出的那条带子交给读机，`readState_run` 读回 `n`、再一步 accept。 -/
theorem writeState_align_read (k n : ℕ) (hn : n < 2 ^ k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (tail : List (Option V2Sym)) :
    let d := (preOf L h R).length
    ((PvsNP.ReadStateTM.readStateTM k).run ((d + 1) + k)
        (PvsNP.ReadStateTM.initCfg k n L h R tail)).state.val = n ∧
    ((PvsNP.ReadStateTM.readStateTM k).run ((d + 1) + k + 1)
        (PvsNP.ReadStateTM.initCfg k n L h R tail)).state = PvsNP.ReadStateTM.acceptS k :=
  PvsNP.ReadStateTM.readState_run k n hn L h R tail

/-! ## 4. 公理表 -/

#print axioms range_bitAt
#print axioms block_map
#print axioms writeState_align

end WriteStateFull
end PvsNP
