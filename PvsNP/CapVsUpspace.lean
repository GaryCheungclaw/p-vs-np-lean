/-
# A10 · 换族到底合不合法：两个方向的屏障强度

**口径（逐字对外）**：本卡**只给依据，不换族**；换不换族 **Gary 拍板**。
`BarrierSummary` 三道屏障口径一字不变；不声称第三道屏障已修好。

结论（每条都有机检定理）：①两方向都只能在「两族切片语言逐字相等」这条显式前提下
搬运（§2）；②该前提不能由 oracle 关系免费得到——每个 `D` 都有具体 tag 使
`capOracle D` 答 false 而 `upspaceOracle` 答 true（§1）；③故两方向互不蕴含；④见 §3–§4。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/

import PvsNP.CapOracleCollapse
import PvsNP.AskVsOracle

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial
open PvsNP.AskVsOracle

/-! ## §1 两族的 oracle 关系（机检的区分证据） -/

/-- **点点包含**：`capOracle D` 答 true 处 `upspaceOracle` 也 true（换族只是削弱 oracle）。 -/
theorem capOracle_true_imp_upspace (D : ℕ) (w : List Bool)
    (h : capOracle D w = true) : upspaceOracle w = true := by
  simp only [capOracle, decide_eq_true_eq] at h
  obtain ⟨i, x, rfl, -, hacc⟩ := h
  exact (upspaceOracle_tag_iff i x).2 hacc
/-- **区分证据（主）**：每个 `D` 有一条具体 tag，`capOracle D` 答 false 而
    `upspaceOracle` 答 true（取 `d = D+1` 的全接受机 `accIdle` 的 tag）。 -/
theorem capOracle_ne_upspace_at (D : ℕ) :
    ∃ (i : ℕ) (x : List Bool),
      capOracle D (tagEncode i x) = false ∧ upspaceOracle (tagEncode i x) = true := by
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective ⟨2, 2, accIdle, D + 1⟩
  refine ⟨i, [], ?_, ?_⟩
  · have hne : capOracle D (tagEncode i []) ≠ true := by
      intro hh
      have hd := ((capOracle_tag_iff D i []).1 hh).1
      rw [hi] at hd
      have hd2 : (⟨2, 2, accIdle, D + 1⟩ : SpaceDecider).d = D + 1 := rfl
      rw [hd2] at hd
      omega
    cases hb : capOracle D (tagEncode i []) with
    | false => rfl
    | true => exact absurd hb hne
  · rw [upspaceOracle_tag_iff, hi]
    simp only [List.length_nil]
    refine acceptsInSpace_of_start_accept accIdle rfl [] (0 ^ (D + 1) + (D + 1)) ?_
    have hs := accIdle_init_space
    have h0 : 0 ^ (D + 1) = 0 := Nat.zero_pow (Nat.succ_pos D)
    omega

/-- 由上直接得到：两族 oracle **不等**（每个 `D` 一个反例）。 -/
theorem capOracle_not_eq_upspace (D : ℕ) :
    ¬ ∀ w : List Bool, capOracle D w = upspaceOracle w := by
  obtain ⟨i, x, hc, hu⟩ := capOracle_ne_upspace_at D
  intro h
  have hh := h (tagEncode i x)
  rw [hc, hu] at hh
  exact Bool.false_ne_true hh
/-- 「互不蕴含」的可机检判据：cap 严格包含于 upspace，但两者不相等。 -/
theorem families_strictly_differ (D : ℕ) :
    (∀ w : List Bool, capOracle D w = true → upspaceOracle w = true) ∧
      ¬ ∀ w : List Bool, capOracle D w = upspaceOracle w :=
  ⟨capOracle_true_imp_upspace D, capOracle_not_eq_upspace D⟩
/-! ## §2 两个方向：都只能穿过「切片语言逐字相等」这道门 -/
/-- **方向一（cap → upspace）的精确条件**：切片语言逐字相等时搬得动（§1 表明不免费）。 -/
theorem upspaceSliceGap_of_capSliceGap_of_lang_eq (D : ℕ)
    (hlang : ∀ (j : ℕ) (q : ℕ[X]),
      oracleSliceLang (capOracle D) j q = oracleSliceLang upspaceOracle j q)
    (h : capSliceGap D) : UpspaceSliceGap := by
  have hv : UpspaceSliceGap = SliceGapFor upspaceOracle := rfl
  rw [hv]
  intro j q
  obtain ⟨s, hs⟩ := h j q
  exact ⟨s, fun x => by rw [← hlang j q]; exact hs x⟩
/-- **方向二（upspace → cap）的精确条件**：同一道门，反方向。 -/
theorem capSliceGap_of_upspaceSliceGap_of_lang_eq (D : ℕ)
    (hlang : ∀ (j : ℕ) (q : ℕ[X]),
      oracleSliceLang (capOracle D) j q = oracleSliceLang upspaceOracle j q)
    (h : UpspaceSliceGap) : capSliceGap D := by
  intro j q
  obtain ⟨s, hs⟩ := h j q
  exact ⟨s, fun x => by rw [hlang j q]; exact hs x⟩
/-- 两族各自的「真实内容」：都只是自己那族切片全部 ∈ `PSPACE`（形状同构、oracle 不同）。 -/
theorem upspaceSliceGap_iff_slices_mem_pspace :
    UpspaceSliceGap ↔ ∀ (j : ℕ) (q : ℕ[X]),
      oracleSliceLang upspaceOracle j q ∈ PSPACE := by
  have h : UpspaceSliceGap = SliceGapFor upspaceOracle := rfl
  rw [h]
  exact sliceGapFor_iff_forall_slice_mem_pspace upspaceOracle
/-! ## §3 换族的代价账（结构体 + `#eval` 两份对比） -/
/-- 「换族要额外买什么」：义务名、`PSPACE` 半边是定理还是假设、失去的强度、前提条数。 -/
structure SwapLedger where
  family : String
  sliceObligation : String
  pspaceHalf : String
  lostStrength : String
  premises : ℕ
deriving Repr
/-- 原族：`PSPACE` 半边无条件（`upspace_pspace_subset_uncond`），无需选 `D`。 -/
def ledgerOriginal : SwapLedger :=
  { family := "upspace", sliceObligation := "UpspaceSliceGap",
    pspaceHalf := "theorem(uncond)", lostStrength := "none",
    premises := 2 }
/-- cap 族：`PSPACE` 半边掉成显式假设 `hPS`，且 `D` 要自己选、成本卡在 `4^D+D`。 -/
def ledgerCapped (D : ℕ) : SwapLedger :=
  { family := s!"cap(D={D})", sliceObligation := "capSliceGap D",
    pspaceHalf := "assumption(hPS)", lostStrength := s!"cost 4^{D}+{D}",
    premises := 3 }
#eval ledgerOriginal
#eval ledgerCapped 3
#eval ledgerCapped 5

/-! ## §4 数字与 `≠` -/
#eval queryAnswerCost 3 4   -- 67
#eval queryAnswerCost 4 4   -- 260
#eval queryAnswerCost 5 4   -- 1029
#eval queryAnswerCost 17 2  -- 131089（原族无界档的爆点，引 A8）

theorem capCost_D5 : queryAnswerCost 5 4 = 1029 := by decide
/-- **`≠`**：`D = 5` 的 `1029` ≠ `D = 3` 的 `67`（换族不是重新参数化）。 -/
theorem cost_1029_ne_67 : (1029 : ℕ) ≠ 67 := by decide

theorem capCost_D5_ne_D3 : queryAnswerCost 5 4 ≠ queryAnswerCost 3 4 := by decide

/-- **原族的爆点**：`upspaceOracle` 侧对每个 `C` 成本都爆过 `|w|^C`（A7），故 cap 的 `n^5+5` 上界在原族不存在。 -/
theorem upspace_cost_beats_cap_bound :
    ∃ (i : ℕ) (x : List Bool),
      (tagEncode i x).length ^ 5 < oracleAnswerCostAt i x.length :=
  exists_query_cost_gt_every_pow 5

/-! ## §5 口径（逐字对外，不许扩写）

* **方向一（`capSliceGap D → UpspaceSliceGap`）**：证不动；只在切片语言逐字相等时成立
  （`upspaceSliceGap_of_capSliceGap_of_lang_eq`）。缺它就搬不动：两族 oracle 每个 `D`
  都不同（`capOracle_not_eq_upspace`），cap 严格弱于 upspace（`families_strictly_differ`）。
* **方向二（`UpspaceSliceGap → ∃ D, capSliceGap D`）**：同样证不动；同一道门
  （`capSliceGap_of_upspaceSliceGap_of_lang_eq`），且 `D` 还得选，库内无此原则。
* **判据**：两方向都压成同一条切片语言等式义务；该等式是额外前提、库内没有、也不能由
  oracle 关系白拿。**「强度是否等价」仍未知**，但「不等价是默认」现在是机检结论。
* **不换族**；`BarrierSummary` 口径不变；换不换 **Gary 拍板**。
-/

#print axioms capOracle_true_imp_upspace
#print axioms capOracle_ne_upspace_at
#print axioms capOracle_not_eq_upspace
#print axioms families_strictly_differ
#print axioms upspaceSliceGap_of_capSliceGap_of_lang_eq
#print axioms capSliceGap_of_upspaceSliceGap_of_lang_eq
#print axioms upspaceSliceGap_iff_slices_mem_pspace
#print axioms cost_1029_ne_67
#print axioms capCost_D5_ne_D3
#print axioms upspace_cost_beats_cap_bound

end PvsNP
