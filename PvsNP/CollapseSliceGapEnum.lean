import PvsNP.SpaceEnum
import PvsNP.SpaceMono

/-!
# L286 · `UpspaceSliceGap` 枚举路线的**成本账**（只证算术钉子，零 sorry）

## 这份文件是什么

`PvsNP/Collapse.lean:109` 的 `UpspaceSliceGap` 要求：对每个 `j q` 造一台
`SpaceDecider s`，用空间 `|x|^s.d + s.d` 判 `sliceLang j q`。施工说明第 4 步写的是
「模拟中遇 `ask` 拿到 `w = tagEncode i z` 时，用
`acceptsInSpace (enumSpaceDecider i).M z (|z|^{d_i} + d_i)` 回答」。

**本文件不造机器**（缺件在 `NOTES_L286_SLICEGAP.md` 里逐条点名），只把那条施工说明
里的**成本**做成定理，钉死两件事：

1. **正面（§3）**：若查询 tag 的次数 `d_i` 被同一个 `D` 压住（截断），那么按
   `|z|^{d_i} + d_i` 回答的成本**落在**「`D` 次预算 `|w|^D + D`」之内 —— 这是
   `upspaceOracleTrunc`（`OracleAsk.lean:117`）能吃下的唯一情形。
2. **反面（§4）**：`upspaceOracle` 的次数**没有**统一上界 ⇒ **不存在** `D` 使所有 tag
   的**精确**预算 `|z|^{d_i} + d_i` 都塞进 `|w|^D + D`。所以「回答 oracle」这一步
   不可能由一台固定次数的机器靠「按预算跑一遍」完成。

配合既有的 `ExactPrinter.padLen_printer_offByOne`（`ExactPrinter.lean:197`：
**预算差 1 格就换答案**，`acceptsInSpace` 不是「预算说大一点到处都对」），
§4 就是 `NOTES_L286_SLICEGAP.md` §3 那条「枚举机路线为什么断在这里」的算术内核。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

open Polynomial

/-! ## §1 tag 几何：`|tagEncode i z| = i + 2 + |z|`，特别地 `i < |w|` -/

theorem tagEncode_length (i : ℕ) (z : List Bool) :
    (tagEncode i z).length = i + 2 + z.length := by
  simp only [tagEncode, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]

theorem tagEncode_length_ge_two (i : ℕ) (z : List Bool) : 2 ≤ (tagEncode i z).length := by
  rw [tagEncode_length]; omega

/-- tag 的下标比 tag 本身短：`d_i < i < |w|`，这正是「成本最多是 `|z|^{|w|}`」的来源。 -/
theorem tag_index_lt (i : ℕ) (z : List Bool) : i < (tagEncode i z).length := by
  rw [tagEncode_length]; omega

/-! ## §2 两个预算的名字 -/

/-- 「`D` 次」机器的空间额度：`n^D + D`（就是 `SpaceDecider` 口径里的 `|x|^s.d + s.d`）。 -/
def sliceAllowance (d n : ℕ) : ℕ := n ^ d + d

theorem queryBudget_eq_allowance (i : ℕ) (z : List Bool) :
    z.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d
      = sliceAllowance (spaceDeciderOf i).d z.length := rfl

theorem allowance_le_of (d D n N : ℕ) (hd : d ≤ D) (hn : n ≤ N) (hN : 1 ≤ N) :
    sliceAllowance d n ≤ sliceAllowance D N := by
  unfold sliceAllowance
  have h1 : n ^ d ≤ N ^ D := by
    refine le_trans (Nat.pow_le_pow_left hn d) ?_
    exact Nat.pow_le_pow_right hN hd
  omega

/-! ## §3 正面：次数被 `D` 压住 ⇒ 回答成本落在 `D` 次额度内（截断 oracle 的情形） -/

theorem trunc_budget_le (i D : ℕ) (z : List Bool) (h : (spaceDeciderOf i).d ≤ D) :
    sliceAllowance (spaceDeciderOf i).d z.length
      ≤ sliceAllowance D (tagEncode i z).length := by
  refine allowance_le_of _ _ _ _ h ?_ (by have := tagEncode_length_ge_two i z; omega)
  rw [tagEncode_length]; omega

/-! ## §4 反面：`upspaceOracle` 的次数无上界 ⇒ 没有固定 `D` 吃得下所有精确预算 -/

/-- 纯算术内核：`i+2 ≤ N` 且 `2^D + D + 1 ≤ N` 且 `D < d_i` ⇒
`(i+2+N)^D + D < N^{d_i} + d_i`。 -/
theorem pow_cost_core (D N i di : ℕ) (hdi : D + 1 ≤ di) (hN2 : i + 2 ≤ N)
    (hNbig : 2 ^ D + D + 1 ≤ N) :
    (i + 2 + N) ^ D + D < N ^ di + di := by
  have hNpos : 0 < N := by omega
  set a : ℕ := 2 ^ D with ha
  set b : ℕ := N ^ D with hb
  have hb1 : 0 < b := by rw [hb]; exact Nat.pow_pos hNpos
  have hab : (i + 2 + N) ^ D ≤ a * b := by
    have h2N : i + 2 + N ≤ 2 * N := by omega
    calc (i + 2 + N) ^ D ≤ (2 * N) ^ D := Nat.pow_le_pow_left h2N D
      _ = 2 ^ D * N ^ D := Nat.mul_pow 2 N D
      _ = a * b := by rw [ha, hb]
  have hkey : (i + 2 + N) ^ D + D < N ^ (D + 1) := by
    have hmul : (a + D) * b < N * b :=
      Nat.mul_lt_mul_of_pos_right (by omega) hb1
    have hDb : D ≤ D * b := by
      calc D = D * 1 := (Nat.mul_one D).symm
        _ ≤ D * b := Nat.mul_le_mul_left D (by omega)
    calc (i + 2 + N) ^ D + D ≤ a * b + D := by omega
      _ ≤ a * b + D * b := by omega
      _ = (a + D) * b := by ring
      _ < N * b := hmul
      _ = N * N ^ D := by rw [hb]
      _ = N ^ (D + 1) := (pow_succ' N D).symm
  have hle : N ^ (D + 1) ≤ N ^ di := Nat.pow_le_pow_right hNpos hdi
  omega

/-- **核心算术钉子**：只要枚举 `E` 的次数无上界，对每个 `D` 都存在一个 tag，
使它的**精确**预算 `|z|^{d_i} + d_i` **严格超过** `|w|^D + D`。

构造：取 `d_i ≥ D + 1`，`z` 长 `N := 2^(D+1) + D + 2(i+2) + 8`；
于是 `|w| = i+2+N ≤ 2N`，`|w|^D ≤ 2^D·N^D`，而
`N^{d_i} ≥ N^{D+1} = N·N^D ≥ (2^D + D + 1)·N^D > 2^D·N^D + D`。 -/
theorem exists_tag_budget_exceeds_of_unbounded (E : ℕ → SpaceDecider)
    (hE : ∀ D : ℕ, ∃ i : ℕ, D < (E i).d) (D : ℕ) :
    ∃ (i : ℕ) (z : List Bool),
      sliceAllowance D (tagEncode i z).length
        < z.length ^ (E i).d + (E i).d := by
  obtain ⟨i, hi⟩ := hE D
  refine ⟨i, List.replicate (2 ^ (D + 1) + D + 2 * (i + 2) + 8) true, ?_⟩
  have hdi : D + 1 ≤ (E i).d := by omega
  have hN2 : i + 2 ≤ 2 ^ (D + 1) + D + 2 * (i + 2) + 8 := by
    nlinarith [Nat.zero_le (2 ^ (D + 1)), Nat.zero_le D]
  have hNbig : 2 ^ D + D + 1 ≤ 2 ^ (D + 1) + D + 2 * (i + 2) + 8 := by
    have hp : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [hp, Nat.zero_le (2 ^ (D + 1)), Nat.zero_le D]
  rw [tagEncode_length, List.length_replicate]
  unfold sliceAllowance
  exact pow_cost_core D _ i _ hdi hN2 hNbig

/-- 对 `enumSpaceDecider`（`upspaceOracle` 用的那套）的次数无上界。 -/
theorem degree_unbounded_enum (D : ℕ) : ∃ i : ℕ, D < (enumSpaceDecider i).d := by
  classical
  let s : SpaceDecider := { (Classical.arbitrary SpaceDecider) with d := D + 1 }
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective s
  refine ⟨i, ?_⟩
  rw [hi]
  show D < D + 1
  omega

/-- **主反面定理**：存在 tag，其精确预算超过任何固定 `D` 的额度。 -/
theorem exists_tag_budget_exceeds (D : ℕ) :
    ∃ (i : ℕ) (z : List Bool),
      sliceAllowance D (tagEncode i z).length
        < z.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d :=
  exists_tag_budget_exceeds_of_unbounded enumSpaceDecider degree_unbounded_enum D

/-- **没有固定次数吃得下所有 tag 的精确预算**（`upspaceOracle` 不可被固定次数的
「按预算跑」内联）。 -/
theorem no_fixed_degree_covers_all_tags :
    ¬ ∃ D : ℕ, ∀ (i : ℕ) (z : List Bool),
      z.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d
        ≤ sliceAllowance D (tagEncode i z).length := by
  rintro ⟨D, hD⟩
  obtain ⟨i, z, hlt⟩ := exists_tag_budget_exceeds D
  exact absurd (hD i z) (not_le.mpr hlt)

/-- 可计算枚举 `spaceDeciderOf` 上的同一反面结论（`SpaceEnum.spaceDeciderOf_d_unbounded`）。 -/
theorem no_fixed_degree_covers_all_tagsC :
    ¬ ∃ D : ℕ, ∀ (i : ℕ) (z : List Bool),
      z.length ^ (spaceDeciderOf i).d + (spaceDeciderOf i).d
        ≤ sliceAllowance D (tagEncode i z).length := by
  rintro ⟨D, hD⟩
  obtain ⟨i, z, hlt⟩ :=
    exists_tag_budget_exceeds_of_unbounded spaceDeciderOf spaceDeciderOf_d_unbounded D
  exact absurd (hD i z) (not_le.mpr hlt)

end PvsNP

#print axioms PvsNP.tagEncode_length
#print axioms PvsNP.tag_index_lt
#print axioms PvsNP.trunc_budget_le
#print axioms PvsNP.exists_tag_budget_exceeds_of_unbounded
#print axioms PvsNP.degree_unbounded_enum
#print axioms PvsNP.exists_tag_budget_exceeds
#print axioms PvsNP.no_fixed_degree_covers_all_tags
#print axioms PvsNP.no_fixed_degree_covers_all_tagsC
