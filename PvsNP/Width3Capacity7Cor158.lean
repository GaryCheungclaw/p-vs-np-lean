/-
  PvsNP/Width3Capacity7Cor158.lean — 推论 C6：无序对 ≤ 153 < 158

  由 `PvsNP.Width3Capacity7Exact.assembly_25_le_306`（任 25 点集，距离 1/2 的
  **有序**点数 ≤ 306）推出**无序**对的口径：

    * `card_two_mul`：有序计数 = 2 × 无序计数（对角项 `d6 x x = 0` 本文件自证，
      不假设；306 是偶数这一步用显式双射 `pairSet ≃ unordSet ⊕ unordSet` 完成）；
    * `unordered_le_153`：任 `T ⊆ {0..63}`、`#T = 25` ⇒ 无序对数 ≤ **153**；
    * `lt_158` / `neq_158`：153 < 158（差 **5**），故无序对数 < 158、≠ 158；
    * `exact_153`：`T306 = {0,…,24}` 上无序对数**恰为 153**（306 / 2）。

  公理账：除 `propext / Classical.choice / Quot.sound` 外，只用到
  `Width3Capacity7Exact` 里 `native_decide` 生成的 `_native.native_decide.ax_*`；
  本文件自身零 `sorry`、零自声明 `axiom`。
-/
import PvsNP.Width3Capacity7Exact
open Finset

namespace PvsNP.Width3Capacity7Cor158

open PvsNP.Width3Capacity7Asm

/-! ## 1 `d6` 的两条基本事实（对角为零、对称） -/

/-- 对角元：`d6 x x = 0`（故不可能是距离 1 或 2）。 -/
lemma d6_self (a : Nat) : d6 a a = 0 := by
  unfold d6
  rw [Nat.xor_self]
  unfold w6 bt
  simp

/-- `d6` 对称。 -/
lemma d6_comm (a b : Nat) : d6 a b = d6 b a := by
  unfold d6
  rw [Nat.xor_comm]

/-! ## 2 有序对集 / 无序对集，与 2 倍双射 -/

/-- 「距离 1 或 2」的**有序**点对集（对角元因 `d6 x x = 0` 自动被排除）。 -/
def pairSet (T : Finset Nat) : Finset (Nat × Nat) :=
  (T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)

/-- 「距离 1 或 2」的**无序**点对集（以 `p.1 < p.2` 为代表元）。 -/
def unordSet (T : Finset Nat) : Finset (Nat × Nat) :=
  (T.product T).filter (fun p => p.1 < p.2 ∧ 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)

/-- 翻转一对点。 -/
def sw (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

/-- 有序对 → 无序对的两份拷贝（`p.1 < p.2` 走左份，否则翻转后走右份）。 -/
def rep (p : Nat × Nat) : (Nat × Nat) ⊕ (Nat × Nat) :=
  if p.1 < p.2 then Sum.inl p else Sum.inr (sw p)

/-- 两份拷贝 → 有序对的逆映射。 -/
def unrep : (Nat × Nat) ⊕ (Nat × Nat) → Nat × Nat
  | Sum.inl a => a
  | Sum.inr a => sw a

lemma unrep_rep (p : Nat × Nat) : unrep (rep p) = p := by
  by_cases h : p.1 < p.2
  · simp [rep, unrep, h]
  · simp [rep, unrep, sw, h]

lemma rep_inl (a : Nat × Nat) (h : a.1 < a.2) : rep a = Sum.inl a := by
  obtain ⟨x, y⟩ := a
  simp [rep, h]

lemma rep_sw (a : Nat × Nat) (h : a.1 < a.2) : rep (sw a) = Sum.inr a := by
  obtain ⟨x, y⟩ := a
  have h' : ¬ y < x := by omega
  simp [rep, sw, h']

/-- **有序计数 = 2 × 无序计数**（对角项为零 + 翻转双射）。 -/
theorem card_two_mul (T : Finset Nat) :
    (pairSet T).card = 2 * (unordSet T).card := by
  classical
  have h1 : (pairSet T).card = ((unordSet T).disjSum (unordSet T)).card := by
    refine Finset.card_bij' (fun p _ => rep p) (fun q _ => unrep q) ?hi ?hj ?hl ?hr
    · -- rep 落在两份无序对里
      intro p hp
      obtain ⟨hpm, hcond⟩ := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := by
        intro heq
        have h1 : 1 ≤ d6 p.1 p.2 := hcond.1
        rw [heq, d6_self] at h1
        omega
      by_cases hlt : p.1 < p.2
      · rw [rep_inl p hlt]
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hpm, hlt, hcond⟩)
      · have hgt : p.2 < p.1 := by omega
        have hrep : rep p = Sum.inr (sw p) := by simp [rep, hlt]
        rw [hrep]
        refine Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨?_, hgt, ?_⟩)
        · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
          have hmem' : (p.2, p.1) ∈ T.product T := Finset.mem_product.mpr ⟨h2, h1⟩
          simpa [sw] using hmem'
        · have hc' : 1 ≤ d6 p.2 p.1 ∧ d6 p.2 p.1 ≤ 2 := by
            rw [d6_comm p.2 p.1]
            exact hcond
          simpa [sw] using hc'
    · -- unrep 落回有序对集
      intro q hq
      rcases q with a | a
      · have ha : a ∈ unordSet T := Finset.inl_mem_disjSum.mp hq
        obtain ⟨hpm, _hlt, hcond⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hpm, hcond⟩
      · have ha : a ∈ unordSet T := Finset.inr_mem_disjSum.mp hq
        obtain ⟨hpm, _hlt, hcond⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
          have hmem' : (a.2, a.1) ∈ T.product T := Finset.mem_product.mpr ⟨h2, h1⟩
          simpa [unrep, sw] using hmem'
        · have hc' : 1 ≤ d6 a.2 a.1 ∧ d6 a.2 a.1 ≤ 2 := by
            rw [d6_comm a.2 a.1]
            exact hcond
          simpa [unrep, sw] using hc'
    · -- unrep ∘ rep = id
      intro p _hp
      exact unrep_rep p
    · -- rep ∘ unrep = id（在无序对集上）
      intro q hq
      rcases q with a | a
      · have ha : a ∈ unordSet T := Finset.inl_mem_disjSum.mp hq
        obtain ⟨_hpm, hlt, _hcond⟩ := Finset.mem_filter.mp ha
        simpa [unrep] using rep_inl a hlt
      · have ha : a ∈ unordSet T := Finset.inr_mem_disjSum.mp hq
        obtain ⟨_hpm, hlt, _hcond⟩ := Finset.mem_filter.mp ha
        simpa [unrep] using rep_sw a hlt
  rw [h1, Finset.card_disjSum]
  omega

/-! ## 3 主推论：无序对 ≤ 153 < 158 -/

/-- **无序对 ≤ 153**：任 `T ⊆ {0..63}`、`#T = 25`，距离 1 或 2 的无序对数 ≤ 153。 -/
theorem unordered_le_153 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) :
    (unordSet T).card ≤ 153 := by
  have h2 := card_two_mul T
  have h306 : (pairSet T).card ≤ 306 := by
    simpa [pairSet] using PvsNP.Width3Capacity7Exact.assembly_25_le_306 T hT hc
  omega

/-- **无序对 < 158**（153 与 158 差 5）。 -/
theorem lt_158 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) :
    (unordSet T).card < 158 := by
  have h := unordered_le_153 T hT hc
  omega

/-- 无序对数**不可能等于 158**。 -/
theorem neq_158 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) :
    (unordSet T).card ≠ 158 := by
  have h := lt_158 T hT hc
  omega

/-- **精确 153**：`T306 = {0,…,24}` 上无序对数恰为 153（306 / 2）。 -/
theorem exact_153 :
    ∃ T ⊆ Finset.range 64, T.card = 25 ∧ (unordSet T).card = 153 := by
  refine ⟨PvsNP.Width3Capacity7Witness310.T306,
    PvsNP.Width3Capacity7Witness310.T306_subset,
    PvsNP.Width3Capacity7Witness310.T306_card, ?_⟩
  have h2 := card_two_mul PvsNP.Width3Capacity7Witness310.T306
  have h306 : (pairSet PvsNP.Width3Capacity7Witness310.T306).card = 306 := by
    simpa [pairSet] using PvsNP.Width3Capacity7Exact.witness306
  omega

/-- 上界 153 是紧的（上界 + 见证合一）。 -/
theorem exact_max_153 :
    (∀ T ⊆ Finset.range 64, T.card = 25 → (unordSet T).card ≤ 153)
      ∧ (∃ T ⊆ Finset.range 64, T.card = 25 ∧ (unordSet T).card = 153) :=
  ⟨fun T hT hc => unordered_le_153 T hT hc, exact_153⟩

end PvsNP.Width3Capacity7Cor158
