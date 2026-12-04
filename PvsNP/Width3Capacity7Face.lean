/-
  PvsNP/Width3Capacity7Face.lean — §SSS1 n=7 宽 3 容量上界改进：27 → 26（机检）

  记号同 Width3Capacity7.lean：点 = Nat < 128，`bit k i` = 第 i 位，
  `OddSet7` / `EvenSet7` = 奇/偶重量点，`nb A u` = u 的 A-邻居数。

  设 A ⊆ OddSet7 且 `Definable3_7 A`。已有 `nb_le_of_definable`：每个偶点 u 有 nb A u ≤ 3。

  【新的一步：按坐标 0 分半】把偶点按 bit 0 分成两半：
      EH 0 c = EvenSet7.filter (fun u => bit u 0 = c)      （各 32 个点）
  记
      a = |A.filter (fun x => bit x 0 = 0)|,   b = |A.filter (fun x => bit x 0 = 1)|.

  关键恒等式（翻位双射）：
      Σ_{u ∈ EH 0 0} nb A u = 6 a + b,
      Σ_{u ∈ EH 0 1} nb A u = 6 b + a.
  理由：u ↦ flip u 0 把 EH 0 0 双射到「奇点 ∧ bit 0 = 1」（贡献 b），
  而 u ↦ flip u j (j ∈ {1..6}) 把 EH 0 0 双射到「奇点 ∧ bit 0 = 0」（贡献 a，共 6 项）。

  两边再用 nb ≤ 3 与 |EH 0 c| = 32：
      6a + b ≤ 96,   6b + a ≤ 96.
  相减 ⇒ a = b；代入 ⇒ 7a ≤ 96 ⇒ a ≤ 13；又 |A| = a + b = 2a ⇒ |A| ≤ 26。

  结论：n=7 的宽 3 容量 ≤ 26（原 `maxCapacity3_7_le` 只给 27）。
  ⚠️ 真值：Python/SAT 穷举（见 /tmp/pnp3/RESULT_AC.md §SSS1）表明 |A| = 25 已不可满足，
  故真值应为 24（下界 24 见 Width3Capacity7Witness）。本文件只机检 26。
-/
import Mathlib.Tactic
import PvsNP.Width3Capacity7
import PvsNP.Width3Capacity7Witness

namespace PvsNP.Width3Capacity7

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 1 半区 -/

/-- 偶重量点中 bit i = c 的那一半。 -/
def EH (i c : Nat) : Finset Nat := EvenSet7.filter (fun u => bit u i = c)

/-- 奇重量点中 bit i = c 的那一半。 -/
def OH (i c : Nat) : Finset Nat := OddSet7.filter (fun a => bit a i = c)

theorem mem_EH {i c u : Nat} : u ∈ EH i c ↔ u ∈ EvenSet7 ∧ bit u i = c := by
  simp [EH]

theorem mem_OH {i c a : Nat} : a ∈ OH i c ↔ a ∈ OddSet7 ∧ bit a i = c := by
  simp [OH]

theorem bit_lt_two (k i : Nat) : bit k i < 2 := by
  unfold bit; exact Nat.mod_lt _ (by decide)

/-! ## 2 有限事实（小 `decide`） -/

theorem EH00_card : (EH 0 0).card = 32 := by decide
theorem EH01_card : (EH 0 1).card = 32 := by decide

/-- 翻第 0 位：EH 0 0 → 奇 ∧ bit 0 = 1。 -/
theorem img_EH00_flip_self : (EH 0 0).image (fun u => flip u 0) = OH 0 1 := by decide

/-- 翻第 j 位（j ≠ 0）：EH 0 0 → 奇 ∧ bit 0 = 0。 -/
theorem img_EH00_flip_other :
    ∀ j ∈ Finset.range 7, j ≠ 0 → (EH 0 0).image (fun u => flip u j) = OH 0 0 := by
  decide

/-- 翻第 0 位：EH 0 1 → 奇 ∧ bit 0 = 0。 -/
theorem img_EH01_flip_self : (EH 0 1).image (fun u => flip u 0) = OH 0 0 := by decide

/-- 翻第 j 位（j ≠ 0）：EH 0 1 → 奇 ∧ bit 0 = 1。 -/
theorem img_EH01_flip_other :
    ∀ j ∈ Finset.range 7, j ≠ 0 → (EH 0 1).image (fun u => flip u j) = OH 0 1 := by
  decide

/-! ## 3 奇半区上的指示和 -/

/-- `Σ_{a ∈ OH 0 c} [a ∈ A] = |A.filter (bit · 0 = c)|`。 -/
theorem oh_sum (A : Finset Nat) (hA : A ⊆ OddSet7) (c : Nat) :
    (∑ a ∈ OH 0 c, (if a ∈ A then (1 : ℤ) else 0))
      = ((A.filter (fun a => bit a 0 = c)).card : ℤ) := by
  have hfilter : (OH 0 c).filter (fun a => a ∈ A) = A.filter (fun a => bit a 0 = c) := by
    ext a
    simp only [Finset.mem_filter, mem_OH]
    constructor
    · rintro ⟨⟨-, hc⟩, hA'⟩; exact ⟨hA', hc⟩
    · rintro ⟨hA', hc⟩; exact ⟨⟨hA hA', hc⟩, hA'⟩
  rw [← Finset.sum_filter, hfilter, Finset.card_eq_sum_ones]
  simp

/-! ## 4 每个 j 的内层求和 -/

/-- 内层和（EH 0 0 那一半）。 -/
theorem inner_sum0 (A : Finset Nat) (hA : A ⊆ OddSet7) {j : Nat} (hj : j ∈ Finset.range 7) :
    (∑ u ∈ EH 0 0, (if flip u j ∈ A then (1 : ℤ) else 0))
      = (if j = 0 then ((A.filter (fun a => bit a 0 = 1)).card : ℤ)
          else ((A.filter (fun a => bit a 0 = 0)).card : ℤ)) := by
  have hinj : ∀ x ∈ EH 0 0, ∀ y ∈ EH 0 0, flip x j = flip y j → x = y := by
    intro x _ y _ h
    unfold flip at h
    have := congrArg (fun t => t ^^^ 2 ^ j) h
    rwa [xor_cancel x j, xor_cancel y j] at this
  have key : (∑ a ∈ (EH 0 0).image (fun u => flip u j), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EH 0 0, (if flip u j ∈ A then (1 : ℤ) else 0) := Finset.sum_image hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, ← oh_sum A hA 1, ← key, img_EH00_flip_self]
  · rw [if_neg hj0, ← oh_sum A hA 0, ← key, img_EH00_flip_other j hj hj0]

/-- 内层和（EH 0 1 那一半）。 -/
theorem inner_sum1 (A : Finset Nat) (hA : A ⊆ OddSet7) {j : Nat} (hj : j ∈ Finset.range 7) :
    (∑ u ∈ EH 0 1, (if flip u j ∈ A then (1 : ℤ) else 0))
      = (if j = 0 then ((A.filter (fun a => bit a 0 = 0)).card : ℤ)
          else ((A.filter (fun a => bit a 0 = 1)).card : ℤ)) := by
  have hinj : ∀ x ∈ EH 0 1, ∀ y ∈ EH 0 1, flip x j = flip y j → x = y := by
    intro x _ y _ h
    unfold flip at h
    have := congrArg (fun t => t ^^^ 2 ^ j) h
    rwa [xor_cancel x j, xor_cancel y j] at this
  have key : (∑ a ∈ (EH 0 1).image (fun u => flip u j), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EH 0 1, (if flip u j ∈ A then (1 : ℤ) else 0) := Finset.sum_image hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, ← oh_sum A hA 0, ← key, img_EH01_flip_self]
  · rw [if_neg hj0, ← oh_sum A hA 1, ← key, img_EH01_flip_other j hj hj0]

/-! ## 5 半区上的矩恒等式 -/

/-- `Σ_{u ∈ EH 0 0} nb A u = 6a + b`。 -/
theorem sum_half0 (A : Finset Nat) (hA : A ⊆ OddSet7) :
    (∑ u ∈ EH 0 0, (nb A u : ℤ))
      = 6 * ((A.filter (fun a => bit a 0 = 0)).card : ℤ)
        + ((A.filter (fun a => bit a 0 = 1)).card : ℤ) := by
  have hpt : ∀ u, (nb A u : ℤ) =
      ∑ j ∈ Finset.range 7, (if flip u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nb_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 6,
      ∑ u ∈ EH 0 0, (if flip u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 6 * ((A.filter (fun a => bit a 0 = 0)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 6,
        (∑ u ∈ EH 0 0, (if flip u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => bit a 0 = 0)).card : ℤ) := by
      intro j hj
      have hj7 : j + 1 ∈ Finset.range 7 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum0 A hA hj7, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    simp
  rw [inner_sum0 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-- `Σ_{u ∈ EH 0 1} nb A u = 6b + a`。 -/
theorem sum_half1 (A : Finset Nat) (hA : A ⊆ OddSet7) :
    (∑ u ∈ EH 0 1, (nb A u : ℤ))
      = 6 * ((A.filter (fun a => bit a 0 = 1)).card : ℤ)
        + ((A.filter (fun a => bit a 0 = 0)).card : ℤ) := by
  have hpt : ∀ u, (nb A u : ℤ) =
      ∑ j ∈ Finset.range 7, (if flip u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nb_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 6,
      ∑ u ∈ EH 0 1, (if flip u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 6 * ((A.filter (fun a => bit a 0 = 1)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 6,
        (∑ u ∈ EH 0 1, (if flip u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => bit a 0 = 1)).card : ℤ) := by
      intro j hj
      have hj7 : j + 1 ∈ Finset.range 7 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum1 A hA hj7, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    simp
  rw [inner_sum1 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-! ## 6 上界 26 -/

theorem cap7_le_26 (A : Finset Nat) (hA : A ⊆ OddSet7) (hdef : Definable3_7 A) :
    A.card ≤ 26 := by
  have h0 := sum_half0 A hA
  have h1 := sum_half1 A hA
  have hb0 : (∑ u ∈ EH 0 0, (nb A u : ℤ)) ≤ 96 := by
    have hsum : (∑ u ∈ EH 0 0, (nb A u : ℤ)) ≤ ∑ _u ∈ EH 0 0, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSet7 := (mem_EH.mp hu).1
        exact_mod_cast nb_le_of_definable A hA hdef u huE)
    have h96 : (∑ _u ∈ EH 0 0, (3 : ℤ)) = 96 := by
      rw [Finset.sum_const, EH00_card]; norm_num
    omega
  have hb1 : (∑ u ∈ EH 0 1, (nb A u : ℤ)) ≤ 96 := by
    have hsum : (∑ u ∈ EH 0 1, (nb A u : ℤ)) ≤ ∑ _u ∈ EH 0 1, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSet7 := (mem_EH.mp hu).1
        exact_mod_cast nb_le_of_definable A hA hdef u huE)
    have h96 : (∑ _u ∈ EH 0 1, (3 : ℤ)) = 96 := by
      rw [Finset.sum_const, EH01_card]; norm_num
    omega
  have hA0 : 6 * ((A.filter (fun a => bit a 0 = 0)).card : ℤ)
      + ((A.filter (fun a => bit a 0 = 1)).card : ℤ) ≤ 96 := by
    rw [← h0]; exact hb0
  have hA1 : 6 * ((A.filter (fun a => bit a 0 = 1)).card : ℤ)
      + ((A.filter (fun a => bit a 0 = 0)).card : ℤ) ≤ 96 := by
    rw [← h1]; exact hb1
  have hpart : (A.filter (fun a => bit a 0 = 0)).card
      + (A.filter (fun a => bit a 0 = 1)).card = A.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => bit x 0 = 0)
    have hcongr : A.filter (fun x => ¬ (bit x 0 = 0)) = A.filter (fun x => bit x 0 = 1) := by
      apply Finset.filter_congr
      intro x _
      have h2 := bit_lt_two x 0
      omega
    rw [← hcongr]; exact h
  omega

/-! ## 7 CNF 层：宽 ≤3 term 的模型数 ≤ 26 -/

/-- **§SSS1 上界（改进）**：n=7、宽 ≤3 term、模型全为奇重量 ⇒ 至多 26 个模型。 -/
theorem maxCapacity3_7_le_26 (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 7)
    (hodd : ∀ x < 128, Sat F x → Odd7 x) : (models F).card ≤ 26 := by
  refine cap7_le_26 _ ?_ (definable_of_term F hwidth hvar)
  intro x hx
  obtain ⟨hx128, hsat⟩ := Finset.mem_filter.mp hx
  exact mem_OddSet7.mpr ⟨Finset.mem_range.mp hx128, hodd x (Finset.mem_range.mp hx128) hsat⟩

/-- **区间收窄**：24 ≤ n=7 宽 3 容量 ≤ 26（下界取 Width3Capacity7Witness 的 24 点见证）。 -/
theorem maxCapacity3_7_bounds_26 :
    (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) →
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) → (∀ x < 128, Sat F x → Odd7 x) →
        (models F).card ≤ 26) ∧
      ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) ∧ (models F).card = 24 ∧
        (∀ x < 128, Sat F x → Odd7 x) :=
  ⟨maxCapacity3_7_le_26, maxCapacity3_7_ge⟩

/-! ## 8 数值复核（`#eval`，与定理独立） -/

#eval (EH 0 0).card
#eval (EH 0 1).card
#eval ((EH 0 0).image (fun u => flip u 0)) == (OH 0 1 : Finset Nat)
#eval ((EH 0 0).image (fun u => flip u 3)) == (OH 0 0 : Finset Nat)

end PvsNP.Width3Capacity7
