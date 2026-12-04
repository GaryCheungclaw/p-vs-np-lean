/-
# 有限样本空间上的均匀分布 / 期望 / 概率（最小可用版）

Razborov 逼近方法需要一个「随机 k-子集上的期望」。仓库里没有分布层，
所以这里只建真正用得到的最小一撮（不做测度论，不碰 Mathlib 的 MeasureTheory）：

* `expect S f`：有限样本空间 `S` 上的均匀期望 `(∑ x ∈ S, f x) / |S|`
* `prob S p`：事件概率（指示函数的期望）
* `expect_zero / expect_const / expect_add / expect_sum / expect_mono`
* `prob_eq_card / prob_nonneg / prob_le_one / prob_mono`
* `prob_exists_le`：**并集界（union bound）**，这是 Razborov 误差估计里唯一用到的概率不等式

零 sorry / 零 admit / 零新增 axiom。
-/
import Mathlib.Tactic

namespace PvsNP.Measure

open Finset

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false

/-- 有限样本空间 `S` 上的均匀期望。 -/
noncomputable def expect (S : Finset α) (f : α → ℚ) : ℚ :=
  (∑ x ∈ S, f x) / (S.card : ℚ)

/-- 事件 `p` 在均匀样本空间 `S` 上的概率。 -/
noncomputable def prob (S : Finset α) (p : α → Prop) [DecidablePred p] : ℚ :=
  expect S (fun x => if p x then 1 else 0)

theorem expect_zero (S : Finset α) : expect S (fun _ => (0 : ℚ)) = 0 := by
  simp [expect]

theorem expect_const (S : Finset α) {c : ℚ} (hS : S.Nonempty) :
    expect S (fun _ => c) = c := by
  have hc : (S.card : ℚ) ≠ 0 := by
    have hpos : 0 < S.card := card_pos.mpr hS
    exact_mod_cast hpos.ne'
  unfold expect
  rw [sum_const, nsmul_eq_mul]
  field_simp

theorem expect_add (S : Finset α) (f g : α → ℚ) :
    expect S (fun x => f x + g x) = expect S f + expect S g := by
  unfold expect
  rw [sum_add_distrib, add_div]

theorem expect_sum (S : Finset α) {ι : Type*} [DecidableEq ι] (T : Finset ι) (g : ι → α → ℚ) :
    expect S (fun x => ∑ i ∈ T, g i x) = ∑ i ∈ T, expect S (g i) := by
  induction T using Finset.induction with
  | empty => simp [expect_zero]
  | insert a T ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a T, g i x)
          = (fun x => g a x + ∑ i ∈ T, g i x) := by
        funext x; rw [sum_insert ha]
      rw [hfun, expect_add, ih, sum_insert ha]

theorem expect_one (S : Finset α) (hS : S.Nonempty) :
    expect S (fun _ => (1 : ℚ)) = 1 := by
  simpa using expect_const S hS (c := 1)

theorem expect_nonneg (S : Finset α) {f : α → ℚ} (h : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ expect S f := by
  unfold expect
  exact div_nonneg (sum_nonneg h) (by positivity)

theorem expect_mono (S : Finset α) {f g : α → ℚ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, f x ≤ g x) : expect S f ≤ expect S g := by
  unfold expect
  rw [div_le_div_iff_of_pos_right (by
    have hpos : 0 < S.card := card_pos.mpr hS
    exact_mod_cast hpos)]
  exact sum_le_sum (fun x hx => h x hx)

/-- 概率 = 满足条件的样本数 / 样本总数。 -/
theorem prob_eq_card (S : Finset α) (p : α → Prop) [DecidablePred p] :
    prob S p = ((S.filter p).card : ℚ) / (S.card : ℚ) := by
  unfold prob expect
  rw [sum_boole]

theorem prob_nonneg (S : Finset α) (p : α → Prop) [DecidablePred p] :
    0 ≤ prob S p := by
  rw [prob_eq_card]
  exact div_nonneg (by positivity) (by positivity)

theorem prob_le_one (S : Finset α) (p : α → Prop) [DecidablePred p]
    (hS : S.Nonempty) : prob S p ≤ 1 := by
  rw [prob_eq_card]
  rw [div_le_one (by
    have hpos : 0 < S.card := card_pos.mpr hS
    exact_mod_cast hpos)]
  exact_mod_cast card_le_card (filter_subset _ _)

theorem prob_mono (S : Finset α) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hS : S.Nonempty) (h : ∀ x ∈ S, p x → q x) : prob S p ≤ prob S q := by
  rw [prob_eq_card, prob_eq_card,
    div_le_div_iff_of_pos_right (by
      have hpos : 0 < S.card := card_pos.mpr hS
      exact_mod_cast hpos)]
  have hsub : S.filter p ⊆ S.filter q := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩
  exact_mod_cast card_le_card hsub

/-- 事件逐点等价 ⇒ 概率相等。 -/
theorem prob_congr (S : Finset α) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hS : S.Nonempty) (h : ∀ x ∈ S, (p x ↔ q x)) : prob S p = prob S q :=
  le_antisymm
    (prob_mono S hS (fun x hx hpx => (h x hx).mp hpx))
    (prob_mono S hS (fun x hx hqx => (h x hx).mpr hqx))

/-- **并集界**：`P(⋃ᵢ Eᵢ) ≤ ∑ᵢ P(Eᵢ)`。 -/
theorem prob_exists_le (S : Finset α) {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)] (hS : S.Nonempty) :
    prob S (fun x => ∃ i ∈ T, E i x) ≤ ∑ i ∈ T, prob S (E i) := by
  have hpt : ∀ x ∈ S, (if (∃ i ∈ T, E i x) then (1 : ℚ) else 0)
      ≤ ∑ i ∈ T, (if E i x then (1 : ℚ) else 0) := by
    intro x _
    by_cases hex : ∃ i ∈ T, E i x
    · rw [ite_eq_left hex]
      obtain ⟨i₀, hi₀T, hi₀⟩ := hex
      have hle : (if E i₀ x then (1 : ℚ) else 0)
          ≤ ∑ i ∈ T, (if E i x then (1 : ℚ) else 0) :=
        Finset.single_le_sum (f := fun i => (if E i x then (1 : ℚ) else 0))
          (fun i _ => by positivity) hi₀T
      simpa [hi₀] using hle
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg (fun i _ => by positivity)
  calc prob S (fun x => ∃ i ∈ T, E i x)
      = expect S (fun x => if (∃ i ∈ T, E i x) then (1 : ℚ) else 0) := rfl
    _ ≤ expect S (fun x => ∑ i ∈ T, (if E i x then (1 : ℚ) else 0)) :=
        expect_mono S hS hpt
    _ = ∑ i ∈ T, expect S (fun x => if E i x then (1 : ℚ) else 0) :=
        expect_sum S T (fun i x => if E i x then (1 : ℚ) else 0)
    _ = ∑ i ∈ T, prob S (E i) := rfl

end PvsNP.Measure
