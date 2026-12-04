/-
  PvsNP/GateShrink.lean — R2：随机限制下单个门的三态精确权重（一般 k，ℚ 上）

  模型：每个变量独立地赋 0（1/4）、赋 1（1/4）、不赋值（1/2）。单变量权重
  `wt : Option Bool → ℚ`（`some _ ↦ 1/4`，`none ↦ 1/2`），整条限制
  `σ : Fin k → Option Bool` 的权重 `wts k σ` 是逐坐标之积。

  结果（一般 k，精确等式，ℚ 上）：
  * AND：全真 = (1/4)^k；出现假 = 1-(3/4)^k；无假且有未定 = (3/4)^k-(1/4)^k。
  * OR ：至少一真 = 1-(3/4)^k；全假 = (1/4)^k；无真且有未定 = (3/4)^k-(1/4)^k。
  * 三态权重之和都 = 1（`and_three_states_sum` / `or_three_states_sum`，非空真检验）。
  * `constProb k = 1-((3/4)^k-(1/4)^k)`：门被强制成常数（true 或 false）的概率。

  诚实条款：这是单门计数；多层需要「整层同时收缩」的概率（R3），本文件不做。
  全部结果只依赖独立坐标的乘积-求和交换 `sum_prod_wts` 与两个初等内层求和，无新公理；
  文件自带定义，不 import 仓库内其它 PvsNP 模块。
-/
import Mathlib.Tactic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace GateShrink

/-! ### 0. 权重与限制 -/
/-- 单变量随机限制的分布：赋 0 → 1/4，赋 1 → 1/4，不赋值 → 1/2。 -/
def wt (o : Option Bool) : ℚ :=
  match o with
  | some _ => 1 / 4
  | none => 1 / 2

/-- 一条完整限制（各变量独立）的权重：逐坐标相乘。 -/
def wts (k : ℕ) (σ : Fin k → Option Bool) : ℚ := ∏ i, wt (σ i)

/-- 所有坐标都取 `some c`（AND 门全真 = `allVal true`；OR 门全假 = `allVal false`）。 -/
abbrev allVal {k : ℕ} (c : Bool) (σ : Fin k → Option Bool) : Prop := ∀ i, σ i = some c

/-- 没有任何坐标取 `some b`（对 AND 取 `b = false`：没有变量被赋假）。 -/
abbrev noVal {k : ℕ} (b : Bool) (σ : Fin k → Option Bool) : Prop := ∀ i, σ i ≠ some b

/-- 至少一个坐标取 `some b`（AND 门被强制为假 ⇔ `hasVal false`）。 -/
abbrev hasVal {k : ℕ} (b : Bool) (σ : Fin k → Option Bool) : Prop := ∃ i, σ i = some b

/-- 至少一个坐标不赋值。 -/
abbrev hasNone {k : ℕ} (σ : Fin k → Option Bool) : Prop := ∃ i, σ i = none

/-! ### 1. 乘积-求和交换与初等内层求和 -/
/-- 独立坐标的乘积-求和交换：`∑_σ ∏_i g i (σ i) = ∏_i ∑_o g i o`。 -/
lemma sum_prod_wts (k : ℕ) (g : Fin k → Option Bool → ℚ) :
    (∑ σ : Fin k → Option Bool, ∏ i, g i (σ i)) = ∏ i, ∑ o : Option Bool, g i o := by
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Option Bool))) g
  simpa [Fintype.piFinset_univ] using h

/-- `Option Bool` 恰好三个元素。 -/
lemma univ_option_bool : (Finset.univ : Finset (Option Bool)) = {none, some true, some false} := by
  decide

/-- 单变量权重之和 = 1。 -/
lemma wt_sum : (∑ o : Option Bool, wt o) = 1 := by
  rw [univ_option_bool]
  simp [wt]
  norm_num

/-- 常数乘积：`∏_{i<k} c = c^k`（ℚ 上）。 -/
lemma prod_const_rat (k : ℕ) (c : ℚ) : (∏ _i : Fin k, c) = c ^ k := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- 所有限制的总权重 = 1。 -/
lemma wts_total (k : ℕ) : (∑ σ : Fin k → Option Bool, wts k σ) = 1 := by
  have h := sum_prod_wts k (fun _ o => wt o)
  simp only [wts]
  rw [h, prod_const_rat, wt_sum]
  simp

/-- 唯一「全赋 `c`」限制的权重 = (1/4)^k。 -/
lemma wts_const (k : ℕ) (c : Bool) : wts k (fun _ => some c) = (1/4 : ℚ) ^ k := by
  simp [wts, wt, Finset.prod_const]

/-- 内层求和：「不取 `some b`」的单变量权重之和 = 3/4（与 b 无关）。 -/
lemma inner_noVal (b : Bool) :
    (∑ o : Option Bool, if o ≠ some b then wt o else 0) = (3/4 : ℚ) := by
  rw [univ_option_bool]
  cases b <;> simp [wt] <;> norm_num

/-! ### 2. 「不取某个值」的总权重 -/
/-- 逐点恒等式：`noVal` 指示加权 = 逐坐标指示之积。 -/
lemma prod_ite_noVal (k : ℕ) (b : Bool) (σ : Fin k → Option Bool) :
    (if noVal b σ then wts k σ else 0)
      = ∏ i, (if σ i ≠ some b then wt (σ i) else 0) := by
  rw [wts]
  by_cases h : noVal b σ
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (h i)]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, σ i = some b := by
      by_contra hc
      exact h (fun i hi => hc ⟨i, hi⟩)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- 没有任何坐标取 `some b` 的总权重 = (3/4)^k。 -/
lemma sum_noVal (k : ℕ) (b : Bool) :
    (∑ σ : Fin k → Option Bool, if noVal b σ then wts k σ else 0) = (3/4 : ℚ) ^ k := by
  calc (∑ σ, if noVal b σ then wts k σ else 0)
      = ∑ σ, ∏ i, (if σ i ≠ some b then wt (σ i) else 0) :=
        Finset.sum_congr rfl (fun σ _ => prod_ite_noVal k b σ)
    _ = ∏ i : Fin k, ∑ o : Option Bool, (if o ≠ some b then wt o else 0) :=
        sum_prod_wts k (fun _ o => if o ≠ some b then wt o else 0)
    _ = ∏ _i : Fin k, (3/4 : ℚ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [inner_noVal b]
    _ = (3/4 : ℚ) ^ k := prod_const_rat k (3/4)

/-- 「全取 `some c`」的唯一性：加权和 = 该唯一限制的权重 = (1/4)^k。 -/
lemma sum_allVal (k : ℕ) (c : Bool) :
    (∑ σ : Fin k → Option Bool, if allVal c σ then wts k σ else 0) = (1/4 : ℚ) ^ k := by
  have hset :
      (Finset.univ.filter (allVal c)) = ({fun _ : Fin k => some c} : Finset (Fin k → Option Bool)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, allVal]
    constructor
    · intro h
      funext i
      exact h i
    · intro h i
      rw [h]
  rw [← Finset.sum_filter, hset, Finset.sum_singleton]
  exact wts_const k c

/-! ### 3. 「取到某个值」的总权重（补事件） -/
/-- `!b ≠ b`（Bool 只有两个值）。 -/
lemma bool_not_ne_self (b : Bool) : (!b) ≠ b := by
  cases b <;> simp

/-- 至少一个坐标取 `some b` 的总权重 = 1 - (3/4)^k。 -/
lemma sum_hasVal (k : ℕ) (b : Bool) :
    (∑ σ : Fin k → Option Bool, if hasVal b σ then wts k σ else 0)
      = 1 - (3/4 : ℚ) ^ k := by
  have hpt : ∀ σ : Fin k → Option Bool,
      (if hasVal b σ then wts k σ else 0) + (if noVal b σ then wts k σ else 0)
        = wts k σ := by
    intro σ
    by_cases h : hasVal b σ
    · have hn : ¬ noVal b σ := by
        intro hn
        obtain ⟨i, hi⟩ := h
        exact hn i hi
      simp [h, hn]
    · have hn : noVal b σ := by
        intro i hi
        exact h ⟨i, hi⟩
      simp [h, hn]
  have hsum :
      (∑ σ, ((if hasVal b σ then wts k σ else 0)
          + (if noVal b σ then wts k σ else 0))) = 1 := by
    calc (∑ σ, ((if hasVal b σ then wts k σ else 0)
            + (if noVal b σ then wts k σ else 0)))
        = ∑ σ, wts k σ := Finset.sum_congr rfl (fun σ _ => hpt σ)
      _ = 1 := wts_total k
  rw [Finset.sum_add_distrib] at hsum
  have hno := sum_noVal k b
  linarith

/-- 逐点恒等式：`noVal` 的加权 = 「有未定」部分 + 「全取 `!b`」部分。 -/
lemma mixed_pt (k : ℕ) (b : Bool) (σ : Fin k → Option Bool) :
    (if noVal b σ then wts k σ else 0)
      = (if noVal b σ ∧ hasNone σ then wts k σ else 0)
        + (if allVal (!b) σ then wts k σ else 0) := by
  by_cases hn : noVal b σ
  · rw [if_pos hn]
    by_cases hnone : hasNone σ
    · have hnall : ¬ allVal (!b) σ := by
        intro hall
        obtain ⟨i, hi⟩ := hnone
        have h2 := hall i
        rw [hi] at h2
        cases h2
      rw [if_pos (show noVal b σ ∧ hasNone σ from ⟨hn, hnone⟩), if_neg hnall]
      ring
    · have hall : allVal (!b) σ := by
        intro i
        cases hσ : σ i with
        | none => exact absurd ⟨i, hσ⟩ hnone
        | some c =>
            have hcb : c ≠ b := by
              intro hcb
              exact hn i (by rw [hσ, hcb])
            have hce : c = !b := by
              cases b <;> cases c <;> simp_all
            rw [hce]
      rw [if_neg (show ¬ (noVal b σ ∧ hasNone σ) from fun hh => hnone hh.2), if_pos hall]
      ring
  · rw [if_neg hn]
    have hnall : ¬ allVal (!b) σ := by
      intro hall
      apply hn
      intro i hi
      have h2 := hall i
      rw [hi] at h2
      exact bool_not_ne_self b (Option.some.inj h2).symm
    rw [if_neg (show ¬ (noVal b σ ∧ hasNone σ) from fun hh => hn hh.1), if_neg hnall]
    ring

/-- 无 `some b` 且至少一个未定（门的「未定」结局）的总权重 = (3/4)^k - (1/4)^k。 -/
lemma sum_mixed (k : ℕ) (b : Bool) :
    (∑ σ : Fin k → Option Bool, if noVal b σ ∧ hasNone σ then wts k σ else 0)
      = (3/4 : ℚ) ^ k - (1/4 : ℚ) ^ k := by
  have hsum :
      (∑ σ, ((if noVal b σ ∧ hasNone σ then wts k σ else 0)
          + (if allVal (!b) σ then wts k σ else 0))) = (3/4 : ℚ) ^ k := by
    calc (∑ σ, ((if noVal b σ ∧ hasNone σ then wts k σ else 0)
            + (if allVal (!b) σ then wts k σ else 0)))
        = ∑ σ, (if noVal b σ then wts k σ else 0) := by
          apply Finset.sum_congr rfl
          intro σ _
          exact (mixed_pt k b σ).symm
      _ = (3/4 : ℚ) ^ k := sum_noVal k b
  rw [Finset.sum_add_distrib] at hsum
  have hall := sum_allVal k (!b)
  linarith

/-! ### 4. AND 门的三态 -/
/-- AND：全赋真 → true，权重 (1/4)^k。 -/
theorem and_true_prob (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if allVal true σ then wts k σ else 0) = (1/4 : ℚ) ^ k :=
  sum_allVal k true

/-- AND：至少一个假 → false，权重 1 - (3/4)^k。 -/
theorem and_false_prob (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if hasVal false σ then wts k σ else 0)
      = 1 - (3/4 : ℚ) ^ k :=
  sum_hasVal k false

/-- AND：无假且至少一个未定 → 未定，权重 (3/4)^k - (1/4)^k。 -/
theorem and_none_prob (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if noVal false σ ∧ hasNone σ then wts k σ else 0)
      = (3/4 : ℚ) ^ k - (1/4 : ℚ) ^ k :=
  sum_mixed k false

/-- **非空真检验**：AND 门三态权重之和 = 1（对一般 k）。 -/
theorem and_three_states_sum (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if allVal true σ then wts k σ else 0)
      + (∑ σ : Fin k → Option Bool, if hasVal false σ then wts k σ else 0)
      + (∑ σ : Fin k → Option Bool, if noVal false σ ∧ hasNone σ then wts k σ else 0)
      = 1 := by
  rw [and_true_prob, and_false_prob, and_none_prob]
  ring

/-! ### 5. OR 门的三态（对偶） -/
/-- OR：至少一个真 → true，权重 1 - (3/4)^k。 -/
theorem or_true_prob (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if hasVal true σ then wts k σ else 0)
      = 1 - (3/4 : ℚ) ^ k :=
  sum_hasVal k true

/-- OR：全赋假 → false，权重 (1/4)^k。 -/
theorem or_false_prob (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if allVal false σ then wts k σ else 0) = (1/4 : ℚ) ^ k :=
  sum_allVal k false

/-- OR：无真且至少一个未定 → 未定，权重 (3/4)^k - (1/4)^k。 -/
theorem or_none_prob (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if noVal true σ ∧ hasNone σ then wts k σ else 0)
      = (3/4 : ℚ) ^ k - (1/4 : ℚ) ^ k :=
  sum_mixed k true

/-- OR 门三态权重之和 = 1（一般 k）。 -/
theorem or_three_states_sum (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if hasVal true σ then wts k σ else 0)
      + (∑ σ : Fin k → Option Bool, if allVal false σ then wts k σ else 0)
      + (∑ σ : Fin k → Option Bool, if noVal true σ ∧ hasNone σ then wts k σ else 0)
      = 1 := by
  rw [or_true_prob, or_false_prob, or_none_prob]
  ring

/-! ### 6. 门被强制成常数的概率 -/
/-- `constProb k`：门被强制成常数（true 或 false）的概率。 -/
def constProb (k : ℕ) : ℚ := 1 - ((3/4 : ℚ) ^ k - (1/4 : ℚ) ^ k)

/-- `constProb` = AND 门 true 权重 + false 权重（两条互斥路径之和）。 -/
theorem constProb_eq_and (k : ℕ) :
    constProb k
      = (∑ σ : Fin k → Option Bool, if allVal true σ then wts k σ else 0)
        + (∑ σ : Fin k → Option Bool, if hasVal false σ then wts k σ else 0) := by
  rw [constProb, and_true_prob, and_false_prob]
  ring

/- k = 1..5 的 `constProb` 精确分数。 -/
#eval (List.range 5).map (fun k => (k + 1, constProb (k + 1)))
-- [1↦1/2, 2↦1/2, 3↦19/32, 4↦11/16, 5↦391/512]

-- 具体数值核对（k = 1..5）：
example : constProb 1 = 1/2 ∧ constProb 2 = 1/2 ∧ constProb 3 = 19/32 ∧
    constProb 4 = 11/16 ∧ constProb 5 = 391/512 := by
  norm_num [constProb]
end GateShrink
