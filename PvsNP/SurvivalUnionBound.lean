/-
  PvsNP/SurvivalUnionBound.lean — AC⁰ 第二块概率砖：存活项的 **并集界**（纯有限计数）

  `RestrictionBase.term_survives_count` 已算出一个宽度 k 的项存活权重 `= (1-p/2)^k`
  （口径：每坐标不赋值记 `1-p`，赋 0/1 各记 `p/2`）。随机限制下界还需要「DNF 里所有
  宽度 > t 的项至少一个存活」的权重；本文件用并集界把它压到各坏项存活权重之和：

      坏权重 ≤ Σ_{宽度>t}(该项存活权重) ≤ (项数) × (1 - p/2)^t

  结果（零 sorry / admit / 新 axiom，不用 native_decide）：`weight_sum_one`（全空间权重和 = 1）、
  `survWeight_eq_pow`（单项存活权重 `= (1-p/2)^宽度`）、`badWeight_le_sum`（主定理·并集界）、
  `survival_prob_le`（推论 `坏权重 ≤ |d| × (1-p/2)^t`）、§8 具体数值非空真检验。

  ## 订正任务书两处笔误（数学上必须改）

  题面写 `(1 + p/2)^(最大宽度)`，但 (1) 实际逐坐标「不被杀」概率是 `1 - p/2` 不是 `1 + p/2`；
  (2) 用「最大宽度」当指数是假命题 —— 反例 `p=1/2`、宽度 1 与 5 两项、`t=0`：宽度 1 项存活
  权重 `3/4`，而 `2×(3/4)^5 = 486/1024 ≈ 0.475 < 3/4`。正确指数应是**阈值 t**。
-/

import PvsNP.RestrictionBase

namespace PvsNP.SurvivalUnionBound

open Finset

set_option linter.unusedVariables false

/-! ## §1 限制的权重与「全局权重和 = 1」 -/

/-- 单坐标权重：不赋值记 `1-p`，赋 0/1 各记 `p/2`（与 `RestrictionBase.wtp` 同口径）。 -/
abbrev wtp (p : ℚ) (o : Option Bool) : ℚ := RestrictionBase.wtp p o

/-- 一条限制 `ρ : Fin k → Option Bool` 的权重 = 逐坐标权重之积。 -/
def weight {k : ℕ} (p : ℚ) (ρ : Fin k → Option Bool) : ℚ := ∏ i, wtp p (ρ i)

/-- **全空间权重和 = 1**：对 `Fin k → Option Bool` 全体求和。 -/
theorem weight_sum_one (p : ℚ) (k : ℕ) :
    (∑ ρ : Fin k → Option Bool, weight p ρ) = 1 := by
  simp only [weight]
  rw [PvsNP.sum_prod_fin (fun (_ : Fin k) (o : Option Bool) => wtp p o)]
  have h : (∏ i : Fin k, (∑ o : Option Bool, wtp p o)) = ∏ _i : Fin k, (1 : ℚ) :=
    Finset.prod_congr rfl (fun i _ => RestrictionBase.sum_wtp p)
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]

/-! ## §2 项、宽度、存活 -/

/-- 抽象项：支撑集（互异的 `Fin k` 坐标）+ 每个坐标的「要求值」（`pol i` 仅在 `i ∈ supp` 有意义）。 -/
structure Term (k : ℕ) where
  supp : Finset (Fin k)
  pol : Fin k → Bool
  deriving DecidableEq

/-- 项宽度 = 支撑集大小。 -/
def Term.width {k : ℕ} (T : Term k) : ℕ := T.supp.card

/-- 限制 `ρ` 下 `T` 存活（可计算版）：每个支撑坐标都未被赋成「杀死」它的值。 -/
def survivesB {k : ℕ} (ρ : Fin k → Option Bool) (T : Term k) : Bool :=
  decide (∀ i : Fin k, i ∈ T.supp → ρ i ≠ some (!(T.pol i)))

lemma survivesB_iff {k : ℕ} (ρ : Fin k → Option Bool) (T : Term k) :
    survivesB ρ T = true ↔ (∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))) := by
  simp [survivesB]

/-! ## §3 存活权重 = `(1 - p/2)^宽度` -/

/-- 某项「存活」事件的权重（对全体 `ρ` 求和）。 -/
def survWeight {k : ℕ} (p : ℚ) (T : Term k) : ℚ :=
  ∑ ρ : Fin k → Option Bool, if survivesB ρ T = true then weight p ρ else 0

/-- **存活权重 = `(1 - p/2)^宽度`**（支撑集互异，逐坐标独立相乘）。 -/
theorem survWeight_eq_pow {k : ℕ} (p : ℚ) (T : Term k) :
    survWeight p T = (1 - p / 2) ^ T.width := by
  -- 步骤 1：`survivesB = true` 换成命题版
  have hstep1 : survWeight p T
      = ∑ ρ : Fin k → Option Bool,
          (if (∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))) then ∏ i, wtp p (ρ i) else 0) := by
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp only [weight]
    by_cases h : ∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))
    · rw [if_pos ((survivesB_iff ρ T).mpr h), if_pos h]
    · rw [if_neg (fun hc => h ((survivesB_iff ρ T).mp hc)), if_neg h]
  -- 步骤 2：指示函数写成「某坐标命中禁止值则乘积为 0」
  have hprod : ∀ ρ : Fin k → Option Bool,
      (if (∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))) then ∏ i, wtp p (ρ i) else 0)
        = ∏ i : Fin k,
            (if i ∈ T.supp ∧ ρ i = some (!(T.pol i)) then (0 : ℚ) else wtp p (ρ i)) := by
    intro ρ
    by_cases h : ∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))
    · rw [if_pos h]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [if_neg (fun hc : i ∈ T.supp ∧ ρ i = some (!(T.pol i)) => h i hc.1 hc.2)]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, hi, heq⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos ⟨hi, heq⟩])).symm
  -- 步骤 3：逐坐标独立乘积
  have hstep3 : (∑ ρ : Fin k → Option Bool,
        (if (∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))) then ∏ i, wtp p (ρ i) else 0))
      = ∏ i : Fin k,
          (∑ o : Option Bool,
            (if i ∈ T.supp ∧ o = some (!(T.pol i)) then (0 : ℚ) else wtp p o)) := by
    rw [Finset.sum_congr rfl (fun ρ _ => hprod ρ)]
    rw [PvsNP.sum_prod_fin (fun (i : Fin k) (o : Option Bool) =>
      if i ∈ T.supp ∧ o = some (!(T.pol i)) then (0 : ℚ) else wtp p o)]
  -- 步骤 4：逐坐标求和
  have hfac : ∀ i : Fin k,
      (∑ o : Option Bool,
          (if i ∈ T.supp ∧ o = some (!(T.pol i)) then (0 : ℚ) else wtp p o))
        = if i ∈ T.supp then (1 - p / 2) else 1 := by
    intro i
    by_cases hi : i ∈ T.supp
    · rw [if_pos hi]
      have e : (∑ o : Option Bool,
            (if i ∈ T.supp ∧ o = some (!(T.pol i)) then (0 : ℚ) else wtp p o))
          = ∑ o : Option Bool,
              (if o = some (!(T.pol i)) then (0 : ℚ) else wtp p o) := by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        by_cases ho : o = some (!(T.pol i))
        · rw [if_pos ⟨hi, ho⟩, if_pos ho]
        · rw [if_neg (fun hc => ho hc.2), if_neg ho]
      rw [e, RestrictionBase.sum_wtp_ite_some p (!(T.pol i))]
    · rw [if_neg hi]
      have e : (∑ o : Option Bool,
            (if i ∈ T.supp ∧ o = some (!(T.pol i)) then (0 : ℚ) else wtp p o))
          = ∑ o : Option Bool, wtp p o := by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        rw [if_neg (fun hc => hi hc.1)]
      rw [e, RestrictionBase.sum_wtp]
  rw [hstep1, hstep3]
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  rw [Finset.prod_ite_mem_eq, Finset.prod_const]
  rfl

/-! ## §4 坏事件与坏权重 -/

/-- 宽度 > `t` 的项组成的列表。 -/
def badTerms {k : ℕ} (d : List (Term k)) (t : ℕ) : List (Term k) :=
  d.filter (fun T => decide (t < T.width))

lemma mem_badTerms {k : ℕ} {d : List (Term k)} {t : ℕ} {T : Term k} :
    T ∈ badTerms d t ↔ T ∈ d ∧ t < T.width := by
  simp [badTerms]

/-- 坏事件（可计算版）：存在一个宽度 > `t` 的项存活。 -/
def badEventB {k : ℕ} (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) : Bool :=
  d.any (fun T => decide (t < T.width) && survivesB ρ T)

lemma badEventB_iff {k : ℕ} (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) :
    badEventB d t ρ = true ↔ ∃ T ∈ d, t < T.width ∧ survivesB ρ T = true := by
  unfold badEventB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨T, hT, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨T, hT, decide_eq_true_iff.mp h.1, h.2⟩
  · rintro ⟨T, hT, hlt, hs⟩
    exact ⟨T, hT, by rw [Bool.and_eq_true]; exact ⟨decide_eq_true_iff.mpr hlt, hs⟩⟩

/-- 坏权重 = 「至少一个坏项存活」的全部限制的权重之和。 -/
def badWeight {k : ℕ} (p : ℚ) (d : List (Term k)) (t : ℕ) : ℚ :=
  ∑ ρ : Fin k → Option Bool, if badEventB d t ρ = true then weight p ρ else 0

/-! ## §5 权重非负（并集界的不等式步骤需要） -/

lemma wtp_nonneg {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (o : Option Bool) : 0 ≤ wtp p o := by
  cases o with
  | none => simp only [wtp, RestrictionBase.wtp]; linarith
  | some b => simp only [wtp, RestrictionBase.wtp]; linarith

lemma weight_nonneg {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {k : ℕ}
    (ρ : Fin k → Option Bool) : 0 ≤ weight p ρ := by
  simp only [weight]
  exact Finset.prod_nonneg (fun i _ => wtp_nonneg h0 h1 _)

/-! ## §6 列表求和的辅助引理 -/

/-- 列表按函数求和。 -/
def lsum {α : Type*} (l : List α) (f : α → ℚ) : ℚ := (l.map f).sum

lemma sum_map_nonneg {α : Type*} {l : List α} {f : α → ℚ}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      simp only [lsum, List.map_cons, List.sum_cons]
      exact add_nonneg (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- 列表里任一元素 ≤ 全列表之和（非负前提下）。 -/
lemma le_sum_map {α : Type*} {l : List α} {f : α → ℚ}
    (h : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ lsum l f := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons x xs ih =>
      simp only [lsum, List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with heq | hmem
      · rw [heq]
        exact le_add_of_nonneg_right
          (sum_map_nonneg (fun y hy => h y (List.mem_cons_of_mem x hy)))
      · exact le_trans (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hmem)
          (le_add_of_nonneg_left (h x List.mem_cons_self))

/-- 逐项单调 ⇒ 全列表求和单调。 -/
lemma sum_map_le {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x ≤ g x) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      simp only [lsum, List.map_cons, List.sum_cons]
      exact add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- 常数列表求和 = 长度 × 常数。 -/
lemma sum_map_const {α : Type*} (l : List α) (c : ℚ) :
    lsum l (fun _ => c) = (l.length : ℚ) * c := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      simp only [lsum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring

/-- 双重和交换：先对 `ρ` 求和再对列表求和 = 先对列表求和再对 `ρ` 求和。 -/
lemma sum_comm_list {k : ℕ} (l : List (Term k))
    (f : Term k → (Fin k → Option Bool) → ℚ) :
    (∑ ρ : Fin k → Option Bool, lsum l (fun T => f T ρ))
      = lsum l (fun T => ∑ ρ : Fin k → Option Bool, f T ρ) := by
  induction l with
  | nil => simp [lsum]
  | cons T Ts ih =>
      simp only [lsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [Finset.sum_add_distrib, ih]

/-! ## §7 主定理：并集界 -/

/-- **主定理（并集界，有限计数形式）**：「至少一个坏项存活」的权重 ≤ 各坏项存活权重之和。 -/
theorem badWeight_le_sum {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ) :
    badWeight p d t ≤ lsum (badTerms d t) (fun T => survWeight p T) := by
  unfold badWeight
  calc (∑ ρ : Fin k → Option Bool, if badEventB d t ρ = true then weight p ρ else 0)
      ≤ ∑ ρ : Fin k → Option Bool, lsum (badTerms d t)
            (fun T => if survivesB ρ T = true then weight p ρ else 0) := by
        refine Finset.sum_le_sum (fun ρ _ => ?_)
        by_cases hb : badEventB d t ρ = true
        · rw [if_pos hb]
          obtain ⟨T, hTd, hlen, hsurv⟩ := (badEventB_iff d t ρ).mp hb
          have hmem : T ∈ badTerms d t := mem_badTerms.mpr ⟨hTd, hlen⟩
          have hle := le_sum_map (l := badTerms d t)
            (f := fun T => if survivesB ρ T = true then weight p ρ else 0)
            (fun T _ => by by_cases h : survivesB ρ T = true <;>
              simp [h, weight_nonneg hp0 hp1 ρ]) hmem
          rwa [if_pos hsurv] at hle
        · rw [if_neg hb]
          exact sum_map_nonneg (fun T _ => by by_cases h : survivesB ρ T = true <;>
            simp [h, weight_nonneg hp0 hp1 ρ])
    _ = lsum (badTerms d t) (fun T => ∑ ρ : Fin k → Option Bool,
            (if survivesB ρ T = true then weight p ρ else 0)) :=
        sum_comm_list (badTerms d t)
          (fun T ρ => if survivesB ρ T = true then weight p ρ else 0)
    _ = lsum (badTerms d t) (fun T => survWeight p T) := rfl

/-- 坏项存活权重 `≤ (1 - p/2)^t`（因为坏项宽度 > `t`）。 -/
theorem survWeight_le_pow_of_lt {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : Term k) {t : ℕ} (ht : t < T.width) : survWeight p T ≤ (1 - p / 2) ^ t := by
  rw [survWeight_eq_pow p T]
  have hb0 : 0 ≤ 1 - p / 2 := by linarith
  have hb1 : 1 - p / 2 ≤ 1 := by linarith
  have hsum : t + (T.width - t) = T.width := by omega
  calc (1 - p / 2) ^ T.width
      = (1 - p / 2) ^ (t + (T.width - t)) := by rw [hsum]
    _ = (1 - p / 2) ^ t * (1 - p / 2) ^ (T.width - t) := by rw [pow_add]
    _ ≤ (1 - p / 2) ^ t * 1 := by
        refine mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 hb1) (pow_nonneg hb0 t)
    _ = (1 - p / 2) ^ t := by rw [mul_one]

/-- **推论**：坏权重 ≤ `|d| × (1 - p/2)^t`。 -/
theorem survival_prob_le {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ) :
    badWeight p d t ≤ (d.length : ℚ) * (1 - p / 2) ^ t := by
  have h1 := badWeight_le_sum hp0 hp1 d t
  have h2 : lsum (badTerms d t) (fun T => survWeight p T)
      ≤ lsum (badTerms d t) (fun _ => (1 - p / 2) ^ t) := by
    refine sum_map_le (fun T hT => ?_)
    exact survWeight_le_pow_of_lt hp0 hp1 T (mem_badTerms.mp hT).2
  have h3 : lsum (badTerms d t) (fun _ => (1 - p / 2) ^ t)
      = ((badTerms d t).length : ℚ) * (1 - p / 2) ^ t :=
    sum_map_const (badTerms d t) _
  have h4 : ((badTerms d t).length : ℚ) ≤ (d.length : ℚ) := by
    exact_mod_cast List.length_filter_le (fun T => decide (t < T.width)) d
  have h5 : 0 ≤ (1 - p / 2) ^ t := pow_nonneg (by linarith) t
  calc badWeight p d t
      ≤ lsum (badTerms d t) (fun T => survWeight p T) := h1
    _ ≤ lsum (badTerms d t) (fun _ => (1 - p / 2) ^ t) := h2
    _ = ((badTerms d t).length : ℚ) * (1 - p / 2) ^ t := h3
    _ ≤ (d.length : ℚ) * (1 - p / 2) ^ t := mul_le_mul_of_nonneg_right h4 h5

/-! ## §8 非空真检验（具体数值）

`k = 2`、`p = 1/2`（不赋值 1/2，赋 0/1 各 1/4）。`T1` 要求 `x₀ = true`（宽度 1），
`T2` 要求 `x₀ = x₁ = true`（宽度 2），阈值 `t = 0`。`T2` 存活 ⇒ `T1` 存活，
故「坏」⟺ `T1` 存活，坏权重 `= 1 - p/2 = 3/4`；各坏项存活权重和 `= 3/4 + 9/16 = 21/16`，
并集界严格：`3/4 = 12/16 < 21/16`（差 9/16 正是两坏事件的重叠）。 -/

def exT1 : Term 2 := { supp := {0}, pol := fun _ => true }
def exT2 : Term 2 := { supp := {0, 1}, pol := fun _ => true }
def exD : List (Term 2) := [exT1, exT2]

#eval (∑ ρ : Fin 2 → Option Bool, weight (1/2) ρ)              -- 全空间权重和，期望 1
#eval survWeight (1/2) exT1                                    -- 期望 3/4
#eval survWeight (1/2) exT2                                    -- 期望 9/16
#eval badWeight (1/2) exD 0                                    -- 期望 3/4
#eval lsum (badTerms exD 0) (fun T => survWeight (1/2) T)       -- 期望 21/16
#eval (exD.length : ℚ) * (1 - (1/2) / 2) ^ 0                    -- 推论右侧，期望 2
#eval (2 : ℚ) * (1 - (1/2 : ℚ) / 2) ^ 5                     -- 反例数字 486/1024 ≈ 0.475 < 3/4

end PvsNP.SurvivalUnionBound
