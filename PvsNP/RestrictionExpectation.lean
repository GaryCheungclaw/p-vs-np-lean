/-
  PvsNP/RestrictionExpectation.lean — FSS 第一块地基：随机限制下「项存活」的**期望**

  口径（与本任务书一致，与 `SurvivalUnionBound` 的「杀值」口径**不同**）：
  每个坐标独立地
    * 以概率 `p` 被钉死（`some _`，具体取 0/1 各 `p/2`），
    * 以概率 `1 - p` 不钉（`none`）。
  「严格存活」= 支撑集里**没有任何坐标被钉死**（不管钉成什么值都算死）。

  于是宽度 `w` 的项严格存活概率 = `(1-p)^w`；DNF 里宽度 `> t` 的项的数目
  的期望 = `Σ_{宽项} (1-p)^w`。这就是 switching lemma / FSS 的第一步
  （限制把宽项抹掉的**期望**下降），条件化的 switching lemma 本体不在本文件。

  结果（零 sorry / admit / 新 axiom，不用 native_decide，全部 `norm_num`，无 `#eval`）：
    `term_survive_prob`      —— 单项严格存活概率 `= (1-p)^宽度`（精确等式，对一切 `p : ℚ`）
    `wide_expected_decrease` —— 宽项数目的期望 `= Σ_{宽项} (1-p)^宽度`（线性性）
    §5 具体数值：`n=8, s=3, t=3, p=1/2`，宽 3 的单向 `1/8`；另附 4 行生存概率表与一张期望宽项数小表。
-/

import PvsNP.SurvivalUnionBound

namespace PvsNP.RestrictionExpectation

open Finset
open PvsNP.SurvivalUnionBound

set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## §1 严格存活与单坐标权重 -/

/-- 严格存活（可计算版）：支撑集的每个坐标都**未被钉死**。 -/
def strictAliveB (ρ : Fin k → Option Bool) (T : Term k) : Bool :=
  decide (∀ i ∈ T.supp, ρ i = none)

lemma strictAliveB_iff (ρ : Fin k → Option Bool) (T : Term k) :
    strictAliveB ρ T = true ↔ ∀ i ∈ T.supp, ρ i = none := by
  simp [strictAliveB]

/-- 「逐坐标避开 none」的乘积 = 「全避开则取乘积、否则 0」。 -/
lemma prod_ite_none (p : ℚ) (ρ : Fin k → Option Bool) (s : Finset (Fin k)) :
    (∏ i : Fin k, (if i ∈ s ∧ ρ i ≠ none then (0 : ℚ) else wtp p (ρ i)))
      = if (∀ i ∈ s, ρ i = none) then ∏ i, wtp p (ρ i) else 0 := by
  by_cases h : ∀ i ∈ s, ρ i = none
  · rw [if_pos h]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [if_neg (fun hc : i ∈ s ∧ ρ i ≠ none => hc.2 (h i hc.1))]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    exact Finset.prod_eq_zero (s := Finset.univ) (f := fun i =>
      if i ∈ s ∧ ρ i ≠ none then (0 : ℚ) else wtp p (ρ i))
      (Finset.mem_univ i) (by rw [if_pos ⟨hi, hne⟩])

/-- 单坐标因子：`i ∈ s` 时求和 = `1 - p`（只剩 `none` 一项），否则 = `1`。 -/
lemma sum_fac_none (p : ℚ) {s : Finset (Fin k)} (i : Fin k) :
    (∑ o : Option Bool, (if i ∈ s ∧ o ≠ none then (0 : ℚ) else wtp p o))
      = if i ∈ s then (1 - p) else 1 := by
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    have e : (∑ o : Option Bool, (if i ∈ s ∧ o ≠ none then (0 : ℚ) else wtp p o))
        = ∑ o : Option Bool, (if o ≠ none then (0 : ℚ) else wtp p o) := by
      refine Finset.sum_congr rfl (fun o _ => ?_)
      by_cases ho : o ≠ none
      · rw [if_pos ⟨hi, ho⟩, if_pos ho]
      · rw [if_neg (fun hc => ho hc.2), if_neg ho]
    rw [e]
    rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by
      decide]
    simp [wtp, RestrictionBase.wtp]
  · rw [if_neg hi]
    have e : (∑ o : Option Bool, (if i ∈ s ∧ o ≠ none then (0 : ℚ) else wtp p o))
        = ∑ o : Option Bool, wtp p o := by
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [if_neg (fun hc => hi hc.1)]
    rw [e, RestrictionBase.sum_wtp]

/-! ## §2 主定理 1：单项严格存活概率 `= (1-p)^宽度` -/

/-- **单项严格存活概率**：宽度 `w` 的项，在「每坐标独立以概率 `p` 被钉死」的
    随机限制下，**一个坐标都没被钉死**的权重（= 概率）恰为 `(1-p)^w`。
    （对一切 `p : ℚ` 成立，不需要 `0 ≤ p ≤ 1`。） -/
theorem term_survive_prob (p : ℚ) (T : Term k) :
    (∑ ρ : Fin k → Option Bool, if strictAliveB ρ T = true then weight p ρ else 0)
      = (1 - p) ^ T.width := by
  -- 步骤 1：指示函数换成命题形式
  have hstep1 : (∑ ρ : Fin k → Option Bool,
        if strictAliveB ρ T = true then weight p ρ else 0)
      = ∑ ρ : Fin k → Option Bool,
          (if (∀ i ∈ T.supp, ρ i = none) then ∏ i, wtp p (ρ i) else 0) := by
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp only [weight]
    by_cases h : ∀ i ∈ T.supp, ρ i = none
    · rw [if_pos ((strictAliveB_iff ρ T).mpr h), if_pos h]
    · rw [if_neg (fun hc => h ((strictAliveB_iff ρ T).mp hc)), if_neg h]
  -- 步骤 2 + 3：逐坐标乘积后对全空间求和
  have hstep3 : (∑ ρ : Fin k → Option Bool,
        (if (∀ i ∈ T.supp, ρ i = none) then ∏ i, wtp p (ρ i) else 0))
      = ∏ i : Fin k,
          (∑ o : Option Bool, (if i ∈ T.supp ∧ o ≠ none then (0 : ℚ) else wtp p o)) := by
    rw [Finset.sum_congr rfl (fun ρ _ => (prod_ite_none p ρ T.supp).symm)]
    rw [PvsNP.sum_prod_fin (fun (i : Fin k) (o : Option Bool) =>
      if i ∈ T.supp ∧ o ≠ none then (0 : ℚ) else wtp p o)]
  rw [hstep1, hstep3]
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    sum_fac_none p i)]
  rw [Finset.prod_ite_mem_eq, Finset.prod_const]
  rfl

/-! ## §3 主定理 2：宽项数目的期望（线性性） -/

/-- 限制 `ρ` 下，宽度 `> t` 的项里**严格存活**的个数（取值在 `ℚ`）。 -/
def wideCount (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) : ℚ :=
  lsum (badTerms d t) (fun T => if strictAliveB ρ T = true then 1 else 0)

/-- **期望宽项数** = 各限制权重 × 该限制下的宽项存活个数，求和。 -/
def expectedWide (p : ℚ) (d : List (Term k)) (t : ℕ) : ℚ :=
  ∑ ρ : Fin k → Option Bool, weight p ρ * wideCount d t ρ

/-- 常数乘列表和 = 逐项乘再求和。 -/
lemma mul_lsum {α : Type*} (c : ℚ) (l : List α) (f : α → ℚ) :
    c * lsum l f = lsum l (fun x => c * f x) := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      simp only [lsum, List.map_cons, List.sum_cons, mul_add]
      rw [show c * (List.map f xs).sum = (List.map (fun x => c * f x) xs).sum from ih]

/-- 列表求和逐点相等 ⇒ 整体相等。 -/
lemma lsum_congr {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x = g x) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = g x := h x List.mem_cons_self
      have hxs : (List.map f xs).sum = (List.map g xs).sum :=
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [lsum, List.map_cons, List.sum_cons]
      rw [hx, hxs]

/-- 单项的「期望指示」= 存活概率：`Σ_ρ weight·[存活] = (1-p)^宽度`。 -/
lemma sum_weight_ite_one (p : ℚ) (T : Term k) :
    (∑ ρ : Fin k → Option Bool,
        weight p ρ * (if strictAliveB ρ T = true then (1 : ℚ) else 0))
      = (1 - p) ^ T.width := by
  rw [← term_survive_prob p T]
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  by_cases h : strictAliveB ρ T = true
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- **主定理 2（期望线性性 / FSS 第一步）**：DNF `d` 里宽度 `> t` 的项的数目，
    在「每坐标独立以概率 `p` 被钉死」的随机限制下，期望 `= Σ_{宽项} (1-p)^宽度`。 -/
theorem wide_expected_decrease (p : ℚ) (d : List (Term k)) (t : ℕ) :
    expectedWide p d t = lsum (badTerms d t) (fun T => (1 - p) ^ T.width) := by
  unfold expectedWide wideCount
  simp_rw [mul_lsum]
  rw [sum_comm_list (badTerms d t)
    (fun T ρ => weight p ρ * (if strictAliveB ρ T = true then (1 : ℚ) else 0))]
  exact lsum_congr (fun T _ => sum_weight_ite_one p T)

/-! ## §4 具体数值实例（`n = 8, s = 3, t = 3, p = 1/2`） -/

/-- 宽 3 的项（支撑 `{0,1,2}`）。 -/
def term3 : Term 8 := { supp := {0, 1, 2}, pol := fun _ => true }
/-- 宽 4 的项。 -/
def term4 : Term 8 := { supp := {0, 1, 2, 3}, pol := fun _ => true }
/-- 宽 5 的项。 -/
def term5 : Term 8 := { supp := {0, 1, 2, 3, 4}, pol := fun _ => true }
/-- 宽 6 的项。 -/
def term6 : Term 8 := { supp := {0, 1, 2, 3, 4, 5}, pol := fun _ => true }

lemma width_term3 : term3.width = 3 := by decide
lemma width_term4 : term4.width = 4 := by decide
lemma width_term5 : term5.width = 5 := by decide
lemma width_term6 : term6.width = 6 := by decide

/-- 任务书点名的实例：宽 3 的项在 `p = 1/2` 下严格存活概率 `= (1/2)^3 = 1/8`。 -/
theorem term_survive_prob_instance :
    (∑ ρ : Fin 8 → Option Bool, if strictAliveB ρ term3 = true then weight (1/2) ρ else 0)
      = 1 / 8 := by
  rw [term_survive_prob, width_term3]
  norm_num

/-- 生存概率表（`p = 1/2`，宽度 3..6）：`2^{-w}`。 -/
theorem survive_table_row1 :
    (∑ ρ : Fin 8 → Option Bool, if strictAliveB ρ term3 = true then weight (1/2) ρ else 0)
      = 1 / 8 := term_survive_prob_instance

theorem survive_table_row2 :
    (∑ ρ : Fin 8 → Option Bool, if strictAliveB ρ term4 = true then weight (1/2) ρ else 0)
      = 1 / 16 := by
  rw [term_survive_prob, width_term4]
  norm_num

theorem survive_table_row3 :
    (∑ ρ : Fin 8 → Option Bool, if strictAliveB ρ term5 = true then weight (1/2) ρ else 0)
      = 1 / 32 := by
  rw [term_survive_prob, width_term5]
  norm_num

theorem survive_table_row4 :
    (∑ ρ : Fin 8 → Option Bool, if strictAliveB ρ term6 = true then weight (1/2) ρ else 0)
      = 1 / 64 := by
  rw [term_survive_prob, width_term6]
  norm_num

/-- 期望宽项数小表用的 DNF：一项宽 4、一项宽 5、一项宽 6，阈值 `t = 3`。 -/
def demoDNF : List (Term 8) := [term4, term5, term6]

/-- 期望宽项数 = `(1/2)^4 + (1/2)^5 + (1/2)^6 = 7/64`。 -/
theorem expectedWide_instance :
    expectedWide (1/2) demoDNF 3 = 7 / 64 := by
  rw [wide_expected_decrease]
  rw [show badTerms demoDNF 3 = [term4, term5, term6] from by decide]
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    width_term4, width_term5, width_term6]
  norm_num

/-- 阈值 `t = 2` 时宽 3 的项也计入：`1/8 + 1/16 + 1/32 + 1/64 = 15/64`。 -/
def demoDNF2 : List (Term 8) := [term3, term4, term5, term6]

theorem expectedWide_instance2 :
    expectedWide (1/2) demoDNF2 2 = 15 / 64 := by
  rw [wide_expected_decrease]
  rw [show badTerms demoDNF2 2 = [term3, term4, term5, term6] from by decide]
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    width_term3, width_term4, width_term5, width_term6]
  norm_num

/-- 归一化检查：全空间权重和 `= 1`（与 `SurvivalUnionBound.weight_sum_one` 一致，
    这里在 `k = 8` 上直接点名，确认本文件口径下仍是概率分布）。 -/
theorem weight_total_eight :
    (∑ ρ : Fin 8 → Option Bool, weight (1/2) ρ) = 1 := weight_sum_one (1/2) 8

end PvsNP.RestrictionExpectation
