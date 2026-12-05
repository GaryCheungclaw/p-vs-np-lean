/-
  PvsNP/BinomialTail.lean — 一般宽度 `w` 的二项式尾和（残余宽概率的精确计数）

  ## 目标
  `IteratedShrink §6` 的联合预算定理需要「期望残余宽项数 `< 1`」。之前只对
  `w = t+1`（残余宽 ⟺ 严格存活）和两个具体数字机检过。本文件补上一股 `w` 的
  **精确计数引理**：

      Σ_ρ weight p ρ · [t < residWidth ρ T]
        = Σ_{j ∈ range (w - t)} C(w,j) · p^j · (1-p)^{w-j}      （w = T.width）

  以及互补形式

      Σ_ρ weight p ρ · [residWidth ρ T ≤ t] = 1 − 上面的尾和。

  ## ⚠️ 先把 `weight` 的口径钉死（不照抄任务书草稿）
  本仓库的分布（`RestrictionBase.wtp` / `SurvivalUnionBound.weight`）：
    * 每个坐标**独立**；`ρ i = none`（留空）权重 `1 - p`；
    * `ρ i = some false` / `some true` 各权重 `p / 2`；
    * `weight p ρ = ∏ i, wtp p (ρ i)`，全空间权重和 = 1。

  所以「某坐标**被赋值**（`≠ none`）」的**权重归一化因子**是
      `p/2 + p/2 = p`，
  而不是 `p/2`。于是：在宽度 `w` 的支撑里，**恰好 j 个坐标被赋值**的那些限制，
  每一个的权重是 `p^j · (1-p)^{w-j}`（支撑外坐标的权重和 = 1，不影响结果），
  共有 `C(w,j)` 种选法（按「被赋值的坐标子集」分类，支撑外坐标自由）。

  ## 先手算（进引理之前）
  * `w = 4, t = 3, p = 1/2`：残余仍宽 ⟺ 残余宽 `> 3` ⟺ 赋值数 `j < 4-3 = 1`
    ⟺ `j = 0`，故 `P = C(4,0)·(1/2)^4 = 1/16`。（互补的 `≤ 3` 是 `15/16`。）
  * `w = 5, t = 3, p = 1/2`：残余仍宽 ⟺ `j < 5-3 = 2`，即 `j = 0, 1`：
    `C(5,0)(1/2)^5 + C(5,1)(1/2)(1/2)^4 = 1/32 + 5/32 = 6/32 = 3/16`。
  * 这两个数字下面都由 `binomTail_term4` / `binomTail_term5` 机检，且
    `expectedResidWide_term4_binomTail` 与旧文件里的 `expectedResidWide_term4`
    给出同一个 `1/16`（口径互校）。

  ## 结构
  §1 逐坐标因子 `coordFactor` 与两个小引理（求和、乘积）。
  §2 固定子集 `A` 的精确事件权重 `= p^|A| (1-p)^{w-|A|}`。
  §3 按基数 `j` 计数（`C(w,j)` 的来源）`sum_weight_card_assigned`。
  §4 一般 `w` 的尾和 `sum_weight_resid_wide` + 互补式 `sum_weight_resid_le`。
  §5 接 `expectedResidWide`（单项 / 均匀宽度列表 / `d.length` 形式）。
  §6 接 `prob_method_budget`：混合口径的最终陈述。
  §7 具体数字 `w=4,t=3` 与 `w=5,t=3` 机检。

  零 sorry / admit / 新 axiom；不用 native_decide；无 #eval；只新建本文件。
-/

import PvsNP.IteratedShrink

namespace PvsNP.BinomialTail

open Finset
open PvsNP.SurvivalUnionBound
open PvsNP.RestrictionExpectation
open PvsNP.FssResidual
open PvsNP.IteratedShrink

set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## §1 逐坐标因子 -/

/-- 逐坐标因子：`A` 内的坐标要求「被赋值」；`T.supp \ A` 内要求「留空」；
    其余坐标（含 `A` 外的支撑外坐标）不设限。 -/
private def coordFactor (p : ℚ) (T : Term k) (A : Finset (Fin k))
    (i : Fin k) (o : Option Bool) : ℚ :=
  if i ∈ A then (if o ≠ none then wtp p o else 0)
  else if i ∈ T.supp then (if o = none then wtp p o else 0)
  else wtp p o

/-- 单坐标因子的和：`A` 内 `= p`（两个 `some` 各 `p/2`），
    `supp \ A` 内 `= 1-p`，其余 `= 1`。这就是「权重归一化因子」。 -/
private lemma sum_coordFactor (p : ℚ) (T : Term k) (A : Finset (Fin k)) (i : Fin k) :
    (∑ o : Option Bool, coordFactor p T A i o)
      = (if i ∈ A then p else if i ∈ T.supp then (1 - p) else 1) := by
  by_cases hA : i ∈ A
  · rw [if_pos hA]
    have hsum : (∑ o : Option Bool, coordFactor p T A i o)
        = ∑ o : Option Bool, (if o ≠ none then wtp p o else 0) := by
      refine Finset.sum_congr rfl (fun o _ => ?_)
      unfold coordFactor
      rw [if_pos hA]
    rw [hsum]
    exact PvsNP.IteratedShrink.sum_wtp_ne_none p
  · rw [if_neg hA]
    by_cases hS : i ∈ T.supp
    · rw [if_pos hS]
      have hsum : (∑ o : Option Bool, coordFactor p T A i o)
          = ∑ o : Option Bool, (if o = none then wtp p o else 0) := by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        unfold coordFactor
        rw [if_neg hA, if_pos hS]
      rw [hsum]
      have hnone : (∑ o : Option Bool, (if o = none then wtp p o else 0)) = 1 - p := by
        rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by
          decide]
        simp [wtp, PvsNP.RestrictionBase.wtp]
      exact hnone
    · rw [if_neg hS]
      have hsum : (∑ o : Option Bool, coordFactor p T A i o)
          = ∑ o : Option Bool, wtp p o := by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        unfold coordFactor
        rw [if_neg hA, if_neg hS]
      rw [hsum]
      exact PvsNP.RestrictionBase.sum_wtp p

/-- 逐坐标因子之积 = 权重 × 「恰好 `A` 内被赋值」事件的指示。 -/
private lemma prod_coordFactor (p : ℚ) (T : Term k) (A : Finset (Fin k))
    (ρ : Fin k → Option Bool) :
    (∏ i : Fin k, coordFactor p T A i (ρ i))
      = weight p ρ *
          (if (∀ i ∈ A, ρ i ≠ none) ∧ (∀ i ∈ T.supp, i ∉ A → ρ i = none)
            then (1 : ℚ) else 0) := by
  by_cases hP : ∀ i ∈ A, ρ i ≠ none
  · by_cases hQ : ∀ i ∈ T.supp, i ∉ A → ρ i = none
    · rw [if_pos ⟨hP, hQ⟩, mul_one]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      unfold coordFactor
      by_cases hA : i ∈ A
      · rw [if_pos hA, if_pos (hP i hA)]
      · rw [if_neg hA]
        by_cases hS : i ∈ T.supp
        · rw [if_pos hS, if_pos (hQ i hS hA)]
        · rw [if_neg hS]
    · rw [if_neg (fun hc => hQ hc.2), mul_zero]
      push_neg at hQ
      obtain ⟨i, hiS, hiA, hin⟩ := hQ
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold coordFactor
      rw [if_neg hiA, if_pos hiS, if_neg hin]
  · rw [if_neg (fun hc => hP hc.1), mul_zero]
    push_neg at hP
    obtain ⟨i, hiA, hin⟩ := hP
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold coordFactor
    rw [if_pos hiA, if_neg (by simp [hin])]

/-! ## §2 固定子集的精确事件权重 -/

/-- 「在支撑里恰好 `A` 这些坐标被赋值」这个事件的权重和
    `= p^{|A|} · (1-p)^{w-|A|}`（`w = T.supp.card`，要求 `A ⊆ T.supp`）。 -/
private lemma sum_weight_exact (p : ℚ) (T : Term k) (A : Finset (Fin k))
    (hA : A ⊆ T.supp) :
    (∑ ρ : Fin k → Option Bool,
        weight p ρ *
          (if (∀ i ∈ A, ρ i ≠ none) ∧ (∀ i ∈ T.supp, i ∉ A → ρ i = none)
            then (1 : ℚ) else 0))
      = p ^ A.card * (1 - p) ^ (T.supp.card - A.card) := by
  rw [show (∑ ρ : Fin k → Option Bool,
        weight p ρ *
          (if (∀ i ∈ A, ρ i ≠ none) ∧ (∀ i ∈ T.supp, i ∉ A → ρ i = none)
            then (1 : ℚ) else 0))
      = ∑ ρ : Fin k → Option Bool, ∏ i : Fin k, coordFactor p T A i (ρ i) from
    Finset.sum_congr rfl (fun ρ _ => (prod_coordFactor p T A ρ).symm)]
  rw [PvsNP.sum_prod_fin (fun (i : Fin k) (o : Option Bool) => coordFactor p T A i o)]
  simp_rw [sum_coordFactor p T A]
  have hge : ∀ i : Fin k,
      (if i ∈ A then p else if i ∈ T.supp then (1 - p) else 1)
        = (if i ∈ A then p else 1) * (if i ∈ T.supp \ A then (1 - p) else 1) := by
    intro i
    by_cases hi : i ∈ A
    · rw [if_pos hi, if_pos hi]
      have hni : i ∉ T.supp \ A := by simp [Finset.mem_sdiff, hi]
      rw [if_neg hni, mul_one]
    · rw [if_neg hi, if_neg hi]
      by_cases hs : i ∈ T.supp
      · rw [if_pos hs]
        have hins : i ∈ T.supp \ A := by simp [Finset.mem_sdiff, hs, hi]
        rw [if_pos hins, one_mul]
      · rw [if_neg hs]
        have hns : i ∉ T.supp \ A := by simp [Finset.mem_sdiff, hs]
        rw [if_neg hns, mul_one]
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hge i)]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
  rw [Finset.prod_const, Finset.prod_const]
  have hcard : (T.supp \ A).card = T.supp.card - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
  rw [hcard]

/-! ## §3 按基数计数（`C(w,j)` 的来源） -/

/-- **核心计数引理**：在宽度 `w` 的支撑里，恰好 `j` 个坐标被赋值的限制，
    总权重 `= C(w,j) · p^j · (1-p)^{w-j}`。 -/
theorem sum_weight_card_assigned (p : ℚ) (T : Term k) (j : ℕ) :
    (∑ ρ : Fin k → Option Bool,
        weight p ρ *
          (if (T.supp.filter (fun i => ρ i ≠ none)).card = j then (1 : ℚ) else 0))
      = (T.width.choose j : ℚ) * p ^ j * (1 - p) ^ (T.width - j) := by
  -- 按「被赋值的坐标集合 A」分类：A 跑遍 `T.supp.powersetCard j`
  have hdecomp : ∀ ρ : Fin k → Option Bool,
      (if (T.supp.filter (fun i => ρ i ≠ none)).card = j then (1 : ℚ) else 0)
        = ∑ A ∈ T.supp.powersetCard j,
            (if (∀ i ∈ A, ρ i ≠ none) ∧ (∀ i ∈ T.supp, i ∉ A → ρ i = none)
              then (1 : ℚ) else 0) := by
    intro ρ
    set B : Finset (Fin k) := T.supp.filter (fun i => ρ i ≠ none) with hB
    have hBsub : B ⊆ T.supp := by
      rw [hB]; exact Finset.filter_subset _ _
    have hBmem : ∀ i, i ∈ B ↔ i ∈ T.supp ∧ ρ i ≠ none := by
      intro i; simp only [hB, Finset.mem_filter]
    by_cases hcard : B.card = j
    · rw [if_pos hcard]
      have hBp : B ∈ T.supp.powersetCard j :=
        Finset.mem_powersetCard.mpr ⟨hBsub, hcard⟩
      rw [Finset.sum_eq_single B
        (by
          intro A hA hAB
          obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
          rw [if_neg (by
            rintro ⟨h1, h2⟩
            apply hAB
            ext i
            exact ⟨fun hiA => (hBmem i).mpr ⟨hAsub hiA, h1 i hiA⟩,
              fun hiB => by
                have hBs := (hBmem i).mp hiB
                by_contra hiA
                exact hBs.2 (h2 i hBs.1 hiA)⟩)])
        (by intro hnot; exact absurd hBp hnot)]
      rw [if_pos ⟨fun i hi => ((hBmem i).mp hi).2,
        fun i hiS hiB => by
          by_contra hne
          exact hiB ((hBmem i).mpr ⟨hiS, hne⟩)⟩]
    · rw [if_neg hcard]
      symm
      apply Finset.sum_eq_zero
      intro A hA
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      rw [if_neg (by
        rintro ⟨h1, h2⟩
        apply hcard
        have hBA : B = A := by
          ext i
          exact ⟨fun hiB => by
              have hBs := (hBmem i).mp hiB
              by_contra hiA
              exact hBs.2 (h2 i hBs.1 hiA),
            fun hiA => (hBmem i).mpr ⟨hAsub hiA, h1 i hiA⟩⟩
        rw [hBA, hAcard])]
  rw [show (∑ ρ : Fin k → Option Bool,
        weight p ρ *
          (if (T.supp.filter (fun i => ρ i ≠ none)).card = j then (1 : ℚ) else 0))
      = ∑ ρ : Fin k → Option Bool, ∑ A ∈ T.supp.powersetCard j,
          weight p ρ *
            (if (∀ i ∈ A, ρ i ≠ none) ∧ (∀ i ∈ T.supp, i ∉ A → ρ i = none)
              then (1 : ℚ) else 0) from by
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [hdecomp ρ, Finset.mul_sum]]
  rw [Finset.sum_comm]
  rw [show (∑ A ∈ T.supp.powersetCard j,
        ∑ ρ : Fin k → Option Bool, weight p ρ *
          (if (∀ i ∈ A, ρ i ≠ none) ∧ (∀ i ∈ T.supp, i ∉ A → ρ i = none)
            then (1 : ℚ) else 0))
      = ∑ A ∈ T.supp.powersetCard j,
          p ^ A.card * (1 - p) ^ (T.supp.card - A.card) from
    Finset.sum_congr rfl (fun A hA =>
      sum_weight_exact p T A (Finset.mem_powersetCard.mp hA).1)]
  rw [show (∑ A ∈ T.supp.powersetCard j,
        p ^ A.card * (1 - p) ^ (T.supp.card - A.card))
      = ∑ A ∈ T.supp.powersetCard j,
          p ^ j * (1 - p) ^ (T.supp.card - j) from
    Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2])]
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hw : T.width = T.supp.card := rfl
  rw [hw, mul_assoc]

/-! ## §4 一般 `w` 的尾和 -/

/-- 二项式尾和（定义）：`Σ_{j < w-t} C(w,j) p^j (1-p)^{w-j}`。 -/
def binomTail (p : ℚ) (w t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (w - t), (w.choose j : ℚ) * p ^ j * (1 - p) ^ (w - j)

/-- **一般宽度的尾和**（残余仍宽的概率，精确等式）：
    `Σ_ρ weight p ρ · [t < residWidth ρ T]`
    `= Σ_{j < w-t} C(w,j) p^j (1-p)^{w-j}`，其中 `w = T.width`。
    （残余宽 `> t` ⟺ 支撑里没被赋值的坐标数 `> t` ⟺ 被赋值坐标数 `j < w - t`。） -/
theorem sum_weight_resid_wide (p : ℚ) (T : Term k) (t : ℕ) :
    (∑ ρ : Fin k → Option Bool,
        weight p ρ * (if t < residWidth ρ T then (1 : ℚ) else 0))
      = ∑ j ∈ Finset.range (T.width - t),
          (T.width.choose j : ℚ) * p ^ j * (1 - p) ^ (T.width - j) := by
  have hiff : ∀ ρ : Fin k → Option Bool,
      (t < residWidth ρ T) ↔
        t + (T.supp.filter (fun i => ρ i ≠ none)).card < T.width := by
    intro ρ
    have h := PvsNP.IteratedShrink.residWidth_add_assignedIn (k := k) ρ T
    have h' : residWidth ρ T + (T.supp.filter (fun i => ρ i ≠ none)).card = T.width := h
    constructor <;> intro hlt <;> omega
  simp_rw [hiff]
  have hpt : ∀ ρ : Fin k → Option Bool,
      (if t + (T.supp.filter (fun i => ρ i ≠ none)).card < T.width
          then (1 : ℚ) else 0)
        = ∑ j ∈ Finset.range (T.width - t),
            (if (T.supp.filter (fun i => ρ i ≠ none)).card = j then (1 : ℚ) else 0) := by
    intro ρ
    set c : ℕ := (T.supp.filter (fun i => ρ i ≠ none)).card with hc
    by_cases h : t + c < T.width
    · rw [if_pos h]
      have hmem : c ∈ Finset.range (T.width - t) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single c
        (by intro b _ hbc; rw [if_neg (fun hcb => hbc hcb.symm)])
        (by intro hnot; exact absurd hmem hnot)]
      simp
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg (by
        intro hcb
        have hb' : b < T.width - t := Finset.mem_range.mp hb
        omega)]
  simp_rw [hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => sum_weight_card_assigned p T j)

/-- 互补形式（任务书里的 `≤ t` 口径）：`Σ_ρ weight·[residWidth ≤ t] = 1 − 尾和`。 -/
theorem sum_weight_resid_le (p : ℚ) (T : Term k) (t : ℕ) :
    (∑ ρ : Fin k → Option Bool,
        weight p ρ * (if residWidth ρ T ≤ t then (1 : ℚ) else 0))
      = 1 - binomTail p T.width t := by
  have hpt : ∀ ρ : Fin k → Option Bool,
      weight p ρ * (if residWidth ρ T ≤ t then (1 : ℚ) else 0)
        = weight p ρ -
          weight p ρ * (if t < residWidth ρ T then (1 : ℚ) else 0) := by
    intro ρ
    by_cases h : residWidth ρ T ≤ t
    · have hnot : ¬ t < residWidth ρ T := Nat.not_lt.mpr h
      rw [if_pos h, if_neg hnot]; ring
    · have hlt : t < residWidth ρ T := Nat.lt_of_not_le h
      rw [if_neg h, if_pos hlt]; ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, weight_sum_one p k, sum_weight_resid_wide p T t]
  rfl

/-! ## §5 接 `expectedResidWide` -/

/-- 单项：`expectedResidWide p [T] t = binomTail p T.width t`。 -/
theorem expectedResidWide_eq_binomTail (p : ℚ) (T : Term k) (t : ℕ) :
    expectedResidWide p [T] t = binomTail p T.width t := by
  unfold expectedResidWide binomTail
  simp_rw [PvsNP.IteratedShrink.residWide_singleton_cast]
  exact sum_weight_resid_wide p T t

/-- 残余宽项数（`ℕ`）写成 `lsum`（`ℚ`）。 -/
theorem residWide_cast_lsum (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) :
    (residWide d t ρ : ℚ)
      = lsum d (fun T => if t < residWidth ρ T then (1 : ℚ) else 0) := by
  induction d with
  | nil => simp [residWide, lsum]
  | cons T Ts ih =>
      simp only [residWide, lsum, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
      by_cases h : t < residWidth ρ T
      · rw [if_pos (by simp [h]), if_pos h]
        simp only [List.length_cons]
        push_cast
        rw [ih]
        ring
      · rw [if_neg (by simp [h]), if_neg h]
        simp only [zero_add]
        exact ih

/-- 一般列表：`expectedResidWide p d t = Σ_{T ∈ d} binomTail p T.width t`。 -/
theorem expectedResidWide_eq_lsum_binomTail (p : ℚ) (d : List (Term k)) (t : ℕ) :
    expectedResidWide p d t = lsum d (fun T => binomTail p T.width t) := by
  unfold expectedResidWide
  simp_rw [residWide_cast_lsum]
  simp_rw [mul_lsum]
  rw [sum_comm_list d
    (fun T ρ => weight p ρ * (if t < residWidth ρ T then (1 : ℚ) else 0))]
  refine lsum_congr (fun T _ => ?_)
  exact sum_weight_resid_wide p T t

/-- 常数列求和。 -/
private lemma lsum_const {α : Type*} (l : List α) (c : ℚ) :
    lsum l (fun _ => c) = (l.length : ℚ) * c := by
  unfold lsum
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      rw [ih]
      ring

/-- 均匀宽度 `w` 的列表：`expectedResidWide p d t = d.length · binomTail p w t`。 -/
theorem expectedResidWide_eq_length_mul_binomTail (p : ℚ) (d : List (Term k)) (t w : ℕ)
    (hw : ∀ T ∈ d, T.width = w) :
    expectedResidWide p d t = (d.length : ℚ) * binomTail p w t := by
  rw [expectedResidWide_eq_lsum_binomTail]
  have hcongr : lsum d (fun T => binomTail p T.width t)
      = lsum d (fun _ => binomTail p w t) :=
    lsum_congr (fun T hT => by rw [hw T hT])
  rw [hcongr, lsum_const]

/-! ## §6 接 `prob_method_budget`（混合口径的最终陈述） -/

/-- **混合口径**：若单项的二项式尾和 `< 1`，则
    `∃ρ, 残余宽全灭 ∧ usedVars ρ · (1 − 尾和) ≤ 期望代价`。 -/
theorem prob_method_budget_binomTail (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : Term k) (t : ℕ) (hE : binomTail p T.width t < 1) :
    ∃ ρ : Fin k → Option Bool, residWide [T] t ρ = 0
      ∧ (usedVars ρ : ℚ) * (1 - binomTail p T.width t) ≤ expectedUsed p k := by
  have hE' : expectedResidWide p [T] t < 1 := by
    rwa [expectedResidWide_eq_binomTail]
  obtain ⟨ρ, h1, h2⟩ := prob_method_budget p hp0 hp1 [T] t hE'
  refine ⟨ρ, h1, ?_⟩
  rwa [expectedResidWide_eq_binomTail] at h2

/-! ## §7 具体数字（机检） -/

/-- `w = 4, t = 3, p = 1/2`：尾和 `= C(4,0)(1/2)^4 = 1/16`。 -/
theorem binomTail_term4 : binomTail (1/2) 4 3 = 1/16 := by
  unfold binomTail
  rw [show 4 - 3 = 1 from rfl, Finset.sum_range_one]
  norm_num [Nat.choose_zero_right]

/-- `w = 5, t = 3, p = 1/2`：尾和 `= 1/32 + 5/32 = 3/16`。 -/
theorem binomTail_term5 : binomTail (1/2) 5 3 = 3/16 := by
  unfold binomTail
  rw [show 5 - 3 = 2 from rfl, show 2 = 1 + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right]

/-- 单项（宽 4）：期望残余宽项数 `= 1/16`（与旧 `expectedResidWide_term4` 口径互校）。 -/
theorem expectedResidWide_term4_binomTail :
    expectedResidWide (1/2) [term4] 3 = 1/16 := by
  rw [expectedResidWide_eq_binomTail, width_term4, binomTail_term4]

/-- 单项（宽 5）：期望残余宽项数 `= 3/16`。 -/
theorem expectedResidWide_term5_binomTail :
    expectedResidWide (1/2) [term5] 3 = 3/16 := by
  rw [expectedResidWide_eq_binomTail, width_term5, binomTail_term5]

/-- 互补口径的具体数字：`w=4,t=3,p=1/2` 时 `residWidth ≤ 3` 的概率 `= 15/16`。 -/
theorem sum_weight_resid_le_term4 :
    (∑ ρ : Fin 8 → Option Bool,
        weight (1/2) ρ * (if residWidth ρ term4 ≤ 3 then (1 : ℚ) else 0))
      = 15/16 := by
  rw [sum_weight_resid_le, width_term4, binomTail_term4]
  norm_num

/-- **具体联合预算（宽 4）**：`k=8, d=[term4], t=3, p=1/2`，
    `∃ρ, residWide [term4] 3 ρ = 0 ∧ usedVars ρ ≤ 4`。 -/
theorem budget_term4_via_tail :
    ∃ ρ : Fin 8 → Option Bool, residWide [term4] 3 ρ = 0 ∧ usedVars ρ ≤ 4 := by
  have hE : binomTail (1/2) term4.width 3 < 1 := by
    rw [width_term4, binomTail_term4]; norm_num
  obtain ⟨ρ, h1, h2⟩ :=
    prob_method_budget_binomTail (p := 1/2) (by norm_num) (by norm_num) term4 3 hE
  refine ⟨ρ, h1, ?_⟩
  have hK : expectedUsed (1/2) 8 = 4 := by rw [expectedUsed_eq]; norm_num
  rw [hK, width_term4, binomTail_term4] at h2
  have h15 : (usedVars ρ : ℚ) * 15 ≤ 64 := by nlinarith [h2]
  have hnat : usedVars ρ * 15 ≤ 64 := by exact_mod_cast h15
  omega

/-- **具体联合预算（宽 5）**：`k=8, d=[term5], t=3, p=1/2`，
    `∃ρ, residWide [term5] 3 ρ = 0 ∧ usedVars ρ ≤ 4`
    （下界 2 见 `IteratedShrink.budget_lower_term5`，故实际在 `[2,4]`）。 -/
theorem budget_term5_via_tail :
    ∃ ρ : Fin 8 → Option Bool, residWide [term5] 3 ρ = 0 ∧ usedVars ρ ≤ 4 := by
  have hE : binomTail (1/2) term5.width 3 < 1 := by
    rw [width_term5, binomTail_term5]; norm_num
  obtain ⟨ρ, h1, h2⟩ :=
    prob_method_budget_binomTail (p := 1/2) (by norm_num) (by norm_num) term5 3 hE
  refine ⟨ρ, h1, ?_⟩
  have hK : expectedUsed (1/2) 8 = 4 := by rw [expectedUsed_eq]; norm_num
  rw [hK, width_term5, binomTail_term5] at h2
  have h13 : (usedVars ρ : ℚ) * 13 ≤ 64 := by nlinarith [h2]
  have hnat : usedVars ρ * 13 ≤ 64 := by exact_mod_cast h13
  omega

end PvsNP.BinomialTail
