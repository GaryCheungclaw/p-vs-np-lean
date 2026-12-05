/-
  PvsNP/IteratedShrink.lean — 逐层压窄的**代价会计**（带预算）

  ## 为什么需要这个文件
  `FssResidual.residWide_exists_trivial` 说明：单看「∃ρ 使残余宽项全灭」是恒真的
  （把全部坐标都赋成 `some _` 即可，代价 = `k` 个变量）。所以「存在性」本身没有内容；
  真正的问题是把阈值从 `t` 压到 `t'` 时**要花多少个赋值**。

  ## 本文件立起来的账
  §1 `usedVars ρ`（已赋值坐标数）、`aliveVars ρ = k - usedVars ρ`；
     `usedVars + aliveVars = k`、`usedVars ≤ k`；
     `usedVars` 的指示函数展开（做期望用）。
  §2 **单步预算下界（确定性，真非平凡）**：
     若 `residWide d t ρ = 0` 且 `T ∈ d`，则 `T.width - t ≤ usedVars ρ`。
     即：想把这个宽 `w` 的项在阈值 `t` 下压窄，**至少**要在它的支撑集里赋值 `w - t` 个坐标。
     具体数字：`term5`（宽 5）、`t = 3` ⇒ 至少 2 个；`term4`（宽 4）、`t = 3` ⇒ 至少 1 个。
  §3 **单步预算的期望账**：对任意 `p : ℚ`，
       `Σ_ρ weight p ρ · usedVars ρ = k · p`
     （逐坐标独立性；精确等式，不需要 `0 ≤ p ≤ 1`）。具体：`k = 8, p = 1/2 ⇒ 4`。
     也就是说，随机限制（每坐标以概率 `p` 被赋值）的**期望代价**恰是 `k p`。
  §4 逐层（可重复）事实：阈值只升不降时「已杀光」保持
     （`residWide_zero_antitone`）；由此 `t₀ > t₁ > … > t_last` 的序列，
     在 `t_last` 杀掉即整条链都杀掉。
  §5 注：残余宽项的期望（`w = t+1` 的情形，引用旧文件）。
  §6 **联合预算定理**（平均法 + 条件化）：若期望残余宽项数 `E < 1`，则
     `∃ρ, residWide d t ρ = 0 ∧ usedVars ρ · (1 - E) ≤ 期望代价`。
     代价是多除了一个 `1 - E` 的因子（方法本身的损失）。
  §7 具体实例：`k = 8`、`d = [term4]`、阈值 `t = 3`、`p = 1/2`，
     期望残余宽项 `= 1/16`、期望代价 `= 4`，机检得到
     `∃ρ, residWide [term4] 3 ρ = 0 ∧ usedVars ρ ≤ 4`（从 `usedVars ρ · 15 ≤ 64` 与整性）。

  ## 单步预算的具体数字（先手算，后进引理）
  随机限制：每坐标以概率 `p` 赋值（`some 0/1` 各 `p/2`），以 `1-p` 留空。
  宽 `w` 的项在阈值 `t'` 下残余仍宽 ⟺ 支撑里未赋值坐标数 `> t'`
  ⟺ 赋值坐标数 `< w - t'`，故
      P = Σ_{j=0}^{w-t'-1} C(w,j) p^j (1-p)^{w-j} ≤ C(w,t'+1)(1-p)^{t'+1}.
  具体例子（`k = 8`，全部手算核对过）：
    * `term4`（`w = 4`，`t' = 3`）：残余宽 ⟺ 4 个坐标全留空，P = `(1/2)^4 = 1/16`。
    * `term5`（`w = 5`，`t' = 4`）：残余宽 ⟺ 5 个坐标全留空，P = `(1/2)^5 = 1/32`。
    * `term5`（`w = 5`，`t' = 3`）：残余宽 ⟺ 赋值 ≤ 1 个，
      P = `(1/2)^5 + 5·(1/2)·(1/2)^4 = 6/32 = 3/16`
      （并集界给 `C(5,4)(1/2)^4 = 5/16`，确实 ≥ 3/16）。
    * `k = 8, p = 1/2`：期望代价 `= 4`（§3），即平均只用掉一半坐标。

  ## 诚实缺口（没闭合的部分）
  1. 一般 `w` 的二项式尾和**没有形式化**：本文件机检的只有 `w = t'+1` 的情形
     （此时残余宽 ⟺ 严格存活，直接引用 `FssResidual.resid_expected_of_width_succ`）
     以及上面的手算数字。缺的引理：把
     `Σ_ρ weight p ρ · [t' < residWidth ρ T]` 对一般 `w` 化成二项式尾和
     （需要对 `supp` 按基数选子集、并做 `C(w,j)` 的计数）。
  2. 「平均法 + 条件化」的联合预算定理在 §6 给出（机器检查）；但代价是
     预算界 `B = 期望代价 / (1 - 期望残余宽项数)`，多除了一个 `1 - E` 的因子。
     当 `E` 不远离 0 时这个界会超过 `k`（等于没用），这是方法本身的损失，不是形式化缺口。
  3. 多步（`m` 次独立随机限制）的**总代价**只给了手算表达式
     `E[usedVars] = k (1 - (1-p)^m)`（每坐标在 `m` 轮里至少被赋值一次的概率），
     没有形式化「限制的复合」；缺的是复合限制的定义与逐坐标乘积测度引理。
     逐层压窄的完整 FSS 迭代仍未证明。

  零 sorry / admit / 新 axiom；不用 native_decide；无 #eval；只新建本文件。
-/

import PvsNP.FssResidual

namespace PvsNP.IteratedShrink

open Finset
open PvsNP.SurvivalUnionBound
open PvsNP.RestrictionExpectation
open PvsNP.FssResidual
open PvsNP.KillWideTerms
open PvsNP.FssAssembly

set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## §1 代价：已用变量数 / 存活变量数 -/

/-- **已用变量数**：限制 `ρ` 里被赋值（`≠ none`）的坐标个数。 -/
def usedVars (ρ : Fin k → Option Bool) : ℕ :=
  (Finset.univ.filter (fun i => ρ i ≠ none)).card

/-- **存活变量数**：还没被赋值、留给下一轮的坐标个数。 -/
def aliveVars (ρ : Fin k → Option Bool) : ℕ := k - usedVars ρ

theorem usedVars_le (ρ : Fin k → Option Bool) : usedVars ρ ≤ k := by
  unfold usedVars
  calc (Finset.univ.filter (fun i => ρ i ≠ none)).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

/-- 已用 + 存活 = 总坐标数。 -/
theorem usedVars_add_aliveVars (ρ : Fin k → Option Bool) :
    usedVars ρ + aliveVars ρ = k := by
  unfold aliveVars
  exact Nat.add_sub_of_le (usedVars_le ρ)

/-- 已用变量数写成逐坐标指示函数之和（做期望用）。 -/
theorem usedVars_eq_sum (ρ : Fin k → Option Bool) :
    (usedVars ρ : ℚ) = ∑ i : Fin k, (if ρ i ≠ none then (1 : ℚ) else 0) := by
  unfold usedVars
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  simp

/-! ## §2 单步预算下界（确定性）：压窄一个宽项至少要赋值 `宽度 - 阈值` 个坐标 -/

/-- 项 `T` 的支撑集里被赋值的坐标个数。 -/
def assignedIn (ρ : Fin k → Option Bool) (T : Term k) : ℕ :=
  (T.supp.filter (fun i => ρ i ≠ none)).card

/-- 残余宽度 + 支撑内已赋值数 = 原宽度。 -/
theorem residWidth_add_assignedIn (ρ : Fin k → Option Bool) (T : Term k) :
    residWidth ρ T + assignedIn ρ T = T.width := by
  unfold residWidth assignedIn Term.width
  simpa using Finset.card_filter_add_card_filter_not
    (s := T.supp) (p := fun i => ρ i = none)

/-- 支撑内已赋值数不超过全局已用变量数。 -/
theorem assignedIn_le_usedVars (ρ : Fin k → Option Bool) (T : Term k) :
    assignedIn ρ T ≤ usedVars ρ := by
  unfold assignedIn usedVars
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩

/-- **单步预算下界**：若限制 `ρ` 把 `d` 在阈值 `t` 下全部压窄（`residWide = 0`），
    则对每个项 `T ∈ d`，至少在 `T` 的支撑里赋值了 `T.width - t` 个坐标。
    特别地，`usedVars ρ ≥ T.width - t`。 -/
theorem killing_needs_assignments {d : List (Term k)} {t : ℕ} {ρ : Fin k → Option Bool}
    (h : residWide d t ρ = 0) {T : Term k} (hT : T ∈ d) :
    T.width - t ≤ usedVars ρ := by
  have hres : residWidth ρ T ≤ t := (residWide_eq_zero_iff d t ρ).mp h T hT
  have hsplit := residWidth_add_assignedIn ρ T
  have hle := assignedIn_le_usedVars ρ T
  omega

/-- 具体数字：宽 5 的 `term5`、阈值 `t = 3`，任何压窄它的限制至少用 2 个坐标。 -/
theorem budget_lower_term5 (ρ : Fin 8 → Option Bool)
    (h : residWide [term5] 3 ρ = 0) : 2 ≤ usedVars ρ := by
  have := killing_needs_assignments (k := 8) (d := [term5]) (t := 3) (ρ := ρ) h
    (T := term5) (by simp)
  rw [width_term5] at this
  norm_num at this ⊢
  exact this

/-- 具体数字：宽 4 的 `term4`、阈值 `t = 3`，至少用 1 个坐标。 -/
theorem budget_lower_term4 (ρ : Fin 8 → Option Bool)
    (h : residWide [term4] 3 ρ = 0) : 1 ≤ usedVars ρ := by
  have := killing_needs_assignments (k := 8) (d := [term4]) (t := 3) (ρ := ρ) h
    (T := term4) (by simp)
  rw [width_term4] at this
  norm_num at this ⊢
  exact this

/-! ## §3 单步预算的期望账：`Σ weight · usedVars = k · p` -/

/-- 单坐标「被赋值」的权重和 = `p`（`none` 记 `1-p`，两个 `some` 各记 `p/2`）。 -/
lemma sum_wtp_ne_none (p : ℚ) :
    (∑ o : Option Bool, (if o ≠ none then wtp p o else 0)) = p := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by
    decide]
  simp [wtp, PvsNP.RestrictionBase.wtp]

/-- **期望代价恒等式**：随机限制（每坐标以概率 `p` 赋值）下，
    `usedVars` 的期望恰为 `k · p`。对一切 `p : ℚ` 成立（精确等式）。 -/
theorem expected_usedVars (p : ℚ) :
    (∑ ρ : Fin k → Option Bool, weight p ρ * (usedVars ρ : ℚ)) = k * p := by
  have hterm : ∀ ρ : Fin k → Option Bool,
      weight p ρ * (usedVars ρ : ℚ)
        = ∑ i : Fin k, weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0) := by
    intro ρ
    rw [usedVars_eq_sum, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hfac : ∀ i : Fin k,
      (∑ ρ : Fin k → Option Bool,
          weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0)) = p := by
    intro i
    have hprod : ∀ ρ : Fin k → Option Bool,
        weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0)
          = ∏ j : Fin k,
              (if j = i then (if ρ j ≠ none then wtp p (ρ j) else 0)
                else wtp p (ρ j)) := by
      intro ρ
      by_cases hi : ρ i = none
      · rw [if_neg (fun h => h hi), mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      · rw [if_pos hi, mul_one, weight]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl, if_pos hi]
        · rw [if_neg hj]
    simp_rw [hprod]
    rw [PvsNP.sum_prod_fin (fun (j : Fin k) (o : Option Bool) =>
      if j = i then (if o ≠ none then wtp p o else 0) else wtp p o)]
    have hsingle : ∀ x : Fin k, x ≠ i →
        (∑ o : Option Bool,
            (if x = i then (if o ≠ none then wtp p o else 0) else wtp p o)) = 1 := by
      intro x hx
      rw [Finset.sum_congr rfl (fun o (_ : o ∈ Finset.univ) => by rw [if_neg hx])]
      exact RestrictionBase.sum_wtp p
    rw [Fintype.prod_eq_single i hsingle]
    simpa using sum_wtp_ne_none p
  simp_rw [hfac]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]

/-- **具体数字**：`k = 8, p = 1/2` 时期望代价 = 4。 -/
theorem expected_usedVars_eight :
    (∑ ρ : Fin 8 → Option Bool, weight (1/2) ρ * (usedVars ρ : ℚ)) = 4 := by
  rw [expected_usedVars]
  norm_num

/-! ## §4 逐层压窄：阈值升高的「已杀光」保持 -/

/-- 阈值越大越容易「已杀光」：在较小阈值 `t'` 杀掉，则在较大阈值 `t ≥ t'` 也杀掉。 -/
theorem residWide_zero_antitone {d : List (Term k)} {t t' : ℕ} {ρ : Fin k → Option Bool}
    (htt : t' ≤ t) (h : residWide d t' ρ = 0) : residWide d t ρ = 0 := by
  rw [residWide_eq_zero_iff] at h ⊢
  intro T hT
  exact le_trans (h T hT) htt

/-- 因此对递减阈值序列 `t₀ ≥ t₁ ≥ … ≥ t_m`，在最小阈值 `t_m` 杀掉即整条链都杀掉。 -/
theorem iterated_kill_of_last {d : List (Term k)} {ρ : Fin k → Option Bool}
    {t : List ℕ} {tlast : ℕ}
    (hmono : ∀ s ∈ t, tlast ≤ s) (hlast : residWide d tlast ρ = 0) :
    ∀ s ∈ t, residWide d s ρ = 0 := by
  intro s hs
  exact residWide_zero_antitone (hmono s hs) hlast

/-! ## §5 注：残余宽项的期望（`w = t+1` 的情形，引用旧文件）

`FssResidual.resid_expected_of_width_succ` 已经给出：若 `T.width = t + 1`，则
`Σ_ρ weight p ρ · [t < residWidth ρ T] = (1-p)^(t+1)`。
具体数字（`k = 8, term4, t = 3, p = 1/2`）就是 `FssResidual.resid_expected_four_instance`：
`= 1/16`。一般 `w` 的二项式尾和没有形式化（见文件头缺口 1）。 -/

/-! ## §6 联合预算定理（平均法 + 条件化） -/

/-- 期望残余宽项数：`Σ_ρ weight p ρ · residWide d t ρ`。 -/
def expectedResidWide (p : ℚ) (d : List (Term k)) (t : ℕ) : ℚ :=
  ∑ ρ : Fin k → Option Bool, weight p ρ * (residWide d t ρ : ℚ)

/-- 期望代价：`Σ_ρ weight p ρ · usedVars ρ`（= `k p`，见 `expectedUsed_eq`）。 -/
def expectedUsed (p : ℚ) (k : ℕ) : ℚ :=
  ∑ ρ : Fin k → Option Bool, weight p ρ * (usedVars ρ : ℚ)

/-- 期望代价闭式：`expectedUsed p k = k · p`。 -/
theorem expectedUsed_eq (p : ℚ) (k : ℕ) : expectedUsed p k = k * p :=
  expected_usedVars p

/-- **联合预算定理**：若期望残余宽项数 `E = expectedResidWide p d t < 1`，
    则存在一个限制**同时**做到（a）把 `d` 在阈值 `t` 下全部压窄（残余宽项为 0），
    且（b）代价 `usedVars ρ · (1 - E) ≤ 期望代价`。

    证明：平均法给出「存在 `ρ` 使残余为 0」；在这个事件上条件化，
    用 `E[usedVars · 1_{事件}] ≤ E[usedVars]` 与 `P(事件) ≥ 1 - E` 得
    `usedVars ≤ 期望代价 / (1 - E)`。`1 - E` 这个除法是方法本身的损失。 -/
theorem prob_method_budget (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ)
    (hE : expectedResidWide p d t < 1) :
    ∃ ρ : Fin k → Option Bool, residWide d t ρ = 0
      ∧ (usedVars ρ : ℚ) * (1 - expectedResidWide p d t) ≤ expectedUsed p k := by
  classical
  set W : (Fin k → Option Bool) → ℚ := fun ρ => weight p ρ with hW
  set X : (Fin k → Option Bool) → ℚ := fun ρ => (residWide d t ρ : ℚ) with hX
  set U : (Fin k → Option Bool) → ℚ := fun ρ => (usedVars ρ : ℚ) with hU
  set G : Finset (Fin k → Option Bool) :=
    Finset.univ.filter (fun ρ => residWide d t ρ = 0) with hG
  set C : Finset (Fin k → Option Bool) :=
    Finset.univ.filter (fun ρ => ¬ residWide d t ρ = 0) with hC
  have hWnn : ∀ ρ, 0 ≤ W ρ := fun ρ => weight_nonneg hp0 hp1 ρ
  have hXnn : ∀ ρ, 0 ≤ X ρ := fun ρ => by
    simp only [hX]
    exact Nat.cast_nonneg _
  have hUnn : ∀ ρ, 0 ≤ U ρ := fun ρ => by
    simp only [hU]
    exact Nat.cast_nonneg _
  have hWsum : (∑ ρ, W ρ) = 1 := by
    simp only [hW]
    exact weight_sum_one p k
  -- (1) 平均法：存在残余全灭的限制
  have hex : ∃ ρ, residWide d t ρ = 0 := by
    by_contra hcon
    have hlt : ∀ ρ, (1 : ℚ) ≤ X ρ := by
      intro ρ
      have hne : residWide d t ρ ≠ 0 := fun h0 => hcon ⟨ρ, h0⟩
      have h1 : 1 ≤ residWide d t ρ := Nat.one_le_iff_ne_zero.mpr hne
      simp only [hX]
      exact_mod_cast h1
    have hge : (1 : ℚ) ≤ expectedResidWide p d t := by
      rw [show expectedResidWide p d t = ∑ ρ, W ρ * X ρ from by
        simp [expectedResidWide, hW, hX]]
      rw [← hWsum]
      exact Finset.sum_le_sum (fun ρ _ => le_mul_of_one_le_right (hWnn ρ) (hlt ρ))
    linarith
  -- (2) 事件的权重下界：P(残余=0) ≥ 1 - E
  have hsplitW : (∑ ρ ∈ G, W ρ) + (∑ ρ ∈ C, W ρ) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin k → Option Bool)))
      (p := fun ρ => residWide d t ρ = 0) (f := fun ρ => W ρ)
    rw [← hWsum]
    simpa [hG, hC] using h
  have hEge : (∑ ρ ∈ C, W ρ) ≤ expectedResidWide p d t := by
    rw [show expectedResidWide p d t = ∑ ρ, W ρ * X ρ from by
      simp [expectedResidWide, hW, hX]]
    have hsplitX : (∑ ρ : Fin k → Option Bool, W ρ * X ρ)
        = (∑ ρ ∈ G, W ρ * X ρ) + (∑ ρ ∈ C, W ρ * X ρ) := by
      have h := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin k → Option Bool)))
        (p := fun ρ => residWide d t ρ = 0) (f := fun ρ => W ρ * X ρ)
      simpa [hG, hC] using h.symm
    rw [hsplitX]
    calc (∑ ρ ∈ C, W ρ) ≤ (∑ ρ ∈ C, W ρ * X ρ) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          have hρ' : ρ ∈ Finset.univ.filter (fun ρ => ¬ residWide d t ρ = 0) := by
            simpa [hC] using hρ
          have hne : residWide d t ρ ≠ 0 := (Finset.mem_filter.mp hρ').2
          have h1 : 1 ≤ residWide d t ρ := Nat.one_le_iff_ne_zero.mpr hne
          have h1q : (1 : ℚ) ≤ X ρ := by
            simp only [hX]
            exact_mod_cast h1
          exact le_mul_of_one_le_right (hWnn ρ) h1q
      _ ≤ (∑ ρ ∈ G, W ρ * X ρ) + (∑ ρ ∈ C, W ρ * X ρ) :=
          le_add_of_nonneg_left
            (Finset.sum_nonneg (fun ρ _ => mul_nonneg (hWnn ρ) (hXnn ρ)))
  have hPG_ge : 1 - expectedResidWide p d t ≤ ∑ ρ ∈ G, W ρ := by linarith
  -- (3) 在事件上条件化：取事件中代价最低的 ρ
  have hPGpos : 0 < ∑ ρ ∈ G, W ρ := by linarith
  obtain ⟨ρ₁, hρ₁G, hWρ₁⟩ : ∃ ρ ∈ G, 0 < W ρ := by
    by_contra h
    have hle : (∑ ρ ∈ G, W ρ) ≤ 0 := by
      apply Finset.sum_nonpos
      intro ρ hρ
      exact le_of_not_gt (fun hpos => h ⟨ρ, hρ, hpos⟩)
    linarith
  have hSle : (∑ ρ ∈ G, W ρ * U ρ) ≤ expectedUsed p k := by
    rw [show expectedUsed p k = ∑ ρ, W ρ * U ρ from by
      simp [expectedUsed, hW, hU]]
    calc (∑ ρ ∈ G, W ρ * U ρ) ≤ ∑ ρ : Fin k → Option Bool, W ρ * U ρ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x _
            exact Finset.mem_univ x
          · intro ρ _ _
            exact mul_nonneg (hWnn ρ) (hUnn ρ)
      _ = _ := rfl
  by_contra hno
  have hlt : ∀ ρ, residWide d t ρ = 0 →
      expectedUsed p k < U ρ * (1 - expectedResidWide p d t) := by
    intro ρ hρ
    by_contra hle
    exact hno ⟨ρ, hρ, not_lt.mp hle⟩
  have hstrict : (∑ ρ ∈ G, W ρ * expectedUsed p k)
      < (∑ ρ ∈ G, W ρ * (U ρ * (1 - expectedResidWide p d t))) := by
    apply Finset.sum_lt_sum
    · intro ρ hρ
      have hzero : residWide d t ρ = 0 :=
        (Finset.mem_filter.mp (by simpa [hG] using hρ)).2
      exact mul_le_mul_of_nonneg_left (le_of_lt (hlt ρ hzero)) (hWnn ρ)
    · refine ⟨ρ₁, by simpa [hG] using hρ₁G, ?_⟩
      have hzero : residWide d t ρ₁ = 0 :=
        (Finset.mem_filter.mp (by simpa [hG] using hρ₁G)).2
      exact mul_lt_mul_of_pos_left (hlt ρ₁ hzero) hWρ₁
  have hS1 : (∑ ρ ∈ G, W ρ * (U ρ * (1 - expectedResidWide p d t)))
      = (∑ ρ ∈ G, W ρ * U ρ) * (1 - expectedResidWide p d t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun ρ _ => by ring)
  have hS2 : (∑ ρ ∈ G, W ρ * expectedUsed p k)
      = (∑ ρ ∈ G, W ρ) * expectedUsed p k := by
    rw [Finset.sum_mul]
  rw [hS1, hS2] at hstrict
  have hKnn : 0 ≤ expectedUsed p k := by
    rw [expectedUsed_eq]
    exact mul_nonneg (Nat.cast_nonneg k) hp0
  have h1mE : 0 ≤ 1 - expectedResidWide p d t := by linarith
  have hS1le : (∑ ρ ∈ G, W ρ * U ρ) * (1 - expectedResidWide p d t)
      ≤ expectedUsed p k * (1 - expectedResidWide p d t) :=
    mul_le_mul_of_nonneg_right hSle h1mE
  have hS2ge : expectedUsed p k * (1 - expectedResidWide p d t)
      ≤ (∑ ρ ∈ G, W ρ) * expectedUsed p k := by
    rw [mul_comm (∑ ρ ∈ G, W ρ) (expectedUsed p k)]
    exact mul_le_mul_of_nonneg_left hPG_ge hKnn
  linarith

/-! ## §7 具体实例：`k = 8`、`d = [term4]`、`t = 3`、`p = 1/2` -/

/-- 单元列表的残余宽项数就是指示函数。 -/
lemma residWide_singleton_cast (T : Term k) (t : ℕ) (ρ : Fin k → Option Bool) :
    (residWide [T] t ρ : ℚ) = (if t < residWidth ρ T then (1 : ℚ) else 0) := by
  unfold residWide
  rw [List.filter_singleton]
  by_cases h : t < residWidth ρ T
  · rw [if_pos h]
    cases hb : decide (t < residWidth ρ T) with
    | false => exact absurd h (of_decide_eq_false hb)
    | true => simp [hb]
  · rw [if_neg h]
    cases hb : decide (t < residWidth ρ T) with
    | true => exact absurd (of_decide_eq_true hb) h
    | false => simp [hb]

/-- 具体：`d = [term4]`、`t = 3`、`p = 1/2` 的期望残余宽项数 `= 1/16`。 -/
theorem expectedResidWide_term4 :
    expectedResidWide (1/2) [term4] 3 = 1/16 := by
  unfold expectedResidWide
  simp_rw [residWide_singleton_cast]
  exact resid_expected_four_instance

/-- **具体联合预算结论**：`k = 8`、`d = [term4]`、`t = 3`、`p = 1/2` 时，
    存在限制把所有（这里只有一个）残余宽项杀光，且只用了 ≤ 4 个坐标
    （全赋值要 8 个；确定性地只杀一个宽 4 项其实 1 个就够——见 §2 的下界，
    所以这条结论的价值在**一般定理**与代价记账，而不在这个实例本身）。 -/
theorem budget_method_term4 :
    ∃ ρ : Fin 8 → Option Bool, residWide [term4] 3 ρ = 0 ∧ usedVars ρ ≤ 4 := by
  have hE : expectedResidWide (1/2) [term4] 3 < 1 := by
    rw [expectedResidWide_term4]
    norm_num
  obtain ⟨ρ, hwid, hbud⟩ := prob_method_budget (p := 1/2) (by norm_num) (by norm_num)
    [term4] 3 hE
  refine ⟨ρ, hwid, ?_⟩
  rw [expectedResidWide_term4] at hbud
  have hK : expectedUsed (1/2) 8 = 4 := by
    rw [expectedUsed_eq]
    norm_num
  rw [hK] at hbud
  have h15 : (usedVars ρ : ℚ) * 15 ≤ 64 := by nlinarith [hbud]
  have hnat : usedVars ρ * 15 ≤ 64 := by exact_mod_cast h15
  omega

end PvsNP.IteratedShrink
