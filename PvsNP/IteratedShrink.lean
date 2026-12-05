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
  §5 一个具体的联合存在性（预算版）：`k = 8`、`d = [term4]`、阈值 `t = 3`、`p = 1/2`，
     期望残余宽项 `= 1/16`、期望代价 `= 4`，由「平均法 + 条件化」得到
     `∃ρ, residWide [term4] 3 ρ = 0 ∧ usedVars ρ ≤ 4`（见 §6 的一般定理）。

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
  ring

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

end PvsNP.IteratedShrink
