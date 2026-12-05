/-
  PvsNP/FssResidual.lean — 修补 FSS「严格存活 ≠ 残余宽度」的核心缺陷

  ## 缺陷回放（已由空真体检定位，主控已复核）
  旧 `FssAssembly.fss_step` 的结论是 `wideCount d t ρ = 0`，而
    `wideCount d t ρ = #{宽项 T | strictAliveB ρ T}`
  只统计**支撑集一个坐标都没被赋值**（`strictAliveB`）的宽项。
  所以 `wideCount = 0` 只保证「没有被原样保留的宽项」，
  **不保证**「残余宽度 ≤ t」：一个原宽 `w` 的项只要还有 `> t` 个坐标没被钉死，
  它残余下来依然宽，却因为哪怕一个坐标被赋值而**不算**进 `wideCount`。

  ## 本文件给出的正确口径
  * §1 `residWidth ρ T = (T.supp.filter (fun i => ρ i = none)).card`
       —— 残余宽度 = 支撑集里**没被赋值**的坐标个数。
  * §2 `residWide d t ρ = (d.filter (fun T => decide (t < residWidth ρ T))).length`
       —— 残余仍宽（残余宽度 `> t`）的项数。注意这里用的正是**残余宽度**，不是原宽度。
  * §3 基本事实：`residWidth ≤ T.width`；`residWidth = T.width ⟺ strictAliveB`；
       `residWide = 0 ⟺ ∀ T∈d, residWidth ρ T ≤ t`。
  * §4 **关键落差（机检反例）**：`demoCW` 下 `wideCount = 0` 但 `residWide = 1`。
       即 `fss_step` 的结论**严格弱于**残余口径。（一般地 `aliveCount ≤ residWide`。）
  * §5 存在性：`residWide d t ρ = 0` 的**无条件**解 = 把全部坐标都赋值
       （`residWide_eq_zero_of_all_assigned` / `residWide_exists_trivial`）；
       更一般地「所有项本来就窄（宽度 ≤ t）」时随便什么 ρ 都行。
       ⇒ **单纯的「∃ρ 使残余宽项全灭」不需要任何条件**，这是恒真的；
         真正非平凡的是「用**尽量少的赋值**做到」——见 §6 的诚实缺口。
  * §6 期望：对原宽 `w` 的项，残余宽度 `= Bin(w, 1-p)`（各坐标独立以概率 `p` 被赋值）。
       残余仍宽 ⇔ 至少 `w-t` 个坐标**没**被赋值 ⇔ 至多 `w-t-1` 个被赋值，故
         `P(残余宽) = Σ_{j=0}^{w-t-1} C(w,j) p^j (1-p)^{w-j}`
                      `≤ C(w,t+1) · (1-p)^{t+1}`（并集界：某 `t+1` 元子集全没被赋值）。
       当 `w = t+1` 时恰为 `(1-p)^{t+1}`（= 旧的严格存活概率）。
       机检数值（`n=8, w=4, t=3, p=1/2`）：
         `resid_expected_four_instance : Σ_ρ weight·[3<residWidth ρ term4] = 1/16`。
       ⚠️ 任务书草稿里 `p^(w-t)` / `(1-p)^(w-t)` 的写法**是错的**：对 `w=4,t=3`
          它们给出 `1/2`，而正确值是 `(1/2)^4 = 1/16`（残余宽 ⇔ 4 个坐标全没赋值）。

  ## 诚实缺口（未闭合）
  期望 `E[#残余宽项] < 1` 确实能给出「存在某个 ρ 使残余宽项全灭」（平均值法），
  但因为「全赋值」已无条件做到，这条期望界**只有在加了『赋值预算 / 残余变量下界』
  约束时才有意义**；而逐层「压窄」还需要每一轮的**残余宽度下降量**与**赋值代价**同步记账，
  本文件只把「残余宽度」这个口径与一步期望界立正，**没有**证明预算版的 FSS 迭代。
  期望界本身也只在 `w = t+1` 与具体实例上机检，一般 `w` 的二项式上界未形式化。

  零 sorry / admit / 新 axiom；不用 native_decide；无 #eval；只新建本文件。
-/

import PvsNP.FssAssembly

namespace PvsNP.FssResidual

open Finset
open PvsNP.SurvivalUnionBound
open PvsNP.RestrictionExpectation
open PvsNP.KillWideTerms
open PvsNP.FssAssembly

set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## §1 残余宽度：支撑集里没被赋值的坐标数 -/

/-- **残余宽度**：限制 `ρ` 下，项 `T` 的支撑集里仍取 `none`（未被赋值）的坐标个数。 -/
def residWidth (ρ : Fin k → Option Bool) (T : Term k) : ℕ :=
  (T.supp.filter (fun i => ρ i = none)).card

/-- 残余宽度不超过原宽度（过滤只会变小）。 -/
theorem residWidth_le_width (ρ : Fin k → Option Bool) (T : Term k) :
    residWidth ρ T ≤ T.width := by
  show (T.supp.filter (fun i => ρ i = none)).card ≤ T.supp.card
  exact Finset.card_filter_le _ _

/-- 残余宽度取到最大值（= 原宽度）⟺ 支撑集里**没有**任何坐标被赋值 ⟺ 严格存活。 -/
theorem residWidth_eq_width_iff (ρ : Fin k → Option Bool) (T : Term k) :
    residWidth ρ T = T.width ↔ ∀ i ∈ T.supp, ρ i = none := by
  show (T.supp.filter (fun i => ρ i = none)).card = T.supp.card ↔ _
  constructor
  · intro h
    have hsub : T.supp.filter (fun i => ρ i = none) ⊆ T.supp :=
      Finset.filter_subset _ _
    have heq : T.supp.filter (fun i => ρ i = none) = T.supp :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm)
    exact Finset.filter_eq_self.mp heq
  · intro h
    rw [Finset.filter_eq_self.mpr h]

/-- 严格存活 ⇒ 残余宽度 = 原宽度（旧口径是残余口径的**极端情形**）。 -/
theorem strictAlive_imp_residWidth_eq (ρ : Fin k → Option Bool) (T : Term k)
    (h : strictAliveB ρ T = true) : residWidth ρ T = T.width :=
  (residWidth_eq_width_iff ρ T).mpr ((strictAliveB_iff ρ T).mp h)

/-- 支撑集全部被赋值 ⇒ 残余宽度 = 0。 -/
theorem residWidth_eq_zero_of_assigned (ρ : Fin k → Option Bool) (T : Term k)
    (h : ∀ i ∈ T.supp, ρ i ≠ none) : residWidth ρ T = 0 := by
  show (T.supp.filter (fun i => ρ i = none)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  exact h i hi

/-! ## §2 残余宽项计数：用**残余宽度**判宽 -/

/-- **残余宽项数**：`d` 中限制后残余宽度仍 `> t` 的项的个数。
    （口径注意：判宽用的是 `residWidth ρ T`，不是原宽度 `T.width`。） -/
def residWide (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) : ℕ :=
  (d.filter (fun T => decide (t < residWidth ρ T))).length

/-- `residWide = 0` ⟺ 每一项的残余宽度都 `≤ t`（这才是「宽度真被压到阈值下」）。 -/
theorem residWide_eq_zero_iff (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) :
    residWide d t ρ = 0 ↔ ∀ T ∈ d, residWidth ρ T ≤ t := by
  show (d.filter (fun T => decide (t < residWidth ρ T))).length = 0 ↔ _
  constructor
  · intro h T hT
    have hnil : d.filter (fun T => decide (t < residWidth ρ T)) = [] :=
      List.eq_nil_of_length_eq_zero h
    have hne := List.filter_eq_nil_iff.mp hnil T hT
    have hnq : ¬ (t < residWidth ρ T) := by
      intro hlt
      exact hne (decide_eq_true_iff.mpr hlt)
    exact Nat.le_of_not_lt hnq
  · intro h
    have hnil : d.filter (fun T => decide (t < residWidth ρ T)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro T hT hd
      exact (Nat.not_lt.mpr (h T hT)) (of_decide_eq_true hd)
    rw [hnil]
    rfl

/-! ## §3 旧口径是新口径的一个（真）子集：`aliveCount ≤ residWide`

严格存活且原宽 `> t` 的项，其残余宽度 `= 原宽 > t`，必然也是残余宽项。 -/

/-- 逐步：`aliveCount`（旧口径）≤ `residWide`（新口径）。 -/
theorem aliveCount_le_residWide (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) :
    aliveCount d t ρ ≤ residWide d t ρ := by
  unfold aliveCount residWide badTerms
  rw [List.filter_filter]
  rw [← List.countP_eq_length_filter
        (p := fun T => decide (t < T.width) && strictAliveB ρ T) (l := d)]
  rw [← List.countP_eq_length_filter
        (p := fun T => decide (t < residWidth ρ T)) (l := d)]
  apply List.countP_mono_left
  intro T _ hT
  rw [Bool.and_eq_true] at hT
  obtain ⟨hP, hS⟩ := hT
  have hlt : t < T.width := of_decide_eq_true hP
  have hres : residWidth ρ T = T.width := strictAlive_imp_residWidth_eq ρ T hS
  rw [hres]
  exact decide_eq_true hlt

/-- ℚ 版：`wideCount ≤ residWide`。 -/
theorem wideCount_le_residWide (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) :
    wideCount d t ρ ≤ (residWide d t ρ : ℚ) := by
  rw [wideCount_eq_aliveCount]
  exact_mod_cast aliveCount_le_residWide d t ρ

/-! ## §4 机检反例：`wideCount = 0` 但 `residWide = 1`

`term5` 宽 5（支撑 `{0,1,2,3,4}`），阈值 `t = 3`。
`demoCW` 只把坐标 `0` 赋值，其余留空 ⇒ 残余宽度 `= 4 > 3`，仍有 1 个残余宽项；
但因为坐标 `0` 被赋值，`strictAliveB = false`，旧口径数出来是 `0`。
这**直接证明** `fss_step` 的结论（`wideCount = 0`）严格弱于残余口径。 -/

/-- 只赋值坐标 `0`（赋成 `some false`），其余留 `none`。 -/
def demoCW : Fin 8 → Option Bool := fun i => if i = 0 then some false else none

/-- 旧口径：宽项 **没有**被原样保留 ⇒ `wideCount = 0`。 -/
theorem demo_wideCount_zero : wideCount [term5] 3 demoCW = 0 := by
  rw [wideCount_eq_aliveCount, Nat.cast_eq_zero]
  decide

/-- 新口径：残余宽度 `= 4 > 3` ⇒ `residWide = 1`。`fss_step` 会在这里误报「已杀光」。 -/
theorem demo_residWide_one : residWide [term5] 3 demoCW = 1 := by
  decide

/-- 把两者并排：存在 `d, t, ρ` 使 `wideCount = 0 ∧ residWide ≠ 0`。 -/
theorem fss_step_insufficient :
    ∃ (d : List (Term 8)) (t : ℕ) (ρ : Fin 8 → Option Bool),
      wideCount d t ρ = 0 ∧ residWide d t ρ ≠ 0 :=
  ⟨[term5], 3, demoCW, demo_wideCount_zero, by rw [demo_residWide_one]; norm_num⟩

/-! ## §5 存在性：无条件可解（全赋值），以及「本来就窄」的干净底座 -/

/-- 全赋值（每个坐标都是 `some _`）⇒ 残余宽度处处为 0 ⇒ `residWide = 0`。 -/
theorem residWide_eq_zero_of_all_assigned (d : List (Term k)) (t : ℕ)
    (ρ : Fin k → Option Bool) (h : ∀ i, ρ i ≠ none) : residWide d t ρ = 0 := by
  rw [residWide_eq_zero_iff]
  intro T _
  rw [residWidth_eq_zero_of_assigned ρ T (fun i _ => h i)]
  exact Nat.zero_le t

/-- **无条件存在**：`∃ρ, residWide d t ρ = 0` **不需要任何条件**（取全赋值即可）。
    正因如此，单看「残余宽项全灭」是恒真的——真正非平凡的是它的**代价**。 -/
theorem residWide_exists_trivial (d : List (Term k)) (t : ℕ) :
    ∃ ρ : Fin k → Option Bool, residWide d t ρ = 0 :=
  ⟨fun _ => some false, residWide_eq_zero_of_all_assigned d t _ (fun _ => by simp)⟩

/-- 「本来就窄」：若 `d` 里每一项原宽都已 `≤ t`，则任何 `ρ`（包括全留空）都让残余不宽。 -/
theorem residWide_eq_zero_of_narrow (d : List (Term k)) (t : ℕ)
    (h : ∀ T ∈ d, T.width ≤ t) (ρ : Fin k → Option Bool) : residWide d t ρ = 0 := by
  rw [residWide_eq_zero_iff]
  intro T hT
  exact le_trans (residWidth_le_width ρ T) (h T hT)

/-! ## §6 期望界：残余宽的概率（`w = t+1` 的干净情形 + 具体实例）

一般式（见文件头）：`P(残余宽) = Σ_{j=0}^{w-t-1} C(w,j) p^j (1-p)^{w-j} ≤ C(w,t+1)(1-p)^{t+1}`。
下面在 `w = t+1`（此时残余宽 ⟺ 严格存活）把它**机检**成等式，并对
`n=8, w=4, t=3, p=1/2` 算出 `= 1/16`。 -/

/-- `w = t+1` 时：「残余仍宽」⟺「严格存活」（残余要 `> t` 就必须一点没被赋值）。 -/
theorem resid_wide_iff_strictAlive_of_width (ρ : Fin k → Option Bool) (T : Term k) {t : ℕ}
    (h : T.width = t + 1) :
    (t < residWidth ρ T) ↔ strictAliveB ρ T = true := by
  have hle : residWidth ρ T ≤ t + 1 := by rw [← h]; exact residWidth_le_width ρ T
  rw [strictAliveB_iff, ← residWidth_eq_width_iff ρ T, h]
  constructor <;> intro hr <;> omega

/-- `w = t+1` 时单项「残余宽」的期望权重 `= (1-p)^{t+1} = (1-p)^w`。 -/
theorem resid_expected_of_width_succ (p : ℚ) (T : Term k) {t : ℕ} (h : T.width = t + 1) :
    (∑ ρ : Fin k → Option Bool,
        weight p ρ * (if t < residWidth ρ T then (1 : ℚ) else 0))
      = (1 - p) ^ T.width := by
  have hc : ∀ ρ : Fin k → Option Bool,
      (if t < residWidth ρ T then (1 : ℚ) else 0)
        = (if strictAliveB ρ T = true then (1 : ℚ) else 0) := by
    intro ρ
    by_cases hp : t < residWidth ρ T
    · have hs : strictAliveB ρ T = true := (resid_wide_iff_strictAlive_of_width ρ T h).mp hp
      rw [if_pos hp, if_pos hs]
    · have hs : ¬ (strictAliveB ρ T = true) :=
        fun hc => hp ((resid_wide_iff_strictAlive_of_width ρ T h).mpr hc)
      rw [if_neg hp, if_neg hs]
  simp_rw [hc]
  exact sum_weight_ite_one p T

/-- **数值实例**（`n=8, w=4, t=3, p=1/2`）：残余宽项的期望数 `= (1/2)^4 = 1/16`。
    ⚠️ 不是任务书草稿里的 `p^(w-t) = 1/2` 或 `(1-p)^(w-t) = 1/2`。 -/
theorem resid_expected_four_instance :
    (∑ ρ : Fin 8 → Option Bool,
        weight (1/2) ρ * (if 3 < residWidth ρ term4 then (1 : ℚ) else 0))
      = 1 / 16 := by
  have h : term4.width = 3 + 1 := by rw [width_term4]
  rw [resid_expected_of_width_succ (1/2) term4 h, width_term4]
  norm_num

end PvsNP.FssResidual
