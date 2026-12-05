/-
  PvsNP/SwitchingInstance.lean — switching lemma 的**有限实例验证**（**不是证明**）

  ⚠️ 这个文件不证明 switching lemma。它把「switching lemma 在某一组具体小参数下成立」
  变成一条**可机检的有限命题**，并给出精确数字。它能被机器验证，但它只是引理结论的
  一个**样本**，不是引理本身。

  做法：`n = 3` 个变量，项宽上限 `s = 2`，阈值 `t`，`p = 1/20`（有理数）。
  限制 `ρ : Fin 3 → Option Bool` 每个坐标三态（不赋值 / 赋 0 / 赋 1）⇒ 共 `3^3 = 27` 个。
  项 `T : Term 3`（复用 `SurvivalUnionBound.Term`）。
  * `resWidth ρ T` = 支撑集里**未被赋值**的坐标数 = 限制后该项的**残余宽度**；
  * 坏事件 = 某个**存活**项（没有文字被证伪）的残余宽度 `> t`；
  * `badCount` = 坏限制的**个数**（等权计数，不按 p 加权）。

  ## 三条结论（都在本文件里机检）

  1. `instance_ok`：题面要求的实例 `s = 2, t = 2, p = 1/20`（右边 `(5·(1/20)·2)^2 = 1/4`）。
     **成立，但是退化的**：残余宽度 ≤ 原宽度 ≤ 2 = t，坏事件**不可能发生**，
     所以坏计数恒为 `0`（`badCount_eq_zero_of_width_le`）。`0 ≤ 1/4` 是真的，但没信息量。
  2. `instance_ok_nonvacuous`：把 `t` 降到 `1`（右边 `(5·(1/20)·2)^1 = 1/2`）。
     这是**非退化**的，而且对 `Fin 3` 上**任意** DNF（连宽度限制都不要）都成立：
     最坏坏计数 `7`（`badCount_three_one_le`），即 `7/27 ≈ 0.2593 ≤ 1/2`。
     `7` 由「12 个宽 2 项全取」的 DNF 取到（`#eval` 见 §4）。
  3. `weight_form_fails_at_t1`：**按概率（`1-p` / `p/2` 权重）加权**的同一结论在
     `p = 1/20, t = 1` 下**不成立**。单个宽 2 项 `x₀ ∧ x₁` 的坏权重
     `= (19/20)^2 = 361/400 ≈ 0.9025 > 1/2`。
     原因：本仓库口径里 `p` 是「**赋值**概率」，`p = 1/20` 意味着 95% 的坐标**不动**，
     宽项几乎必然整条存活；教科书（Arora–Barak 的 `R_p`）口径相反，`p` 是「**保留自由**」
     概率。所以计数版能过、加权版过不了 —— 这是参数口径问题，不是证明漏洞。

  零 `sorry` / `admit` / 新 `axiom`；不用 `native_decide`。
-/

import PvsNP.SurvivalUnionBound

namespace PvsNP.SwitchingInstance

open PvsNP.SurvivalUnionBound
open Finset

set_option linter.unusedVariables false

/-! ## §1 参数与定义 -/

/-- 变量个数。 -/
def nVars : ℕ := 3

/-- 项宽上限 `s`。 -/
def sMax : ℕ := 2

/-- 深度阈值 `t`（题面实例）。 -/
def tDepth : ℕ := 2

/-- 保留（赋值）概率 `p`，有理数。 -/
def pKeep : ℚ := 1 / 20

/-- 限制下项的**残余宽度**：支撑集里还没被赋值的坐标个数。 -/
def resWidth {k : ℕ} (ρ : Fin k → Option Bool) (T : Term k) : ℕ :=
  (T.supp.filter (fun i => ρ i = none)).card

/-- 坏事件（可计算版）：存在一个残余宽度 `> t` 的**存活**项。 -/
def badB {k : ℕ} (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) : Bool :=
  d.any (fun T => decide (t < resWidth ρ T) && survivesB ρ T)

/-- 坏限制的**个数**（等权计数）。 -/
def badCount (k : ℕ) (d : List (Term k)) (t : ℕ) : ℕ :=
  ((univ : Finset (Fin k → Option Bool)).filter (fun ρ => badB d t ρ = true)).card

/-- 限制总数 `= 3^k`（每个坐标三态）。 -/
def restrictionCount (k : ℕ) : ℕ := (univ : Finset (Fin k → Option Bool)).card

theorem restrictionCount_eq (k : ℕ) : restrictionCount k = 3 ^ k := by
  simp [restrictionCount, Finset.card_univ, Fintype.card_fin,
    Fintype.card_option, Fintype.card_bool]

/-- 加权坏权重（本文件的坏事件，按 `1-p` / `p/2` 概率口径求和）。 -/
def badWeightR (k : ℕ) (p : ℚ) (d : List (Term k)) (t : ℕ) : ℚ :=
  ∑ ρ : Fin k → Option Bool, if badB d t ρ = true then weight p ρ else 0

/-! ## §2 基本不等式：残余宽度 ≤ 原宽度 ≤ 未赋值坐标数 -/

lemma resWidth_le_width {k : ℕ} (ρ : Fin k → Option Bool) (T : Term k) :
    resWidth ρ T ≤ T.width := by
  simp only [resWidth, Term.width]
  exact Finset.card_filter_le _ _

lemma resWidth_le_unassigned {k : ℕ} (ρ : Fin k → Option Bool) (T : Term k) :
    resWidth ρ T ≤ ((univ : Finset (Fin k)).filter (fun i => ρ i = none)).card := by
  simp only [resWidth]
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, hi.2⟩

/-- 坏 ⟹ 未赋值坐标数 `> t`（因为 `resWidth ≤ 未赋值数`）。 -/
lemma bad_imp_unassigned {k : ℕ} {d : List (Term k)} {t : ℕ} {ρ : Fin k → Option Bool}
    (h : badB d t ρ = true) :
    t < ((univ : Finset (Fin k)).filter (fun i => ρ i = none)).card := by
  unfold badB at h
  rw [List.any_eq_true] at h
  obtain ⟨T, _, hh⟩ := h
  rw [Bool.and_eq_true] at hh
  exact lt_of_lt_of_le (of_decide_eq_true hh.1) (resWidth_le_unassigned ρ T)

/-- 坏限制集 ⊆ 「未赋值坐标数 > t」的限制集，故个数被后者控制。 -/
lemma badCount_le_unassigned (k : ℕ) (d : List (Term k)) (t : ℕ) :
    badCount k d t ≤
      ((univ : Finset (Fin k → Option Bool)).filter
        (fun ρ => t < ((univ : Finset (Fin k)).filter (fun i => ρ i = none)).card)).card := by
  simp only [badCount]
  refine Finset.card_le_card ?_
  intro ρ hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨Finset.mem_univ ρ, bad_imp_unassigned hr.2⟩

/-- **退化定理**：若所有项宽 `≤ t`，则坏事件不可能发生，坏计数 `= 0`。 -/
theorem badCount_eq_zero_of_width_le {k : ℕ} (d : List (Term k)) (t : ℕ)
    (h : ∀ T ∈ d, T.width ≤ t) : badCount k d t = 0 := by
  have hempty : ((univ : Finset (Fin k → Option Bool)).filter
      (fun ρ => badB d t ρ = true)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ρ _ hb
    unfold badB at hb
    rw [List.any_eq_true] at hb
    obtain ⟨T, hT, hh⟩ := hb
    rw [Bool.and_eq_true] at hh
    have hlt : t < resWidth ρ T := of_decide_eq_true hh.1
    have h1 : resWidth ρ T ≤ T.width := resWidth_le_width ρ T
    have h2 : T.width ≤ t := h T hT
    omega
  simp [badCount, hempty]

/-- 具体计数：`n = 3` 上「至少 2 个坐标未赋值」的限制恰有 `7` 个。 -/
theorem seven_unassigned_restrictions :
    ((univ : Finset (Fin 3 → Option Bool)).filter
      (fun ρ => 1 < ((univ : Finset (Fin 3)).filter (fun i => ρ i = none)).card)).card
      = 7 := by
  decide

/-- **非退化上界**：`n = 3`、`t = 1` 时，任何 DNF（不限项宽）的坏计数 `≤ 7`。 -/
theorem badCount_three_one_le (d : List (Term 3)) : badCount 3 d 1 ≤ 7 := by
  have h := badCount_le_unassigned 3 d 1
  rw [seven_unassigned_restrictions] at h
  exact h

/-! ## §3 两条 `instance_ok` -/

/-- 题面实例：`n = 3, s = 2, t = 2, p = 1/20`，计数版结论 `坏/27 ≤ 1/4`。
    ⚠️ **成立但退化**：坏计数恒为 0，见文件头。 -/
theorem instance_ok (d : List (Term 3)) (hw : ∀ T ∈ d, T.width ≤ sMax) :
    (badCount 3 d tDepth : ℚ) / (restrictionCount 3 : ℚ) ≤ (5 * pKeep * sMax) ^ tDepth := by
  have hz : badCount 3 d tDepth = 0 :=
    badCount_eq_zero_of_width_le d tDepth (fun T hT => by
      simpa [sMax, tDepth] using hw T hT)
  have hc : (restrictionCount 3 : ℚ) = 27 := by
    rw [restrictionCount_eq]; norm_num
  have hR : (5 * pKeep * sMax : ℚ) ^ tDepth = 1 / 4 := by
    norm_num [pKeep, sMax, tDepth]
  rw [hz, hc, hR]
  norm_num

/-- 非退化实例：`n = 3, s = 2, **t = 1**, p = 1/20`，右边 `(5·(1/20)·2)^1 = 1/2`；
    最坏坏比例 `7/27 ≈ 0.2593`。**这个是真有内容的**（对任意 DNF 都成立）。 -/
theorem instance_ok_nonvacuous (d : List (Term 3)) (hw : ∀ T ∈ d, T.width ≤ sMax) :
    (badCount 3 d 1 : ℚ) / (restrictionCount 3 : ℚ) ≤ (5 * pKeep * sMax) ^ 1 := by
  have h7 : badCount 3 d 1 ≤ 7 := badCount_three_one_le d
  have h7q : (badCount 3 d 1 : ℚ) ≤ 7 := by exact_mod_cast h7
  have hc : (restrictionCount 3 : ℚ) = 27 := by
    rw [restrictionCount_eq]; norm_num
  have hR : (5 * pKeep * sMax : ℚ) ^ 1 = 1 / 2 := by
    norm_num [pKeep, sMax]
  rw [hc, hR]
  linarith

/-! ## §4 具体枚举与非空真检验

手算（`n = 3`，宽 ≤ 2、变量互异的项）：
  * 宽 0（空项，恒真）：`1` 个；
  * 宽 1：`C(3,1) · 2 = 6` 个；
  * 宽 2：`C(3,2) · 2^2 = 12` 个；
  合计 `19` 个候选项 ⇒ DNF（项集去重后）共 `2^19 = 524288` 个；
  限制 `27` 个 ⇒ 全部 (DNF, 限制) 对 `= 14155776` 个。数字由下面 `#eval` 复核。
-/

/-- `n = 3` 的全部坐标。 -/
def idx3 : List (Fin 3) := [0, 1, 2]

/-- 所有 Bool 三元组（8 个）。 -/
def bool3 : List (Fin 3 → Bool) :=
  [[false,false,false],[false,false,true],[false,true,false],[false,true,true],
   [true,false,false],[true,false,true],[true,true,false],[true,true,true]].map
    (fun l => fun i : Fin 3 => l.getD i.val false)

/-- 支撑外取值必须为 `true`（规范形，用来去重）。 -/
def okPol (s : Finset (Fin 3)) (pol : Fin 3 → Bool) : Bool :=
  idx3.all (fun i => if i ∈ s then true else pol i)

/-- 宽 ≤ 2 的全部候选支撑（7 个）。 -/
def subsets3 : List (Finset (Fin 3)) := [{}, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}]

/-- `n = 3` 上所有「宽度 ≤ 2、变量互异」的项（支撑外 `pol` 规范化为 `true`）。 -/
def termCandidates : List (Term 3) :=
  subsets3.flatMap fun s => (bool3.filter (okPol s)).map (fun pol => (⟨s, pol⟩ : Term 3))

/-- 单个宽 2 项 `x₀ ∧ x₁`（`pol` 恒 `true`，即要求两变量都为 `true`）构成的 DNF。 -/
def dnfTwo : List (Term 3) := [{ supp := {0, 1}, pol := fun _ => true }]

-- 候选项个数，期望 19
#eval termCandidates.length
-- DNF 个数（子集数），期望 524288 = 2^19
#eval termCandidates.sublists.length
-- 限制个数，期望 27
#eval restrictionCount 3
-- t = 2（题面参数）：全取 DNF 的坏计数，期望 0（退化）
#eval badCount 3 termCandidates 2
-- t = 1：全取 DNF 的坏计数，期望 7（= 7/27，非退化最坏值）
#eval badCount 3 termCandidates 1
-- 单个宽 2 项在 t = 1 的坏计数，期望 3（3/27 = 1/9）
#eval badCount 3 dnfTwo 1
-- 加权版反例：t = 1 时单个宽 2 项的坏权重，期望 361/400
#eval badWeightR 3 pKeep dnfTwo 1

/-- 「全不赋值」限制（`ρ ≡ none`）的权重 `= (1-p)^3 = (19/20)^3 = 6859/8000`。 -/
theorem weight_all_none : weight pKeep (fun _ : Fin 3 => none) = 6859 / 8000 := by
  simp only [weight]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [wtp, RestrictionBase.wtp, pKeep]

/-- 全不赋值是坏限制（两个文字都没被赋值 ⇒ 残余宽度 2 > 1，项存活）。 -/
theorem bad_all_none : badB dnfTwo 1 (fun _ : Fin 3 => none) = true := by
  simp [badB, dnfTwo, resWidth, survivesB]

/-- **加权（真概率）版结论在 `p = 1/20, t = 1` 下不成立**：
    全不赋值这一条限制的坏权重就 `= (19/20)^3 = 6859/8000 > 1/2 = (5ps)^1`，
    故总坏权重（`#eval` 给出精确值 `361/400`）更大。 -/
theorem weight_form_fails_at_t1 :
    (5 * pKeep * sMax : ℚ) ^ 1 < badWeightR 3 pKeep dnfTwo 1 := by
  have hp0 : (0 : ℚ) ≤ pKeep := by norm_num [pKeep]
  have hp1 : pKeep ≤ 1 := by norm_num [pKeep]
  have hnn : ∀ ρ : Fin 3 → Option Bool,
      0 ≤ (if badB dnfTwo 1 ρ = true then weight pKeep ρ else 0) := by
    intro ρ
    by_cases hb : badB dnfTwo 1 ρ = true
    · rw [if_pos hb]; exact weight_nonneg hp0 hp1 ρ
    · rw [if_neg hb]
  have hle : (if badB dnfTwo 1 (fun _ : Fin 3 => none) = true
        then weight pKeep (fun _ : Fin 3 => none) else 0)
      ≤ badWeightR 3 pKeep dnfTwo 1 := by
    rw [badWeightR]
    exact Finset.single_le_sum (fun ρ _ => hnn ρ) (Finset.mem_univ _)
  rw [if_pos bad_all_none] at hle
  rw [weight_all_none] at hle
  calc (5 * pKeep * sMax : ℚ) ^ 1 = 1 / 2 := by norm_num [pKeep, sMax]
    _ < 6859 / 8000 := by norm_num
    _ ≤ badWeightR 3 pKeep dnfTwo 1 := hle

end PvsNP.SwitchingInstance
