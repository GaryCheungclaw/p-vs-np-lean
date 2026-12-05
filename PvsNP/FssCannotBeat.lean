/-
  PvsNP/FssCannotBeat.lean — 把「这套限制方法压不动」写成判死定理

  ## 背景（依据 `paper/DEPTH3_ASSESSMENT.md` §2 与 §5 判死清单 1–2）
  多步复合的限制在**数学上等于一次重参数化**：把限制看成「每坐标独立、
  以概率 `p` 被赋值（赋 0/1 各 `p/2`），以 `1-p` 留空」的随机变量。
  复合 `m` 轮、每轮概率 `p`，一个坐标最终被赋值的概率是

        q = 1 - (1-p)^m.

  所以「迭代」本身不产生新的自由度：`(残余宽的期望, 已用坐标的期望)` 都只是 `q` 的函数，
  `m` 轮 `p` 与 1 轮 `q` 给出**完全相同**的期望代价。这不是「类似」，是等式。

  ## 本文件机检的东西
  §1 单坐标权重和：`Σ_o [o≠none]·wtp p o = p`、`Σ_o [o=none]·wtp p o = 1-p`。
  §2 复合的逐坐标指示恒等式：`[compose σ ρ i ≠ none]`
       `= [ρ i ≠ none] + [ρ i = none]·[σ i ≠ none]`（按 `ρ i` 分情况，值无关）。
  §3 **两轮 = 一轮**（期望代价，精确等式）：
       `Σ_σ Σ_ρ weight p σ·weight p ρ·usedVars(compose σ ρ) = k·(1-(1-p)^2)`，
       并写成 `two_round_cost_eq_one_round`：等于单轮 `q = 1-(1-p)^2` 的期望代价。
  §4 **一般 m 的递归**：`1-(1-p)^(m+1) = (1-(1-p)^m) + (1-p)^m·p`（再叠一轮 p 的合成律）。
  §5 **宽度 3、t=2 的那一档**：FSS 把残余宽度压到 ≤2 后套 `capacity_le_uncond`，
       得到的指数 `(n-u)/2 - 1` **恒 ≤** `n/2 - 1`（`u = usedVars ≥ 0`），故不改进界。
  §6 **宽度 2、t=1 的那一档**：具体数字（`n=8`、`M=8`、`q=3/4`）机检显示
       预算界 `k·q/(1-E)` 已经 `> k`（超出 `usedVars ≤ k` 的硬上界），即这一步是循环、给不出约束。
  §7 `fss_iterated_no_gain`：把 §3 与 §5 打包成一条「迭代不改进」的判死定理。

  ## 诚实说明
  * 两轮的**全分布**（对任意 `f` 的推送测度等于 `weight q`）未在此形式化；本文件只到
    **期望代价相等**（任务书允许的最强下限），外加逐坐标指示结构与一般 m 的递归。
  * 宽度 2 / t=1 的「循环」在数学上由「存在性阈值」与「预算阈值」两个 `q` 交叉造成，
    无法压成一条干净的单项不等式；§6 只机检其在一个具体参数点上的退化（预算失效），
    一般性在注释里说明，不冒充一般定理。
  * 宽度 3 / t=2 的单调性（§5）是**一般 n、一般 u** 的机检定理，不是逐点数值。

  零 sorry / admit / 新 axiom；不用 native_decide；无 #eval；只新建本文件。
  不改动 `FssResidual` / `IteratedShrink` / `FssAssembly` 的任何已有内容。
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PvsNP.IteratedShrink

namespace PvsNP.FssCannotBeat

open Finset
open PvsNP.SurvivalUnionBound
open PvsNP.FssAssembly
open PvsNP.IteratedShrink

set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## §1 单坐标权重和（`p` 与 `1-p`） -/

/-- 单坐标「被赋值」的权重和 = `p`（`none` 记 `1-p`，两个 `some` 各记 `p/2`）。 -/
lemma sum_wtp_nonNone (p : ℚ) :
    (∑ o : Option Bool, (if o ≠ none then wtp p o else 0)) = p := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by
    decide]
  simp [wtp, PvsNP.RestrictionBase.wtp]

/-- **逐坐标：随机限制下坐标 `i` 被赋值的概率 = `p`**。 -/
lemma sum_weight_assigned (p : ℚ) (i : Fin k) :
    (∑ ρ : Fin k → Option Bool, weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0)) = p := by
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
  simpa using sum_wtp_nonNone p

/-- **逐坐标：随机限制下坐标 `i` 留空的概率 = `1-p`**。 -/
lemma sum_weight_unassigned (p : ℚ) (i : Fin k) :
    (∑ ρ : Fin k → Option Bool, weight p ρ * (if ρ i = none then (1 : ℚ) else 0))
      = 1 - p := by
  have hsplit : (∑ ρ : Fin k → Option Bool, weight p ρ * (if ρ i = none then (1 : ℚ) else 0))
      = (∑ ρ : Fin k → Option Bool, weight p ρ)
        - (∑ ρ : Fin k → Option Bool,
            weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    have hc : (if ρ i = none then (1 : ℚ) else 0)
        = 1 - (if ρ i ≠ none then (1 : ℚ) else 0) := by
      by_cases h : ρ i = none
      · rw [if_pos h]
        have hne : ¬ (ρ i ≠ none) := by rw [h]; simp
        rw [if_neg hne]; ring
      · rw [if_neg h, if_pos h]; ring
    rw [hc]; ring
  rw [hsplit, weight_sum_one p k, sum_weight_assigned p i]
  ring

/-! ## §2 复合的逐坐标指示恒等式 -/

/-- `compose σ ρ` 在坐标 `i` 处被赋值 ⟺ `ρ` 在该处赋值，或 `ρ` 留空而 `σ` 赋值。
    值无关：只记录「是否被赋值」。 -/
lemma indicator_compose (σ ρ : Fin k → Option Bool) (i : Fin k) :
    (if compose σ ρ i ≠ none then (1 : ℚ) else 0)
      = (if ρ i ≠ none then (1 : ℚ) else 0)
        + (if ρ i = none then (1 : ℚ) else 0) * (if σ i ≠ none then (1 : ℚ) else 0) := by
  by_cases h : ρ i = none
  · have hcomp : compose σ ρ i = σ i := by simp [compose, h]
    rw [hcomp, h]
    simp
  · obtain ⟨b, hb⟩ : ∃ b, ρ i = some b := by
      cases hh : ρ i with
      | none => exact absurd hh h
      | some b => exact ⟨b, hh⟩
    have hcomp : compose σ ρ i = some b := by simp [compose, hb]
    rw [hcomp, hb]
    simp

/-! ## §3 两轮 `p` 的期望代价 = 单轮 `q = 1-(1-p)^2` 的期望代价 -/

/-- 一般的「双求和可分离」：`Σ_σ Σ_ρ f σ · g ρ = (Σ_σ f σ)·(Σ_ρ g ρ)`。 -/
lemma sum_sum_mul_factor {n : ℕ} (f g : (Fin n → Option Bool) → ℚ) :
    (∑ σ : Fin n → Option Bool, ∑ ρ : Fin n → Option Bool, f σ * g ρ)
      = (∑ σ : Fin n → Option Bool, f σ) * (∑ ρ : Fin n → Option Bool, g ρ) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]

/-- 逐坐标的「两轮赋值指示」的期望 = `p + (1-p)·p = 1-(1-p)^2`。 -/
lemma double_sum_assigned (p : ℚ) (i : Fin k) :
    (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
        weight p σ * weight p ρ * (if compose σ ρ i ≠ none then (1 : ℚ) else 0))
      = p + (1 - p) * p := by
  have hpt : ∀ σ ρ : Fin k → Option Bool,
      weight p σ * weight p ρ * (if compose σ ρ i ≠ none then (1 : ℚ) else 0)
        = weight p σ * (weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0))
          + (weight p σ * (if σ i ≠ none then (1 : ℚ) else 0))
              * (weight p ρ * (if ρ i = none then (1 : ℚ) else 0)) := by
    intro σ ρ
    rw [indicator_compose]; ring
  have hA : (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
        weight p σ * (weight p ρ * (if ρ i ≠ none then (1 : ℚ) else 0))) = p := by
    rw [sum_sum_mul_factor, weight_sum_one p k, one_mul, sum_weight_assigned p i]
  have hB : (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
        (weight p σ * (if σ i ≠ none then (1 : ℚ) else 0))
          * (weight p ρ * (if ρ i = none then (1 : ℚ) else 0))) = p * (1 - p) := by
    rw [sum_sum_mul_factor, sum_weight_assigned p i, sum_weight_unassigned p i]
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib]
  rw [hA, hB]
  ring

/-- **两轮 `p` 的期望代价**（`compose` 的 `usedVars` 期望）`= k·(1-(1-p)^2)`。 -/
theorem expected_usedVars_compose (p : ℚ) :
    (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
        weight p σ * weight p ρ * (usedVars (compose σ ρ) : ℚ))
      = k * (1 - (1 - p) ^ 2) := by
  have hstep : ∀ σ ρ : Fin k → Option Bool,
      weight p σ * weight p ρ * (usedVars (compose σ ρ) : ℚ)
        = ∑ i : Fin k,
            weight p σ * weight p ρ * (if compose σ ρ i ≠ none then (1 : ℚ) else 0) := by
    intro σ ρ
    rw [usedVars_eq_sum, Finset.mul_sum]
  simp_rw [hstep]
  calc (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool, ∑ i : Fin k,
          weight p σ * weight p ρ * (if compose σ ρ i ≠ none then (1 : ℚ) else 0))
      = ∑ σ : Fin k → Option Bool, ∑ i : Fin k, ∑ ρ : Fin k → Option Bool,
          weight p σ * weight p ρ * (if compose σ ρ i ≠ none then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin k, ∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
          weight p σ * weight p ρ * (if compose σ ρ i ≠ none then (1 : ℚ) else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ _i : Fin k, (p + (1 - p) * p) := by
        apply Finset.sum_congr rfl
        intro i _
        exact double_sum_assigned p i
    _ = k * (p + (1 - p) * p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
    _ = k * (1 - (1 - p) ^ 2) := by ring

/-- **重参数化（期望代价，精确等式）**：两轮概率 `p` 的复合，其期望代价
    **等于**单轮概率 `q = 1-(1-p)^2` 的期望代价。这就是「迭代不产生新界」的核心：
    `m` 步的复合只是把单步定理里的 `p` 换成 `q`，没有任何新的不等式。 -/
theorem two_round_cost_eq_one_round (p : ℚ) :
    (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
        weight p σ * weight p ρ * (usedVars (compose σ ρ) : ℚ))
      = (∑ τ : Fin k → Option Bool,
          weight (1 - (1 - p) ^ 2) τ * (usedVars τ : ℚ)) := by
  rw [expected_usedVars_compose, expected_usedVars]

/-! ## §4 一般 `m` 的递归：再叠一轮 `p` 的合成律 -/

/-- **一般 `m` 的合成律**：设 `q_m = 1-(1-p)^m` 表示「`m` 轮后一个坐标被赋值的概率」。
    再叠一轮 `p`：`q_{m+1} = q_m + (1-q_m)·p`，即新的留空质量 `(1-p)^m` 再以 `p` 被吃掉。
    这正是 `q_m = 1-(1-p)^m` 的递归，故任意 `m` 轮等价于单轮 `q = 1-(1-p)^m`。 -/
theorem q_rec (p : ℚ) (m : ℕ) :
    1 - (1 - p) ^ (m + 1) = (1 - (1 - p) ^ m) + (1 - p) ^ m * p := by
  rw [pow_succ]; ring

/-! ## §5 宽度 3、t=2：FSS 派生的指数恒 ≤ 现有指数（一般 n、一般 u） -/

/-- 把残余宽度压到 ≤2 后，套容量给的下界指数是 `(n-u)/2 - 1`（`u = usedVars`）。
    因为 `u ≥ 0 ⇒ (n-u)/2 ≤ n/2`，减去 1 后仍 `≤ n/2 - 1`，故派生界 `2^{(n-u)/2-1}`
    **恒弱于**现有界 `2^{n/2-1}`。对一切 `n` 与 `u ≤ n` 成立。 -/
theorem rung2_derived_le_existing (n u : ℕ) (hu : u ≤ n) :
    (2 : ℝ) ^ (((n - u : ℕ) : ℝ) / 2 - 1)
      ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hle : ((n - u : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n u
  linarith

/-! ## §6 宽度 2、t=1：具体参数点上的预算退化（`n=8`、`M=8`、`q=3/4`）

  宽度 2 的项、阈值 `t=1` 时，残余仍宽的概率 `binomTail q 2 1 = (1-q)^2`（文字都是单文字，
  残余宽 ⟺ 该项支撑的两个坐标全没被赋值）。存在性要求 `M·(1-q)^2 < 1`。
  取现有界的值 `M = 2^{n/2-1} = 2^3 = 8`（`n=8`），在最自然的「存在性留余量」点
  `M·(1-q)^2 = 1/2`（即 `(1-q)^2 = 1/16`、`1-q = 1/4`、`q = 3/4`）：
    * 期望残余宽项 `E = 8·(1/4)^2 = 1/2`，
    * 预算界 `k·q/(1-E) = 8·(3/4)/(1/2) = 12`。
  而 `usedVars ≤ k = 8` 是硬上界，所以「`usedVars ≤ 12`」这条预算约束**自动成立**、
  不能把自由坐标压下去，故不改进任何界。这就是「循环」的具体退化点：
  存在性把 `q` 顶到接近 1，预算的 `1-E` 把分母顶到接近 0，两者相乘使约束失效。
  一般性（任意 n）需要一个「存在性阈值 vs 预算阈值」的交叉比较，形态依赖 `M = 2^{αn}`，
  不是一条单项不等式，故只机检这个参数点，其余在正文与注释里叙述。 -/

/-- 具体：(1-q)^2 = 1/16 当 q = 3/4。 -/
example : (1 - (3 / 4 : ℚ)) ^ 2 = 1 / 16 := by norm_num

/-- 具体：M·(1-q)^2 = 8·(1/16) = 1/2（存在性成立，`1 - E = 1/2`）。 -/
example : (8 : ℚ) * (1 - (3 / 4 : ℚ)) ^ 2 = 1 / 2 := by norm_num

/-- 具体：预算界 `k·q/(1-E) = 8·(3/4)/(1/2) = 12`。 -/
example : (8 : ℚ) * (3 / 4) / (1 - (8 : ℚ) * (1 - (3 / 4 : ℚ)) ^ 2) = 12 := by norm_num

/-- 具体：`12 > k = 8`，故预算约束 `usedVars ≤ 12` 弱于硬上界 `usedVars ≤ 8`，失效。 -/
example : (12 : ℚ) > 8 := by norm_num

/-! ## §7 判死定理：迭代不改进界 -/

/-- **`fss_iterated_no_gain`（迭代不改进界）**。两件事：
    (1) 复合的重参数化（对任意 `k, p`）：两轮 `p` 的期望代价 = 单轮 `q = 1-(1-p)^2` 的期望代价
        —— 迭代只是重参数化，不产生新界；
    (2) 宽度 3 / `t=2` 那一档（对任意 `n, u ≤ n`）：FSS 派生指数 `≤` 现有指数 `n/2-1`，
        即不改进界。 -/
theorem fss_iterated_no_gain (k : ℕ) :
    (∀ p : ℚ,
        (∑ σ : Fin k → Option Bool, ∑ ρ : Fin k → Option Bool,
            weight p σ * weight p ρ * (usedVars (compose σ ρ) : ℚ))
          = (∑ τ : Fin k → Option Bool,
              weight (1 - (1 - p) ^ 2) τ * (usedVars τ : ℚ)))
    ∧ (∀ n u : ℕ, u ≤ n →
        (2 : ℝ) ^ (((n - u : ℕ) : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - 1)) :=
  ⟨fun p => two_round_cost_eq_one_round (k := k) p,
   fun n u hu => rung2_derived_le_existing n u hu⟩

/-! ## §8 代 n=8、w=4、t=3、p=1/2 的具体数字核对（任务书硬要求） -/

/-- 逐坐标：`p=1/2` 时两轮赋值概率 `p + (1-p)p = 1/2 + 1/4 = 3/4 = 1-(1-1/2)^2`。 -/
example : (1 / 2 : ℚ) + (1 - 1 / 2) * (1 / 2) = 1 - (1 - (1 / 2 : ℚ)) ^ 2 := by norm_num

/-- `k=8, p=1/2`：两轮复合的期望代价 `= 8·(3/4) = 6`。 -/
example : (8 : ℚ) * (1 - (1 - (1 / 2 : ℚ)) ^ 2) = 6 := by norm_num

/-- 递归数值：`q_1 = 1/2`、`q_2 = 3/4`、`q_3 = 7/8`（`q_m = 1-(1/2)^m`）。 -/
example : (1 : ℚ) - (1 - 1 / 2) ^ 2 = 3 / 4 := by norm_num
example : (1 : ℚ) - (1 - 1 / 2) ^ 3 = 7 / 8 := by norm_num

/-- `n=8, u=4`（宽度 3、t=2 档）：派生指数 `(8-4)/2-1 = 1`，现有指数 `8/2-1 = 3`。 -/
example : (((8 - 4 : ℕ) : ℝ) / 2 - 1) = 1 := by norm_num
example : ((8 : ℝ) / 2 - 1) = 3 := by norm_num

/-- 对应的真实数值比较 `2^1 = 2 ≤ 8 = 2^3`（派生界弱于现有界）。 -/
example : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ 3 := by norm_num

end PvsNP.FssCannotBeat
