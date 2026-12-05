/-
  PvsNP/KillWideTerms.lean — 平均法：期望 < 1 ⇒ 存在一个限制**同时杀光所有宽项**

  口径与 `RestrictionExpectation` 完全一致：每个坐标独立地
    * 以概率 `p` 被钉死（`some _`，取 0/1 各 `p/2`），
    * 以概率 `1 - p` 不钉（`none`）；
  「严格存活」= 支撑集里没有任何坐标被钉死。宽度 `w` 的项严格存活概率 `= (1-p)^w`，
  宽项（宽度 `> t`）数目 `X(ρ)` 的期望 `= Σ_{宽项} (1-p)^{w_i}`（见 `RestrictionExpectation`）。

  主定理 `kill_wide_exists`：若 `Σ_{宽项} (1-p)^{w_i} < 1`，则**存在**一个限制 `ρ` 使
  一个宽项都不严格存活（`wideCount d t ρ = 0`）。

  证明是标准的「期望 < 1 ⇒ 存在 0」：把 `wideCount` 换成 ℕ 值计数 `aliveCount`，
  若每个 `ρ` 都至少存活 1 个宽项，则
      `1 = Σ_ρ weight ρ ≤ Σ_ρ weight ρ · wideCount ρ = E[X] = Σ_{宽项}(1-p)^{w_i} < 1`，
  矛盾。（只用到 `weight ≥ 0` 与 `Σ weight = 1`，不需要权重处处为正。）

  结果（零 sorry / admit / 新 axiom，不用 native_decide，无 `#eval`）：
    `lsum_ite_bool`           —— 0/1 指示列表和 = 过滤后长度（ℚ 与 ℕ 的对齐）
    `wideCount_eq_aliveCount` —— `wideCount` 就是 `aliveCount` 的 ℚ 转换
    `kill_wide_exists`        —— 主定理（平均法，不用并集界）
    §3 数值：`n=8`、4 条宽 3 项、`p=1/2` ⇒ 期望 `1/2 < 1`，存在杀光它们的具体 `ρ`；
             对照：8 条宽 3 项 ⇒ 期望恰为 `1`，假设「< 1」不成立（平均法在这一档失效）。
-/

import PvsNP.RestrictionExpectation

namespace PvsNP.KillWideTerms

open Finset
open PvsNP.SurvivalUnionBound
open PvsNP.RestrictionExpectation

variable {k : ℕ}

/-! ## §1 0/1 指示和的计数形式 -/

/-- 列表上 0/1 指示（由 `Bool` 谓词给出）求和 = 过滤后长度，转成 ℚ。 -/
lemma lsum_ite_bool {α : Type*} (l : List α) (f : α → Bool) :
    lsum l (fun x => if f x = true then (1 : ℚ) else 0) = ((l.filter f).length : ℚ) := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih =>
      simp only [lsum, List.map_cons, List.sum_cons, List.filter_cons]
      rw [show (List.map (fun y => if f y = true then (1 : ℚ) else 0) xs).sum
            = ((List.filter f xs).length : ℚ) from ih]
      cases h : f x
      · simp
      · simp [Nat.cast_add, Nat.cast_one, add_comm]

/-- 限制 `ρ` 下，宽度 `> t` 的项里**严格存活**的个数（ℕ 版，`wideCount` 的原像）。 -/
def aliveCount (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) : ℕ :=
  ((badTerms d t).filter (fun T => strictAliveB ρ T)).length

/-- `wideCount` 是 `aliveCount` 的 ℚ 转换（同一口径，无 ℚ 舍入问题）。 -/
lemma wideCount_eq_aliveCount (d : List (Term k)) (t : ℕ) (ρ : Fin k → Option Bool) :
    wideCount d t ρ = (aliveCount d t ρ : ℚ) := by
  unfold wideCount aliveCount
  exact lsum_ite_bool (badTerms d t) (fun T => strictAliveB ρ T)

/-! ## §2 主定理：期望 < 1 ⇒ 存在一个限制杀光所有宽项 -/

/-- **主定理（平均法）**：若宽项严格存活权重之和 `Σ_{宽项} (1-p)^{w_i} < 1`，
    则存在限制 `ρ` 使**所有**宽度 `> t` 的项都不严格存活（`wideCount d t ρ = 0`）。

    证明：把「存活个数」记为 ℕ 值 `aliveCount`。若每个 `ρ` 都至少存活 1 个宽项，
    则 `Σ_ρ weight ρ · wideCount ρ ≥ Σ_ρ weight ρ · 1 = 1`，而左边等于
    `Σ_{宽项} (1-p)^{w_i} < 1`，矛盾。 -/
theorem kill_wide_exists (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ)
    (h : lsum (badTerms d t) (fun T => (1 - p) ^ T.width) < 1) :
    ∃ ρ : Fin k → Option Bool, wideCount d t ρ = 0 := by
  by_contra hc
  rw [not_exists] at hc
  -- 每个 ρ 至少存活 1 个宽项
  have hge : ∀ ρ : Fin k → Option Bool, (1 : ℚ) ≤ wideCount d t ρ := by
    intro ρ
    have hne : aliveCount d t ρ ≠ 0 := by
      intro h0
      exact hc ρ (by rw [wideCount_eq_aliveCount, h0]; norm_num)
    have h1 : 1 ≤ aliveCount d t ρ := Nat.one_le_iff_ne_zero.mpr hne
    rw [wideCount_eq_aliveCount]
    exact_mod_cast h1
  -- 逐项比较，再用全空间权重和 = 1
  have hle : (∑ ρ : Fin k → Option Bool, weight p ρ) ≤
      ∑ ρ : Fin k → Option Bool, weight p ρ * wideCount d t ρ := by
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    calc weight p ρ = weight p ρ * 1 := (mul_one _).symm
      _ ≤ weight p ρ * wideCount d t ρ :=
        mul_le_mul_of_nonneg_left (hge ρ) (weight_nonneg hp0 hp1 ρ)
  rw [weight_sum_one p k] at hle
  have heq : (∑ ρ : Fin k → Option Bool, weight p ρ * wideCount d t ρ)
      = expectedWide p d t := rfl
  rw [heq, wide_expected_decrease] at hle
  linarith

/-! ## §3 数值实例（`n = 8`、宽 3 项、`p = 1/2`） -/

/-- 四条互不相同的宽 3 项（支撑不同即项不同）。 -/
def wa : Term 8 := { supp := {0, 1, 2}, pol := fun _ => true }
def wb : Term 8 := { supp := {3, 4, 5}, pol := fun _ => true }
def wc : Term 8 := { supp := {0, 1, 3}, pol := fun _ => true }
def wd : Term 8 := { supp := {4, 5, 6}, pol := fun _ => true }

def fourWide : List (Term 8) := [wa, wb, wc, wd]

lemma width_wa : wa.width = 3 := by decide
lemma width_wb : wb.width = 3 := by decide
lemma width_wc : wc.width = 3 := by decide
lemma width_wd : wd.width = 3 := by decide

/-- 阈值 `t = 2` 时四条都算宽项。 -/
theorem badTerms_fourWide : badTerms fourWide 2 = [wa, wb, wc, wd] := by decide

/-- 期望 = `4 · (1/2)^3 = 1/2 < 1`。 -/
theorem numeric_four :
    lsum (badTerms fourWide 2) (fun T => (1 - (1 / 2 : ℚ)) ^ T.width) = 1 / 2 := by
  rw [badTerms_fourWide]
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    width_wa, width_wb, width_wc, width_wd]
  norm_num

/-- 假设成立：期望 `1/2 < 1`。 -/
theorem numeric_four_lt_one :
    lsum (badTerms fourWide 2) (fun T => (1 - (1 / 2 : ℚ)) ^ T.width) < 1 := by
  rw [numeric_four]
  norm_num

/-- **数值主定理**：存在一个限制同时杀光这 4 条宽 3 项。 -/
theorem kill_four_wide_exists :
    ∃ ρ : Fin 8 → Option Bool, wideCount fourWide 2 ρ = 0 :=
  kill_wide_exists (1 / 2) (by norm_num) (by norm_num) fourWide 2 numeric_four_lt_one

/-- 具体的杀光限制：把 0、3、4 号坐标钉成 `false`，其余不钉。 -/
def killRho : Fin 8 → Option Bool :=
  fun i => if i = 0 ∨ i = 3 ∨ i = 4 then some false else none

/-- 机检：这个具体 `ρ` 确实让存活宽项数为 0（不是靠平均法「保证非空」）。 -/
theorem kill_four_wide_explicit : wideCount fourWide 2 killRho = 0 := by
  rw [wideCount_eq_aliveCount, Nat.cast_eq_zero]
  decide

/-- 对照：8 条宽 3 项 ⇒ 期望 `8 · (1/2)^3 = 1`，**恰等于 1**。 -/
def we1 : Term 8 := { supp := {0, 1, 2}, pol := fun _ => true }
def we2 : Term 8 := { supp := {0, 1, 3}, pol := fun _ => true }
def we3 : Term 8 := { supp := {0, 1, 4}, pol := fun _ => true }
def we4 : Term 8 := { supp := {0, 1, 5}, pol := fun _ => true }
def we5 : Term 8 := { supp := {0, 1, 6}, pol := fun _ => true }
def we6 : Term 8 := { supp := {0, 1, 7}, pol := fun _ => true }
def we7 : Term 8 := { supp := {2, 3, 4}, pol := fun _ => true }
def we8 : Term 8 := { supp := {5, 6, 7}, pol := fun _ => true }

def eightWide : List (Term 8) := [we1, we2, we3, we4, we5, we6, we7, we8]

lemma width_we1 : we1.width = 3 := by decide
lemma width_we2 : we2.width = 3 := by decide
lemma width_we3 : we3.width = 3 := by decide
lemma width_we4 : we4.width = 3 := by decide
lemma width_we5 : we5.width = 3 := by decide
lemma width_we6 : we6.width = 3 := by decide
lemma width_we7 : we7.width = 3 := by decide
lemma width_we8 : we8.width = 3 := by decide

theorem badTerms_eightWide : badTerms eightWide 2 = [we1, we2, we3, we4, we5, we6, we7, we8] := by
  decide

theorem numeric_eight :
    lsum (badTerms eightWide 2) (fun T => (1 - (1 / 2 : ℚ)) ^ T.width) = 1 := by
  rw [badTerms_eightWide]
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    width_we1, width_we2, width_we3, width_we4, width_we5, width_we6, width_we7, width_we8]
  norm_num

/-- 对照的结论：假设「期望 < 1」在这一档**不成立**，`kill_wide_exists` 无法适用。 -/
theorem numeric_eight_not_lt :
    ¬ (lsum (badTerms eightWide 2) (fun T => (1 - (1 / 2 : ℚ)) ^ T.width) < 1) := by
  rw [numeric_eight]
  norm_num

end PvsNP.KillWideTerms
