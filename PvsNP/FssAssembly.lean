/-
  PvsNP/FssAssembly.lean — 把 FSS 三步（存活概率 → 期望下降 → 存在限制杀光）**串成一条能用的组合引理**

  三块地基现成（均已机检）：
    * `RestrictionExpectation.term_survive_prob`     宽 `w` 项严格存活概率 `= (1-p)^w`
    * `RestrictionExpectation.wide_expected_decrease` 宽项数期望 `= Σ_{宽项} (1-p)^{w_i}`
    * `KillWideTerms.kill_wide_exists`                `Σ_{宽项} (1-p)^{w_i} < 1 ⇒ ∃ρ, 宽项全灭`

  本文件要解决的是**可用性**：`kill_wide_exists` 的假设是一串和式，实际用的时候
  手上只有「宽项个数 × (1-p)^t」这种可算的量。于是：

    §1 `lsum_pow_le_len_mul`       `Σ_{宽项} (1-p)^{w_i} ≤ (宽项数) × (1-p)^t`（`t ≤ w_i`）
    §1 `kill_all_wide_of_small`    把假设改写成显式可算形状 `宽项数 × (1-p)^t < 1`
    §2 `freeVars` / `restricted_vars_le`  限制后变量数（未钉死坐标数）`≤ n`
    §3 `fss_step`                  **一步限制后：没有宽项，且变量数不增**
    §4 `iterated_kill`             再限制只会更钉死 ⇒ 已经杀光的宽项永远杀光（归纳）
    §5 数值实例：`n = 8`、4 条宽 4 项、`t = 3`、`p = 1/2`
       可算上界 `4 · (1/2)^3 = 1/2 < 1`（实际期望 `4·(1/2)^4 = 1/4`），
       并给出一个具体 `ρ` 由 `decide` 机检其宽项数为 0。

  零 sorry / admit / 新 axiom；不用 native_decide；无 `#eval`。
-/

import PvsNP.KillWideTerms

namespace PvsNP.FssAssembly

open Finset
open PvsNP.SurvivalUnionBound
open PvsNP.RestrictionExpectation
open PvsNP.KillWideTerms

set_option linter.unusedVariables false

variable {k : ℕ}

/-! ## §1 从「期望和」到「个数 × 幂」：可算形状的假设 -/

/-- 宽项（`t ≤ 宽度`）的存活权重 `(1-p)^宽度 ≤ (1-p)^t`（`0 ≤ p ≤ 1`）。 -/
lemma pow_width_le_pow_t (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {T : Term k} {t : ℕ} (h : t ≤ T.width) :
    (1 - p) ^ T.width ≤ (1 - p) ^ t :=
  pow_le_pow_of_le_one (by linarith) (by linarith) h

/-- **可算上界**：宽度都 `≥ t` 的项，其存活权重之和 `≤ 项数 × (1-p)^t`。 -/
lemma lsum_pow_le_len_mul (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (l : List (Term k)) (t : ℕ) (h : ∀ T ∈ l, t ≤ T.width) :
    lsum l (fun T => (1 - p) ^ T.width) ≤ (l.length : ℚ) * (1 - p) ^ t := by
  induction l with
  | nil => simp [lsum]
  | cons T ts ih =>
      have hT : t ≤ T.width := h T (List.mem_cons_self T ts)
      have hts : ∀ S ∈ ts, t ≤ S.width := fun S hS => h S (List.mem_cons_of_mem T hS)
      have hstep : lsum (T :: ts) (fun S => (1 - p) ^ S.width)
          = (1 - p) ^ T.width + lsum ts (fun S => (1 - p) ^ S.width) := by
        simp [lsum]
      rw [hstep]
      have ih' := ih hts
      have hw := pow_width_le_pow_t p hp0 hp1 hT
      rw [List.length_cons]
      push_cast
      nlinarith [hw, ih']

/-- **`kill_wide_exists` 的可算版本**：只需检查 `宽项数 × (1-p)^t < 1`，
    就存在限制把**所有**宽项一起杀光。

    （与 `kill_wide_exists` 的区别：那里要检查一串 `Σ (1-p)^{w_i}`；
    这里用 `lsum_pow_le_len_mul` 把它压成「个数 × 幂」，可以当场用数算。） -/
theorem kill_all_wide_of_small (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ)
    (h : ((badTerms d t).length : ℚ) * (1 - p) ^ t < 1) :
    ∃ ρ : Fin k → Option Bool, wideCount d t ρ = 0 := by
  apply kill_wide_exists p hp0 hp1 d t
  have hmem : ∀ T ∈ badTerms d t, t ≤ T.width := by
    intro T hT
    obtain ⟨-, hlt⟩ := List.mem_filter.mp hT
    exact Nat.le_of_lt (of_decide_eq_true hlt)
  have hle := lsum_pow_le_len_mul p hp0 hp1 (badTerms d t) t hmem
  linarith

/-! ## §2 限制后的变量数 -/

/-- 限制后还「自由」的变量 = **未被钉死**（取 `none`）的坐标个数。 -/
def freeVars (ρ : Fin k → Option Bool) : ℕ :=
  (Finset.univ.filter (fun i => ρ i = none)).card

/-- 变量数不超过总坐标数 `k`（= `n`）。 -/
theorem restricted_vars_le (ρ : Fin k → Option Bool) : freeVars ρ ≤ k := by
  unfold freeVars
  calc (Finset.univ.filter (fun i => ρ i = none)).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

/-! ## §3 核心：一步限制的合成引理 -/

/-- **`fss_step`（一步限制）**：若 `宽项数 × (1-p)^t < 1`，则存在一个限制 `ρ`，使
    (a) 宽项一个都不剩（`wideCount d t ρ = 0`），
    (b) 剩余变量数不增（`freeVars ρ ≤ k`）。

    这就是 FSS 随机限制第一步的**完整结论**：宽度被压到阈值以下，变量数不涨。 -/
theorem fss_step (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ)
    (h : ((badTerms d t).length : ℚ) * (1 - p) ^ t < 1) :
    ∃ ρ : Fin k → Option Bool, wideCount d t ρ = 0 ∧ freeVars ρ ≤ k := by
  obtain ⟨ρ, hρ⟩ := kill_all_wide_of_small p hp0 hp1 d t h
  exact ⟨ρ, hρ, restricted_vars_le ρ⟩

/-! ## §3.5 数值实例：`n = 8`、4 条宽 4 项、`t = 3`、`p = 1/2` -/

/-- 四条互不相同的宽 4 项（两两支撑不同 ⇒ 项不同）。 -/
def va : Term 8 := { supp := {0, 1, 2, 3}, pol := fun _ => true }
def vb : Term 8 := { supp := {4, 5, 6, 7}, pol := fun _ => true }
def vc : Term 8 := { supp := {0, 1, 4, 5}, pol := fun _ => true }
def vd : Term 8 := { supp := {2, 3, 6, 7}, pol := fun _ => true }

def fourWide4 : List (Term 8) := [va, vb, vc, vd]

lemma width_va : va.width = 4 := by decide
lemma width_vb : vb.width = 4 := by decide
lemma width_vc : vc.width = 4 := by decide
lemma width_vd : vd.width = 4 := by decide

/-- 阈值 `t = 3` 时四条都算宽项（`3 < 4`）。 -/
theorem badTerms_fourWide4 : badTerms fourWide4 3 = [va, vb, vc, vd] := by decide

theorem fourWide4_len : (badTerms fourWide4 3).length = 4 := by
  rw [badTerms_fourWide4]; rfl

/-- 可算上界：`4 · (1/2)^3 = 1/2`（任务书点名的那条）。 -/
theorem bound_four :
    ((badTerms fourWide4 3).length : ℚ) * (1 - (1 / 2 : ℚ)) ^ 3 = 1 / 2 := by
  rw [fourWide4_len]; norm_num

/-- 上界确实 `< 1`，于是 `fss_step` 适用。 -/
theorem bound_four_lt_one :
    ((badTerms fourWide4 3).length : ℚ) * (1 - (1 / 2 : ℚ)) ^ 3 < 1 := by
  rw [bound_four]; norm_num

/-- 实际期望（按真实宽度算）：`4 · (1/2)^4 = 1/4`，比可算上界 `1/2` 还小 —— 上界是保守的。 -/
theorem exact_expected_four :
    lsum (badTerms fourWide4 3) (fun T => (1 - (1 / 2 : ℚ)) ^ T.width) = 1 / 4 := by
  rw [badTerms_fourWide4]
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    width_va, width_vb, width_vc, width_vd]
  norm_num

/-- **数值 `fss_step`**：存在限制杀光这 4 条宽项，且变量数 `≤ 8`。 -/
theorem fss_step_instance :
    ∃ ρ : Fin 8 → Option Bool, wideCount fourWide4 3 ρ = 0 ∧ freeVars ρ ≤ 8 :=
  fss_step (1 / 2) (by norm_num) (by norm_num) fourWide4 3 bound_four_lt_one

/-- 具体的杀光限制：钉死坐标 0、4、6（分别命中 `va`、`vb`、`vb/vd`）。
    注意 `vc = {0,1,4,5}` 被 0 与 4 双重命中，`vd = {2,3,6,7}` 被 6 命中。 -/
def killRho4 : Fin 8 → Option Bool :=
  fun i => if i = 0 ∨ i = 4 ∨ i = 6 then some false else none

/-- 机检：这个**具体** `ρ` 确实让存活宽项数为 0（不是靠平均法「保证非空」）。 -/
theorem kill_four_explicit : wideCount fourWide4 3 killRho4 = 0 := by
  rw [wideCount_eq_aliveCount, Nat.cast_eq_zero]
  decide

/-- 该具体限制剩下的自由变量数 = 5（8 个坐标钉了 3 个），满足 `≤ 8`。 -/
theorem freeVars_killRho4 : freeVars killRho4 = 5 := by decide

/-! ## §4 迭代：再限制不会复活已杀光的宽项 -/

/-- 两个限制复合：`ρ` 已钉的坐标保持，`ρ` 留空的坐标由 `σ` 决定。
    结果比两者都更「钉死」（更窄）。 -/
def compose (σ ρ : Fin k → Option Bool) : Fin k → Option Bool :=
  fun i => match ρ i with
    | some b => some b
    | none => σ i

/-- 复合后仍严格存活 ⇒ 复合前也严格存活（复合只会多钉坐标）。 -/
lemma alive_imp_alive_compose {σ ρ : Fin k → Option Bool} {T : Term k}
    (h : strictAliveB (compose σ ρ) T = true) : strictAliveB ρ T = true := by
  rw [strictAliveB_iff] at h ⊢
  intro i hi
  have hi' := h i hi
  unfold compose at hi'
  cases hρ : ρ i with
  | some b =>
      rw [hρ] at hi'
      exact absurd hi' (by simp)
  | none => rfl

/-- 0/1 指示的过滤长度单调性：`f` 处处蕴含 `g` ⇒ `|filter f| ≤ |filter g|`。 -/
lemma filter_length_le {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = true → g x = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hxs : ∀ y ∈ xs, f y = true → g y = true :=
        fun y hy => h y (List.mem_cons_of_mem x hy)
      have ih' := ih hxs
      cases hf : f x with
      | false =>
          cases hg : g x with
          | false => simp [List.filter_cons, hf, hg]; omega
          | true => simp [List.filter_cons, hf, hg]; omega
      | true =>
          have hgx : g x = true := h x (List.mem_cons_self x xs) hf
          rw [List.filter_cons, hf, hgx, List.filter_cons]
          simp only [List.length_cons]
          omega

/-- 复合后存活的宽项个数 ≤ 复合前的（过滤长度单调）。 -/
lemma aliveCount_compose_le (d : List (Term k)) (t : ℕ) (σ ρ : Fin k → Option Bool) :
    aliveCount d t (compose σ ρ) ≤ aliveCount d t ρ := by
  unfold aliveCount
  exact filter_length_le (badTerms d t) (fun T => strictAliveB (compose σ ρ) T)
    (fun T => strictAliveB ρ T) (fun T _ hT => alive_imp_alive_compose hT)

/-- `wideCount` 的单调性（ℚ 版）。 -/
theorem wideCount_compose_le (d : List (Term k)) (t : ℕ) (σ ρ : Fin k → Option Bool) :
    wideCount d t (compose σ ρ) ≤ wideCount d t ρ := by
  rw [wideCount_eq_aliveCount, wideCount_eq_aliveCount]
  exact_mod_cast aliveCount_compose_le d t σ ρ

/-- **杀光后不会复活**：若 `ρ` 已杀光所有宽项，任何进一步限制 `σ` 复合后仍然杀光。 -/
theorem kill_persists (d : List (Term k)) (t : ℕ) {ρ : Fin k → Option Bool}
    (h : wideCount d t ρ = 0) (σ : Fin k → Option Bool) :
    wideCount d t (compose σ ρ) = 0 := by
  have hle := wideCount_compose_le d t σ ρ
  have hnn : (0 : ℚ) ≤ wideCount d t (compose σ ρ) := by
    rw [wideCount_eq_aliveCount]
    exact Nat.cast_nonneg _
  rw [h] at hle
  linarith

/-- 依次复合一串限制（从 `ρ` 出发）。 -/
def foldComp (ρ : Fin k → Option Bool) : List (Fin k → Option Bool) → (Fin k → Option Bool)
  | [] => ρ
  | σ :: rest => foldComp (compose σ ρ) rest

/-- **迭代杀光（归纳）**：`ρ` 杀光宽项 ⇒ 再叠任意多步限制，宽项仍为 0。
    这是「k 步限制后仍无宽项」的正确形状：多限制只会更钉死，杀掉的不会回来。 -/
theorem iterated_kill (d : List (Term k)) (t : ℕ) {ρ : Fin k → Option Bool}
    (h : wideCount d t ρ = 0) (rs : List (Fin k → Option Bool)) :
    wideCount d t (foldComp ρ rs) = 0 := by
  induction rs generalizing ρ with
  | nil => exact h
  | cons σ rest ih =>
      exact ih (kill_persists d t h σ)

/-- 数值版迭代：已用 `killRho4` 杀光后，再叠 3 步任意限制，宽项数仍为 0。 -/
theorem iterated_kill_instance (σ₁ σ₂ σ₃ : Fin 8 → Option Bool) :
    wideCount fourWide4 3 (foldComp killRho4 [σ₁, σ₂, σ₃]) = 0 :=
  iterated_kill fourWide4 3 kill_four_explicit [σ₁, σ₂, σ₃]

end PvsNP.FssAssembly
