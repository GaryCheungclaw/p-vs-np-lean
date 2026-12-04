/-
  PvsNP/Independence.lean — R5：限制后的独立性（R3 并集界缺的那一块）

  模型（同 GateShrink）：每变量独立赋 0(1/4)/1(1/4)/不赋值(1/2)。`wt` 为单变量权重，
  `wts ρ = ∏ i, wt (ρ i)`，总权重 = 1。R3 的并集界假设坏事件可任意重叠，差一 log 因子；
  但**变量集不交**的项在独立随机限制下**独立**，并集界可换成乘积界。本文件机检此独立性。

  结果：`wts_total`（总权重=1）；**`weight_factor`**（骨头：不交两块上的函数之积，加权
  求和 = 各块之积）；`undet_weight`（k 变量 AND 项「保持未定」权重 = (3/4)^k-(1/4)^k）；
  **`disjoint_terms_independent`**（两不交块同时未定 = 各自未定之积）；
  **`union_sharper`**（m 个两两不交块「至少一个未定」= 1-(1-q)^m，比并集界 m·q 更紧）。

  诚实条款：真实 DNF 的项**不保证变量不交**；本文件只做「理想情形」（变量已切成两两
  不交的块）。用到一般 DNF 需切分/覆盖论证，本卡不做，留作缺口。

  零 sorry / 零 admit / 零新 axiom；自带全部定义，不 import 仓库内其它模块。
-/
import Mathlib.Tactic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace PvsNP.Independence

/-! ## §0 权重与限制 -/

/-- 单变量的随机限制分布：赋 0 → 1/4，赋 1 → 1/4，不赋值 → 1/2。 -/
def wt (o : Option Bool) : ℚ :=
  match o with
  | some _ => 1 / 4
  | none => 1 / 2

/-- 一条限制的权重：逐坐标相乘（各坐标独立）。 -/
def wts {ι : Type} [Fintype ι] (ρ : ι → Option Bool) : ℚ := ∏ i, wt (ρ i)

/-- 独立坐标的乘积-求和交换：`∑_σ ∏_i g i (σ i) = ∏_i ∑_o g i o`。 -/
lemma sum_prod_wts {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : ι → κ → ℚ) :
    (∑ σ : ι → κ, ∏ i, g i (σ i)) = ∏ i, ∑ o : κ, g i o := by
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset κ)) g
  simpa [Fintype.piFinset_univ] using h

/-- `Option Bool` 恰好三个元素。 -/
lemma univ_option_bool : (Finset.univ : Finset (Option Bool)) = {none, some true, some false} := by
  decide

/-- 单变量权重之和 = 1。 -/
lemma wt_sum : (∑ o : Option Bool, wt o) = 1 := by
  rw [univ_option_bool]; simp [wt]; norm_num

/-- 常数乘积：`∏_{i<k} c = c^k`。 -/
lemma prod_const_rat (k : ℕ) (c : ℚ) : (∏ _i : Fin k, c) = c ^ k := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- 所有限制的总权重 = 1。 -/
lemma wts_total {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∑ ρ : ι → Option Bool, wts ρ) = 1 := by
  simp only [wts]
  rw [sum_prod_wts (ι := ι) (κ := Option Bool) (fun _ o => wt o)]
  have h : (∑ o : Option Bool, wt o) = 1 := wt_sum
  rw [h]; simp

/-- 限制权重在 `⊕` 上分裂成两块之积。 -/
lemma wts_sum_type {α β : Type} [Fintype α] [Fintype β]
    (ρ : α ⊕ β → Option Bool) :
    wts ρ = wts (fun a => ρ (Sum.inl a)) * wts (fun b => ρ (Sum.inr b)) := by
  simp only [wts]; rw [Fintype.prod_sum_type]

/-! ## §1 主定理：不交变量块上的独立性（加权求和乘积化） -/

/-- **`weight_factor`（骨头）**：变量分成不交两块 `α ⊞ β`，`F` 只依赖 α 块、`G` 只依赖
    β 块。则加权求和 = 两块加权求和之积（= 独立）。 -/
theorem weight_factor {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : (α → Option Bool) → ℚ) (G : (β → Option Bool) → ℚ) :
    (∑ ρ : α ⊕ β → Option Bool,
        wts ρ * (F (fun a => ρ (Sum.inl a)) * G (fun b => ρ (Sum.inr b))))
      = (∑ σ : α → Option Bool, wts σ * F σ)
        * (∑ τ : β → Option Bool, wts τ * G τ) := by
  have hstep :
      (∑ ρ : α ⊕ β → Option Bool,
        wts ρ * (F (fun a => ρ (Sum.inl a)) * G (fun b => ρ (Sum.inr b))))
      = ∑ p : (α → Option Bool) × (β → Option Bool),
          wts p.1 * wts p.2 * (F p.1 * G p.2) := by
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β (Option Bool)) _ _ ?_
    intro ρ
    show wts ρ * (F (fun a => ρ (Sum.inl a)) * G (fun b => ρ (Sum.inr b)))
        = (wts (fun a => ρ (Sum.inl a)) * wts (fun b => ρ (Sum.inr b)))
            * (F (fun a => ρ (Sum.inl a)) * G (fun b => ρ (Sum.inr b)))
    rw [wts_sum_type]
  rw [hstep, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

/-! ## §2 单块：AND 项「保持未定」的精确权重 -/

/-- 全取 `some c`。 -/
abbrev allVal {k : ℕ} (c : Bool) (σ : Fin k → Option Bool) : Prop := ∀ i, σ i = some c

/-- 没有任何坐标取 `some b`。 -/
abbrev noVal {k : ℕ} (b : Bool) (σ : Fin k → Option Bool) : Prop := ∀ i, σ i ≠ some b

/-- 至少一个坐标不赋值。 -/
abbrev hasNone {k : ℕ} (σ : Fin k → Option Bool) : Prop := ∃ i, σ i = none

/-- AND 项「保持未定」：没有任何变量被赋假，且不是全真（即至少一个未赋值）。 -/
abbrev undet (k : ℕ) (σ : Fin k → Option Bool) : Prop := noVal false σ ∧ ¬ allVal true σ

/-- 内层求和：「不取 `some b`」的单变量权重之和 = 3/4。 -/
lemma inner_noVal (b : Bool) :
    (∑ o : Option Bool, if o ≠ some b then wt o else 0) = (3 / 4 : ℚ) := by
  rw [univ_option_bool]; cases b <;> simp [wt] <;> norm_num

/-- 逐点恒等式：`noVal` 指示加权 = 逐坐标指示之积。 -/
lemma prod_ite_noVal (k : ℕ) (b : Bool) (σ : Fin k → Option Bool) :
    (if noVal b σ then wts σ else 0)
      = ∏ i, (if σ i ≠ some b then wt (σ i) else 0) := by
  change (if noVal b σ then (∏ i, wt (σ i)) else 0)
      = ∏ i, (if σ i ≠ some b then wt (σ i) else 0)
  by_cases h : noVal b σ
  · rw [if_pos h]
    apply Finset.prod_congr rfl; intro i _; rw [if_pos (h i)]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, σ i = some b := by
      by_contra hc; exact h (fun i hi => hc ⟨i, hi⟩)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- 没有任何坐标取 `some b` 的总权重 = (3/4)^k。 -/
lemma sum_noVal (k : ℕ) (b : Bool) :
    (∑ σ : Fin k → Option Bool, if noVal b σ then wts σ else 0) = (3 / 4 : ℚ) ^ k := by
  calc (∑ σ, if noVal b σ then wts σ else 0)
      = ∑ σ, ∏ i, (if σ i ≠ some b then wt (σ i) else 0) :=
        Finset.sum_congr rfl (fun σ _ => prod_ite_noVal k b σ)
    _ = ∏ i : Fin k, ∑ o : Option Bool, (if o ≠ some b then wt o else 0) :=
        sum_prod_wts (fun _ o => if o ≠ some b then wt o else 0)
    _ = ∏ _i : Fin k, (3 / 4 : ℚ) := by
        apply Finset.prod_congr rfl; intro i _; rw [inner_noVal b]
    _ = (3 / 4 : ℚ) ^ k := prod_const_rat k (3 / 4)

/-- 唯一「全取 `some c`」限制的权重 = (1/4)^k。 -/
lemma wts_const (k : ℕ) (c : Bool) : wts (fun _ : Fin k => some c) = (1 / 4 : ℚ) ^ k := by
  simp [wts, wt, Finset.prod_const]

/-- 全取 `some c` 的总权重 = (1/4)^k。 -/
lemma sum_allVal (k : ℕ) (c : Bool) :
    (∑ σ : Fin k → Option Bool, if allVal c σ then wts σ else 0) = (1 / 4 : ℚ) ^ k := by
  have hset :
      (Finset.univ.filter (allVal c)) = ({fun _ : Fin k => some c} : Finset (Fin k → Option Bool)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, allVal]
    constructor
    · intro h; funext i; exact h i
    · intro h i; rw [h]
  rw [← Finset.sum_filter, hset, Finset.sum_singleton]
  exact wts_const k c

/-- **`undet_weight`**：AND 项「保持未定」的权重 = (3/4)^k - (1/4)^k。 -/
lemma undet_weight (k : ℕ) :
    (∑ σ : Fin k → Option Bool, if undet k σ then wts σ else 0)
      = (3 / 4 : ℚ) ^ k - (1 / 4 : ℚ) ^ k := by
  set Sno := Finset.univ.filter (noVal false) with hSno
  set Sall := Finset.univ.filter (allVal true) with hSall
  have hsub : Sall ⊆ Sno := by
    intro σ hσ
    simp only [hSall, Finset.mem_filter, Finset.mem_univ, true_and, allVal] at hσ
    simp only [hSno, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i; rw [hσ i]; simp
  have hsdiff : Sno \ Sall = Finset.univ.filter (undet k) := by
    ext σ
    simp only [hSno, hSall, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, undet]
  have h1 : (∑ σ ∈ Sno, wts σ) = (3 / 4 : ℚ) ^ k := by
    simpa [hSno, Finset.sum_filter] using sum_noVal k false
  have h2 : (∑ σ ∈ Sall, wts σ) = (1 / 4 : ℚ) ^ k := by
    simpa [hSall, Finset.sum_filter] using sum_allVal k true
  have hs := Finset.sum_sdiff hsub (f := wts)
  rw [← Finset.sum_filter, ← hsdiff]
  linarith [hs, h1, h2]

/-- 未定事件对「全真」的补事件做差即可（`undet = noVal false \ allVal true`）。 -/
lemma undet_indicator_weight (k : ℕ) :
    (∑ σ : Fin k → Option Bool, wts σ * (if undet k σ then (1 : ℚ) else 0))
      = (3 / 4 : ℚ) ^ k - (1 / 4 : ℚ) ^ k := by
  rw [show (∑ σ, wts σ * (if undet k σ then (1 : ℚ) else 0))
        = ∑ σ, if undet k σ then wts σ else 0 from by
      apply Finset.sum_congr rfl; intro σ _; by_cases h : undet k σ <;> simp [h]]
  exact undet_weight k

/-! ## §3 两个不交块：同时保持未定 = 乘积 -/

/-- **`disjoint_terms_independent`**：变量集不交（各 k1、k2 个变量）的两项「同时保持
    未定」的权重 = 各自未定权重之积。 -/
theorem disjoint_terms_independent (k1 k2 : ℕ) :
    (∑ ρ : (Fin k1 ⊕ Fin k2) → Option Bool,
        wts ρ * ((if undet k1 (fun a => ρ (Sum.inl a)) then (1 : ℚ) else 0)
               * (if undet k2 (fun b => ρ (Sum.inr b)) then (1 : ℚ) else 0)))
      = ((3 / 4 : ℚ) ^ k1 - (1 / 4 : ℚ) ^ k1)
        * ((3 / 4 : ℚ) ^ k2 - (1 / 4 : ℚ) ^ k2) := by
  rw [weight_factor (F := fun σ => if undet k1 σ then (1 : ℚ) else 0)
        (G := fun τ => if undet k2 τ then (1 : ℚ) else 0)]
  rw [undet_indicator_weight k1, undet_indicator_weight k2]

/-! ## §4 m 个两两不交块：并的乘积界 -/

/-- 单块未定概率 `q = (3/4)^k - (1/4)^k`。 -/
def qprob (k : ℕ) : ℚ := (3 / 4 : ℚ) ^ k - (1 / 4 : ℚ) ^ k

/-- m 个块（各 k 个变量）的联合限制权重。 -/
def wtsm (m k : ℕ) (σ : Fin m → (Fin k → Option Bool)) : ℚ := ∏ i, wts (σ i)

/-- 联合限制总权重 = 1。 -/
lemma wtsm_total (m k : ℕ) :
    (∑ σ : Fin m → (Fin k → Option Bool), wtsm m k σ) = 1 := by
  simp only [wtsm]
  rw [sum_prod_wts (ι := Fin m) (κ := (Fin k → Option Bool)) (fun _ τ => wts τ)]
  simp [wts_total]

/-- 单块「被强制成常数」的权重 = 1 - q。 -/
lemma one_const_weight (k : ℕ) :
    (∑ τ : Fin k → Option Bool, wts τ * (if undet k τ then (0 : ℚ) else 1))
      = 1 - qprob k := by
  have hsplit :
      (∑ τ : Fin k → Option Bool, wts τ * (if undet k τ then (0 : ℚ) else 1))
        = (∑ τ : Fin k → Option Bool, wts τ)
          - (∑ τ, wts τ * (if undet k τ then (1 : ℚ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro τ _
    by_cases h : undet k τ
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [hsplit, wts_total, undet_indicator_weight]; simp [qprob]

/-- m 块**全部**被强制成常数的权重 = (1 - q)^m。 -/
lemma all_const_weight (m k : ℕ) :
    (∑ σ : Fin m → (Fin k → Option Bool),
        wtsm m k σ * ∏ i, (if undet k (σ i) then (0 : ℚ) else 1))
      = (1 - qprob k) ^ m := by
  have hprod : ∀ σ : Fin m → (Fin k → Option Bool),
      wtsm m k σ * ∏ i, (if undet k (σ i) then (0 : ℚ) else 1)
        = ∏ i, (wts (σ i) * (if undet k (σ i) then (0 : ℚ) else 1)) := by
    intro σ; rw [wtsm, ← Finset.prod_mul_distrib]
  calc (∑ σ, wtsm m k σ * ∏ i, (if undet k (σ i) then (0 : ℚ) else 1))
      = ∑ σ, ∏ i, (wts (σ i) * (if undet k (σ i) then (0 : ℚ) else 1)) :=
        Finset.sum_congr rfl (fun σ _ => hprod σ)
    _ = ∏ i : Fin m, ∑ τ : Fin k → Option Bool,
          (wts τ * (if undet k τ then (0 : ℚ) else 1)) :=
        sum_prod_wts (ι := Fin m) (κ := (Fin k → Option Bool))
          (fun _ τ => wts τ * (if undet k τ then (0 : ℚ) else 1))
    _ = ∏ _i : Fin m, (1 - qprob k) := by
        apply Finset.prod_congr rfl; intro i _; exact one_const_weight k
    _ = (1 - qprob k) ^ m := prod_const_rat m (1 - qprob k)

/-- **`union_sharper`**：m 个两两不交的项，「至少一个未定」的权重 = 1-(1-q)^m ≤ 1-(1-q)^m。
    （等式成立，故 ≤；比并集界 m·q 更紧。） -/
theorem union_sharper (m k : ℕ) :
    (∑ σ : Fin m → (Fin k → Option Bool),
        wtsm m k σ * (if (∃ i, undet k (σ i)) then (1 : ℚ) else 0))
      ≤ 1 - (1 - qprob k) ^ m := by
  have hiff : ∀ σ : Fin m → (Fin k → Option Bool),
      (if (∃ i, undet k (σ i)) then (1 : ℚ) else 0)
        = 1 - ∏ i, (if undet k (σ i) then (0 : ℚ) else 1) := by
    intro σ
    by_cases h : ∃ i, undet k (σ i)
    · rw [if_pos h]
      obtain ⟨j, hj⟩ := h
      have hz : (∏ i : Fin m, (if undet k (σ i) then (0 : ℚ) else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [hz]; ring
    · rw [if_neg h]; push_neg at h
      have ho : (∏ i : Fin m, (if undet k (σ i) then (0 : ℚ) else 1)) = 1 := by
        apply Finset.prod_eq_one; intro i _; rw [if_neg (h i)]
      rw [ho]; ring
  calc (∑ σ, wtsm m k σ * (if (∃ i, undet k (σ i)) then (1 : ℚ) else 0))
      = ∑ σ, wtsm m k σ * (1 - ∏ i, (if undet k (σ i) then (0 : ℚ) else 1)) :=
        Finset.sum_congr rfl (fun σ _ => by rw [hiff σ])
    _ = (∑ σ, wtsm m k σ)
          - (∑ σ, wtsm m k σ * ∏ i, (if undet k (σ i) then (0 : ℚ) else 1)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro σ _; ring
    _ = 1 - (1 - qprob k) ^ m := by rw [wtsm_total, all_const_weight]
    _ ≤ 1 - (1 - qprob k) ^ m := le_rfl

/-! ## §5 `#eval` 证据：k1 = k2 = 2，乘积式与直接枚举一致 -/

/-- 可直接求值的未定判定（与 `undet` 在 `noVal false` 下等价：无假且至少一个未赋值）。 -/
def undetEval (k : ℕ) (σ : Fin k → Option Bool) : Bool :=
  decide (noVal false σ) && decide (hasNone σ)

-- q(2) = (3/4)^2-(1/4)^2 = 1/2；乘积式 q(2)·q(2) = 1/4；直接枚举（Fin 2 ⊕ Fin 2，81 条）应同为 1/4
#eval qprob 2
#eval qprob 2 * qprob 2
#eval (∑ ρ : (Fin 2 ⊕ Fin 2) → Option Bool,
    wts ρ * ((if undetEval 2 (fun a => ρ (Sum.inl a)) = true then (1 : ℚ) else 0)
           * (if undetEval 2 (fun b => ρ (Sum.inr b)) = true then (1 : ℚ) else 0)))

-- 机器复核：乘积式与具体数字一致
example : qprob 2 * qprob 2 = (1 / 4 : ℚ) := by norm_num [qprob]

end PvsNP.Independence
