/-
  PvsNP/Boundary.lean — §G1 边界情形体检（防审稿人第一刀）

  ## 一句话结论（每条都机检）
  * n = 0：`PARITY` 是常函数 `false`（`psum` 空和 = 0）。深度 3 的项数下界
    `2^(n-1-⌊n/2⌋) ≤ D.length` 在 n=0 为**假**（`2^(0-1-0) = 1 > 0 = |[]|`）：
    空 DNF 恰好算 PARITY。故 `depth3_lower_sharp` 的 `2 ≤ n` 在 n=0 处**必要**。
    深度 2 的 `no_small_depth2_full` 的 `0 < n` 同样**必要**（`.or []`：深度 1、规模 0、
    求值恒假 = PARITY₀，而界要求 `2^(0-1) = 1 ≤ 0` 矛盾）——`depth2_bound_false_at_zero`。
  * n = 1：最小项数 = **1**（下界 `one_lower` + 上界 `one_upper`），而公式
    `2^(1-1-1/2) = 1` 恰等于它。故 `2 ≤ n` 对 n=1 是**保守**的：`1 ≤ n` 就够
    （`depth3_lower_sharp_pos`，与已证版同证明、只松开前提一格）。
  * 空 DNF：仅 n=0 时算 PARITY（`empty_dnf_parity_at_zero`）；n ≥ 1 时恒假 ≠ PARITY
    （`empty_dnf_not_parity`），故下界定理的前提 `hcov` 对 `D = []` **不可满足**
    （`empty_dnf_no_cover`）⇒ 下界没有空 DNF 实例，不产生矛盾。
  * 宽度 0/1：n=1 的单字面量 term 容量**恰为 1 = 2^⌊1/2⌋**（界饱和，`lit_term_capacity_at_one`）；
    n=2 时同一 term 容量 2 = 2^⌊2/2⌋ 但**不满足**“只收奇点”（`lit_term_n2_not_parity`）；
    宽 0 clause（空 clause）的 term 容量 0（`empty_clause_term_card`）。
  * 常函数：`[[ ]]`（空 term）恒真，永不算 PARITY（n ≥ 1，`empty_term_not_parity_only`）；
    n=0 的 PARITY 是常假，不可能是常真（`const_true_ne_parity_at_zero`）。
  * `blk 0 = 0 = (0+1)/2`（`blk_eq_ceil`，Nat 除法在 0 处正确取 0）；但
    `2^(blk 0)/2 = 0 ≠ 1 = 2^(0-1)`——论文里两种写法在 n=0 相差 1（`boundary_numbers`）。

  ## 与论文的关系（诚实条款）
  Lean 里的定理全部带 `2 ≤ n` / `0 < n`，**没有一条在边界上为假**。
  但 `paper/p7_depth3.md` 与 `RESULT_AC.md §T2.4` 的**散文**把上界与最优性写成
  “for every n / 对一切 n”，在 **n=0** 上为假：真实最小值是 0（空 DNF），
  而 `2^(⌈n/2⌉-1)` 给出 1。本文件 `boundary_numbers` 把这个偏差钉成数字。
  修法：散文加 “n ≥ 1”（或把公式写成 `2^(blk n)/2`，它在 n=0 正确）。

  零 sorry / admit / 新 axiom（只用 propext / Classical.choice / Quot.sound）；未跑全库。
-/
import PvsNP.MajorityParity
import PvsNP.Parity3Construct
import PvsNP.CnfParity

open PvsNP.ShortClause
open PvsNP.ParityDnf
open PvsNP.TermCapacity (odd wsum)
open PvsNP.Depth3LowerGeneral (flip0 odd_flip0 oddCount)

namespace PvsNP.Boundary

/-! ## §1 n = 0：PARITY 恒假 -/

lemma psum_zero (x : Fin 0 → Bool) : psum x = 0 := by
  simp [psum]

lemma parity_zero (x : Fin 0 → Bool) : parity x = false := by
  simp [parity, psum]

lemma odd_zero (x : Fin 0 → Bool) : odd x = false := by
  simp [odd, wsum]

lemma dnf3Eval_nil {n : ℕ} (x : Fin n → Bool) : dnf3Eval x ([] : DNF3 n) = false := rfl

lemma term3Eval_nilterm {n : ℕ} (x : Fin n → Bool) : term3Eval x ([] : Term3 n) = true := by
  simp [term3Eval]

lemma dnf3Eval_unit {n : ℕ} (x : Fin n → Bool) : dnf3Eval x ([[]] : DNF3 n) = true := by
  simp [dnf3Eval, term3Eval]

lemma term3Eval_emptyClause {n : ℕ} (x : Fin n → Bool) :
    term3Eval x ([[]] : Term3 n) = false := by
  simp [term3Eval, clauseEval]

lemma parity_one (x : Fin 1 → Bool) : parity x = x 0 := by
  unfold parity psum
  rw [Fin.sum_univ_one]
  cases h : x 0 <;> simp_all

/-! ## §2 `blk`：n=0 处 Nat 除法取值正确 -/

lemma blk_zero : PvsNP.Parity3Construct.blk 0 = 0 := rfl

lemma blk_eq_ceil : ∀ n : ℕ, PvsNP.Parity3Construct.blk n = (n + 1) / 2
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have ih := blk_eq_ceil n
      simp only [PvsNP.Parity3Construct.blk]
      rw [ih]
      omega

lemma parity3Gen_zero : PvsNP.Parity3Construct.parity3Gen 0 = [] := by decide

lemma parity3Gen_one :
    PvsNP.Parity3Construct.parity3Gen 1 = [[[(⟨0, by norm_num⟩, true)]]] := by
  decide

/-! ## §3 边界数值（两种公式在 n=0 的分歧，钉数字） -/

theorem boundary_numbers :
    (2 : ℕ) ^ (PvsNP.Parity3Construct.blk 0) / 2 = 0 ∧
    (2 : ℕ) ^ (0 - 1 - 0 / 2) = 1 ∧
    (2 : ℕ) ^ (1 - 1 - 1 / 2) = 1 ∧
    PvsNP.Parity3Construct.blk 0 = (0 + 1) / 2 ∧
    (2 : ℕ) ^ (1 - 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [PvsNP.Parity3Construct.blk]

/-! ## §4 n = 1：精确最小值 1（下界 + 上界） -/

lemma odd_one_true : odd (fun _ : Fin 1 => true) = true := by
  simp [odd, wsum]

/-- n=1 的下界：任何合法的宽≤2 DNF3 至少 1 个 term。 -/
theorem one_lower {D : DNF3 1}
    (_hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (_hval : ∀ T ∈ D, ∀ x : Fin 1 → Bool, term3Eval x T = true → odd x = true)
    (hcov : ∀ x : Fin 1 → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    1 ≤ D.length := by
  cases D with
  | nil =>
      obtain ⟨T, hT, _⟩ := hcov (fun _ => true) odd_one_true
      simp at hT
  | cons T tl => simp

/-- n=1 的上界：显式构造恰 1 个 term，宽≤2，逐点等于 PARITY。 -/
theorem one_upper :
    (PvsNP.Parity3Construct.parity3Gen 1).length = 1 ∧
    (∀ T ∈ PvsNP.Parity3Construct.parity3Gen 1, ∀ c ∈ T, c.length ≤ 2) ∧
    (∀ x : Fin 1 → Bool, dnf3Eval x (PvsNP.Parity3Construct.parity3Gen 1) = parity x) :=
  ⟨by decide, PvsNP.Parity3Construct.parity3Gen_width 1,
    fun x => PvsNP.Parity3Construct.parity3Gen_computes 1 x⟩

/-! ## §5 n = 0 反例：depth3 结论在 n=0 为假 ⇒ `2 ≤ n` 必要 -/

theorem depth3_bound_false_at_zero :
    ∃ D : DNF3 0,
      (∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) ∧
      (∀ T ∈ D, ∀ x : Fin 0 → Bool, term3Eval x T = true → odd x = true) ∧
      (∀ x : Fin 0 → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) ∧
      ¬ (2 ^ (0 - 1 - 0 / 2) ≤ D.length) := by
  refine ⟨[], by simp, by simp, ?_, by simp⟩
  intro x hx
  rw [odd_zero] at hx
  exact absurd hx (by simp)

/-! ## §6 `2 ≤ n` 是保守的：`1 ≤ n` 就够（同证明，只松一格） -/

theorem depth3_lower_sharp_pos {n : ℕ} (hn : 1 ≤ n) {D : DNF3 n}
    (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (hval : ∀ T ∈ D, ∀ x : Fin n → Bool, term3Eval x T = true → odd x = true)
    (hcov : ∀ x : Fin n → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    2 ^ (n - 1 - n / 2) ≤ D.length := by
  have hcap : ∀ T ∈ D,
      (Finset.univ.filter (fun x : Fin n → Bool => term3Eval x T = true)).card
        ≤ 2 ^ (n / 2) := fun T hT =>
    PvsNP.MajorityParity.capacity_le_uncond (hwidth T hT) (hval T hT)
  have hcount := PvsNP.Depth3LowerGeneral.count_lower_bound (C := 2 ^ (n / 2)) hcap hcov
  rw [PvsNP.Depth3LowerGeneral.oddCount n (by omega)] at hcount
  have hpos : 0 < (2 : ℕ) ^ (n / 2) := Nat.pow_pos (by norm_num)
  have hsplit : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 1 - n / 2) * 2 ^ (n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hcount
  exact Nat.le_of_mul_le_mul_right hcount hpos

/-! ## §7 空 DNF：n=0 算 PARITY，n≥1 不算；下界在 n≥1 对空 DNF 无实例 -/

lemma exists_odd {n : ℕ} (hn : 1 ≤ n) : ∃ x : Fin n → Bool, odd x = true := by
  have hpos : 0 < (Finset.univ.filter (fun x : Fin n → Bool => odd x = true)).card := by
    rw [oddCount n hn]
    positivity
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, by simpa using hx⟩

lemma exists_even {n : ℕ} (hn : 1 ≤ n) : ∃ x : Fin n → Bool, odd x = false := by
  obtain ⟨y, hy⟩ := exists_odd hn
  exact ⟨flip0 hn y, by rw [odd_flip0, hy]; rfl⟩

theorem empty_dnf_parity_at_zero (x : Fin 0 → Bool) :
    dnf3Eval x ([] : DNF3 0) = parity x := by
  rw [dnf3Eval_nil, parity_zero]

theorem empty_dnf_not_parity {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → Bool, dnf3Eval x ([] : DNF3 n) ≠ parity x := by
  obtain ⟨x, hx⟩ := exists_odd hn
  refine ⟨x, ?_⟩
  rw [dnf3Eval_nil]
  have hp : parity x = true := by
    have hsum : (∑ i, PvsNP.MajorityParity.toZ x i) = 1 :=
      (PvsNP.MajorityParity.toZ_sum_eq_one_iff x).mpr hx
    have hps : psum x = 1 := by
      simpa [psum, PvsNP.MajorityParity.toZ] using hsum
    unfold parity
    rw [hps]
    rfl
  rw [hp]
  simp

/-- 空 DNF 连“覆盖全部奇点”都做不到（n ≥ 1）⇒ 下界定理前提不可满足。 -/
theorem empty_dnf_no_cover {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ x : Fin n → Bool, odd x = true → ∃ T ∈ ([] : DNF3 n), term3Eval x T = true) := by
  obtain ⟨x, hx⟩ := exists_odd hn
  intro h
  obtain ⟨T, hT, _⟩ := h x hx
  simp at hT

/-! ## §8 容量 / 宽度退化：宽 0、宽 1 -/

theorem capacity_at_zero (T : Term3 0) :
    (Finset.univ.filter (fun x : Fin 0 → Bool => term3Eval x T = true)).card ≤ 2 ^ (0 / 2) := by
  simpa using Finset.card_le_univ
    (Finset.univ.filter (fun x : Fin 0 → Bool => term3Eval x T = true))

/-- n=1 单字面量 term：容量恰 1。 -/
lemma lit_term_one_card :
    (Finset.univ.filter (fun x : Fin 1 → Bool =>
      term3Eval x [[(⟨0, by norm_num⟩, true)]] = true)).card = 1 := by
  decide

/-- n=1：容量界 `2^⌊n/2⌋ = 1` **饱和**（退化到 1 且取到）。 -/
lemma lit_term_capacity_at_one :
    (Finset.univ.filter (fun x : Fin 1 → Bool =>
      term3Eval x [[(⟨0, by norm_num⟩, true)]] = true)).card = 2 ^ (1 / 2) := by
  rw [lit_term_one_card]
  norm_num

/-- n=2 单字面量 term：容量 2（也饱和 `2^⌊2/2⌋`）。 -/
lemma lit_term_n2_card :
    (Finset.univ.filter (fun x : Fin 2 → Bool =>
      term3Eval x [[(⟨0, by norm_num⟩, true)]] = true)).card = 2 := by
  decide

/-- n=2 单字面量 term 不满足“只收奇点”：全真点 `(1,1)` 被抓。 -/
lemma lit_term_n2_not_parity :
    ¬ (∀ x : Fin 2 → Bool, term3Eval x [[(⟨0, by norm_num⟩, true)]] = true → odd x = true) := by
  intro h
  have h1 : term3Eval (fun _ : Fin 2 => true) [[(⟨0, by norm_num⟩, true)]] = true := by decide
  have h2 : odd (fun _ : Fin 2 => true) = false := by decide
  have := h _ h1
  rw [h2] at this
  exact absurd this (by simp)

/-- 宽 0 clause（空 clause）的 term：容量 0。 -/
lemma empty_clause_term_card (n : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => term3Eval x ([[]] : Term3 n) = true)).card = 0 := by
  simp [term3Eval_emptyClause]

/-! ## §9 空 term 恒真 ⇒ 永不算 PARITY（n ≥ 1） -/

theorem empty_term_not_parity_only {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ x : Fin n → Bool, term3Eval x ([] : Term3 n) = true → odd x = true) := by
  obtain ⟨x, hx⟩ := exists_even hn
  intro h
  have := h x (term3Eval_nilterm x)
  rw [hx] at this
  exact absurd this (by simp)

/-! ## §10 常函数与 PARITY 的关系 -/

/-- n=0：PARITY = 常假，不可能是常真（`[[ ]]` 的求值）。 -/
theorem const_true_ne_parity_at_zero (x : Fin 0 → Bool) :
    dnf3Eval x ([[]] : DNF3 0) ≠ parity x := by
  rw [dnf3Eval_unit, parity_zero]
  simp

/-- n=1：常真仍不等于 PARITY（取全假点）。 -/
theorem const_true_ne_parity_at_one :
    dnf3Eval (fun _ : Fin 1 => false) ([[]] : DNF3 1)
      ≠ parity (fun _ : Fin 1 => false) := by
  rw [dnf3Eval_unit]
  have hp : parity (fun _ : Fin 1 => false) = false := by
    rw [parity_one]
  rw [hp]
  simp

/-! ## §11 depth 2：`0 < n` 必要；n=1 锐利 -/

open PvsNP.Target

theorem depth2_bound_false_at_zero :
    ¬ (∀ C : Circuit 0, depthC C ≤ 2 → evalC C = parityFn 0 → 2 ^ (0 - 1) ≤ sizeC C) := by
  intro h
  have hd : depthC (.or ([] : List (Circuit 0))) ≤ 2 := by simp [depthC, depthL]
  have hev : evalC (.or ([] : List (Circuit 0))) = parityFn 0 := by
    funext x
    simp [evalC, evalAny, parityFn, parity_zero]
  have h3 := h _ hd hev
  simp [sizeC, sizeL] at h3

theorem depth2_n1_sharp :
    depthC (.lit (⟨0, by norm_num⟩ : Fin 1) true) ≤ 2 ∧
    evalC (.lit (⟨0, by norm_num⟩ : Fin 1) true) = parityFn 1 ∧
    sizeC (.lit (⟨0, by norm_num⟩ : Fin 1) true) = 2 ^ (1 - 1) := by
  refine ⟨by simp [depthC], ?_, by simp [sizeC]⟩
  funext x
  rw [parityFn, parity_one]
  cases h : x 0 <;> simp [evalC, h]

/-! ## §12 公理审计 -/

#print axioms depth3_bound_false_at_zero
#print axioms depth3_lower_sharp_pos
#print axioms empty_dnf_not_parity
#print axioms depth2_bound_false_at_zero

end PvsNP.Boundary
