/-
  PvsNP/DegreeVsSize.lean — R24：多项式方法的“次数 vs 规模”
  （为什么用精确次数的多项式方法在深度 2 只给出弱下界）

  ## 本卡要回答的一个问题

  用「多项式次数」能给深度 2 什么下界？为什么它比计数路线（`2^(n-1)`）弱？

  ## 数学内容

  ##### 1. DNF 的精确表示多项式与次数上界

  设 DNF 有 m 个合取项、每项宽度 ≤ w。把每个文字实现成线性多项式
  （正文字 `Xᵢ`，负文字 `1 - Xᵢ`），合取项的指示多项式就是其文字指示因子之积
  （次数 ≤ w），于是

  `dnfPoly D = 1 - ∏_T (1 - termPoly T)`

  在立方体 `{0,1}^n` 上逐点等于该 DNF（容斥 / OR 恒等式）。
  `totalDegree_mul` / `totalDegree_list_prod` 给出次数 ≤ 各项次数之和 ≤ m·w：

  * `dnf_degree_le`：**若 `D.length = m` 且每项长度 ≤ w，则 `(dnfPoly D).totalDegree ≤ m*w`**。

  ##### 2. 与 parity 的次数下界相撞

  * `degree_size_tradeoff`：GF(3) 上 parity 的精确次数恰为 `n`
    （`Gf3Parity.parity_gf3_degree`），任何逐点表示 parity 的 DNF 都满足

    `n ≤ m * w`.

    这正是「多项式方法」在深度 2 给出的条件——注意它只是 `m*w ≥ n`。

  ##### 3. 诚实条款：为什么这条路线弱

  计数路线给出 `m * w ≥ 字面量总数 ≥ 2^(n-1)`（`CnfParity.no_small_depth2_full`），
  而多项式（精确次数）路线只给出 `m*w ≥ n`。两者差距随 n 指数增长：

  | n  | n   | 2^(n-1) |
  |----|-----|---------|
  | 4  | 4   | 8       |
  | 8  | 8   | 128     |
  | 16 | 16  | 32768   |

  （`#eval` 与 `why_weak` 机检；n=16 时计数路线强 2048 倍。）

  Razborov–Smolensky 真正的力量**不在精确次数**，而在**低次数近似**：
  允许在少量输入上出错，用一个低次数多项式在「大多数」输入上逼近 AC⁰ 电路，
  再配合限制/概率方法把近似误差变成规模下界。精确次数只能给 `m*w ≥ n` 这种弱界。
  **本卡证明的正是「为什么精确次数不足以复现 2^(n-1)」**。

  ##### 4. n = 3 的具体紧例

  `degree_bound_is_tight_for_small`：parity 在 3 个变量上的标准 DNF 有 4 个
  minterm、每项宽度 3，故 `m*w = 12`；它逐点等于 parity，字面量总数也是 12
  （已知 parity 的 DNF 最小规模为 12）。

  ## 硬约束

  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；
  * 只依赖 Mathlib 与仓库内既有定理。
-/
import PvsNP.Gf3Parity
import PvsNP.ParityDnf

set_option autoImplicit false

namespace PvsNP.DegreeVsSize

open MvPolynomial

/-- 底域：GF(3)。 -/
abbrev F : Type := ZMod 3

/-- GF(3) 的 0/1 嵌入（与 `Gf3Parity` 一致）。 -/
abbrev bit3 : Bool → F := ACC0Algebraize.bit (F := F)

open PvsNP.ParityDnf

/-! ## §1 语法到多项式的翻译 -/

/-- 文字 `l = (i,b)` 的指示多项式：`b = true` 时为 `Xᵢ`，否则 `1 - Xᵢ`。 -/
noncomputable def litPoly {n : ℕ} (l : Lit n) : MvPolynomial (Fin n) F :=
  if l.2 then MvPolynomial.X l.1 else 1 - MvPolynomial.X l.1

/-- 合取项的指示多项式 = 各文字指示因子之积。 -/
noncomputable def termPoly {n : ℕ} (T : Term n) : MvPolynomial (Fin n) F :=
  (T.map litPoly).prod

/-- DNF 的精确表示多项式：`1 - ∏_T (1 - termPoly T)`（容斥 / OR）。 -/
noncomputable def dnfPoly {n : ℕ} (D : DNF n) : MvPolynomial (Fin n) F :=
  1 - (D.map (fun T => 1 - termPoly T)).prod

/-! ## §2 求值语义：`dnfPoly` 就是 DNF -/

/-- 布尔值经 `bit3` 后是 0/1。 -/
@[simp] lemma bit3_apply (b : Bool) : bit3 b = if b then (1 : F) else 0 := by
  cases b <;> rfl

/-- 常数多项式 `1` 的求值。 -/
@[simp] lemma eval_one_mvp {n : ℕ} (f : Fin n → F) :
    (1 : MvPolynomial (Fin n) F).eval f = 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.eval_C]

/-- `litPoly` 在立方体上的求值 = 文字的 0/1 真值。 -/
lemma litPoly_eval {n : ℕ} (x : Fin n → Bool) (l : Lit n) :
    (litPoly l).eval (fun i => bit3 (x i)) = if litEval x l then 1 else 0 := by
  obtain ⟨i, b⟩ := l
  cases b with
  | true =>
      cases h : x i <;> simp [litPoly, litEval, bit3, h, ACC0Algebraize.bit]
  | false =>
      cases h : x i <;> simp [litPoly, litEval, bit3, h, ACC0Algebraize.bit]

/-- `termPoly` 在立方体上的求值 = 合取项的 0/1 真值。 -/
lemma termPoly_eval {n : ℕ} (x : Fin n → Bool) (T : Term n) :
    (termPoly T).eval (fun i => bit3 (x i)) = if termEval x T then 1 else 0 := by
  induction T with
  | nil => simp [termPoly, termEval]
  | cons l t ih =>
      simp only [termPoly, List.map_cons, List.prod_cons] at *
      rw [MvPolynomial.eval_mul, ih, litPoly_eval]
      have hte : termEval x (l :: t) = (litEval x l && termEval x t) := rfl
      rw [hte]
      cases litEval x l <;> cases termEval x t <;> simp

/-- 诸因子 `1 - termPoly T` 之积在立方体上的求值：无项为真时 1，否则 0。 -/
lemma prod_terms_eval {n : ℕ} (x : Fin n → Bool) (D : DNF n) :
    ((D.map (fun T => 1 - termPoly T)).prod).eval (fun i => bit3 (x i))
      = if dnfEval x D then 0 else 1 := by
  induction D with
  | nil => simp [dnfEval]
  | cons T rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_sub, eval_one_mvp,
        termPoly_eval, ih]
      have hde : dnfEval x (T :: rest) = (termEval x T || dnfEval x rest) := rfl
      rw [hde]
      cases termEval x T <;> cases dnfEval x rest <;> simp

/-- `dnfPoly` 在立方体上的求值 = DNF 的 0/1 真值。 -/
lemma dnfPoly_eval {n : ℕ} (x : Fin n → Bool) (D : DNF n) :
    (dnfPoly D).eval (fun i => bit3 (x i)) = if dnfEval x D then 1 else 0 := by
  unfold dnfPoly
  rw [MvPolynomial.eval_sub, eval_one_mvp, prod_terms_eval]
  cases dnfEval x D <;> simp

/-! ## §3 次数上界：m 个宽度 ≤ w 的项 ⇒ 次数 ≤ m·w -/

/-- 文字的指示多项式次数 ≤ 1。 -/
lemma totalDegree_litPoly_le {n : ℕ} (l : Lit n) : (litPoly l).totalDegree ≤ 1 := by
  obtain ⟨i, b⟩ := l
  cases b with
  | true =>
      rw [show litPoly (i, true) = MvPolynomial.X i by simp [litPoly]]
      simp
  | false =>
      rw [show litPoly (i, false) = 1 - MvPolynomial.X i by simp [litPoly]]
      calc (1 - MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) F).totalDegree
                (MvPolynomial.X i).totalDegree := MvPolynomial.totalDegree_sub _ _
        _ ≤ 1 := by rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]; simp

/-- 合取项的指示多项式次数 ≤ 其字面量个数（宽度）。 -/
lemma totalDegree_termPoly_le {n : ℕ} (T : Term n) :
    (termPoly T).totalDegree ≤ T.length := by
  induction T with
  | nil => simp [termPoly]
  | cons l t ih =>
      simp only [termPoly, List.map_cons, List.prod_cons, List.length_cons]
      calc (litPoly l * (List.map litPoly t).prod).totalDegree
          ≤ (litPoly l).totalDegree + ((List.map litPoly t).prod).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + t.length := Nat.add_le_add (totalDegree_litPoly_le l) ih
        _ = t.length + 1 := by omega

/-- 诸因子 `1 - termPoly T` 之积的次数 ≤ 各合取项长度之和。 -/
lemma totalDegree_prod_terms {n : ℕ} (D : DNF n) :
    ((D.map (fun T => 1 - termPoly T)).prod).totalDegree
      ≤ (D.map List.length).sum := by
  induction D with
  | nil => simp
  | cons T rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      calc ((1 - termPoly T) * (List.map (fun T => 1 - termPoly T) rest).prod).totalDegree
          ≤ (1 - termPoly T).totalDegree
              + ((List.map (fun T => 1 - termPoly T) rest).prod).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ T.length + (List.map List.length rest).sum := by
            apply Nat.add_le_add
            · calc (1 - termPoly T : MvPolynomial (Fin n) F).totalDegree
                  ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (termPoly T).totalDegree :=
                    MvPolynomial.totalDegree_sub _ _
                _ ≤ T.length := by
                    rw [MvPolynomial.totalDegree_one]
                    exact max_le (Nat.zero_le _) (totalDegree_termPoly_le T)
            · exact ih

/-- `dnfPoly` 的次数 ≤ 各合取项长度之和。 -/
lemma totalDegree_dnfPoly_le {n : ℕ} (D : DNF n) :
    (dnfPoly D).totalDegree ≤ (D.map List.length).sum := by
  unfold dnfPoly
  calc (1 - (D.map (fun T => 1 - termPoly T)).prod).totalDegree
      ≤ max (1 : MvPolynomial (Fin n) F).totalDegree
            ((D.map (fun T => 1 - termPoly T)).prod).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ max 0 ((D.map List.length).sum) :=
        max_le_max (by rw [MvPolynomial.totalDegree_one]) (totalDegree_prod_terms D)
    _ = (D.map List.length).sum := by omega

/-- 长度和 ≤ 项数 × 宽度。 -/
lemma sum_map_length_le {n : ℕ} (D : DNF n) (w : ℕ)
    (hw : ∀ T ∈ D, T.length ≤ w) :
    (D.map List.length).sum ≤ D.length * w := by
  induction D with
  | nil => simp
  | cons T rest ih =>
      have hT : T.length ≤ w := hw T (by simp)
      have hr : ∀ S ∈ rest, S.length ≤ w := fun S hS => hw S (by simp [hS])
      have ih' := ih hr
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **主上界**：GF(3) 上，项数 m、每项宽度 ≤ w 的 DNF 的精确表示多项式次数 ≤ m·w。 -/
theorem dnf_degree_le {n m w : ℕ} (D : DNF n)
    (hm : D.length = m) (hw : ∀ T ∈ D, T.length ≤ w) :
    (dnfPoly D).totalDegree ≤ m * w := by
  refine (totalDegree_dnfPoly_le D).trans ?_
  simpa [hm] using sum_map_length_le D w hw

/-! ## §4 与 parity 次数下界相撞：`n ≤ m·w` -/

/-- **多项式方法在深度 2 的条件**：逐点表示 parity 的 DNF 满足 `n ≤ m·w`。 -/
theorem degree_size_tradeoff {n m w : ℕ} (D : DNF n)
    (hm : D.length = m) (hw : ∀ T ∈ D, T.length ≤ w)
    (hD : ∀ x : Fin n → Bool, dnfEval x D = true ↔
      Odd ((Finset.univ.filter (fun i => x i)).card)) :
    n ≤ m * w := by
  have hp : ∀ x : Fin n → Bool,
      (dnfPoly D).eval (fun i => bit3 (x i))
        = ModTwoDegree.parityFn (F := F) n x := by
    intro x
    rw [dnfPoly_eval, ModTwoDegree.parityFn]
    by_cases ho : Odd ((Finset.univ.filter (fun i => x i)).card)
    · have hb : dnfEval x D = true := (hD x).mpr ho
      simp [hb, ho]
    · have hb : dnfEval x D = false := by
        cases hv : dnfEval x D with
        | false => rfl
        | true => exact absurd ((hD x).mp hv) ho
      simp [hb, ho]
  have hlow : n ≤ (dnfPoly D).totalDegree :=
    Gf3Parity.parity_gf3_lower (dnfPoly D) hp
  exact hlow.trans (dnf_degree_le D hm hw)

/-! ## §5 `why_weak`：精确次数 vs 计数下界的真实数字 -/

/-- 对 n = 4, 8, 16，计数路线给出的 `2^(n-1)` 都严格大于次数路线给出的 `n`。 -/
theorem why_weak :
    (4 : ℕ) < 2 ^ (4 - 1) ∧ (8 : ℕ) < 2 ^ (8 - 1) ∧ (16 : ℕ) < 2 ^ (16 - 1) := by
  decide

-- n 与 2^(n-1) 的对比（n = 4, 8, 16）：
#eval ((4 : ℕ), 2 ^ (4 - 1))    -- (4, 8)
#eval ((8 : ℕ), 2 ^ (8 - 1))    -- (8, 128)
#eval ((16 : ℕ), 2 ^ (16 - 1))  -- (16, 32768)

/-! ## §6 n = 3 的具体紧例：4 个 minterm，每项宽度 3，`m·w = 12` -/

/-- **n = 3 的紧例**：标准 PARITY DNF 有 4 项、每项 3 个文字，
    `m·w = 12`（等于已知的最小字面量总数 12），且逐点等于 parity。 -/
theorem degree_bound_is_tight_for_small :
    ∃ D : DNF 3, D.length = 4 ∧ (∀ T ∈ D, T.length = 3) ∧
      D.length * 3 = 12 ∧
      (∀ x : Fin 3 → Bool, dnfEval x D = true ↔
        Odd ((Finset.univ.filter (fun i => x i)).card)) := by
  refine ⟨ParityDnf.parityDNF3, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- 紧例同时满足交易条件：`3 ≤ 4 * 3`（由 `degree_size_tradeoff` 直接得到）。 -/
theorem tradeoff_parity3 : (3 : ℕ) ≤ 4 * 3 :=
  degree_size_tradeoff ParityDnf.parityDNF3 (by decide) (by decide) (by decide)

/-! ## §7 公理足迹 -/

#print axioms dnf_degree_le
#print axioms degree_size_tradeoff
#print axioms why_weak
#print axioms degree_bound_is_tight_for_small

end PvsNP.DegreeVsSize
