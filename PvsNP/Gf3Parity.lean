/-
  PvsNP/Gf3Parity.lean — R22：GF(3) 上 parity 的次数 = n
  （Razborov–Smolensky 的代数起点）

  ## 为什么做这条

  `PvsNP.F2Repr` 已机检 F₂ 上 parity 是**线性**的（次数 1），
  所以 F₂ 的次数下界对 parity 毫无约束。Razborov–Smolensky 必须换到特征 ≥ 3。
  本文件把 **GF(3) 上 parity 的次数为 n** 机检出来。

  ## 内容

  1. `parityPoly n = 2 + ∏ᵢ (1 + Xᵢ)`：parity 在 GF(3) 上的**显式**表示。
     GF(3) 里 `2 = -1`，且在立方体上 `1 + xᵢ = (-1)^{xᵢ}`，所以
     `parityPoly n` 就是 `2 + (-1)^{Σxᵢ}` 的多项式形。
     `parity_gf3_form`：在每个立方体点 `x : Fin n → Bool` 上，
     `(parityPoly n).eval (bit ∘ x) = parityFn n x`（0/1 奇偶值）。
  2. `parityPoly_totalDegree_le`：`(parityPoly n).totalDegree ≤ n`。
  3. `parity_gf3_lower`：**任何**在全部 `2^n` 个输入上与 parity 一致的
     GF(3) 多项式 `P` 都满足 `n ≤ P.totalDegree`。
     这里直接引用 `ModTwoDegreeLowerBound.modTwo_degree_lower_bound`
     （对任意 char ≠ 2 的域已机检），专化到 `F = ZMod 3`——不重证。
  4. `parity_gf3_degree`：`(parityPoly n).totalDegree = n`（n ≥ 1）。
  5. `f2_parity_linear`：F₂ 上 parity 由 `Σ Xᵢ` 表示（次数 ≤ 1）。
  6. `gf3_vs_f2`：**同一个** parity 函数，F₂ 上次数 1、GF(3) 上次数 n ——
     次数差 n 倍。这是 R-S 换域的动机，写成一条可引用的定理。
  7. `#eval`：n = 1,2,3 的 GF(3) 最高单项式系数（全 1）。

  ## 诚实条款

  次数下界 ≠ 电路下界。把多项式次数变成 AC⁰ 电路规模下界需要**近似方法**
  （低次数多项式在多数输入上近似 AC⁰ 电路，Razborov–Smolensky），
  本卡只做**精确表示 + 次数**，不做近似、不推任何电路分离。
-/
import PvsNP.ModTwoDegreeLowerBound
import PvsNP.F2Repr

namespace PvsNP.Gf3Parity

open MvPolynomial

abbrev F : Type := ZMod 3

/-- GF(3) 的 0/1 嵌入。 -/
abbrev bit3 : Bool → F := ACC0Algebraize.bit (F := F)

/-! ## §1 显式表示：`2 + ∏ᵢ (1 + Xᵢ)` -/

/-- parity 在 GF(3) 上的候选多项式。 -/
noncomputable def parityPoly (n : ℕ) : MvPolynomial (Fin n) F :=
  2 + ∏ i : Fin n, (1 + MvPolynomial.X i)

/-- 单个因子的求值：`1 + b` 是 `2`（b = true）或 `1`（b = false）。 -/
lemma one_add_bit (b : Bool) : (1 : F) + bit3 b = if b then (2 : F) else 1 := by
  cases b <;> decide

/-- `∏ᵢ (if pᵢ then a else 1) = a^{#p}`。 -/
lemma prod_ite_pow {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (a : F) :
    (∏ i ∈ s, (if p i then a else 1)) = a ^ (s.filter p).card := by
  rw [Finset.prod_ite]
  simp

/-- 若干 `1 + bᵢ` 的乘积 = `2^{#true}`。 -/
lemma prod_one_add_bit {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, ((1 : F) + bit3 (x i)))
      = (2 : F) ^ (Finset.univ.filter (fun i => x i)).card := by
  rw [Finset.prod_congr rfl (fun i _ => one_add_bit (x i))]
  simpa using prod_ite_pow (s := Finset.univ) (p := fun i : Fin n => x i) (a := 2)

/-- `2 + 2^k` 在 GF(3) 里就是 k 的奇偶（0/1 值）。 -/
lemma two_add_two_pow (k : ℕ) : (2 : F) + (2 : F) ^ k = if Odd k then (1 : F) else 0 := by
  have h2 : (2 : F) = -1 := by decide
  rw [h2]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr hk)]
    decide
  · rw [hk.neg_one_pow, ite_eq_left hk]
    decide

/-- `parityPoly` 在立方体点上的求值：`2 + 2^{#true}`。 -/
lemma eval_parityPoly {n : ℕ} (x : Fin n → Bool) :
    (parityPoly n).eval (fun i => bit3 (x i))
      = (2 : F) + (2 : F) ^ (Finset.univ.filter (fun i => x i)).card := by
  unfold parityPoly
  rw [MvPolynomial.eval_add, MvPolynomial.eval_prod]
  refine congrArg₂ (fun a b => a + b) (by simp) ?_
  rw [show (∏ i : Fin n, (MvPolynomial.eval (fun i => bit3 (x i))) (1 + MvPolynomial.X i))
      = ∏ i : Fin n, ((1 : F) + bit3 (x i)) from
    Finset.prod_congr rfl (fun i _ => by simp [MvPolynomial.eval_add])]
  exact prod_one_add_bit x

/-- **主公式**：`parityPoly n` 在每个立方体点上等于 parity 的 0/1 值。 -/
theorem parity_gf3_form {n : ℕ} (x : Fin n → Bool) :
    (parityPoly n).eval (fun i => bit3 (x i)) = ModTwoDegree.parityFn n x := by
  rw [eval_parityPoly, two_add_two_pow]
  rfl

/-! ## §2 次数上界：`parityPoly n` 的次数 ≤ n -/

/-- 每个因子 `1 + Xᵢ` 的次数 ≤ 1。 -/
lemma totalDegree_one_add_X {n : ℕ} (i : Fin n) :
    ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i).totalDegree ≤ 1 := by
  calc ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i).totalDegree
      ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (MvPolynomial.X i).totalDegree :=
        MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := by rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]; decide

/-- 乘积的次数 ≤ n。 -/
lemma totalDegree_prod_le (n : ℕ) :
    (∏ i : Fin n, ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i)).totalDegree ≤ n := by
  have h1 : (∏ i : Fin n, ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i)).totalDegree
      ≤ ∑ i : Fin n, ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i).totalDegree :=
    MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun i => (1 : MvPolynomial (Fin n) F) + MvPolynomial.X i)
  have h2 : (∑ i : Fin n, ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i).totalDegree)
      ≤ ∑ _i : Fin n, (1 : ℕ) :=
    Finset.sum_le_sum (fun i _ => totalDegree_one_add_X i)
  have h3 : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  exact h1.trans (h2.trans h3.le)

/-- `(2 : MvPolynomial · F)` 是常数多项式。 -/
lemma two_eq_C (n : ℕ) : (2 : MvPolynomial (Fin n) F) = MvPolynomial.C 2 :=
  (map_natCast MvPolynomial.C 2).symm

/-- **次数上界**：`parityPoly n` 的全次数 ≤ n。 -/
theorem parityPoly_totalDegree_le (n : ℕ) : (parityPoly n).totalDegree ≤ n := by
  unfold parityPoly
  calc (2 + ∏ i : Fin n, ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i)).totalDegree
      ≤ max (2 : MvPolynomial (Fin n) F).totalDegree
            (∏ i : Fin n, ((1 : MvPolynomial (Fin n) F) + MvPolynomial.X i)).totalDegree :=
        MvPolynomial.totalDegree_add _ _
    _ ≤ max 0 n := by
        refine max_le_max ?_ (totalDegree_prod_le n)
        rw [two_eq_C, MvPolynomial.totalDegree_C]
    _ = n := by omega

/-! ## §3 次数下界：任何表示 parity 的 GF(3) 多项式次数 ≥ n -/

/-- **次数下界**（对 char ≠ 2 的域的通用定理专化到 GF(3)）。 -/
theorem parity_gf3_lower {n : ℕ} (P : MvPolynomial (Fin n) F)
    (hP : ∀ x : Fin n → Bool, P.eval (fun i => bit3 (x i)) = ModTwoDegree.parityFn n x) :
    n ≤ P.totalDegree :=
  ModTwoDegree.modTwo_degree_lower_bound (F := F) (by decide) n P hP

/-- **精确次数**：parity 在 GF(3) 上的最小次数就是 n（n ≥ 1）。 -/
theorem parity_gf3_degree (n : ℕ) (_hn : 1 ≤ n) : (parityPoly n).totalDegree = n :=
  le_antisymm (parityPoly_totalDegree_le n)
    (parity_gf3_lower (parityPoly n) (fun x => parity_gf3_form x))

/-! ## §4 F₂ 侧：parity 线性（次数 1） -/

/-- F₂ 中自然数的像就是其奇偶的 0/1 值。 -/
lemma natCast_zmod2 (k : ℕ) : (k : ZMod 2) = if Odd k then (1 : ZMod 2) else 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Nat.cast_succ, ih]
      by_cases h : Odd k
      · have h' : ¬ Odd (k + 1) := by
          rw [Nat.odd_iff] at h ⊢
          omega
        rw [ite_eq_left h, ite_eq_right h']
        decide
      · have h' : Odd (k + 1) := by
          rw [Nat.odd_iff] at h ⊢
          omega
        rw [ite_eq_right h, ite_eq_left h']
        decide

/-- **F₂ 上 parity 是线性的**：`Σ Xᵢ` 在每个布尔输入上给出奇偶值。 -/
theorem f2_parity_linear (n : ℕ) (x : Fin n → Bool) :
    (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).eval
        (fun i => F2Repr.boolToF2 (x i))
      = ModTwoDegree.parityFn n (F := ZMod 2) x := by
  have hsum : (∑ i : Fin n, F2Repr.boolToF2 (x i))
      = ((Finset.univ.filter (fun i => x i)).card : ZMod 2) := by
    have hstep : (∑ i : Fin n, F2Repr.boolToF2 (x i))
        = ∑ i : Fin n, (if x i then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases h : x i <;> simp [F2Repr.boolToF2]
    rw [hstep]
    exact Finset.sum_boole (fun i => x i) Finset.univ
  rw [MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_X, hsum, natCast_zmod2]
  rfl

/-- F₂ 上 `Σ Xᵢ` 的次数 ≤ 1。 -/
theorem f2_linear_degree_le (n : ℕ) :
    (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ 1 := by
  calc (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree
      ≤ Finset.sup Finset.univ
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ 1 := Finset.sup_le (fun i _ => by rw [MvPolynomial.totalDegree_X])

/-! ## §5 `gf3_vs_f2`：同一函数、不同域、次数差 n 倍 -/

/-- **R-S 的动机**：同一个 parity 函数在 F₂ 上次数 1（线性），
    在 GF(3) 上次数 n —— 同一个组合函数，换特征后次数从 1 跳到 n。 -/
theorem gf3_vs_f2 (n : ℕ) (hn : 1 ≤ n) :
    (∃ P : MvPolynomial (Fin n) F,
        (∀ x : Fin n → Bool, P.eval (fun i => bit3 (x i)) = ModTwoDegree.parityFn n x) ∧
        P.totalDegree = n) ∧
    (∀ P : MvPolynomial (Fin n) F,
        (∀ x : Fin n → Bool, P.eval (fun i => bit3 (x i)) = ModTwoDegree.parityFn n x) →
        n ≤ P.totalDegree) ∧
    (∃ Q : MvPolynomial (Fin n) (ZMod 2),
        (∀ x : Fin n → Bool,
          Q.eval (fun i => F2Repr.boolToF2 (x i)) = ModTwoDegree.parityFn n (F := ZMod 2) x) ∧
        Q.totalDegree ≤ 1) := by
  refine ⟨⟨parityPoly n, fun x => parity_gf3_form x, parity_gf3_degree n hn⟩,
    fun P hP => parity_gf3_lower P hP, ?_⟩
  exact ⟨∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)),
    f2_parity_linear n, f2_linear_degree_le n⟩

/-! ## §6 机检数值：n = 1,2,3 的最高单项式（x₀x₁···）系数

  ⚠️ 本文件的 `MvPolynomial` 运算在 Mathlib 里是 `noncomputable`，不能直接 `#eval`。
  这里给一个**可计算镜像**（单项式 = 变量下标的有序列表，系数取 ℕ 模 3），
  用它真乘出 `2 + ∏(1 + Xᵢ)` 再读最高项系数；定理侧（§1–§3）的对象仍是真多项式。 -/

/-- 单项式：变量下标的有序（可重复）列表。 -/
abbrev CM := List ℕ

/-- 多项式：非零系数的单项式支撑（系数 1/2，模 3）。 -/
abbrev CP := List (CM × ℕ)

/-- 有序插入（保持升序，可重复 = 幂）。 -/
def vInsert (a : ℕ) : CM → CM
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: vInsert a bs

/-- 单项式乘法（指数相加）。 -/
def vMonoMul (m₁ m₂ : CM) : CM := m₂.foldr (fun a acc => vInsert a acc) m₁

/-- 加一项（模 3 合并同类项，系数零则删）。 -/
def vAddTerm : CP → CM → ℕ → CP
  | [], m, c => if c % 3 = 0 then [] else [(m, c % 3)]
  | (m', c') :: ps, m, c =>
      if m' = m then
        let c'' := (c' + c) % 3
        if c'' = 0 then ps else (m', c'') :: ps
      else (m', c') :: vAddTerm ps m c

/-- 多项式加法。 -/
def vAdd (p q : CP) : CP := q.foldl (fun acc t => vAddTerm acc t.1 t.2) p

/-- 多项式乘法。 -/
def vMul (p q : CP) : CP :=
  p.foldl (fun acc t₁ =>
    q.foldl (fun acc₂ t₂ => vAddTerm acc₂ (vMonoMul t₁.1 t₂.1) ((t₁.2 * t₂.2) % 3)) acc) []

/-- `2 + ∏ᵢ (1 + Xᵢ)` 的可计算镜像。 -/
def parityCPoly (n : ℕ) : CP :=
  vAdd [([], 2)]
    ((List.finRange n).foldl (fun acc i => vMul acc [([], 1), ([i], 1)]) [([], 1)])

/-- 读单项式 `m` 的系数。 -/
def vCoeff (p : CP) (m : CM) : ℕ := (p.find? (fun t => t.1 = m)).map (·.2) |>.getD 0

-- n = 1,2,3 时最高单项式 `x₀x₁···x_{n-1}` 的 GF(3) 系数。
#eval vCoeff (parityCPoly 1) (List.finRange 1)
#eval vCoeff (parityCPoly 2) (List.finRange 2)
#eval vCoeff (parityCPoly 3) (List.finRange 3)

-- 对照：Möbius 系数公式 `(-1)^{n+1}·2^{n-1}` 在 GF(3) 中的值。
#eval (((-1 : F) ^ (1 + 1) * 2 ^ (1 - 1)).val,
        ((-1 : F) ^ (2 + 1) * 2 ^ (2 - 1)).val,
        ((-1 : F) ^ (3 + 1) * 2 ^ (3 - 1)).val)

/-! ## §7 公理足迹 -/

#print axioms parity_gf3_form
#print axioms parity_gf3_lower
#print axioms parity_gf3_degree
#print axioms f2_parity_linear
#print axioms gf3_vs_f2

end PvsNP.Gf3Parity
