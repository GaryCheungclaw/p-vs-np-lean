/-
  PvsNP/AlgDegree.lean

  S2-N42 —— 次数的账：`mulExt` 到底多「低次」，以及「为什么必须 1，2 就不行」。

  §1  逐变量次数 ≤ 1，以及 support 里每条单项式 squarefree
  §2  总次数 ≤ 变量个数 `m`
  §3  系数没有分母：由 `ℤ` 上的展开 map 过去（因此 `ZMod p` 上可算）
  §4  反例：把「每变量次数 ≤ 1」放宽到「≤ 2」，唯一性立刻失效（`X` vs `X²`）

  §4 是这张卡的价值：它机器可检验地说明 Aaronson–Wigderson 为什么用多线性
  而不是二次 —— 次数一放宽，`mulExt` 这个「扩展」就失去定义性（同一个布尔函数
  有两个不同的低次多项式与它一致）。
-/
import PvsNP.AlgModel

namespace PvsNP

/-! ## §1 逐变量次数 ≤ 1 -/

/-- `mulExt f` 对每个变量的次数 ≤ 1。（`Multilinear` 的展开形式。） -/
theorem mulExt_degreeOf_le_one {R : Type*} [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → R) (i : Fin m) : (mulExt (R := R) f).degreeOf i ≤ 1 :=
  mulExt_multilinear f i

/-- support 里的每条单项式都是 squarefree：每个变量次数 ≤ 1。 -/
theorem mulExt_mem_support_squarefree {R : Type*} [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → R) {s : Fin m →₀ ℕ} (hs : s ∈ (mulExt (R := R) f).support)
    (i : Fin m) : s i ≤ 1 :=
  (MvPolynomial.degreeOf_le_iff.mp (mulExt_degreeOf_le_one f i)) s hs

/-- squarefree 的推论：support 里每条单项式的指数和 ≤ 变量个数。 -/
theorem mulExt_support_sum_le {R : Type*} [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → R) {s : Fin m →₀ ℕ} (hs : s ∈ (mulExt (R := R) f).support) :
    s.sum (fun _ e => e) ≤ m := by
  have hexp : ∀ i ∈ s.support, s i ≤ 1 := fun i _ => mulExt_mem_support_squarefree f hs i
  calc s.sum (fun _ e => e) ≤ s.sum (fun _ _ => 1) := Finsupp.sum_le_sum hexp
    _ = s.support.card := by
        show s.support.sum (fun _ => (1 : ℕ)) = s.support.card
        simp
    _ ≤ m := by
        have h1 : s.support.card ≤ Fintype.card (Fin m) :=
          Finset.card_le_card (Finset.subset_univ s.support)
        simpa using h1

/-! ## §2 总次数 ≤ 变量个数 -/

/-- **§2 主定理**：多线性扩展的总次数不超过变量个数。 -/
theorem totalDegree_mulExt_le {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    (mulExt (R := R) f).totalDegree ≤ m := by
  rw [MvPolynomial.totalDegree_eq]
  refine Finset.sup_le (fun s hs => ?_)
  rw [Finsupp.card_toMultiset]
  exact mulExt_support_sum_le f hs

/-! ## §3 系数没有分母（`ℤ` 上的展开 map 过去） -/

/-- 指示多项式对 `ℤ → R` 的强制转换是相容的。 -/
theorem map_lagrangeTerm {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → Bool) :
    (lagrangeTerm (R := ℤ) x).map (Int.castRingHom R) = lagrangeTerm (R := R) x := by
  simp only [lagrangeTerm, map_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hx : x i
  · simp [hx]
  · simp [hx]

/-- 若 `f` 的取值来自整数 `g`（经 `ℤ → R`），则 `mulExt f` 就是 `ℤ` 上展开再 map 过去。
    换句话说：扩展过程**只用加法和乘法**，不需要任何除法。 -/
theorem mulExt_intCast {R : Type*} [CommRing R] {m : ℕ} (g : (Fin m → Bool) → ℤ) :
    mulExt (R := R) (fun x => (g x : R)) = (mulExt (R := ℤ) g).map (Int.castRingHom R) := by
  simp only [mulExt, map_sum, map_mul, MvPolynomial.map_C, map_lagrangeTerm,
    Int.coe_castRingHom]

/-- 系数逐个也是整数（`ℤ` 上的系数经 `ℤ → R` 强转过来）。 -/
theorem mulExt_coeff_intCast {R : Type*} [CommRing R] {m : ℕ} (g : (Fin m → Bool) → ℤ)
    (s : Fin m →₀ ℕ) :
    (mulExt (R := R) (fun x => (g x : R))).coeff s = ((mulExt (R := ℤ) g).coeff s : R) := by
  rw [mulExt_intCast, MvPolynomial.coeff_map]
  rfl

/-- **§3 主定理**：立方体上的取值只取 `0 / 1` 时，多线性扩展的每个系数都是整数
    （某个 `c : ℤ` 经 `ℤ → R` 强转而来）。这是「`ZMod p` 上算得出来、没有分母」的形式化。 -/
theorem mulExt_coeff_int {R : Type*} [CommRing R] {m : ℕ} {f : (Fin m → Bool) → R}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (s : Fin m →₀ ℕ) :
    ∃ c : ℤ, (mulExt (R := R) f).coeff s = (c : R) := by
  classical
  let g : (Fin m → Bool) → ℤ := fun x => if f x = 1 then 1 else 0
  have hfg : ∀ x, f x = (g x : R) := by
    intro x
    show f x = ((if f x = 1 then 1 else 0 : ℤ) : R)
    by_cases h : f x = 1
    · simp [h]
    · have h0 : f x = 0 := (hf x).resolve_right h
      simp [h0]
  refine ⟨(mulExt (R := ℤ) g).coeff s, ?_⟩
  rw [show f = fun x => (g x : R) from funext hfg]
  exact mulExt_coeff_intCast g s

/-! ## §4 反例：次数 ≤ 2 时唯一性失效 -/

/-- **§4 主定理**：把「每变量次数 ≤ 1」放宽到「≤ 2」，唯一性立刻失效。
    取 `p = X`、`q = X²`（在 `ZMod 3` 上）：两者在每个变量上的次数分别 `1`、`2`，
    在布尔立方体 `{0,1}` 上取值一致，但作为多项式 `p ≠ q`（在 `x = 2` 处 `2 ≠ 4 = 1`）。

    这就是 Aaronson–Wigderson 必须用「多线性」而不是「二次」的原因：
    次数一放宽，「立方体上的取值」就不再唯一决定多项式，扩展无从定义。 -/
theorem not_unique_degree_two :
    ∃ p q : MvPolynomial (Fin 1) (ZMod 3),
      (∀ i, p.degreeOf i ≤ 2) ∧ (∀ i, q.degreeOf i ≤ 2) ∧
      (∀ x : Fin 1 → Bool,
        MvPolynomial.eval (cubePt (R := ZMod 3) x) p = MvPolynomial.eval (cubePt (R := ZMod 3) x) q) ∧
      p ≠ q := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    simp
  · intro i
    fin_cases i
    simp
  · intro x
    have hx : cubePt (R := ZMod 3) x 0 = 0 ∨ cubePt (R := ZMod 3) x 0 = 1 := by
      cases h : x 0 <;> simp [cubePt, h]
    simp only [MvPolynomial.eval_X, MvPolynomial.eval_pow]
    rcases hx with h | h <;> rw [h] <;> norm_num
  · intro hpq
    have h2 : MvPolynomial.eval (fun _ : Fin 1 => (2 : ZMod 3)) (MvPolynomial.X 0)
        ≠ MvPolynomial.eval (fun _ : Fin 1 => (2 : ZMod 3)) (MvPolynomial.X 0 ^ 2) := by
      simp only [MvPolynomial.eval_X, MvPolynomial.eval_pow]
      have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [hsq]
      decide
    exact h2 (congrArg (MvPolynomial.eval (fun _ : Fin 1 => (2 : ZMod 3))) hpq)

end PvsNP

