/-
  PvsNP/AlgModel.lean

  代数 oracle 骨架 —— 第一块地基（S2-N37）。

  §1  多线性多项式在布尔立方体上的取值唯一性            (`multilinear_unique`)
  §2  低次（多线性）扩展的存在性 + 唯一性                 (`mulExt` 及其性质)
  §3  反例：去掉「多线性」唯一性立刻失效（`ZMod 3` 上 `X` vs `X²`）
  §4  位编码接口：代数 oracle 仍是 `List Bool → Bool`       (`algOracle`)

  设计要点：**全程只用一般交换环 `[CommRing R]`**，不依赖有限域、
  不依赖 `MvPolynomial.funext`（后者只对无限整环成立）。
  唯一性通过「按变量个数归纳 + `finSuccEquiv` 把 `X 0` 拆出来」证明；
  存在性用 Lagrange/指示多项式给出（等价于 Möbius 反演，但不需要除法）。
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import PvsNP.Relativization

namespace PvsNP

/-! ## §1 多线性多项式与立方体取值唯一性 -/

/-- 布尔立方体的点，作为环 `R` 中的 `0/1` 向量。 -/
def cubePt {R : Type*} [Zero R] [One R] {m : ℕ} (x : Fin m → Bool) : Fin m → R :=
  fun i => if x i then 1 else 0

/-- 多线性：每个变量的次数 ≤ 1。 -/
def Multilinear {R : Type*} [CommSemiring R] {m : ℕ} (p : MvPolynomial (Fin m) R) : Prop :=
  ∀ i, p.degreeOf i ≤ 1

theorem cubePt_cons {R : Type*} [Zero R] [One R] {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    cubePt (R := R) (Fin.cons b s) = Fin.cons (if b then (1 : R) else 0) (cubePt (R := R) s) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [cubePt]

theorem cubePt_cons_false {R : Type*} [Zero R] [One R] {n : ℕ} (s : Fin n → Bool) :
    cubePt (R := R) (Fin.cons false s) = Fin.cons (0 : R) (cubePt (R := R) s) := by
  rw [cubePt_cons]; simp

theorem cubePt_cons_true {R : Type*} [Zero R] [One R] {n : ℕ} (s : Fin n → Bool) :
    cubePt (R := R) (Fin.cons true s) = Fin.cons (1 : R) (cubePt (R := R) s) := by
  rw [cubePt_cons]; simp

/-- 单变量指示因子：`x i = true` 时取 `X i`，否则取 `1 - X i`。 -/
noncomputable def lagrangeTerm {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → Bool) :
    MvPolynomial (Fin m) R :=
  ∏ i : Fin m, if x i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- 单个指示因子的 `degreeOf` 上界。 -/
theorem degreeOf_lagrangeFactor_le {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (x : Fin m → Bool) (j i : Fin m) :
    ((if x i then MvPolynomial.X i else 1 - MvPolynomial.X i) : MvPolynomial (Fin m) R).degreeOf j
      ≤ if i = j then 1 else 0 := by
  have hC : (MvPolynomial.C (-1 : R) : MvPolynomial (Fin m) R) = -1 := by
    rw [map_neg, map_one]
  have hsub : (1 - MvPolynomial.X i : MvPolynomial (Fin m) R)
      = 1 + MvPolynomial.C (-1 : R) * MvPolynomial.X i := by
    rw [hC, sub_eq_add_neg, neg_mul, one_mul]
  have hXj : (MvPolynomial.X i : MvPolynomial (Fin m) R).degreeOf j = if j = i then 1 else 0 :=
    MvPolynomial.degreeOf_X j i
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hx : x i = true
    · rw [ite_eq_left hx, MvPolynomial.degreeOf_X_self]
    · have hf : x i = false := by cases h : x i <;> simp_all
      rw [ite_eq_right (by simp [hf]), hsub]
      refine le_trans (MvPolynomial.degreeOf_add_le i 1 (MvPolynomial.C (-1 : R) * MvPolynomial.X i)) ?_
      have h1 : (1 : MvPolynomial (Fin m) R).degreeOf i ≤ 1 := by simp
      have h2 : (MvPolynomial.C (-1 : R) * MvPolynomial.X i : MvPolynomial (Fin m) R).degreeOf i ≤ 1 := by
        refine le_trans (MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X i) i (-1 : R)) ?_
        rw [MvPolynomial.degreeOf_X_self]
      exact max_le h1 h2
  · rw [ite_eq_right hij]
    by_cases hx : x i = true
    · rw [ite_eq_left hx, Nat.le_zero, hXj, ite_eq_right (Ne.symm hij)]
    · have hf : x i = false := by cases h : x i <;> simp_all
      rw [ite_eq_right (by simp [hf]), hsub]
      refine le_trans (MvPolynomial.degreeOf_add_le j 1 (MvPolynomial.C (-1 : R) * MvPolynomial.X i)) ?_
      have h1 : (1 : MvPolynomial (Fin m) R).degreeOf j = 0 := by simp
      have h2 : (MvPolynomial.C (-1 : R) * MvPolynomial.X i : MvPolynomial (Fin m) R).degreeOf j = 0 := by
        refine le_antisymm ?_ (Nat.zero_le _)
        refine le_trans (MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X i) j (-1 : R)) ?_
        rw [hXj, ite_eq_right (Ne.symm hij)]
      rw [h1, h2]
      simp

/-- 指示多项式是多线性的。 -/
theorem lagrangeTerm_multilinear {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (x : Fin m → Bool) : Multilinear (lagrangeTerm (R := R) x) := by
  intro j
  have h1 : (lagrangeTerm (R := R) x).degreeOf j
      ≤ ∑ i : Fin m,
          ((if x i then MvPolynomial.X i else 1 - MvPolynomial.X i) : MvPolynomial (Fin m) R).degreeOf j := by
    simpa [lagrangeTerm] using
      (MvPolynomial.degreeOf_prod_le (R := R) (σ := Fin m) j Finset.univ
        (fun i => (if x i then MvPolynomial.X i else 1 - MvPolynomial.X i : MvPolynomial (Fin m) R)))
  refine le_trans h1 ?_
  refine le_trans (Finset.sum_le_sum (fun i _ => degreeOf_lagrangeFactor_le x j i)) ?_
  have h3 : (∑ i : Fin m, (if i = j then (1 : ℕ) else 0)) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h3]

/-! ## §2 存在性：Laplace/指示多项式构造（等价 Möbius 反演） -/

/-- 任给布尔立方体上的取值，构造一个多线性多项式（Lagrange 指示函数线性组合）。 -/
noncomputable def mulExt {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    MvPolynomial (Fin m) R :=
  ∑ x : Fin m → Bool, MvPolynomial.C (f x) * lagrangeTerm (R := R) x

/-- 指示多项式在立方体点上的取值：Kronecker delta。 -/
theorem lagrangeTerm_eval {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → Bool) :
    MvPolynomial.eval (cubePt (R := R) y) (lagrangeTerm (R := R) x) = if x = y then 1 else 0 := by
  rw [lagrangeTerm, map_prod]
  have h : ∀ i : Fin m,
      MvPolynomial.eval (cubePt (R := R) y)
          ((if x i then MvPolynomial.X i else 1 - MvPolynomial.X i) : MvPolynomial (Fin m) R)
        = if x i = y i then 1 else 0 := by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, cubePt]
  simp_rw [h]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `mulExt` 在立方体上确实取值 `f`。 -/
theorem mulExt_eval {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R)
    (y : Fin m → Bool) : MvPolynomial.eval (cubePt (R := R) y) (mulExt (R := R) f) = f y := by
  show MvPolynomial.eval (cubePt (R := R) y)
      (∑ x : Fin m → Bool, MvPolynomial.C (f x) * lagrangeTerm (R := R) x) = f y
  rw [map_sum]
  have hterm : ∀ x : Fin m → Bool,
      MvPolynomial.eval (cubePt (R := R) y) (MvPolynomial.C (f x) * lagrangeTerm (R := R) x)
        = f x * (if x = y then 1 else 0) := by
    intro x
    rw [map_mul, MvPolynomial.eval_C, lagrangeTerm_eval]
  simp_rw [hterm]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- `mulExt` 是多线性的。 -/
theorem mulExt_multilinear {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    Multilinear (mulExt (R := R) f) := by
  by_cases hR : Nontrivial R
  · haveI := hR
    intro j
    show (∑ x : Fin m → Bool, MvPolynomial.C (f x) * lagrangeTerm (R := R) x).degreeOf j ≤ 1
    refine le_trans (MvPolynomial.degreeOf_sum_le j Finset.univ
      (fun x => MvPolynomial.C (f x) * lagrangeTerm (R := R) x)) ?_
    refine Finset.sup_le (fun x _ => ?_)
    exact le_trans (MvPolynomial.degreeOf_C_mul_le (lagrangeTerm (R := R) x) j (f x))
      (lagrangeTerm_multilinear x j)
  · haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have h0 : mulExt (R := R) f = 0 := by
      apply MvPolynomial.ext
      intro d
      exact Subsingleton.elim _ _
    intro j
    show (mulExt (R := R) f).degreeOf j ≤ 1
    rw [h0]
    simp

/-! ## §1 唯一性：立方体取值唯一决定多线性多项式 -/

/-- 多线性 ⇒ 拆出 `X 0` 后得到的一元多项式次数 ≤ 1。 -/
theorem natDegree_finSuccEquiv_le_one {R : Type*} [CommRing R] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) R} (hp : Multilinear p) :
    (MvPolynomial.finSuccEquiv R n p).natDegree ≤ 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply MvPolynomial.ext
  intro m
  show (Polynomial.coeff (MvPolynomial.finSuccEquiv R n p) i).coeff m = 0
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  by_contra hc
  have hm : Finsupp.cons i m ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
  have hle : (Finsupp.cons i m) (0 : Fin (n + 1)) ≤ 1 :=
    (MvPolynomial.degreeOf_le_iff (n := (0 : Fin (n + 1))) (f := p) (d := 1)).mp
      (hp (0 : Fin (n + 1))) (Finsupp.cons i m) hm
  rw [Finsupp.cons_zero] at hle
  omega

/-- 多线性时，`finSuccEquiv` 的每个系数多项仍然多线性。 -/
theorem multilinear_coeff_finSuccEquiv {R : Type*} [CommRing R] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) R} (hp : Multilinear p) (i : ℕ) :
    Multilinear ((MvPolynomial.finSuccEquiv R n p).coeff i) := by
  intro j
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_coeff_finSuccEquiv] at hm
  have hle : (Finsupp.cons i m) j.succ ≤ 1 :=
    (MvPolynomial.degreeOf_le_iff (n := j.succ) (f := p) (d := 1)).mp
      (hp j.succ) (Finsupp.cons i m) hm
  rwa [Finsupp.cons_succ] at hle

/-- 核心引理：多线性多项式在布尔立方体上处处为 `0`，则它恒为 `0`。
    （对变量个数归纳，用 `finSuccEquiv` 拆出 `X 0`。**不需要域、不需要除法。**） -/
theorem eq_zero_of_multilinear_of_cube_zero {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (p : MvPolynomial (Fin m) R),
      Multilinear p → (∀ x : Fin m → Bool, MvPolynomial.eval (cubePt (R := R) x) p = 0) → p = 0
  | 0, p, _hp, hz => by
      haveI : IsEmpty (Fin 0) := ⟨fun i => Nat.not_lt_zero i.val i.isLt⟩
      have hC : p = MvPolynomial.C ((MvPolynomial.isEmptyAlgEquiv (R := R) (σ := Fin 0)) p) := by
        conv_lhs =>
          rw [← AlgEquiv.symm_apply_apply (MvPolynomial.isEmptyAlgEquiv (R := R) (σ := Fin 0)) p]
        rw [MvPolynomial.isEmptyAlgEquiv_symm_apply]
      have h0 : (MvPolynomial.isEmptyAlgEquiv (R := R) (σ := Fin 0)) p = 0 := by
        have h1 := hz (Fin.elim0 : Fin 0 → Bool)
        rwa [hC, MvPolynomial.eval_C] at h1
      rw [hC, h0, map_zero]
  | n + 1, p, hp, hz => by
      have hdeg : (MvPolynomial.finSuccEquiv R n p).natDegree ≤ 1 :=
        natDegree_finSuccEquiv_le_one hp
      obtain ⟨a, b, hPab⟩ :=
        Polynomial.exists_eq_X_add_C_of_natDegree_le_one (p := MvPolynomial.finSuccEquiv R n p) hdeg
      have ha_eq : a = (MvPolynomial.finSuccEquiv R n p).coeff 1 := by
        have h := congrArg (fun q => Polynomial.coeff q 1) hPab
        simpa using h.symm
      have hb_eq : b = (MvPolynomial.finSuccEquiv R n p).coeff 0 := by
        have h := congrArg (fun q => Polynomial.coeff q 0) hPab
        simpa using h.symm
      have ha : Multilinear a := ha_eq ▸ multilinear_coeff_finSuccEquiv hp 1
      have hb : Multilinear b := hb_eq ▸ multilinear_coeff_finSuccEquiv hp 0
      have hev : ∀ (s : Fin n → Bool) (y : R),
          MvPolynomial.eval (Fin.cons y (cubePt (R := R) s)) p
            = MvPolynomial.eval (cubePt (R := R) s) a * y + MvPolynomial.eval (cubePt (R := R) s) b := by
        intro s y
        rw [MvPolynomial.eval_eq_eval_mv_eval' (cubePt (R := R) s) y p, hPab]
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hb0 : ∀ s : Fin n → Bool, MvPolynomial.eval (cubePt (R := R) s) b = 0 := by
        intro s
        have h1 := hz (Fin.cons false s)
        rw [cubePt_cons_false] at h1
        rw [hev s 0] at h1
        simpa using h1
      have ha0 : ∀ s : Fin n → Bool, MvPolynomial.eval (cubePt (R := R) s) a = 0 := by
        intro s
        have h1 := hz (Fin.cons true s)
        rw [cubePt_cons_true] at h1
        rw [hev s 1] at h1
        rw [hb0 s] at h1
        simpa using h1
      have haZ : a = 0 := eq_zero_of_multilinear_of_cube_zero n a ha ha0
      have hbZ : b = 0 := eq_zero_of_multilinear_of_cube_zero n b hb hb0
      have hP0 : MvPolynomial.finSuccEquiv R n p = 0 := by
        rw [hPab, haZ, hbZ]; simp
      exact (MvPolynomial.finSuccEquiv R n).injective (by simpa using hP0)

/-- 多线性在减法下封闭。 -/
theorem multilinear_sub {R : Type*} [CommRing R] {m : ℕ} {p q : MvPolynomial (Fin m) R}
    (hp : Multilinear p) (hq : Multilinear q) : Multilinear (p - q) := by
  intro i
  have hC : (MvPolynomial.C (-1 : R) : MvPolynomial (Fin m) R) = -1 := by
    rw [map_neg, map_one]
  have hpq : p - q = p + MvPolynomial.C (-1 : R) * q := by
    rw [hC, sub_eq_add_neg, neg_mul, one_mul]
  rw [hpq]
  refine le_trans (MvPolynomial.degreeOf_add_le i p (MvPolynomial.C (-1 : R) * q)) ?_
  refine max_le (hp i) ?_
  exact le_trans (MvPolynomial.degreeOf_C_mul_le q i (-1 : R)) (hq i)

/-- **§1 主定理**：任给布尔立方体上的取值，多线性多项式**至多一个**。 -/
theorem multilinear_unique {R : Type*} [CommRing R] {m : ℕ} {p q : MvPolynomial (Fin m) R}
    (hp : Multilinear p) (hq : Multilinear q)
    (h : ∀ x : Fin m → Bool,
      MvPolynomial.eval (cubePt (R := R) x) p = MvPolynomial.eval (cubePt (R := R) x) q) :
    p = q := by
  have hr : Multilinear (p - q) := multilinear_sub hp hq
  have hz : ∀ x : Fin m → Bool, MvPolynomial.eval (cubePt (R := R) x) (p - q) = 0 := by
    intro x
    rw [map_sub, h x, sub_self]
  have h0 := eq_zero_of_multilinear_of_cube_zero m (p - q) hr hz
  exact sub_eq_zero.mp h0

/-! ## §2 主定理：存在性 -/

/-- **§2 主定理**：任给布尔立方体上的取值，**存在**多线性多项式取这些值。 -/
theorem multilinear_exists {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    ∃ p : MvPolynomial (Fin m) R, Multilinear p ∧
      ∀ x : Fin m → Bool, MvPolynomial.eval (cubePt (R := R) x) p = f x :=
  ⟨mulExt (R := R) f, mulExt_multilinear f, mulExt_eval f⟩

/-- 唯一性：任何多线性且在立方体上取 `f` 的多项式都等于 `mulExt f`。 -/
theorem mulExt_unique {R : Type*} [CommRing R] {m : ℕ} {p : MvPolynomial (Fin m) R}
    {f : (Fin m → Bool) → R} (hp : Multilinear p)
    (h : ∀ x : Fin m → Bool, MvPolynomial.eval (cubePt (R := R) x) p = f x) :
    p = mulExt f :=
  multilinear_unique hp (mulExt_multilinear f) (fun x => by rw [h x, mulExt_eval])

/-! ## §3 反例：去掉「多线性」，唯一性立刻失效 -/

/-- 在 `ZMod 3` 上，`X` 与 `X²` 在布尔立方体 `{0,1}` 上取值相同，但两者**不同**
    （在 `x = 2` 处，`2 ≠ 4 = 1`）。这说明「多线性」条件不可去。 -/
theorem uniqueness_fails_without_multilinear :
    ∃ p q : MvPolynomial (Fin 1) (ZMod 3),
      (∀ x : Fin 1 → Bool,
        MvPolynomial.eval (cubePt (R := ZMod 3) x) p = MvPolynomial.eval (cubePt (R := ZMod 3) x) q) ∧
        p ≠ q := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, ?_, ?_⟩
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

/-! ## §4 位编码接口 -/

/-- 代数 oracle（位编码口径）：查询串先解码成布尔立方体上的点，再用布尔函数 `f` 回答。
    `enc` 的具体编码方式由后续卡片定义；这里只保证类型落回 `List Bool → Bool`。 -/
def algOracle {m : ℕ} (f : (Fin m → Bool) → Bool) (enc : List Bool → Option (Fin m → Bool)) :
    List Bool → Bool :=
  fun w => match enc w with
    | some x => f x
    | none => false

/-- 它确实是 `Bool` 值：与 `OTM.ostep` 需要的 oracle 形状 `List Bool → Bool` 完全一致。 -/
theorem algOracle_isBoolValued {m : ℕ} (f : (Fin m → Bool) → Bool)
    (enc : List Bool → Option (Fin m → Bool)) :
    ∀ w : List Bool, algOracle f enc w = true ∨ algOracle f enc w = false := by
  intro w
  cases h : enc w with
  | none => simp [algOracle, h]
  | some x => cases hx : f x <;> simp [algOracle, h, hx]

/-- 形状检查：`algOracle f enc` 可以直接作为 `OTM.ostep` 的 oracle 参数。 -/
example {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) {m : ℕ}
    (f : (Fin m → Bool) → Bool) (enc : List Bool → Option (Fin m → Bool)) (c : OCfg Q Γ) :
    OCfg Q Γ := M.ostep (algOracle f enc) c

end PvsNP

