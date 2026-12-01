/-
  PvsNP/MobiusInversion.lean

  布尔格上的 Möbius 反演，以及 `mulExt` 的**一般系数公式**（S2-N112）。

  背景：`AlgDegree.mulExt_coeff_int` 只处理「`f` 在立方体上取值 ∈ {0,1}」这一档，
  它证明系数是某个整数 `c : ℤ` 经 `ℤ → R` 强转而来，但**没有给出 `c` 的显式表达式**。
  `ALGEBRAIZATION.md` 的「明确的缺口」第 3 条要求把系数账补到任意 `f : cube → R`；
  这正是 Möbius 反演的用武之地。

  本文件内容（**不重复已有定理**：次数上界沿用 `AlgDegree.totalDegree_mulExt_le`）：

  §1  Boole 格的 zeta / Möbius 变换（在 `Finset (Fin m)` 上）
  §2  Möbius 反演主恒等式             `mobiusSum_zetaSum`
  §3  多线性多项式在立方体顶点上的取值 = 系数的 zeta 变换   `eval_cubeVec_eq_zeta`
  §4  一般系数公式（任意交换环）       `mulExt_coeff_general`
  §5  与 0/1 档 `AlgDegree.mulExt_coeff_int` 对齐，以及边界自检

  设计要点：**系数环是一般交换环 `[CommRing R]`，绝不用 `Nat`（没有负号）**；
  `(-1)^k` 在 `ℤ`、`ZMod p` 上都能算（§5 给实例）。
-/
import PvsNP.AlgDegree
import PvsNP.AlgExtFormula
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace PvsNP

open Finset

variable {m : ℕ}

/-! ## §1 Boole 格的 zeta / Möbius 变换 -/

/-- 集合和变换（zeta）：`g ↦ (S ↦ ∑_{T ⊆ S} g T)`。 -/
def zetaSum {R : Type*} [AddCommMonoid R] {m : ℕ} (g : Finset (Fin m) → R)
    (S : Finset (Fin m)) : R :=
  ∑ T ∈ S.powerset, g T

/-- Möbius 变换：`g ↦ (S ↦ ∑_{T ⊆ S} (-1)^{|S|-|T|} g T)`。
    这就是 Boole 格上的 Möbius 函数 `μ(T,S) = (-1)^{|S|-|T|}` 的卷积。 -/
def mobiusSum {R : Type*} [Ring R] {m : ℕ} (g : Finset (Fin m) → R)
    (S : Finset (Fin m)) : R :=
  ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * g T

/-- zeta 变换在 `insert` 下拆成「不含 `a`」与「含 `a`」两部分。 -/
theorem zetaSum_insert {R : Type*} [AddCommMonoid R] {m : ℕ}
    (g : Finset (Fin m) → R) {a : Fin m} {s : Finset (Fin m)} (ha : a ∉ s) :
    zetaSum g (insert a s) = zetaSum g s + zetaSum (fun u => g (insert a u)) s := by
  unfold zetaSum
  rw [Finset.sum_powerset_insert ha]

/-! ## §2 Möbius 反演 -/

/-- `(-1)^{a-b} = (-1)^a · (-1)^b`（`b ≤ a` 时有意义，因 `a-b` 与 `a+b` 同奇偶）。 -/
theorem neg_one_pow_sub {R : Type*} [Ring R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ (a - b) = (-1) ^ a * (-1) ^ b := by
  rw [← pow_add]
  have hab : a + b = (a - b) + 2 * b := by omega
  rw [hab, pow_add]
  have h2 : (-1 : R) ^ (2 * b) = 1 := by
    rw [pow_mul]; simp
  rw [h2, mul_one]

/-- 一个顶点侧的符号账：把 `n+1` 层的指数换成 `n` 层，多出一个 `-1`。 -/
theorem coeff_insert_sub {R : Type*} [Ring R] {n k : ℕ} (hk : k ≤ n) :
    (-1 : R) ^ (n + 1 - k) = -((-1) ^ (n - k)) := by
  rw [neg_one_pow_sub (R := R) (a := n + 1) (b := k) (by omega)]
  rw [show (-1 : R) ^ (n + 1) = (-1) ^ n * (-1) from pow_succ _ _]
  rw [show (-1 : R) ^ (n - k) = (-1) ^ n * (-1) ^ k from neg_one_pow_sub hk]
  rw [mul_neg, mul_one, neg_mul]

/-- 两个顶点同时加一时指数不变。 -/
theorem coeff_insert_insert_sub {R : Type*} [Ring R] (n k : ℕ) :
    (-1 : R) ^ (n + 1 - (k + 1)) = (-1) ^ (n - k) := by
  congr 1
  omega

/-- **§2 主定理**：zeta 与 Möbius 互为逆变换（`Möbius ∘ zeta = id`）。
    这是 Boole 格 `2^m` 个点上标准的 Möbius 反演；
    用 `Finset.sum_powerset_insert` 对基底集合归纳，符号账由 §1 的两条 `(-1)` 引理吸收。 -/
theorem mobiusSum_zetaSum {R : Type*} [CommRing R] {m : ℕ} :
    ∀ (S : Finset (Fin m)) (g : Finset (Fin m) → R), mobiusSum (zetaSum g) S = g S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro g
      simp [mobiusSum, zetaSum]
  | insert a s ha ih =>
      intro g
      -- 「不含 a」的一半
      have h1 : (∑ t ∈ s.powerset, (-1 : R) ^ (s.card + 1 - t.card) * zetaSum g t)
          = -mobiusSum (zetaSum g) s := by
        rw [mobiusSum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hk : t.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
        rw [coeff_insert_sub hk]
        ring
      -- 「含 a」的一半
      have h2 : (∑ t ∈ s.powerset, (-1 : R) ^ (s.card + 1 - (insert a t).card)
            * zetaSum g (insert a t))
          = mobiusSum (zetaSum g) s
            + mobiusSum (zetaSum (fun u => g (insert a u))) s := by
        have hpt : ∀ t ∈ s.powerset,
            (-1 : R) ^ (s.card + 1 - (insert a t).card) * zetaSum g (insert a t)
              = (-1) ^ (s.card - t.card)
                  * (zetaSum g t + zetaSum (fun u => g (insert a u)) t) := by
          intro t ht
          have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hat, coeff_insert_insert_sub, zetaSum_insert g hat]
        rw [Finset.sum_congr rfl hpt]
        simp only [mul_add]
        rw [Finset.sum_add_distrib, mobiusSum, mobiusSum]
      rw [mobiusSum, Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, h1, h2,
        ih (fun u => g (insert a u))]
      ring

/-! ## §3 立方体顶点的位编码 -/

/-- 把子集 `T ⊆ Fin m` 读成布尔点（真正的取 `true` 的位置是 `T`）。 -/
def boolIndicator {m : ℕ} (T : Finset (Fin m)) : Fin m → Bool :=
  fun i => decide (i ∈ T)

/-- 立方体顶点 `T` 在环 `R` 中的 `0/1` 坐标。 -/
def cubeVec {R : Type*} [Zero R] [One R] {m : ℕ} (T : Finset (Fin m)) : Fin m → R :=
  cubePt (R := R) (boolIndicator T)

@[simp] theorem cubeVec_apply {R : Type*} [Zero R] [One R] {m : ℕ}
    (T : Finset (Fin m)) (i : Fin m) : cubeVec (R := R) T i = if i ∈ T then 1 else 0 := by
  unfold cubeVec cubePt boolIndicator
  by_cases h : i ∈ T <;> simp [h]

theorem cubeVec_eq_cubePt {R : Type*} [Zero R] [One R] {m : ℕ} (T : Finset (Fin m)) :
    cubeVec (R := R) T = cubePt (R := R) (boolIndicator T) := rfl

/-- 任一布尔点都等于某个子集的指示向量。 -/
theorem boolIndicator_filter_eq {m : ℕ} (x : Fin m → Bool) :
    boolIndicator (Finset.univ.filter (fun i => x i)) = x := by
  funext i
  simp only [boolIndicator, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> simp

/-! ## §4 单项式指数向量，以及多线性多项式的顶点取值 -/

/-- 平方自由单项式 `∏_{i∈S} X_i` 的指数向量（每个变量指数 0 或 1）。 -/
noncomputable def monoExp {m : ℕ} (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  Finsupp.onFinset S (fun i => if i ∈ S then 1 else 0)
    (fun i hi => by by_contra h; simp [h] at hi)

@[simp] theorem monoExp_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    monoExp S i = if i ∈ S then 1 else 0 := by
  simp [monoExp]

@[simp] theorem support_monoExp {m : ℕ} (S : Finset (Fin m)) : (monoExp S).support = S := by
  ext i
  rw [Finsupp.mem_support_iff, monoExp_apply]
  by_cases h : i ∈ S <;> simp [h]

theorem monoExp_injective {m : ℕ} : Function.Injective (monoExp (m := m)) := by
  intro S S' h
  have := congrArg Finsupp.support h
  simpa using this

/-- 平方自由的 `Finsupp` 由其支撑唯一决定。 -/
theorem eq_monoExp_support {m : ℕ} {d : Fin m →₀ ℕ} (h : ∀ i, d i ≤ 1) :
    monoExp d.support = d := by
  ext i
  rw [monoExp_apply]
  by_cases hi : i ∈ d.support
  · rw [ite_eq_left hi]
    have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle : d i ≤ 1 := h i
    omega
  · rw [ite_eq_right hi]
    exact (Finsupp.notMem_support_iff.mp hi).symm

/-- 多线性多项式支撑里的单项式是平方自由的。 -/
theorem squarefree_of_mem_support {R : Type*} [CommRing R] {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : Multilinear p) {d : Fin m →₀ ℕ}
    (hd : d ∈ p.support) (i : Fin m) : d i ≤ 1 :=
  (MvPolynomial.degreeOf_le_iff (n := i) (f := p) (d := 1)).mp (hp i) d hd

/-- 单项式在立方体顶点上的取值：`1` 当支撑被 `T` 包含，否则 `0`。 -/
theorem eval_prod_cubeVec {R : Type*} [CommRing R] {m : ℕ}
    (s : Fin m →₀ ℕ) (T : Finset (Fin m)) :
    (∏ i ∈ s.support, cubeVec (R := R) T i ^ s i) = if s.support ⊆ T then 1 else 0 := by
  by_cases hsub : s.support ⊆ T
  · rw [ite_eq_left hsub]
    refine Finset.prod_eq_one (fun i hi => ?_)
    rw [cubeVec_apply, ite_eq_left (hsub hi), one_pow]
  · rw [ite_eq_right hsub]
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp hsub
    have hfac : cubeVec (R := R) T i ^ s i = 0 := by
      rw [cubeVec_apply, ite_eq_right hiT]
      exact zero_pow (Finsupp.mem_support_iff.mp hi)
    exact Finset.prod_eq_zero hi hfac

/-- **§4 主定理**：多线性多项式在顶点 `T` 上的取值，正好是它各项系数关于
    「子集支撑」的 zeta 变换：`p(cubeVec T) = ∑_{S ⊆ T} coeff(X_S)`。
    换言之，`p` 的系数表就是 `p` 在立方体上的取值表的 Möbius 逆。 -/
theorem eval_cubeVec_eq_zeta {R : Type*} [CommRing R] {m : ℕ}
    (p : MvPolynomial (Fin m) R) (hp : Multilinear p) (T : Finset (Fin m)) :
    MvPolynomial.eval (cubeVec (R := R) T) p = ∑ S ∈ T.powerset, p.coeff (monoExp S) := by
  classical
  rw [MvPolynomial.eval_eq]
  simp_rw [eval_prod_cubeVec]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hbij : (∑ d ∈ p.support.filter (fun d => d.support ⊆ T), p.coeff d : R)
      = (∑ S ∈ T.powerset.filter (fun S => monoExp S ∈ p.support), p.coeff (monoExp S) : R) := by
    refine Finset.sum_bij (M := R) (s := p.support.filter (fun d => d.support ⊆ T))
      (t := T.powerset.filter (fun S => monoExp S ∈ p.support))
      (f := fun d => p.coeff d) (g := fun S => p.coeff (monoExp S))
      (fun d _ => d.support) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_supp, hd_sub⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hd_sub, by
        rw [eq_monoExp_support (squarefree_of_mem_support hp hd_supp)]
        exact hd_supp⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hs1 := squarefree_of_mem_support hp (Finset.mem_filter.mp hd₁).1
      have hs2 := squarefree_of_mem_support hp (Finset.mem_filter.mp hd₂).1
      rw [← eq_monoExp_support hs1, ← eq_monoExp_support hs2, heq]
    · intro S hS
      obtain ⟨hS_pow, hS_supp⟩ := Finset.mem_filter.mp hS
      exact ⟨monoExp S, Finset.mem_filter.mpr
        ⟨hS_supp, by rw [support_monoExp]; exact Finset.mem_powerset.mp hS_pow⟩, by simp⟩
    · intro d hd
      have hs := squarefree_of_mem_support hp (Finset.mem_filter.mp hd).1
      rw [eq_monoExp_support hs]
  have hzero : (∑ S ∈ T.powerset.filter (fun S => monoExp S ∈ p.support), p.coeff (monoExp S) : R)
      = (∑ S ∈ T.powerset, p.coeff (monoExp S) : R) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun S hS hSnot => ?_)
    have hmem : monoExp S ∉ p.support :=
      fun hc => hSnot (Finset.mem_filter.mpr ⟨hS, hc⟩)
    exact MvPolynomial.notMem_support_iff.mp hmem
  rw [hbij, hzero]

/-! ## §5 `mulExt` 的一般系数公式 -/

/-- **§5 主定理（缺口第 3 条的正面回答）**：对**任意** `f : (Fin m → Bool) → R`
    （取值不限 0/1，`R` 任意交换环），`mulExt f` 在单项式 `∏_{i∈S} X_i` 上的系数是
    Boole 格上的 Möbius 反演：
    `∑_{T ⊆ S} (-1)^{|S|-|T|} · f(indicator T)`。

    证明：`mulExt f` 多线性（`mulExt_multilinear`），故 `eval` 等于系数的 zeta 变换
    （`eval_cubeVec_eq_zeta`）；而 `eval` 又等于 `f`（`mulExt_eval`）。
    两边套 `Möbius ∘ zeta = id`（`mobiusSum_zetaSum`）即得。 -/
theorem mulExt_coeff_general {R : Type*} [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → R) (S : Finset (Fin m)) :
    (mulExt (R := R) f).coeff (monoExp S)
      = ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (boolIndicator T) := by
  classical
  have hp : Multilinear (mulExt (R := R) f) := mulExt_multilinear f
  have hzeta : ∀ T : Finset (Fin m),
      zetaSum (fun U => (mulExt (R := R) f).coeff (monoExp U)) T = f (boolIndicator T) := by
    intro T
    rw [zetaSum, ← eval_cubeVec_eq_zeta (mulExt (R := R) f) hp T]
    exact mulExt_eval (R := R) f (boolIndicator T)
  have h := mobiusSum_zetaSum (R := R) S
    (fun U => (mulExt (R := R) f).coeff (monoExp U))
  rw [show zetaSum (fun U => (mulExt (R := R) f).coeff (monoExp U))
        = fun T => f (boolIndicator T) from funext hzeta] at h
  rw [← h, mobiusSum]

/-! ## §6 与 0/1 档对齐（`AlgDegree.mulExt_coeff_int`）+ 边界自检 -/

/-- **§6 对齐定理**：把 `f` 看成 `Bool → R` 的 `0/1` 值函数。新的一般公式给出的
    `R`-系数，**恰好是** `ℤ` 上 Möbius 和（即 `AlgDegree.mulExt_coeff_int` 所
    保证存在的那个整数）经 `ℤ → R` 强转的结果。

    这就把新公式接回了旧定理：`mulExt_coeff_int` 说系数是某个 `(c : R)` 而说不出 `c`；
    本条把 `c` 显式写出来，并在任意 `R` 上验证二者一致——不是另起一套理论。 -/
theorem mulExt_coeff_int_agrees {R : Type*} [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → Bool) (S : Finset (Fin m)) :
    (mulExt (R := R) (fun x => if f x then (1 : R) else 0)).coeff (monoExp S)
      = ((∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card)
            * (if f (boolIndicator T) then (1 : ℤ) else 0) : ℤ) : R) := by
  rw [mulExt_coeff_general]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Int.cast_mul, Int.cast_pow]
  have hbase : ((-1 : ℤ) : R) = -1 := by norm_num
  rw [hbase]
  congr 1
  by_cases h : f (boolIndicator T) <;> simp [h]

/-- 边界：`S = ∅` ⟹ 常数项就是「全 false 顶点」上的 `f` 值。 -/
theorem mulExt_coeff_empty {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    (mulExt (R := R) f).coeff (monoExp (∅ : Finset (Fin m)))
      = f (boolIndicator (∅ : Finset (Fin m))) := by
  rw [mulExt_coeff_general]
  simp

/-- 边界：`S = univ` ⟹ 系数是遍历全部 `2^m` 个子集的 Möbius 和。 -/
theorem mulExt_coeff_univ {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    (mulExt (R := R) f).coeff (monoExp (Finset.univ : Finset (Fin m)))
      = ∑ T : Finset (Fin m), (-1 : R) ^ (m - T.card) * f (boolIndicator T) := by
  rw [mulExt_coeff_general]
  have hpu : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by
    ext T
    simp
  rw [hpu, Finset.card_univ]
  simp

/-- 边界 `m = 0`：立方体只有一个点，唯一系数就是常数项。 -/
example (f : (Fin 0 → Bool) → ℤ) :
    (mulExt (R := ℤ) f).coeff (monoExp (∅ : Finset (Fin 0)))
      = f (boolIndicator (∅ : Finset (Fin 0))) :=
  mulExt_coeff_empty f

/-- 系数环不是 `Nat`：`ZMod p` 上同样成立（有负号，故 `Nat` 不行）。 -/
example (f : (Fin 2 → Bool) → ZMod 3) (S : Finset (Fin 2)) :
    (mulExt (R := ZMod 3) f).coeff (monoExp S)
      = ∑ T ∈ S.powerset, (-1 : ZMod 3) ^ (S.card - T.card) * f (boolIndicator T) :=
  mulExt_coeff_general f S

/-- §6 次数对照：**不重复造**。总次数上界已有 `AlgDegree.totalDegree_mulExt_le`；
    §5 的系数公式给出的每个指标都是子集 `S`（`|S| ≤ m`），与之相容。 -/
example {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R) :
    (mulExt (R := R) f).totalDegree ≤ m :=
  totalDegree_mulExt_le f

end PvsNP
