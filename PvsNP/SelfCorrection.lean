/-
  PvsNP/SelfCorrection.lean

  **自校正（self-correction）的数学核心：单变量根计数 + 沿随机直线的坏点计数
  + 「`d+1` 个点定 `d` 次多项式」的唯一性。**

  上游：`PvsNP/LowDegreeTest.lean`（Schwartz–Zippel 的差形态，已含 `n·d/|F|` 概率界），
  Mathlib `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'`（根的个数版
  「次数 < 点数 ⇒ 零多项式」）与 `Polynomial.card_roots'`。

  ## 结构

  §1 单变量核心
     * `card_roots_le`：`f ≠ 0`、`natDegree f ≤ d` ⇒ `#{t | f(t) = 0} ≤ d`；
     * `root_prob_le`：同一件事的概率形式 `Pr_{t 均匀}[f(t)=0] ≤ d/|F|`；
     * `interp_unique`：两个 `natDegree ≤ d` 的多项式在 `d+1` 个点上相等 ⇒ 相等
       （即「`d+1` 个点确定 `d` 次多项式」，靠 `natDegree < #T` 的根计数）。

  §2 沿随机直线限制 `t ↦ y + t·z`
     * `linePt y z t`：点 `fun i => y i + t * z i`；
     * `linePoly P y z`：把 `P` 限制到这条直线上的**单变量**多项式
       `∑_{m ∈ P.support} P.coeff m · ∏ i, (C (y i) + X * C (z i)) ^ m i`；
     * `linePoly_eval`：`(linePoly P y z).eval t = eval (linePt y z t) P`；
     * `linePoly_natDegree_le`：`natDegree (linePoly P y z) ≤ P.totalDegree`
       （逐单项式 `∑ i, m i ≤ totalDegree`）；
     * `linePoly_root_card_le` / `linePoly_root_prob_le`：固定 `y,z`，坏 `t`
       （`P(y+t·z)=0`）至多 `d` 个，比例 `≤ d/|F|`。

  §3 坏 `z` 的计数（自校正的第一步计数）
     * `badZ B y T`：`T` 里某个 `t` 使 `y + t·z` 落进坏点集 `B` 的 `z` 之集；
     * `badZ_card_le`：`#(badZ B y T) ≤ #T · #B`。对于固定的 `t ≠ 0`，映射
       `z ↦ y + t·z` 是 `F^n` 上的双射 ⇒ `#{z | y+t·z ∈ B} = #B`；再对 `t ∈ T` 做并集上界。
     * `badZ_prob_le`：`#(badZ)/|F|^n ≤ #T · (#B/|F|^n)`。
     * `badZ_card_le_d1`：具体数值一例（`#T=2`、`#B=3` ⇒ `#badZ ≤ 6`）。

  §4 自校正引理（自校正的第二步计数 + 结论）
     * `selfCorrection`：设 `Ã` 在 `B` 外与 `P` 一致，`y` 是目标点，`T` 是 `d+1` 个
       非零点构成的集合。则存在坏 `z` 集 `Z`（`#Z ≤ (d+1)·#B`），使得只要
       `z ∉ Z`，**任何** `natDegree ≤ d` 且在第 `T` 条查询上等于 `Ã (y+t·z)` 的
       多项式 `g`，都满足 `g.eval 0 = P(y)`。
     * `selfCorrection_prob`：上述计数除以 `|F|^n`，若 `#B/|F|^n ≤ ε` 则坏 `z` 比例
       `≤ (d+1)·ε`。

  ## 诚实边界（必须读）

  1. **这是自校正的数学核心，不是 algebrization 定理。** 没有「把任意 oracle 归约到
     代数 oracle」的归约，没有查询次数 / 域大小 / 次数的代价记账，没有任意长度查询的
     扩展族。这里只有：单变量根计数、直线限制、坏 `z` 的并集上界、插值唯一性。
  2. **`linePoly P y z` 非零是 §2/§3 的前提假设**（`hz`）。「对随机 `z`，限制非零」
     本身是另一条 Schwartz–Zippel 型陈述（`LowDegreeTest` 里只有**点求值**版的
     `≤ n·d/|F|`，没有「整条直线限制恒为零」的版本）。这是**明确命名的缺口**：
     `restriction_generic`（若 `P ≠ 0` 则随机 `z` 的限制非零，比例 `≤ totalDegree/|F|`）
     本文件**未证**。
  3. **插值算法没构造。** §4 只证「任何满足查询值、次数 ≤ d 的 `g` 都给出正确答案」，
     即**唯一性**；没有构造 Lagrange 插值多项式，也没有证它存在（存在的标准构造见
     Mathlib `Polynomial.lagrange`，本文件未用）。
  4. 这里 `Ã` 是**任意函数**（只要求 `B` 外等于 `P` 的多项式求值），不是可计算/多项式
     时间的 oracle；§4 不涉及计算模型。

  硬约束：零 `sorry` / 零 `admit` / 零新增 `axiom`。只新建本文件。
-/
import PvsNP.LowDegreeTest
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

set_option autoImplicit false

namespace PvsNP

namespace SelfCorrection

open Polynomial

/-- `ℚ≥0` 里同分母除法的单调性：`a ≤ b ⇒ a/c ≤ b/c`。 -/
theorem div_le_div_right_nn {a b c : ℚ≥0} (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h zero_le

/-! ## §1 单变量核心 -/

/-- **单变量根计数（基数形式）。**

若 `f ≠ 0 : F[X]` 且 `natDegree f ≤ d`，则 `f` 在 `F` 里至多有 `d` 个根。

直接用 Mathlib 的 `eq_zero_of_natDegree_lt_card_of_eval_eq_zero'`：若根集 `s` 满足
`natDegree f < #s`，则 `f = 0`，与 `hf` 矛盾。 -/
theorem card_roots_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {f : F[X]}
    (hf : f ≠ 0) {d : ℕ} (hd : f.natDegree ≤ d) :
    (Finset.univ.filter (fun t : F => f.eval t = 0)).card ≤ d := by
  by_contra h
  push Not at h
  have hlt : f.natDegree < (Finset.univ.filter (fun t : F => f.eval t = 0)).card :=
    lt_of_le_of_lt hd h
  have hzero : f = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f _ (fun i hi => (Finset.mem_filter.mp hi).2) hlt
  exact hf hzero

/-- **单变量根计数的概率形式**：均匀随机取 `t : F`，`f(t) = 0` 的概率 `≤ d/|F|`。 -/
theorem root_prob_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {f : F[X]}
    (hf : f ≠ 0) {d : ℕ} (hd : f.natDegree ≤ d) :
    ((Finset.univ.filter (fun t : F => f.eval t = 0)).card : ℚ≥0) / (Fintype.card F : ℚ≥0)
      ≤ (d : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  have h : ((Finset.univ.filter (fun t : F => f.eval t = 0)).card : ℚ≥0) ≤ (d : ℚ≥0) := by
    exact_mod_cast card_roots_le hf hd
  exact div_le_div_right_nn h

/-- **「`d+1` 个点确定 `d` 次多项式」（插值唯一性）。**

若 `f, g : F[X]` 都满足 `natDegree ≤ d`，且在 `d+1` 个点构成的集合 `T` 上逐点相等，
则 `f = g`。证明：`max natDegree < #T` 时 Mathlib 的
`eq_of_natDegree_lt_card_of_eval_eq'` 直接给 `f = g`。 -/
theorem interp_unique {F : Type*} [Field F] {d : ℕ} {T : Finset F} (hT : T.card = d + 1)
    {f g : F[X]} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hagree : ∀ t ∈ T, f.eval t = g.eval t) : f = g := by
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' f g T hagree ?_
  rw [hT]
  exact Nat.lt_succ_of_le (max_le hf hg)

/-! ## §2 沿随机直线的限制 -/

/-- 直线 `t ↦ y + t·z` 上的点。 -/
def linePt {n : ℕ} {F : Type*} [Field F] (y z : Fin n → F) (t : F) : Fin n → F :=
  fun i => y i + t * z i

/-- 直线上的点：`t = 0` 时回到 `y`。 -/
@[simp] theorem linePt_zero {n : ℕ} {F : Type*} [Field F] (y z : Fin n → F) :
    linePt y z 0 = y := by
  funext i
  simp [linePt]

/-- **把多元多项式限制到直线 `t ↦ y + t·z` 得到的单变量多项式。**

`∑_{m ∈ P.support} P.coeff m · ∏ i, (C (y i) + X * C (z i)) ^ (m i)`。 -/
noncomputable def linePoly {n : ℕ} {F : Type*} [Field F]
    (P : MvPolynomial (Fin n) F) (y z : Fin n → F) : F[X] :=
  ∑ m ∈ P.support, Polynomial.C (P.coeff m) *
    ∏ i : Fin n, (Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)) ^ (m i)

/-- **求值一致**：直线限制在 `t` 处求值 = `P` 在 `y + t·z` 处求值。 -/
theorem linePoly_eval {n : ℕ} {F : Type*} [Field F]
    (P : MvPolynomial (Fin n) F) (y z : Fin n → F) (t : F) :
    (linePoly P y z).eval t = MvPolynomial.eval (linePt y z t) P := by
  rw [MvPolynomial.eval_eq']
  rw [show (Polynomial.eval t) = (⇑(Polynomial.evalRingHom t)) from rfl]
  simp only [linePoly]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [map_mul, map_prod]
  congr 1
  · simp
  · refine Finset.prod_congr rfl ?_
    intro i _
    rw [map_pow, map_add, map_mul]
    simp [linePt]

/-- **次数界**：直线限制的次数不超过 `P.totalDegree`。

逐单项式：`natDegree (∏ i, (C (y i) + X * C (z i)) ^ m i) ≤ ∑ i, m i`
（每个因子的次数 `≤ 1`），而 `∑ i, m i = m.sum (fun _ e => e) ≤ P.totalDegree`
（`MvPolynomial.le_totalDegree`）。 -/
theorem linePoly_natDegree_le {n : ℕ} {F : Type*} [Field F]
    (P : MvPolynomial (Fin n) F) (y z : Fin n → F) :
    (linePoly P y z).natDegree ≤ P.totalDegree := by
  simp only [linePoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro m hm
  -- 单个单项式：先抹掉系数，再用 `natDegree_prod_le` 拆成逐变量之和
  calc (Polynomial.C (P.coeff m) *
        ∏ i : Fin n, (Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)) ^ (m i)).natDegree
      ≤ (∏ i : Fin n, (Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)) ^ (m i)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i : Fin n, ((Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)) ^ (m i)).natDegree :=
        Polynomial.natDegree_prod_le (s := Finset.univ)
          (f := fun i : Fin n =>
            (Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)) ^ (m i))
    _ ≤ ∑ i : Fin n, m i := by
        refine Finset.sum_le_sum ?_
        intro i _
        calc ((Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)) ^ (m i)).natDegree
            ≤ m i * (Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i)).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ m i * 1 := Nat.mul_le_mul_left _ (by
              calc (Polynomial.C (y i) + Polynomial.X * Polynomial.C (z i) : F[X]).natDegree
                  ≤ max (Polynomial.C (y i)).natDegree (Polynomial.X * Polynomial.C (z i)).natDegree :=
                    Polynomial.natDegree_add_le _ _
                _ ≤ 1 := by
                    rw [max_le_iff]
                    refine ⟨?_, ?_⟩
                    · rw [Polynomial.natDegree_C]
                      exact zero_le
                    · calc (Polynomial.X * Polynomial.C (z i) : F[X]).natDegree
                          ≤ Polynomial.X.natDegree + (Polynomial.C (z i)).natDegree :=
                            Polynomial.natDegree_mul_le
                        _ = 1 := by rw [Polynomial.natDegree_X, Polynomial.natDegree_C])
          _ = m i := Nat.mul_one _
    _ = m.sum (fun _ e => e) := by
        rw [Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ _)
          (fun x _ hx => by
            by_contra h
            exact hx (Finsupp.mem_support_iff.mpr h))).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

/-- **固定直线的坏 `t` 计数**：若限制多项式非零且 `totalDegree ≤ d`，则使
`P(y+t·z) = 0` 的 `t` 至多 `d` 个。 -/
theorem linePoly_root_card_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (y z : Fin n → F) (hz : linePoly P y z ≠ 0) {d : ℕ}
    (hd : P.totalDegree ≤ d) :
    (Finset.univ.filter (fun t : F => (linePoly P y z).eval t = 0)).card ≤ d :=
  card_roots_le hz (le_trans (linePoly_natDegree_le P y z) hd)

/-- **固定直线的坏 `t` 概率界**：`Pr_{t 均匀}[P(y+t·z) = 0] ≤ d/|F|`。 -/
theorem linePoly_root_prob_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (y z : Fin n → F) (hz : linePoly P y z ≠ 0) {d : ℕ}
    (hd : P.totalDegree ≤ d) :
    ((Finset.univ.filter (fun t : F => (linePoly P y z).eval t = 0)).card : ℚ≥0)
        / (Fintype.card F : ℚ≥0) ≤ (d : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
  root_prob_le hz (le_trans (linePoly_natDegree_le P y z) hd)

/-! ## §3 坏 `z` 的计数 -/

/-- 「坏 `z`」集合：存在 `t ∈ T` 使 `y + t·z` 落在坏点集 `B` 里。 -/
def badZ {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset (Fin n → F)) (y : Fin n → F) (T : Finset F) : Finset (Fin n → F) :=
  T.biUnion (fun t => Finset.univ.filter (fun z => linePt y z t ∈ B))

/-- **坏 `z` 的并集上界**：`#(badZ B y T) ≤ #T · #B`。

固定 `t ∈ T`（`t ≠ 0`，由 `0 ∉ T` 保证），`z ↦ y + t·z` 是双射，故
`#{z | y+t·z ∈ B} = #B`；再对 `t ∈ T` 做 `Finset.card_biUnion_le`。 -/
theorem badZ_card_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset (Fin n → F)) (y : Fin n → F) (T : Finset F) (hT0 : (0 : F) ∉ T) :
    (badZ B y T).card ≤ T.card * B.card := by
  have hstep : ∀ t ∈ T,
      (Finset.univ.filter (fun z : Fin n → F => linePt y z t ∈ B)).card = B.card := by
    intro t ht
    have ht0 : t ≠ 0 := fun h => hT0 (h ▸ ht)
    have himg : (Finset.univ.filter (fun z : Fin n → F => linePt y z t ∈ B))
        = B.image (fun b : Fin n → F => fun i => (b i - y i) / t) := by
      ext z
      constructor
      · intro hz
        rw [Finset.mem_filter] at hz
        refine Finset.mem_image.mpr ⟨linePt y z t, hz.2, ?_⟩
        funext i
        simp only [linePt]
        field_simp [ht0]
        ring
      · intro hz
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        convert hb using 1
        funext i
        simp only [linePt]
        field_simp [ht0]
        ring
    rw [himg]
    exact Finset.card_image_of_injective _ (by
      intro b b' h
      funext i
      have hi := congrFun h i
      have h' : b i - y i = b' i - y i := by
        have hmul := congrArg (fun x => x * t) hi
        rw [div_mul_cancel₀ _ ht0, div_mul_cancel₀ _ ht0] at hmul
        exact hmul
      exact sub_left_inj.mp h')
  calc (badZ B y T).card
      ≤ ∑ t ∈ T, (Finset.univ.filter (fun z : Fin n → F => linePt y z t ∈ B)).card :=
        Finset.card_biUnion_le
    _ = ∑ t ∈ T, B.card := Finset.sum_congr rfl hstep
    _ = T.card * B.card := by
        rw [Finset.sum_const]
        simp

/-- **坏 `z` 的比例上界**：`#(badZ)/|F|^n ≤ #T · (#B/|F|^n)`。 -/
theorem badZ_prob_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset (Fin n → F)) (y : Fin n → F) (T : Finset F) (hT0 : (0 : F) ∉ T) :
    ((badZ B y T).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ (T.card : ℚ≥0) * ((B.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) := by
  have hcard : ((badZ B y T).card : ℚ≥0) ≤ (T.card : ℚ≥0) * (B.card : ℚ≥0) := by
    have hle : (badZ B y T).card ≤ T.card * B.card := badZ_card_le B y T hT0
    exact_mod_cast hle
  calc ((badZ B y T).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ ((T.card : ℚ≥0) * (B.card : ℚ≥0)) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) :=
        div_le_div_right_nn hcard
    _ = (T.card : ℚ≥0) * ((B.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) :=
        (mul_div_assoc' _ _ _).symm

/-- **具体数值一例**：`#T = 2`（即 `d = 1`）、`#B = 3` ⇒ 坏 `z` 至多 `2·3 = 6` 个。
注意 `6` 与全空间 `|F|^n`（至少 `5`，实际随 `|F|, n` 增长）是两个不同的数：
这条界**与域大小无关**，是纯组合的并集上界。 -/
theorem badZ_card_le_d1 {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {B : Finset (Fin n → F)} (hB : B.card = 3) (y : Fin n → F) (T : Finset F)
    (hT : T.card = 2) (hT0 : (0 : F) ∉ T) :
    (badZ B y T).card ≤ 6 := by
  have := badZ_card_le B y T hT0
  rw [hT, hB] at this
  simpa using this

/-! ## §4 自校正引理 -/

/-- **自校正（计数 + 结论）。**

设 `P` 的 `totalDegree ≤ d`，`Ã` 在坏点集 `B` 之外与 `P` 的多项式求值一致，
`T` 是 `d+1` 个**非零**域元素（`0 ∉ T`）。则存在坏 `z` 集 `Z`，`#Z ≤ (d+1)·#B`，
使得对任何 `z ∉ Z`，只要 `g : F[X]` 满足 `natDegree g ≤ d` 且在第 `T` 条查询上
`g(t) = Ã(y + t·z)`，就有 `g(0) = P(y)`。

即：**`d+1` 个「多数可信」查询点唯一确定 `P` 在这条直线上的限制，从而唯一确定
`P(y)`**。证明用 `interp_unique`（`g` 与 `linePoly` 在 `d+1` 点相等、次数都 `≤ d`）。 -/
theorem selfCorrection {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) (T : Finset F) (hTcard : T.card = d + 1) (hT0 : (0 : F) ∉ T) :
    ∃ Z : Finset (Fin n → F), Z.card ≤ (d + 1) * B.card ∧
      ∀ z ∉ Z, ∀ g : F[X], g.natDegree ≤ d →
        (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) → g.eval 0 = MvPolynomial.eval y P := by
  refine ⟨badZ B y T, ?_, ?_⟩
  · have hle := badZ_card_le B y T hT0
    simpa [hTcard] using hle
  · intro z hz g hg hgt
    have hgood : ∀ t ∈ T, linePt y z t ∉ B := by
      intro t ht hmem
      exact hz (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
    have hagree : ∀ t ∈ T, g.eval t = (linePoly P y z).eval t := by
      intro t ht
      rw [hgt t ht, hB _ (hgood t ht), linePoly_eval]
    have hgd : (linePoly P y z).natDegree ≤ d :=
      le_trans (linePoly_natDegree_le P y z) hd
    have hEq : g = linePoly P y z := interp_unique hTcard hg hgd hagree
    rw [hEq, linePoly_eval, linePt_zero]

/-- **自校正（比例形式）**：若坏点比例 `#B/|F|^n ≤ ε`，则坏 `z` 比例 `≤ (d+1)·ε`，
且对好 `z` 上任何次数 `≤ d`、通过 `d+1` 条查询的插值多项式 `g`，`g(0) = P(y)`。 -/
theorem selfCorrection_prob {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) (T : Finset F) (hTcard : T.card = d + 1) (hT0 : (0 : F) ∉ T)
    {ε : ℚ≥0} (hBeps : (B.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) ≤ ε) :
    ∃ Z : Finset (Fin n → F),
      ((Z.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) ≤ ((d + 1 : ℕ) : ℚ≥0) * ε) ∧
      ∀ z ∉ Z, ∀ g : F[X], g.natDegree ≤ d →
        (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) → g.eval 0 = MvPolynomial.eval y P := by
  obtain ⟨Z, hZcard, hZgood⟩ := selfCorrection P hd Atilde B hB y T hTcard hT0
  refine ⟨Z, ?_, hZgood⟩
  have h1 : ((Z.card : ℚ≥0)) ≤ ((d + 1 : ℕ) : ℚ≥0) * (B.card : ℚ≥0) := by
    have hle : Z.card ≤ (d + 1) * B.card := hZcard
    exact_mod_cast hle
  calc ((Z.card : ℚ≥0)) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ (((d + 1 : ℕ) : ℚ≥0) * (B.card : ℚ≥0)) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) :=
        div_le_div_right_nn h1
    _ = ((d + 1 : ℕ) : ℚ≥0) * ((B.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) :=
        (mul_div_assoc' _ _ _).symm
    _ ≤ ((d + 1 : ℕ) : ℚ≥0) * ε := by
        exact mul_le_mul_of_nonneg_left hBeps zero_le

end SelfCorrection

end PvsNP
