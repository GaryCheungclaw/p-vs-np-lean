/-
  PvsNP/SelfCorrectionRand.lean

  **补上 `SelfCorrection.lean` 里明确命名的那条缺口 `restriction_generic`：
  「`P ≠ 0` ⇒ 随机方向 `z` 上，整条直线限制 `t ↦ P(y + t·z)` 恒为零的比例
  ≤ `totalDegree P / |F|`」，并且把自校正升级到「`T` 与 `z` 都随机」的全随机版。**

  上游：`PvsNP/SelfCorrection.lean`（`linePoly` / `linePoly_eval` /
  `linePoly_natDegree_le` / `badZ` / `badZ_card_le` / `interp_unique`）与
  Mathlib `MvPolynomial.schwartz_zippel_totalDegree`（**总次数**版的 Schwartz–Zippel：
  非零多项式在均匀随机点处取零的比例 `≤ totalDegree / |F|`）。

  ## 结构

  §1 纯算术
     * `choose_identity`：`q · C(q-1, d) = (d+1) · C(q, d+1)`
       （由 `Nat.choose_mul` 与 `Nat.choose_mul_succ_eq` 两边都等于 `C(q,d)·(q-d)`）；
     * `ratio_bound`：`q·M = D·N`、`Bc/Q ≤ ε`、正分母 ⇒
       `(M·Q + N·D·Bc)/(N·Q) ≤ D/q + D·ε`（清分母 + 单调性，纯 `ℚ≥0` 算术）。

  §2 点求值版零点计数
     * `zeros_prob_le`：`P ≠ 0` ⇒ 均匀随机 `x : F^n` 上 `P(x) = 0` 的比例
       `≤ totalDegree P / |F|`（`schwartz_zippel_totalDegree` 的直接改写）。

  §3 `restriction_generic`（**本文件的主交付，无条件成立，不需要大域假设**）
     * `badDirection_subset`：整条直线限制恒为零的 `z`，取 `t = 1` 就得到
       `P(y + z) = 0`，故坏方向集 ⊆ `{z | P(y+z) = 0}`；
     * `card_shift_filter`：`z ↦ y + z` 是 `F^n` 的置换 ⇒ 两边基数相同；
     * `restriction_generic`：坏方向比例 `≤ totalDegree P / |F|`；
     * `restriction_generic_card`：基数形式 `≤ totalDegree P · |F|^(n-1)`；
     * `restriction_generic_of_large_field`：任务里给的「大域退路」——其实用不着，
       因为无条件版已经成立，这条只是把接口留着（`|F| > totalDegree` 时直接是上一条）。

     ⚠️ 数学上关键的一步是「**取 `t = 1`**」：`linePoly P y z = 0` ⇒ 它在 `1` 处求值为 `0`
     ⇒ `P(y + z) = 0`。于是「整条线为零」这种强条件被放松成「一个点为零」，代价只是把
     坏方向的集合放大成 `{z | P(y+z) = 0}`，而后者是 `P` 零点集在平移下的原像，
     基数完全一样。省掉了「提取首齐次分量 + 对 `z` 再做一次零点计数」的麻烦。

  §4 全随机版自校正（`T` 与 `z` 都随机）
     * `selfCorrection_badZ`：把 `selfCorrection` 的结论落到「坏 `z` 恰是 `badZ`」上；
     * `goodTuple_correct`：`T ∈ bigTs`、`0 ∉ T`、`z ∉ badZ` ⇒ 任何次数 ≤ d、通过 `T`
       上查询值的插值多项式都给出 `P(y)`；
     * `selfCorrection_random`：`T` 均匀取自所有 `(d+1)`-子集、`z` 均匀取自 `F^n` 时，
       失败概率（`0 ∈ T` 或 `z ∈ badZ`）`≤ (d+1)/|F| + (d+1)·ε`，
       其中 `ε = #B/|F|^n` 是坏点比例。

  §5 插值多项式的存在性（补上 §4 的「给定 `g`」前提）
     * `interpPoly`：拉格朗日插值的显式构造
       `∑_{t∈T} C (v t / ∏_{s∈T\{t}} (t-s)) · ∏_{s∈T\{t}} (X - C s)`；
     * `natDegree_interpPoly_le`：次数 `≤ #T - 1`；
     * `eval_interpPoly`：在 `T` 上取给定值 `v`；
     * `exists_interpPoly` / `exists_interpPoly_card`：`#T = d+1` 时存在次数 `≤ d` 的插值多项式；
     * `selfCorrection_exists_g` / `goodTuple_correct_exists`：在好 `(T,z)` 上**存在**一个
       通过查询、次数 `≤ d` 且给出 `P(y)` 的多项式 —— 把 §4 里「给定 `g`」的前提消掉。

  ## 诚实边界（必须读）

  1. **这是自校正随机化那一层，不是 algebrization 定理。** 没有「把任意 oracle 归约到
     代数 oracle」的归约，没有查询次数 / 域大小 / 次数的代价记账，没有任意长度查询的
     扩展族，没有把 `d+1` 次查询、域大小 `≥ d+1` 三者折算进多项式预算。
  2. **`restriction_generic` 只数「方向」，不数「直线」**：`y` 任意固定；坏 `z` 的比例
     `≤ d/|F|` 与 `y`、与 `n` 无关（只有 `d = totalDegree P` 和 `|F|` 进界）。
  3. **全随机版要求 `d+1 ≤ |F|`**（否则根本取不出 `d+1` 个不同域元素，`bigTs` 为空）。
     这是标准的「域足够大」条件，写进了定理的显式假设 `hcard`。
  4. `Ã` 仍是**任意函数**（只要求 `B` 外等于 `P` 的多项式求值），不是可计算/多项式时间的
     oracle；§4 不涉及计算模型。

  硬约束：零 `sorry` / 零 `admit` / 零新增 `axiom`。只新建本文件，不改任何既有文件。
-/
import PvsNP.SelfCorrection
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace PvsNP

namespace SelfCorrectionRand

open Polynomial
open PvsNP.SelfCorrection

/-! ## §1 纯算术 -/

/-- **计数恒等式**：`q · C(q-1, d) = (d+1) · C(q, d+1)`。

两边都等于 `C(q, d) · (q - d)`：
* 左边由 `Nat.choose_mul_succ_eq (q-1) d`（`C(q-1,d) · q = C(q,d) · (q-d)`）；
* 右边由 `Nat.choose_mul`（`C(q,d+1) · C(d+1,d) = C(q,d) · C(q-d, 1)`
  且 `C(d+1,d) = d+1`、`C(q-d,1) = q-d`）。

这条恒等式正是「随机 `(d+1)`-子集含固定元素 `0` 的概率 = `(d+1)/q`」。 -/
theorem choose_identity (q d : ℕ) :
    q * (q - 1).choose d = (d + 1) * q.choose (d + 1) := by
  have h1 : q.choose (d + 1) * (d + 1) = q.choose d * (q - d) := by
    have h := Nat.choose_mul (n := q) (k := d + 1) (s := d) (by omega)
    simpa [Nat.choose_succ_self_right, Nat.choose_one_right] using h
  have h2 : (q - 1).choose d * q = q.choose d * (q - d) := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · subst hq0; simp
    · have h := Nat.choose_mul_succ_eq (q - 1) d
      have hq1 : q - 1 + 1 = q := Nat.succ_pred_eq_of_pos hqpos
      simpa [hq1] using h
  calc q * (q - 1).choose d = (q - 1).choose d * q := Nat.mul_comm _ _
    _ = q.choose d * (q - d) := h2
    _ = (d + 1) * q.choose (d + 1) := by
        rw [mul_comm (d + 1) (q.choose (d + 1))]
        exact h1.symm

/-- **清分母的算术骨架**：若 `q·M = D·N`、`Bc/Q ≤ ε`、`q, N, Q > 0`，则

    (M·Q + N·D·Bc) / (N·Q) ≤ D/q + D·ε.

（左端拆成 `M·Q/(N·Q) + N·D·Bc/(N·Q) = M/N + D·(Bc/Q)`，再用 `M/N = D/q`。） -/
theorem ratio_bound {q M N Q Bc D ε : ℚ≥0} (hq : 0 < q) (hN : 0 < N) (hQ : 0 < Q)
    (hid : q * M = D * N) (hB : Bc / Q ≤ ε) :
    (M * Q + N * (D * Bc)) / (N * Q) ≤ D / q + D * ε := by
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1 : M * Q / (N * Q) = M / N := mul_div_mul_right M N hQ0
  have h2 : N * (D * Bc) / (N * Q) = D * (Bc / Q) := by
    field_simp
  have hMN : M / N = D / q := by
    rw [div_eq_div_iff hN0 hq0, mul_comm M q]
    exact hid
  calc (M * Q + N * (D * Bc)) / (N * Q)
      = M * Q / (N * Q) + N * (D * Bc) / (N * Q) := by
        rw [add_div]
    _ = M / N + D * (Bc / Q) := by rw [h1, h2]
    _ = D / q + D * (Bc / Q) := by rw [hMN]
    _ ≤ D / q + D * ε := by
        gcongr

/-! ## §2 点求值版的零点计数 -/

/-- **非零多项式在随机点取零的比例 `≤ totalDegree / |F|`**。

`MvPolynomial.schwartz_zippel_totalDegree` 的直接改写（取 `S = univ`）：
`#{x | P(x)=0} / |F|^n ≤ totalDegree P / |F|`。 -/
theorem zeros_prob_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) :
    ((Finset.univ.filter (fun x : Fin n → F => MvPolynomial.eval x P = 0)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ (P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  have h := MvPolynomial.schwartz_zippel_totalDegree (p := P) (S := (Finset.univ : Finset F)) hP
  simpa using h

/-! ## §3 `restriction_generic`：随机方向上整条直线限制为零的比例 -/

/-- **坏方向必让 `P` 在 `y + z` 处取零**：`linePoly P y z = 0` ⇒ `P(y + 1·z) = 0`。

（关键就是取 `t = 1`，把「整条线为零」放松成「一个点为零」。） -/
theorem badDirection_subset {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (y : Fin n → F) :
    (Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0))
      ⊆ (Finset.univ.filter (fun z : Fin n → F => MvPolynomial.eval (linePt y z 1) P = 0)) := by
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rw [← linePoly_eval, hz]
  simp

/-- **平移不改变基数**：`z ↦ y + z` 是 `F^n` 的置换，故
`#{z | P(y+z) = 0} = #{x | P(x) = 0}`。 -/
theorem card_shift_filter {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (y : Fin n → F) :
    (Finset.univ.filter (fun z : Fin n → F => MvPolynomial.eval (linePt y z 1) P = 0)).card
      = (Finset.univ.filter (fun x : Fin n → F => MvPolynomial.eval x P = 0)).card := by
  refine Finset.card_bij (fun z _ => linePt y z 1) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, hz.2⟩
  · intro z1 _ z2 _ h
    funext i
    have hi := congrFun h i
    simpa [linePt] using hi
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨fun i => x i - y i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpt : linePt y (fun i => x i - y i) 1 = x := by
        funext i; simp only [linePt]; ring
      rw [hpt]; exact hx.2
    · funext i; simp only [linePt]; ring

/-- **`restriction_generic`（比例形式）——本文件的主交付，无条件成立。**

设 `P : MvPolynomial (Fin n) F` 非零、`y : F^n` 任意。则使「整条直线限制
`t ↦ P(y + t·z)` 恒为零多项式」的方向 `z` 占全空间 `F^n` 的比例不超过
`totalDegree P / |F|`。

证明：坏 `z` ⇒ `P(y+z) = 0`（`badDirection_subset`），平移不改基数
（`card_shift_filter`），再对 `P` 用总次数版 Schwartz–Zippel（`zeros_prob_le`）。 -/
theorem restriction_generic {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (y : Fin n → F) :
    ((Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ (P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  have hcard : (Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0)).card
      ≤ (Finset.univ.filter (fun x : Fin n → F => MvPolynomial.eval x P = 0)).card := by
    calc (Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0)).card
        ≤ (Finset.univ.filter
            (fun z : Fin n → F => MvPolynomial.eval (linePt y z 1) P = 0)).card :=
          Finset.card_le_card (badDirection_subset P y)
      _ = (Finset.univ.filter (fun x : Fin n → F => MvPolynomial.eval x P = 0)).card :=
          card_shift_filter P y
  calc ((Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ ((Finset.univ.filter (fun x : Fin n → F => MvPolynomial.eval x P = 0)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) := by
        apply div_le_div_right_nn
        exact_mod_cast hcard
    _ ≤ (P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := zeros_prob_le P hP

/-- **`restriction_generic`（基数形式）**：坏方向的个数 `≤ totalDegree P · |F|^(n-1)`。 -/
theorem restriction_generic_card {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (y : Fin n → F) :
    (Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0)).card
      ≤ P.totalDegree * (Fintype.card F) ^ (n - 1) :=
  LowDegreeTest.card_le_of_div_pow_le (Fintype.card_pos) (restriction_generic P hP y)

/-- **任务里给的「大域退路」**：`|F| > totalDegree P` 时的版本。

其实用不着——`restriction_generic` 无条件成立；这里把这个接口留着，
说明大域条件不是必需的（它只是保证 `d+1 ≤ |F|` 一类采样条件时更方便）。 -/
theorem restriction_generic_of_large_field {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (y : Fin n → F)
    (_hlarge : P.totalDegree < Fintype.card F) :
    ((Finset.univ.filter (fun z : Fin n → F => linePoly P y z = 0)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ (P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
  restriction_generic P hP y

/-! ## §4 全随机版自校正（`T` 与 `z` 都随机） -/

/-- 所有大小为 `d+1` 的域元素子集（随机 `T` 的样本空间）。 -/
def bigTs {F : Type*} [Fintype F] [DecidableEq F] (d : ℕ) : Finset (Finset F) :=
  (Finset.univ : Finset F).powersetCard (d + 1)

/-- **失败对**：`T` 是 `(d+1)`-子集、`z` 是方向，且「`0 ∈ T`（退化：查询集合里含目标点
`y` 本身）或 `z ∈ badZ`（某条查询 `y + t·z` 落在坏点集 `B` 里）」。 -/
def badTuples {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset (Fin n → F)) (y : Fin n → F) (d : ℕ) : Finset (Finset F × (Fin n → F)) :=
  (bigTs (F := F) d ×ˢ (Finset.univ : Finset (Fin n → F))).filter
    (fun p => (0 : F) ∈ p.1 ∨ p.2 ∈ badZ B y p.1)

/-- `(d+1)`-子集的总数 `= C(q, d+1)`。 -/
theorem bigTs_card {F : Type*} [Fintype F] [DecidableEq F] (d : ℕ) :
    (bigTs (F := F) d).card = (Fintype.card F).choose (d + 1) := by
  simp [bigTs]

/-- **含 `0` 的 `(d+1)`-子集个数** `= C(q-1, d)`（把 `0` 摘掉就是 `F \ {0}` 的 `d`-子集）。 -/
theorem bigTs_contains_zero_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card
      = (Fintype.card F - 1).choose d := by
  have hiff : ∀ T : Finset F, (({0} : Finset F) ⊆ T) ↔ (0 ∈ T) := by
    intro T; simp
  rw [show (bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)
      = (bigTs (F := F) d).filter (fun T => ({0} : Finset F) ⊆ T) from
    Finset.filter_congr (fun T _ => (hiff T).symm)]
  rw [bigTs, Finset.card_filter_powersetCard_subset ({0} : Finset F) (Finset.univ : Finset F)
    (d + 1) (by simp) (by simp)]
  simp

/-- **`selfCorrection` 的「坏 `z` 恰为 `badZ`」版本**：对 `0 ∉ T`、`T.card = d+1` 与
`z ∉ badZ B y T`，任何次数 `≤ d` 且在 `T` 上与 `Ã(y + t·z)` 一致的插值多项式 `g`
都满足 `g(0) = P(y)`。（证明与 `SelfCorrection.selfCorrection` 的后半段相同，只是把
存在的坏集 `Z` 明确取成 `badZ`。） -/
theorem selfCorrection_badZ {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) (T : Finset F) (hTcard : T.card = d + 1) (_hT0 : (0 : F) ∉ T)
    {z : Fin n → F} (hz : z ∉ badZ B y T) :
    ∀ g : F[X], g.natDegree ≤ d →
      (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) → g.eval 0 = MvPolynomial.eval y P := by
  intro g hg hgt
  have hgood : ∀ t ∈ T, linePt y z t ∉ B := by
    intro t ht hmem
    exact hz (Finset.mem_biUnion.mpr
      ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
  have hagree : ∀ t ∈ T, g.eval t = (linePoly P y z).eval t := by
    intro t ht
    rw [hgt t ht, hB _ (hgood t ht), linePoly_eval]
  have hgd : (linePoly P y z).natDegree ≤ d :=
    le_trans (linePoly_natDegree_le P y z) hd
  have hEq : g = linePoly P y z := interp_unique hTcard hg hgd hagree
  rw [hEq, linePoly_eval, linePt_zero]

/-- **好对（`T ∈ bigTs`、`0 ∉ T`、`z ∉ badZ`）上自校正一定正确**。 -/
theorem goodTuple_correct {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) {T : Finset F} (hT : T ∈ bigTs (F := F) d) {z : Fin n → F}
    (hgood : ¬ ((0 : F) ∈ T ∨ z ∈ badZ B y T)) :
    ∀ g : F[X], g.natDegree ≤ d →
      (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) → g.eval 0 = MvPolynomial.eval y P := by
  have hTcard : T.card = d + 1 := by
    have hTmem : T ∈ (Finset.univ : Finset F).powersetCard (d + 1) := by simpa [bigTs] using hT
    exact (Finset.mem_powersetCard.mp hTmem).2
  have hT0 : (0 : F) ∉ T := fun h => hgood (Or.inl h)
  have hz : z ∉ badZ B y T := fun h => hgood (Or.inr h)
  exact selfCorrection_badZ P hd Atilde B hB y T hTcard hT0 hz

/-- **全随机版自校正（失败概率上界）——本文件第二个交付。**

`P` 的 `totalDegree ≤ d`，`Ã` 在坏点集 `B` 外等于 `P`，`y` 是目标点，
`T` 均匀取自所有 `(d+1)`-子集、`z` 均匀取自 `F^n`（要求 `d+1 ≤ |F|`）。
则「失败」——即 `0 ∈ T`（`y` 本身进了查询集）或 `z ∈ badZ`（某条查询落在 `B`）——
的概率不超过

    (d+1)/|F| + (d+1)·ε,       其中 ε = #B/|F|^n.

即 `Pr[自校正正确] ≥ 1 − (d+1)/|F| − (d+1)·ε`。

证明：失败对 ⊆ (`0 ∈ T` 的那些对) ∪ (`0 ∉ T` 且 `z ∈ badZ` 的那些对)；
前者个数 `= C(q-1,d)·q^n`（`bigTs_contains_zero_card`），后者
`≤ C(q,d+1)·(d+1)·#B`（`badZ_card_le` 逐个 `T` 求和）。清分母后用
`choose_identity`（`q·C(q-1,d) = (d+1)·C(q,d+1)`）与 `ratio_bound` 收口。 -/
theorem badTuples_prob_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset (Fin n → F)) (y : Fin n → F) {d : ℕ} (hcard : d + 1 ≤ Fintype.card F)
    {ε : ℚ≥0} (hBeps : (B.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) ≤ ε) :
    ((badTuples B y d).card : ℚ≥0)
        / (((bigTs (F := F) d).card : ℚ≥0) * (((Fintype.card F) ^ n : ℕ) : ℚ≥0))
      ≤ ((d + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) + ((d + 1 : ℕ) : ℚ≥0) * ε := by
  -- 记号
  set Qn : ℕ := Fintype.card F ^ n with hQndef
  have hqpos : 0 < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  -- 各个基数
  have hN : (bigTs (F := F) d).card = (Fintype.card F).choose (d + 1) := bigTs_card d
  have hM : ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card
      = (Fintype.card F - 1).choose d := bigTs_contains_zero_card d
  have hNpos : 0 < (bigTs (F := F) d).card := by
    rw [hN]
    exact Nat.choose_pos hcard
  have hQnpos : 0 < Qn := by
    rw [hQndef]; exact pow_pos Fintype.card_pos n
  have hunivcard : ((Finset.univ : Finset (Fin n → F)).card) = Qn := by
    rw [hQndef]; simp
  -- 把失败对拆成 P1（`0 ∈ T`）∪ P2（`0 ∉ T` 且 `z ∈ badZ`）
  set S0 : Finset (Finset F) := (bigTs (F := F) d).filter (fun T => (0 : F) ∉ T) with hS0
  set P1 : Finset (Finset F × (Fin n → F)) :=
    ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)) ×ˢ
      (Finset.univ : Finset (Fin n → F)) with hP1
  set P2 : Finset (Finset F × (Fin n → F)) :=
    (S0 ×ˢ (Finset.univ : Finset (Fin n → F))).filter
      (fun p => p.2 ∈ badZ B y p.1) with hP2
  have hsub : badTuples B y d ⊆ P1 ∪ P2 := by
    intro p hp
    simp only [badTuples] at hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hTin, hz⟩, hcond⟩ := hp
    have aux : (0 : F) ∈ p.1 ∨ ((0 : F) ∉ p.1 ∧ p.2 ∈ badZ B y p.1) := by
      rcases hcond with h0 | hbad
      · exact Or.inl h0
      · by_cases h0 : (0 : F) ∈ p.1
        · exact Or.inl h0
        · exact Or.inr ⟨h0, hbad⟩
    rcases aux with h0 | ⟨h0, hbad⟩
    · rw [Finset.mem_union]; left
      rw [hP1, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨hTin, h0⟩, hz⟩
    · rw [Finset.mem_union]; right
      rw [hP2, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨by rw [hS0, Finset.mem_filter]; exact ⟨hTin, h0⟩, hz⟩, hbad⟩
  -- P1 的基数
  have hP1card : P1.card
      = ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card * Qn := by
    rw [hP1, Finset.card_product, hunivcard]
  -- P2 的基数上界
  have hP2bound : P2.card ≤ (bigTs (F := F) d).card * ((d + 1) * B.card) := by
    have hbi : P2 = S0.biUnion (fun T => (badZ B y T).image (fun z => (T, z))) := by
      ext p
      constructor
      · intro hp
        rw [hP2, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨hT, -⟩, hbad⟩ := hp
        rw [Finset.mem_biUnion]
        exact ⟨p.1, hT, Finset.mem_image.mpr ⟨p.2, hbad, rfl⟩⟩
      · intro hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨T, hT, hp'⟩ := hp
        rw [Finset.mem_image] at hp'
        obtain ⟨z, hz, rfl⟩ := hp'
        rw [hP2, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hT, Finset.mem_univ _⟩, hz⟩
    calc P2.card = (S0.biUnion (fun T => (badZ B y T).image (fun z => (T, z)))).card := by
          rw [hbi]
      _ ≤ ∑ T ∈ S0, ((badZ B y T).image (fun z => (T, z))).card := Finset.card_biUnion_le
      _ ≤ ∑ T ∈ S0, (badZ B y T).card :=
          Finset.sum_le_sum (fun T _ => Finset.card_image_le)
      _ ≤ ∑ T ∈ S0, (d + 1) * B.card := by
          apply Finset.sum_le_sum
          intro T hT
          have hT0 : (0 : F) ∉ T := by
            rw [hS0, Finset.mem_filter] at hT; exact hT.2
          have hTc : T.card = d + 1 := by
            rw [hS0, Finset.mem_filter] at hT
            have hTmem : T ∈ (Finset.univ : Finset F).powersetCard (d + 1) :=
              by simpa [bigTs] using hT.1
            exact (Finset.mem_powersetCard.mp hTmem).2
          have := badZ_card_le B y T hT0
          rw [hTc] at this
          exact this
      _ = S0.card * ((d + 1) * B.card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (bigTs (F := F) d).card * ((d + 1) * B.card) := by
          apply Nat.mul_le_mul_right
          rw [hS0]
          exact Finset.card_filter_le _ _
  -- 失败对的基数上界
  have hbadcard : (badTuples B y d).card
      ≤ ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card * Qn
        + (bigTs (F := F) d).card * ((d + 1) * B.card) := by
    calc (badTuples B y d).card ≤ (P1 ∪ P2).card := Finset.card_le_card hsub
      _ ≤ P1.card + P2.card := Finset.card_union_le _ _
      _ = ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card * Qn + P2.card := by
          rw [hP1card]
      _ ≤ ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card * Qn
            + (bigTs (F := F) d).card * ((d + 1) * B.card) := Nat.add_le_add_left hP2bound _
  -- 转到 `ℚ≥0`
  have hcast : ((badTuples B y d).card : ℚ≥0)
      ≤ (((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card : ℚ≥0) * (Qn : ℚ≥0)
        + ((bigTs (F := F) d).card : ℚ≥0) * (((d + 1 : ℕ) : ℚ≥0) * (B.card : ℚ≥0)) := by
    exact_mod_cast hbadcard
  -- 纯算术收口
  have hratio := ratio_bound (q := (Fintype.card F : ℚ≥0))
      (M := (((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card : ℚ≥0))
      (N := ((bigTs (F := F) d).card : ℚ≥0))
      (Q := (Qn : ℚ≥0)) (Bc := (B.card : ℚ≥0))
      (D := ((d + 1 : ℕ) : ℚ≥0)) (ε := ε)
      hqpos (by exact_mod_cast hNpos) (by exact_mod_cast hQnpos)
      (by
        have hidn : Fintype.card F * ((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card
            = (d + 1) * (bigTs (F := F) d).card := by
          rw [hM, hN]; exact choose_identity (Fintype.card F) d
        exact_mod_cast hidn)
      (by rw [hQndef]; exact hBeps)
  calc ((badTuples B y d).card : ℚ≥0)
        / (((bigTs (F := F) d).card : ℚ≥0) * (Qn : ℚ≥0))
      ≤ ((((bigTs (F := F) d).filter (fun T => (0 : F) ∈ T)).card : ℚ≥0) * (Qn : ℚ≥0)
          + ((bigTs (F := F) d).card : ℚ≥0) * (((d + 1 : ℕ) : ℚ≥0) * (B.card : ℚ≥0)))
        / (((bigTs (F := F) d).card : ℚ≥0) * (Qn : ℚ≥0)) :=
        div_le_div_right_nn hcast
    _ ≤ ((d + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) + ((d + 1 : ℕ) : ℚ≥0) * ε := hratio

/-- **全随机版自校正（正确概率下界，打包版）**。

 `T` 均匀取自所有 `(d+1)`-子集、`z` 均匀取自 `F^n`（要求 `d+1 ≤ |F|`）。则

 * 失败（`0 ∈ T` 或 `z ∈ badZ`）的概率 `≤ (d+1)/|F| + (d+1)·ε`（`badTuples_prob_le`）；
 * 只要不在失败集里，任何次数 `≤ d`、在 `T` 上取到 `Ã(y + t·z)` 的插值多项式
   `g` 都满足 `g(0) = P(y)`（`goodTuple_correct`），即算法输出正确。

 合起来：`Pr[正确] ≥ 1 − (d+1)/|F| − (d+1)·ε`，其中 `ε = #B/|F|^n`。 -/
theorem selfCorrection_random {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) (hcard : d + 1 ≤ Fintype.card F)
    {ε : ℚ≥0} (hBeps : (B.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) ≤ ε) :
    (((badTuples B y d).card : ℚ≥0)
        / (((bigTs (F := F) d).card : ℚ≥0) * (((Fintype.card F) ^ n : ℕ) : ℚ≥0))
      ≤ ((d + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) + ((d + 1 : ℕ) : ℚ≥0) * ε)
    ∧ ∀ T ∈ bigTs (F := F) d, ∀ z : Fin n → F,
        ¬ ((0 : F) ∈ T ∨ z ∈ badZ B y T) →
          ∀ g : F[X], g.natDegree ≤ d →
            (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) →
              g.eval 0 = MvPolynomial.eval y P := by
  refine ⟨badTuples_prob_le B y hcard hBeps, ?_⟩
  intro T hT z hgood g hg hgt
  exact goodTuple_correct P hd Atilde B hB y hT hgood g hg hgt

/-! ## §5 插值多项式的存在性（补上 §4 的「给定 `g`」前提） -/

/-- **拉格朗日插值多项式（显式构造）。**

`∑_{t∈T} C (v t / ∏_{s∈T\{t}} (t-s)) · ∏_{s∈T\{t}} (X - C s)`：
第 `t` 项在 `t` 处取 `v t`，在其它 `T` 中的点处因乘积含零因子而消失。 -/
noncomputable def interpPoly {F : Type*} [Field F] [DecidableEq F] (T : Finset F)
    (v : F → F) : F[X] :=
  ∑ t ∈ T, Polynomial.C (v t / ∏ s ∈ T.erase t, (t - s)) *
    ∏ s ∈ T.erase t, (Polynomial.X - Polynomial.C s)

/-- **插值多项式的次数界**：`natDegree (interpPoly T v) ≤ #T - 1`。

逐项：常数因子不掉次数；乘积的次数 `≤ ∑_{s∈T\{t}} natDegree (X - C s) = #(T\{t}) = #T - 1`。 -/
theorem natDegree_interpPoly_le {F : Type*} [Field F] [DecidableEq F] (T : Finset F)
    (v : F → F) :
    (interpPoly T v).natDegree ≤ T.card - 1 := by
  classical
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro t ht
  calc (Polynomial.C (v t / ∏ s ∈ T.erase t, (t - s)) *
        ∏ s ∈ T.erase t, (Polynomial.X - Polynomial.C s)).natDegree
      ≤ (∏ s ∈ T.erase t, (Polynomial.X - Polynomial.C s)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ s ∈ T.erase t, (Polynomial.X - Polynomial.C s : F[X]).natDegree :=
        Polynomial.natDegree_prod_le (s := T.erase t)
          (f := fun s => (Polynomial.X - Polynomial.C s : F[X]))
    _ = ∑ s ∈ T.erase t, 1 := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        exact Polynomial.natDegree_X_sub_C s
    _ = (T.erase t).card := by simp
    _ = T.card - 1 := Finset.card_erase_of_mem ht

/-- **插值性**：对 `t ∈ T`，`interpPoly T v` 在 `t` 处取值 `v t`。 -/
theorem eval_interpPoly {F : Type*} [Field F] [DecidableEq F] (T : Finset F) (v : F → F)
    {t : F}
    (ht : t ∈ T) : (interpPoly T v).eval t = v t := by
  classical
  rw [interpPoly, Polynomial.eval_finsetSum]
  trans (Polynomial.C (v t / ∏ s ∈ T.erase t, (t - s)) *
      ∏ s ∈ T.erase t, (Polynomial.X - Polynomial.C s)).eval t
  · refine Finset.sum_eq_single (s := T) t ?_ ?_
    · -- `b ≠ t`：乘积含因子 `t - t = 0`，整项为零
      intro b hb hne
      have hmem : t ∈ T.erase b := Finset.mem_erase.mpr ⟨fun h => hne h.symm, ht⟩
      have hzero : (∏ s ∈ T.erase b, (t - s)) = 0 := Finset.prod_eq_zero hmem (by simp)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [hzero]
      ring
    · -- 若 `t ∉ T` 则空和，与 `ht` 矛盾
      intro htnot
      exact absurd ht htnot
  · -- 主项：`(v t / P) * P = v t`，其中 `P = ∏_{s∈T\{t}} (t - s) ≠ 0`
    have hne : (∏ s ∈ T.erase t, (t - s)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s hs
      have hst : s ≠ t := (Finset.mem_erase.mp hs).1
      exact sub_ne_zero.mpr (fun h => hst h.symm)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [div_mul_cancel₀ _ hne]

/-- **插值多项式存在**：任意有限点集 `T` 与任意值函数 `v`，存在次数 `≤ #T - 1`、
在 `T` 上取值为 `v` 的多项式。 -/
theorem exists_interpPoly {F : Type*} [Field F] [DecidableEq F] (T : Finset F) (v : F → F) :
    ∃ g : F[X], g.natDegree ≤ T.card - 1 ∧ ∀ t ∈ T, g.eval t = v t :=
  ⟨interpPoly T v, natDegree_interpPoly_le T v, fun _ ht => eval_interpPoly T v ht⟩

/-- **次数 `≤ d` 的插值多项式存在**：`#T = d+1` 时，`#T - 1 = d`。 -/
theorem exists_interpPoly_card {F : Type*} [Field F] [DecidableEq F] (T : Finset F) (v : F → F)
    {d : ℕ} (hT : T.card = d + 1) :
    ∃ g : F[X], g.natDegree ≤ d ∧ ∀ t ∈ T, g.eval t = v t := by
  obtain ⟨g, hg, hgt⟩ := exists_interpPoly T v
  refine ⟨g, ?_, hgt⟩
  rw [hT] at hg
  simpa using hg

/-- **§4 的「给定 `g`」前提可以消掉**：在好 `(T,z)`（`0 ∉ T`、`z ∉ badZ`）上，
存在一个次数 `≤ d`、通过 `T` 上查询值、并给出 `P(y)` 的插值多项式。 -/
theorem selfCorrection_exists_g {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) (T : Finset F) (hTcard : T.card = d + 1) (hT0 : (0 : F) ∉ T)
    {z : Fin n → F} (hz : z ∉ badZ B y T) :
    ∃ g : F[X], g.natDegree ≤ d ∧
      (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) ∧
      g.eval 0 = MvPolynomial.eval y P := by
  obtain ⟨g, hgdeg, hgt⟩ := exists_interpPoly_card T (fun t => Atilde (linePt y z t)) hTcard
  exact ⟨g, hgdeg, hgt, selfCorrection_badZ P hd Atilde B hB y T hTcard hT0 hz g hgdeg hgt⟩

/-- **好对上的存在版**（接 `bigTs` 口径）：`T ∈ bigTs d` 且 `0 ∉ T`、`z ∉ badZ` 时，
存在这样的 `g`。 -/
theorem goodTuple_correct_exists {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : P.totalDegree ≤ d)
    (Atilde : (Fin n → F) → F) (B : Finset (Fin n → F))
    (hB : ∀ x, x ∉ B → Atilde x = MvPolynomial.eval x P)
    (y : Fin n → F) {T : Finset F} (hT : T ∈ bigTs (F := F) d) {z : Fin n → F}
    (hgood : ¬ ((0 : F) ∈ T ∨ z ∈ badZ B y T)) :
    ∃ g : F[X], g.natDegree ≤ d ∧
      (∀ t ∈ T, g.eval t = Atilde (linePt y z t)) ∧
      g.eval 0 = MvPolynomial.eval y P := by
  have hTcard : T.card = d + 1 := by
    have hTmem : T ∈ (Finset.univ : Finset F).powersetCard (d + 1) := by simpa [bigTs] using hT
    exact (Finset.mem_powersetCard.mp hTmem).2
  have hT0 : (0 : F) ∉ T := fun h => hgood (Or.inl h)
  have hz : z ∉ badZ B y T := fun h => hgood (Or.inr h)
  exact selfCorrection_exists_g P hd Atilde B hB y T hTcard hT0 hz

end SelfCorrectionRand

end PvsNP
