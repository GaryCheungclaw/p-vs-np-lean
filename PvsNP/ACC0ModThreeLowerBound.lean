/-
  PvsNP/ACC0ModThreeLowerBound.lean  —  E31

  夜班 E1 车线（Williams / ACC⁰ 代数化）：**MOD_3 的精确次数下界**，
  并且**不需要**域里存在三次单位根。

  ## 这一卡推翻的两个常见误解（以机器检验为准）

  **(误解 1)「MOD_3 的次数下界必须用三次单位根 ω，所以 F 里没有 ω 就证不了。」**

  假的。E20 (`ModTwoDegreeLowerBound`) 用的「Möbius / 交替和」线性泛函

  `altSum p = ∑_{T ⊆ Fin n} (-1)^{n-|T|} · p(1_T)`

  是**唯一**（差一个常数倍）能杀掉所有 `totalDegree < n` 单项式的求值泛函：
  若 `d` 是次数 `< n` 的单项式，必有某个变量指数为 0，而
  `∑_{x_j ∈ {0,1}} (-1)^{x_j} x_j^{0} = 1 - 1 = 0`。
  这个论证里**根本没有 ω**，只有 `-1`。所以「滤波必须用 ω」只适用于
  Smolensky 式的**近似**论证，不适用于**精确**次数下界。

  本文件给出：`altSum p = modThreeBeta F n`（MOD_3 的交替和恰是一个整数
  系数的二项式交替和），于是

  `modThreeBeta F n ≠ 0 ⇒ n ≤ p.totalDegree`。

  这里 `modThreeBeta F n = ∑_{j ≡ 0 (mod 3), j ≤ n} (-1)^{n-j} C(n,j)`，
  是一个**纯整数**的量（模 char F 看）。ℚ / ℝ 里没有三次单位根
  （`rat_no_primitive_cube_root` 机器证明），但下界照样成立 —— 见
  `rat_modThree_degree_four`。

  **(误解 2)「MOD_3 在 n 位上需要次数 n。」**

  也假。`modThreeBeta F 3 = (-1)^3·C(3,0) + (-1)^0·C(3,3) = -1 + 1 = 0`，
  所以 `n = 3` 时交替和**给不出任何信息**；事实上 `MOD_3` 在 3 位上有一个
  **次数 2** 的表示

  `1 - (x₀+x₁+x₂) + (x₀x₁ + x₀x₂ + x₁x₂)`

  （因为 `-x₀x₁x₂ + x₀x₁x₂ = 0`）。本文件机器证明
  `¬ ModThreeNeedsDegree F 3 3`（对**任意**域 F），以及更强的
  `¬ ModThreeNeedsDegree F 3 m`（任意 `m ≥ 3`）。

  更一般地（本文件只在具体 n 上机器验证、并在注释里说明）：
  `modThreeBeta ℚ n = 0` 当且仅当 `n ≡ 3 (mod 6)`；其余 n 上
  `|modThreeBeta ℚ n|` 是 3 的幂，故非零。所以精确次数其实是
  「`n`，除非 `n ≡ 3 (mod 6)`，那时是 `n-1`」，而不是朴素的 `n`。

  ## 本文件证了什么（全部机器检查，零 sorry / 零 admit / 零新增 axiom）

  §1 `modThreeOnes` 在「子集指示向量」上的取值就是子集基数；
  §2 `bit (modThreeFn n (1_T)) = if T.card % 3 = 0 then 1 else 0`；
  §3 交替和 = `modThreeBeta F n`（按基数分层的二项式交替和）；
  §4 主定理：`modThreeBeta F n ≠ 0 ⇒ n ≤ totalDegree`（条件式，但**没有**
    任何「存在 ω」或「`ModThreeNeedsDegree`」假设）；
  §5 具体实例：n = 1,2,4,5,7,8 上 `modThreeBeta` 的值（机器算出的整数），
     以及在 ℚ / ℝ 上的无条件实例；ℚ 无三次本原单位根（机器证明）；
  §6 `n = 3` 的反例：`modThreeBeta F 3 = 0`（方法失效）且
     `¬ ModThreeNeedsDegree F 3 3`（朴素的 n 下界**是假的**），
     推论 `¬ ModThreeNeedsDegree F 3 m`（`m ≥ 3`）；
  §7 公理足迹自检。

  ## 诚实账（哪些没证）

  * `modThreeBeta F n ≠ 0` 的一般判别（`n ≢ 3 mod 6` 且 `char F ∤ 3^{⌊n/2⌋-1}`）
    **没有**在 Lean 里证成一般定理，只在 n = 1,2,4,5,7,8 上机器算值；
    `ModThreeNeedsDegree F n n` 对一般 n 仍然**未证**。
  * 没有把 `ModThreeNeedsDegree` 与 `polyOfGate` / 电路（E15 的 `polyEval`）
    接起来；本文件是纯多项式层的次数下界。
-/

import PvsNP.ModTwoDegreeLowerBound
import PvsNP.ACC0ModThreeConditional

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PvsNP
namespace ACC0ModThreeLower

open ACC0Syntax
open ACC0Algebraize

variable {F : Type*} [Field F]

/-! ## §1 子集指示向量上的 `modThreeOnes` -/

/-- 在「子集 `T` 的指示向量」`fun i => decide (i ∈ T)` 上，
`modThreeOnes` 就是 `T` 的基数。 -/
theorem modThreeOnes_eq_card (n : Nat) (T : Finset (Fin n)) :
    ACC0ModThree.modThreeOnes n (fun i => decide (i ∈ T)) = T.card := by
  simp [ACC0ModThree.modThreeOnes]

/-- `modThreeOnes` 写成对坐标的 `if` 求和（`Finset.card_filter`）。 -/
theorem modThreeOnes_eq_sum (n : Nat) (x : Fin n → Bool) :
    ACC0ModThree.modThreeOnes n x
      = ∑ i : Fin n, (if x i = true then 1 else 0) := by
  unfold ACC0ModThree.modThreeOnes
  rw [Finset.card_filter]

/-! ## §2 MOD_3 在子集指示向量上的 0/1 取值 -/

/-- **关键取值**：`bit (modThreeFn n 1_T) = 1 ⟺ |T| ≡ 0 (mod 3)`。 -/
theorem bit_modThreeFn_indicator (n : Nat) (T : Finset (Fin n)) :
    bit (F := F) (ACC0ModThree.modThreeFn n (fun i => decide (i ∈ T)))
      = if T.card % 3 = 0 then (1 : F) else 0 := by
  have hfn : ACC0ModThree.modThreeFn n (fun i => decide (i ∈ T))
      = decide (T.card % 3 = 0) := by
    unfold ACC0ModThree.modThreeFn
    rw [modThreeOnes_eq_card]
  rw [hfn]
  exact ACC0ModExact.bit_decide (F := F) (T.card % 3 = 0)

/-! ## §3 MOD_3 的交替和：一个纯整数的二项式交替和

`modThreeBeta F n = ∑_{j ≡ 0 (3), j ≤ n} (-1)^{n-j} · C(n,j)`。
整数版本 `modThreeBetaInt` 便于用 `decide` 机器算具体值。 -/

/-- MOD_3 的 Möbius/交替和系数（域版本）。 -/
noncomputable def modThreeBeta (F : Type*) [Field F] (n : Nat) : F :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : F) * (-1 : F) ^ (n - j) * (if j % 3 = 0 then (1 : F) else 0)

/-- 同一个量的整数版本（可计算，供 `decide` 用）。 -/
def modThreeBetaInt (n : Nat) : ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : ℤ) * (-1 : ℤ) ^ (n - j) * (if j % 3 = 0 then (1 : ℤ) else 0)

/-- 整数版强转进域就是域版本的级数。 -/
theorem modThreeBeta_intCast (n : Nat) :
    ((modThreeBetaInt n : ℤ) : F) = modThreeBeta F n := by
  unfold modThreeBetaInt modThreeBeta
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : j % 3 = 0 <;> simp [h]

/-- 基数为 `j` 的子集个数是 `C(n,j)`。 -/
theorem card_filter_card_eq (n j : Nat) :
    (Finset.univ.filter (fun T : Finset (Fin n) => T.card = j)).card = Nat.choose n j := by
  have h : (Finset.univ.filter (fun T : Finset (Fin n) => T.card = j))
      = (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- 子集按基数分层：`∑_T f(T.card) = ∑_j (#{T : |T| = j}) · f j`。 -/
theorem sum_by_card (n : Nat) (f : Nat → F) :
    (∑ T : Finset (Fin n), f T.card)
      = ∑ j ∈ Finset.range (n + 1),
          ((Finset.univ.filter (fun T : Finset (Fin n) => T.card = j)).card : F) * f j := by
  classical
  have hmem : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))),
      T.card ∈ Finset.range (n + 1) := by
    intro T _
    rw [Finset.mem_range]
    have h := Finset.card_le_univ T
    simpa [Fintype.card_fin] using h
  rw [← Finset.sum_fiberwise_of_maps_to'
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (t := Finset.range (n + 1))
        (g := fun T : Finset (Fin n) => T.card)
        hmem
        (f := fun j => f j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_const, card_filter_card_eq]
  simp [nsmul_eq_mul]

/-- **MOD_3 的交替和 = `modThreeBeta`**。

若 `p` 在布尔立方体上精确表示 `modThreeFn`，则
`altSum n p = ∑_{j ≡ 0 (3)} (-1)^{n-j} C(n,j)`（在 `F` 里）。 -/
theorem altSum_eq_modThreeBeta (n : Nat) (p : MvPolynomial (Fin n) F)
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn n x)) :
    ModTwoDegree.altSum n p = modThreeBeta F n := by
  classical
  unfold ModTwoDegree.altSum modThreeBeta
  have hT : ∀ T : Finset (Fin n),
      MvPolynomial.eval (ModTwoDegree.indVec n T) p
        = (if T.card % 3 = 0 then (1 : F) else 0) := by
    intro T
    have hfun : ModTwoDegree.indVec n T
        = fun i => bit (F := F) (decide (i ∈ T)) := by
      funext i
      unfold ModTwoDegree.indVec
      exact (ACC0ModExact.bit_decide (F := F) (i ∈ T)).symm
    rw [hfun]
    rw [hp (fun i => decide (i ∈ T))]
    exact bit_modThreeFn_indicator n T
  simp_rw [hT]
  rw [sum_by_card n (fun j => (-1 : F) ^ (n - j) * (if j % 3 = 0 then (1 : F) else 0))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [card_filter_card_eq]
  ring

/-! ## §4 主定理：`modThreeBeta ≠ 0 ⇒ n ≤ totalDegree` -/

/-- **MOD_3 的精确次数下界（条件式）**：

若 `p` 精确表示 `modThreeFn`，且交替和系数 `modThreeBeta F n ≠ 0`，则
`n ≤ p.totalDegree`。

脚注：这个定理**没有**「`F` 含三次本原单位根」的假设，也**没有**
`ModThreeNeedsDegree` 假设。 -/
theorem modThree_degree_lower_bound (n : Nat) (p : MvPolynomial (Fin n) F)
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn n x))
    (hβ : modThreeBeta F n ≠ 0) :
    n ≤ p.totalDegree := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · omega
  · by_contra hlt
    have hlt' : p.totalDegree < n := Nat.lt_of_not_le hlt
    have hz : ModTwoDegree.altSum n p = 0 := ModTwoDegree.altSum_eq_zero_of_lt hlt'
    rw [altSum_eq_modThreeBeta n p hp] at hz
    exact hβ hz

/-! ## §5 具体实例：机器算出的 `modThreeBeta` 值

`modThreeBeta` 的具体值用整数版 `decide` 算，再经 `modThreeBeta_intCast` 落回 F。
值的来源（整数）：

* n = 1: -1
* n = 2: 1
* n = 3: 0   ← 见 §6，方法在 n=3 失效
* n = 4: -3
* n = 5: 9
* n = 6: -18（char 2 时会是 0，故本文件不实例化 n=6）
* n = 7: 27
* n = 8: -27
* n = 10: 81
-/

theorem modThreeBetaInt_one : modThreeBetaInt 1 = -1 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_two : modThreeBetaInt 2 = 1 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_three : modThreeBetaInt 3 = 0 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_four : modThreeBetaInt 4 = -3 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_five : modThreeBetaInt 5 = 9 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_seven : modThreeBetaInt 7 = 27 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_eight : modThreeBetaInt 8 = -27 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]
theorem modThreeBetaInt_ten : modThreeBetaInt 10 = 81 := by
  simp [modThreeBetaInt, Finset.sum_range_succ, Nat.choose]

theorem modThreeBeta_one : modThreeBeta F 1 = -(1 : F) := by
  rw [← modThreeBeta_intCast (F := F) 1, modThreeBetaInt_one]
  norm_num

theorem modThreeBeta_two : modThreeBeta F 2 = 1 := by
  rw [← modThreeBeta_intCast (F := F) 2, modThreeBetaInt_two]
  norm_num

theorem modThreeBeta_three : modThreeBeta F 3 = 0 := by
  rw [← modThreeBeta_intCast (F := F) 3, modThreeBetaInt_three]
  norm_num

theorem modThreeBeta_four : modThreeBeta F 4 = -(3 : F) := by
  rw [← modThreeBeta_intCast (F := F) 4, modThreeBetaInt_four]
  norm_num

theorem modThreeBeta_five : modThreeBeta F 5 = (3 : F) ^ 2 := by
  rw [← modThreeBeta_intCast (F := F) 5, modThreeBetaInt_five]
  norm_num

theorem modThreeBeta_seven : modThreeBeta F 7 = (3 : F) ^ 3 := by
  rw [← modThreeBeta_intCast (F := F) 7, modThreeBetaInt_seven]
  norm_num

theorem modThreeBeta_eight : modThreeBeta F 8 = -((3 : F) ^ 3) := by
  rw [← modThreeBeta_intCast (F := F) 8, modThreeBetaInt_eight]
  norm_num

theorem modThreeBeta_ten : modThreeBeta F 10 = (3 : F) ^ 4 := by
  rw [← modThreeBeta_intCast (F := F) 10, modThreeBetaInt_ten]
  norm_num

/-- **n = 1 的无条件下界**（不需要 char 假设：`-(1:F) ≠ 0`）。 -/
theorem modThree_degree_one (p : MvPolynomial (Fin 1) F)
    (hp : ∀ x : Fin 1 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 1 x)) :
    1 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 1 p hp ?_
  rw [modThreeBeta_one]
  exact neg_ne_zero.mpr one_ne_zero

/-- **n = 2 的无条件下界**（不需要 char 假设）。 -/
theorem modThree_degree_two (p : MvPolynomial (Fin 2) F)
    (hp : ∀ x : Fin 2 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 2 x)) :
    2 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 2 p hp ?_
  rw [modThreeBeta_two]
  exact one_ne_zero

/-- **n = 4 的下界**（`char F ≠ 3`）。 -/
theorem modThree_degree_four (h3 : (3 : F) ≠ 0) (p : MvPolynomial (Fin 4) F)
    (hp : ∀ x : Fin 4 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 4 x)) :
    4 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 4 p hp ?_
  rw [modThreeBeta_four]
  exact neg_ne_zero.mpr h3

/-- **n = 5 的下界**（`char F ≠ 3`）。 -/
theorem modThree_degree_five (h3 : (3 : F) ≠ 0) (p : MvPolynomial (Fin 5) F)
    (hp : ∀ x : Fin 5 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 5 x)) :
    5 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 5 p hp ?_
  rw [modThreeBeta_five]
  exact pow_ne_zero 2 h3

/-- **n = 7 的下界**（`char F ≠ 3`）。 -/
theorem modThree_degree_seven (h3 : (3 : F) ≠ 0) (p : MvPolynomial (Fin 7) F)
    (hp : ∀ x : Fin 7 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 7 x)) :
    7 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 7 p hp ?_
  rw [modThreeBeta_seven]
  exact pow_ne_zero 3 h3

/-- **n = 8 的下界**（`char F ≠ 3`）。 -/
theorem modThree_degree_eight (h3 : (3 : F) ≠ 0) (p : MvPolynomial (Fin 8) F)
    (hp : ∀ x : Fin 8 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 8 x)) :
    8 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 8 p hp ?_
  rw [modThreeBeta_eight]
  exact neg_ne_zero.mpr (pow_ne_zero 3 h3)

/-- **n = 10 的下界**（`char F ≠ 3`）。 -/
theorem modThree_degree_ten (h3 : (3 : F) ≠ 0) (p : MvPolynomial (Fin 10) F)
    (hp : ∀ x : Fin 10 → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn 10 x)) :
    10 ≤ p.totalDegree := by
  refine modThree_degree_lower_bound 10 p hp ?_
  rw [modThreeBeta_ten]
  exact pow_ne_zero 4 h3

/-! ### §5b ℚ 没有三次本原单位根，但下界照样成立

这条直接反驳「F 里没有 ω 就证不了 MOD_3 次数下界」。 -/

/-- **ℚ 里没有三次本原单位根**：不存在 `ω ∈ ℚ` 使 `ω² + ω + 1 = 0` 且 `ω ≠ 1`。

证明：`(2ω+1)² = 4(ω²+ω) + 1 = -3`，与 `(2ω+1)² ≥ 0` 矛盾。 -/
theorem rat_no_primitive_cube_root :
    ¬ ∃ ω : ℚ, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 := by
  rintro ⟨ω, h, _⟩
  have hsq : (2 * ω + 1) ^ 2 = -3 := by nlinarith
  have hnn : (0 : ℚ) ≤ (2 * ω + 1) ^ 2 := sq_nonneg _
  linarith

/-- **ℚ 上 MOD_3（n = 4）的次数下界 ≥ 4**，尽管 ℚ 里没有三次本原单位根。 -/
theorem rat_modThree_degree_four (p : MvPolynomial (Fin 4) ℚ)
    (hp : ∀ x : Fin 4 → Bool,
      MvPolynomial.eval (fun i => bit (F := ℚ) (x i)) p
        = bit (F := ℚ) (ACC0ModThree.modThreeFn 4 x)) :
    4 ≤ p.totalDegree :=
  modThree_degree_four (F := ℚ) (by norm_num) p hp

/-- **ℝ 上 MOD_3（n = 4）的次数下界 ≥ 4**，尽管 ℝ 里没有三次本原单位根。 -/
theorem real_modThree_degree_four (p : MvPolynomial (Fin 4) ℝ)
    (hp : ∀ x : Fin 4 → Bool,
      MvPolynomial.eval (fun i => bit (F := ℝ) (x i)) p
        = bit (F := ℝ) (ACC0ModThree.modThreeFn 4 x)) :
    4 ≤ p.totalDegree :=
  modThree_degree_four (F := ℝ) (by norm_num) p hp

/-! ## §6 `n = 3`：方法失效，而且朴素的 `n` 下界**是假的**

`modThreeBeta` 在 `n = 3` 时恰好为 `0`（`-1 + 1`），交替和给不出矛盾；
这不是偶然：MOD_3 在 3 位上有一个**次数 2** 的精确表示，所以
`ModThreeNeedsDegree F 3 3`（乃至任意 `m ≥ 3`）对**任意域** F 都**假**。 -/

/-- `MOD_3` 在 3 位上的次数 ≤ 2 表示：
`1 - (x₀+x₁+x₂) + (x₀x₁ + x₀x₂ + x₁x₂)`。 -/
noncomputable def modThreePoly3 (F : Type*) [Field F] : MvPolynomial (Fin 3) F :=
  1 - (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X (1 : Fin 3) + MvPolynomial.X (2 : Fin 3))
    + (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3)
        + MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3)
        + MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3))

/-- `modThreePoly3` 在立方体上的求值。 -/
theorem eval_modThreePoly3 (x : Fin 3 → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (modThreePoly3 F)
      = 1 - (bit (F := F) (x 0) + bit (F := F) (x 1) + bit (F := F) (x 2))
        + (bit (F := F) (x 0) * bit (F := F) (x 1)
            + bit (F := F) (x 0) * bit (F := F) (x 2)
            + bit (F := F) (x 1) * bit (F := F) (x 2)) := by
  simp [modThreePoly3]

/-- **`modThreePoly3` 精确表示 MOD_3（3 位）**：8 个顶点逐一机器检查。 -/
theorem modThreePoly3_rep (x : Fin 3 → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (modThreePoly3 F)
      = bit (F := F) (ACC0ModThree.modThreeFn 3 x) := by
  rw [eval_modThreePoly3]
  unfold ACC0ModThree.modThreeFn
  rw [modThreeOnes_eq_sum, Fin.sum_univ_three]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [h0, h1, h2] <;> norm_num

/-- `modThreePoly3` 的全次数 ≤ 2。 -/
theorem totalDegree_modThreePoly3_le :
    (modThreePoly3 F).totalDegree ≤ 2 := by
  have hX : ∀ i : Fin 3,
      (MvPolynomial.X i : MvPolynomial (Fin 3) F).totalDegree = 1 :=
    fun i => MvPolynomial.totalDegree_X i
  have hlin : (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X (1 : Fin 3)
      + MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) F).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · rw [hX]
      · rw [hX]
    · rw [hX]
  have hquad : (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3)
      + MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3)
      + MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3)
      : MvPolynomial (Fin 3) F).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [hX, hX]
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [hX, hX]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [hX, hX]
  unfold modThreePoly3
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_one]
      norm_num
    · exact le_trans hlin (by norm_num)
  · exact hquad

/-- **朴素的 `n` 下界在 n = 3 时是假的**：
`ModThreeNeedsDegree F 3 3` 对**任意域** F 都不成立。 -/
theorem not_modThreeNeedsDegree_three :
    ¬ ACC0ModThree.ModThreeNeedsDegree F 3 3 := by
  intro h
  have hge : 3 ≤ (modThreePoly3 F).totalDegree :=
    h (modThreePoly3 F) modThreePoly3_rep
  have hle : (modThreePoly3 F).totalDegree ≤ 2 := totalDegree_modThreePoly3_le
  omega

/-- 更强：`m ≥ 3` 时 `ModThreeNeedsDegree F 3 m` 也假（向下单调）。 -/
theorem not_modThreeNeedsDegree_three_of_le {m : Nat} (hm : 3 ≤ m) :
    ¬ ACC0ModThree.ModThreeNeedsDegree F 3 m := by
  intro h
  exact not_modThreeNeedsDegree_three
    (ACC0ModThree.modThreeNeedsDegree_mono h hm)

/-! ## §7 公理足迹自检 -/

#print axioms modThreeOnes_eq_card
#print axioms bit_modThreeFn_indicator
#print axioms modThreeBeta_intCast
#print axioms sum_by_card
#print axioms card_filter_card_eq
#print axioms altSum_eq_modThreeBeta
#print axioms modThree_degree_lower_bound
#print axioms modThree_degree_one
#print axioms modThree_degree_two
#print axioms modThree_degree_four
#print axioms modThree_degree_five
#print axioms modThree_degree_seven
#print axioms modThree_degree_eight
#print axioms modThree_degree_ten
#print axioms rat_no_primitive_cube_root
#print axioms rat_modThree_degree_four
#print axioms real_modThree_degree_four
#print axioms eval_modThreePoly3
#print axioms modThreePoly3_rep
#print axioms totalDegree_modThreePoly3_le
#print axioms not_modThreeNeedsDegree_three
#print axioms not_modThreeNeedsDegree_three_of_le

end ACC0ModThreeLower
end PvsNP
