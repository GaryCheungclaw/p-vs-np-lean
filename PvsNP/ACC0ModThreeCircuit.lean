/-
  PvsNP/ACC0ModThreeCircuit.lean  —  E34

  夜班 E1 车线（Williams / ACC⁰）：把 E31/E32 的 **MOD_3 多项式次数下界**
  接到 E15 的 **电路层**，得到「常数深度、无真 MOD 门的电路算不出 MOD_3」。

  ## 这一卡补的是哪个缺口

  * E15 (`ACC0Algebraize`)：`degree_le_of_depth`，`WellFormed` + `ModTrivial`
    ⇒ `totalDegree (polyEval n C) ≤ 2 ^ C.depth`；
  * E31 (`ACC0ModThreeLowerBound`)：`modThreeBeta F n ≠ 0` ⇒ 精确表示
    `modThreeFn` 的多项式次数 ≥ `n`（**纯多项式层**，不接电路）；
  * E32 (`ModThreeBetaPeriod`)：`n % 6 ≠ 3`、`char F ≠ 2,3` ⇒
    `modThreeBeta F n ≠ 0`（所有 `n`，一般定理）；
  * E27 (`ACC0ModThreeConditional`)：`eval_polyEval_on_cube`（多项式求值 =
    电路求值），以及把次数下界当**显式假设** `ModThreeNeedsDegree` 的条件式版本。

  E34 把三块拼起来：`ModThreeNeedsDegree F n n` 现在对**所有** `n ≢ 3 (mod 6)`
  是**无条件定理**（§1），于是电路层的界 `n ≤ 2 ^ C.depth` 也不再需要
  `ModThreeNeedsDegree` 假设（§2）。§3/§4 是推论与数值实例。

  ## 定理清单（全部机器检查，零 sorry / 零 admit / 零新增 axiom）

  §1 多项式层（把 E31+E32 打包成 E27 的假设谓词，无条件）
     * `modThreeNeedsDegree_of_mod_ne_three : n % 6 ≠ 3 → char ≠ 2,3 →
         ModThreeNeedsDegree F n n`
     * `modThreeNeedsDegree_rat : n % 6 ≠ 3 → ModThreeNeedsDegree ℚ n n`

  §2 电路层（主定理）
     * `acc0_no_modthree_of_mod_ne_three`：
         `n % 6 ≠ 3`、`char F ≠ 2,3`、`C.WellFormed`、`C.ModTrivial`、
         `C` 在 `{0,1}^n` 上算出 `modThreeFn n`
         ⇒ **`n ≤ 2 ^ C.depth`**（即 `C.depth ≥ log₂ n`）。

  §3 推论（不存在性）
     * `no_acc0_modthree`：`2 ^ d < n` ⇒ 不存在深度 ≤ `d` 的 `ModTrivial`
       电路算 `modThreeFn n`。
     * `rat_no_acc0_modthree`：同上，`F = ℚ`（`char` 假设自动消掉）。

  §4 数值实例（d = 10）
     * `two_pow_ten_lt_1025 : 2 ^ 10 < 1025`
     * `no_acc0_modthree_depth10_real`：`n ≥ 1025`、`n % 6 ≠ 3` ⇒
       不存在深度 ≤ 10 的 `ModTrivial` 电路算 `modThreeFn n`。
     * `no_acc0_modthree_at_1025`：**完全封闭**的实例（`n = 1025`, `F = ℚ`，
       没有任何假设）——深度 10 的 `ModTrivial` 电路算不出 `MOD_3`。

  §5 边界（明确写清，不夸大）
     * `modTrivial_excludes_mod_three`：`ModTrivial` 电路里**没有** `MOD_3` 门。
     * `beta_eq_zero_of_mod_six_three`：`n ≡ 3 (mod 6)` 时 `modThreeBeta = 0`，
       本卡的次数方法在此**失效**（不是说不存在电路下界，而是这条路给不出）。
     * `not_modThreeNeedsDegree_three`（转引 E31）：`n = 3` 时
       `ModThreeNeedsDegree F 3 3` 是**假的**（MOD_3 在 3 位上有次数 2 的表示）。

  ## 边界声明（务必按这个口径引用）

  1. **只覆盖 `ModTrivial`**，即「所有 MOD 门的模数都是 1（= 没有真 MOD 门）」
     的电路。`ACC0 d 3` 允许 `MOD_3` 门，**不在**本卡覆盖范围内；`polyOfGate`
     对 `k = 3` 只是占位符 `0`（E15 §9 `mod_placeholder_gap`），
     跨过这一点需要 CKK 式近似代数化（研究级，未做）。
  2. **不覆盖 `n ≡ 3 (mod 6)`**：那里 `modThreeBeta F n = 0`，交替和泛函失效。
     这是方法的边界，不是电路下界本身的边界。
  3. 结论是 `n ≤ 2 ^ C.depth`，对常数深度 `d` 给出 `n ≤ 2^d`：
     即**深度必须随 `log₂ n` 增长**，这正是「常数深度算不了 MOD_3」的定量形式。
-/

import PvsNP.ModThreeBetaPeriod

set_option autoImplicit false

namespace PvsNP
namespace ACC0ModThreeCircuit

open ACC0Syntax
open ACC0Algebraize
open ACC0ModThree
open ACC0ModThreeLower
open ModThreeBetaPeriod

variable {F : Type*} [Field F]

/-! ## §1 多项式层：`ModThreeNeedsDegree F n n` 的无条件版本

E27 把这个谓词当显式假设；E31+E32 已经证明它（对 `n ≢ 3 mod 6`）。
这里只做打包，不新增数学内容。 -/

/-- **`MOD_3` 的次数下界（E27 假设谓词的无条件形式）**：

若 `n % 6 ≠ 3` 且 `char F ≠ 2, 3`，则任何在布尔立方体上精确表示
`modThreeFn n` 的多项式，全次数至少是 `n`。 -/
theorem modThreeNeedsDegree_of_mod_ne_three {n : Nat} (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ModThreeNeedsDegree F n n := by
  intro p hp
  exact modThree_degree_lower_bound_of_mod_ne_three h6 h2 h3 p hp

/-- 特例：`ℚ` 上（`char = 0`），所有 `n ≢ 3 (mod 6)`。 -/
theorem modThreeNeedsDegree_rat {n : Nat} (h6 : n % 6 ≠ 3) :
    ModThreeNeedsDegree ℚ n n :=
  modThreeNeedsDegree_of_mod_ne_three (F := ℚ) h6 (by norm_num) (by norm_num)

/-! ## §2 主定理：电路层 `n ≤ 2 ^ C.depth` -/

/-- **主定理**：`n % 6 ≠ 3`、`char F ≠ 2,3`，`C` 良形且 `ModTrivial`，
并且 `C` 在 `{0,1}^n` 上算出 `MOD_3`。则 `n ≤ 2 ^ C.depth`。

证明：`degree_le_of_depth` 给上界 `2^C.depth`；§1 给下界 `n`。
两条都是关于**同一个** `polyEval F n C` 的全次数，直接夹逼。 -/
theorem acc0_no_modthree_of_mod_ne_three (n : Nat) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x) :
    n ≤ 2 ^ C.depth := by
  have hlower : n ≤ (polyEval F n C).totalDegree := by
    refine modThreeNeedsDegree_of_mod_ne_three (F := F) h6 h2 h3 (polyEval F n C) ?_
    intro x
    rw [eval_polyEval_on_cube n C hmod x, hcomp x]
  have hupper : (polyEval F n C).totalDegree ≤ 2 ^ C.depth :=
    degree_le_of_depth F n C hWF hmod
  exact Nat.le_trans hlower hupper

/-! ## §3 推论：`2 ^ d < n` 时不存在深度 ≤ d 的电路 -/

/-- **不存在性推论**：若 `2 ^ d < n`（即 `d < log₂ n`），则不存在深度 ≤ `d`
的 `ModTrivial` 电路在 `{0,1}^n` 上算出 `MOD_3`。 -/
theorem no_acc0_modthree (n d : Nat) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x := by
  rintro ⟨C, hWF, hmod, hd, hcomp⟩
  have hmain : n ≤ 2 ^ C.depth :=
    acc0_no_modthree_of_mod_ne_three n h6 h2 h3 C hWF hmod hcomp
  have hpow : 2 ^ C.depth ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- `ℚ` 上的版本：`char` 假设自动满足。 -/
theorem rat_no_acc0_modthree (n d : Nat) (h6 : n % 6 ≠ 3) (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x :=
  no_acc0_modthree (F := ℚ) n d h6 (by norm_num) (by norm_num) hnd

/-! ## §4 数值实例：`d = 10` -/

/-- `2 ^ 10 = 1024 < 1025`。 -/
theorem two_pow_ten_lt_1025 : (2 : Nat) ^ 10 < 1025 := by norm_num

/-- **数值实例（d = 10）**：`n ≥ 1025` 且 `n % 6 ≠ 3` 时，深度 ≤ 10 的
`ModTrivial` 电路算不出 `MOD_3`。 -/
theorem no_acc0_modthree_depth10_real (n : Nat) (hn : 1025 ≤ n) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ 10 ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x := by
  refine no_acc0_modthree (F := F) n 10 h6 h2 h3 ?_
  have h1024 : (2 : Nat) ^ 10 = 1024 := by norm_num
  rw [h1024]
  omega

/-- **完全封闭的实例**：`n = 1025`、`F = ℚ`，无任何假设——
深度 10 的 `ModTrivial` 电路算不出 `MOD_3`。 -/
theorem no_acc0_modthree_at_1025 :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ 10 ∧
      ∀ x : Fin 1025 → Bool, C.eval (List.ofFn x) = modThreeFn 1025 x :=
  no_acc0_modthree_depth10_real (F := ℚ) 1025 (le_refl 1025) (by norm_num)
    (by norm_num) (by norm_num)

/-! ## §5 边界（诚实的范围声明）

下面三条不是主线的推论，而是把「这一卡**没有**说什么」写成机器可查的形式。 -/

/-- **范围之 1**：`ModTrivial` 电路里不可能出现 `MOD_3` 门。

所以本卡的主定理说的是「**不用** `MOD_3` 门的深度-`d` 电路算不了 `MOD_3`」，
而不是「`ACC0 d 3` 算不了 `MOD_3`」（后者允许 `MOD_3` 门，见文件头边界声明）。 -/
theorem modTrivial_excludes_mod_three {C : Circuit} (h : C.ModTrivial)
    {nd : Node} (hnd : nd ∈ C.nodes) {args : List Nat}
    (hg : nd.gate = Gate.mod 3 args) : False := by
  have h1 : nd.gate.ModTrivial := h nd hnd
  rw [hg] at h1
  have h31 : (3 : Nat) = 1 := by simpa [Gate.ModTrivial] using h1
  omega

/-- **范围之 2**：`n ≡ 3 (mod 6)` 时 `modThreeBeta F n = 0`，
交替和泛函（E31 的 `altSum_eq_modThreeBeta`）给不出任何次数下界。
这是**方法**的边界。 -/
theorem beta_eq_zero_of_mod_six_three {n : Nat} (h : n % 6 = 3) :
    modThreeBeta F n = 0 :=
  ModThreeBetaPeriod.modThreeBeta_eq_zero_of_mod_three (F := F) h

/-- **范围之 3**：`n = 3` 时 `ModThreeNeedsDegree F 3 3` 是**假的**
（MOD_3 在 3 位上有次数 2 的精确表示）。所以主定理里的 `n % 6 ≠ 3`
不是装饰：把它去掉，多项式层的下界 `n` 本身就不成立。 -/
theorem not_modThreeNeedsDegree_three_self :
    ¬ ModThreeNeedsDegree F 3 3 :=
  not_modThreeNeedsDegree_three (F := F)

/-! ## §6 公理足迹自检 -/

#print axioms modThreeNeedsDegree_of_mod_ne_three
#print axioms modThreeNeedsDegree_rat
#print axioms acc0_no_modthree_of_mod_ne_three
#print axioms no_acc0_modthree
#print axioms rat_no_acc0_modthree
#print axioms two_pow_ten_lt_1025
#print axioms no_acc0_modthree_depth10_real
#print axioms no_acc0_modthree_at_1025
#print axioms modTrivial_excludes_mod_three
#print axioms beta_eq_zero_of_mod_six_three
#print axioms not_modThreeNeedsDegree_three_self

end ACC0ModThreeCircuit
end PvsNP
