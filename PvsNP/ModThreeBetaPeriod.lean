/-
  PvsNP/ModThreeBetaPeriod.lean  —  E32

  夜班 E1 车线（Williams / ACC⁰）：把 E31 留下的
  「β_n 的零点周期结构」做掉。**一般 n 全证，不是有限检查。**

  ## 记号回顾（E31）

  `modThreeBeta F n = ∑_{j ≡ 0 (3), j ≤ n} (-1)^{n-j} · C(n,j)`（域版本），
  整数版本 `modThreeBetaInt`。E31 证明
  `modThreeBeta F n ≠ 0 ⇒ n ≤ totalDegree`，但只在 n ≤ 25 上机器算过 β 值。

  ## 修正说明（重要，任务卡里的递推有小错）

  任务卡给的「`β_{n+6} = -27·β_n`，基值 `β_0 = 1, β_1 = -1, …, β_5 = 9`」
  在 `n = 0` 处**不成立**：直接算
  `β_6 = C(6,0) - C(6,3) + C(6,6) = 1 - 20 + 1 = -18`，而 `-27·β_0 = -27`。
  正确陈述：

  * `(ω-1)^6 = -27`，故 `β_{n+6} = -27·β_n` 对 **n ≥ 1** 成立；
  * `β_0 = 1` 是唯一例外（`β_n = (1/3)[1^n + (ω-1)^n + (ω²-1)^n]` 里的
    `1^n` 项只在 n = 0 存活）；
  * 基值应取 `β_1..β_6 = -1, 1, 0, -3, 9, -18`。

  零点结论不受影响：**`β_n = 0 ↔ n ≡ 3 (mod 6)`**（n = 0 时 `β_0 = 1 ≠ 0`，
  `0 % 6 = 0 ≠ 3`，一致）。

  ## 证明路线（纯整数，不用 ω、不用复分析）

  令 `A_n(r) = ∑_{j ≡ r (3)} (-1)^{n-j} C(n,j)`（本文件的 `AC n r`；`AC n 0`
  就是 `modThreeBetaInt n`，定义上相同）。三步：

  1. **转移**（`AC_succ`，对 r = 0,1,2 统一证明）：
     `A_{n+1}(r) = -A_n(r) + A_n(r+2 mod 3)`
     —— 只用 Pascal 恒等式 `C(n+1,j+1) = C(n,j) + C(n,j+1)` 和
     `j+1 ≡ r (3) ⟺ j ≡ r+2 (3)`；
  2. **三类和为零**（`AC_zero_sum`）：`A_n(0)+A_n(1)+A_n(2) = (1-1)^n = 0`
     （n ≥ 1，二项式定理）；
  3. 于是 `A_{n+2}(0) = -3A_{n+1}(0) - 3A_n(0)`（n ≥ 1），六步迭代得
     **周期 `A_{n+6}(0) = -27·A_n(0)`**（n ≥ 1）。

  再由基值 `A_1..A_6(0) = -1,1,0,-3,9,-18` 与 `betaZ` 的同一递推/基值，
  强归纳得 **`modThreeBetaInt n = betaZ n` 对所有 n 成立**（`§5`）。

  ## 本文件证了什么（全部机器检查，零 sorry / 零 admit / 零新增 axiom）

  §0 `betaZ : Nat → ℤ` 的可计算闭式；
  §1 六个剩余类的闭式；§2 主定理 `betaZ n = 0 ↔ n % 6 = 3`；
  §3 周期性 `betaZ (n+6) = -27·betaZ n`（n ≥ 1）；
  §4 三剩余类分解的转移/递归/周期（一般 n）；
  §5 **一般恒等式 `modThreeBetaInt n = betaZ n`**（所有 n）；
  §6 域上推论（所有 n，无 n ≤ 25 限制）：
     `n % 6 ≠ 3`、`char F ≠ 2,3` ⇒ `modThreeBeta F n ≠ 0`；
     `n % 6 = 3`（任意域）⇒ `modThreeBeta F n = 0`；
  §7 回接 E31：**MOD_3 的次数下界 `n ≤ totalDegree` 在 `n ≢ 3 (mod 6)`、
     `char F ≠ 2,3` 时对一般 n 无条件成立**；
  §8 公理足迹自检。

  ## 诚实账

  * `n ≡ 3 (mod 6)` 时 `β_n = 0`，E31 的交替和泛函给不出任何下界；
    这不是本文件的缺陷（E31 §6 已证 n = 3 时次数 2 就够，朴素 n 下界是假的）。
  * `char F ∈ {2, 3}` 时 β 的像可能为零（如 char 2、n ≡ 0 (mod 6)：
    `β_6 = -18 ≡ 0`），所以 `char ≠ 2,3` 的假设在 §6/§7 中不可去。
  * 频率学派的 `(ω-1)^6 = -27` 解释只写在注释里；Lean 证明完全走整数路线。
  * 没有改任何既有文件；`PvsNP.lean` 未动。
-/

import PvsNP.ACC0ModThreeLowerBound

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace PvsNP
namespace ModThreeBetaPeriod

open ACC0ModThreeLower
open ACC0Algebraize

/-! ## §0 `betaZ` 的可计算闭式 -/

/-- 六个基值：`β_1, β_2, β_3, β_4, β_5, β_6`（按 `(n-1) % 6` 索引）。 -/
def betaBaseVal : Nat → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 0
  | 3 => -3
  | 4 => 9
  | 5 => -18
  | _ => 0

/-- `betaZ n`：`n = 0` 时取例外值 `1`；`n ≥ 1` 时
`betaZ n = (-27)^((n-1)/6) · β_{1 + (n-1)%6}`。 -/
def betaZ (n : Nat) : ℤ :=
  if n = 0 then 1
  else (-27 : ℤ) ^ ((n - 1) / 6) * betaBaseVal ((n - 1) % 6)

/-- `n ≥ 1` 时 `betaZ` 的展开式（定义展开，方便后续改写）。 -/
theorem betaZ_eq (n : Nat) (hn : 0 < n) :
    betaZ n = (-27 : ℤ) ^ ((n - 1) / 6) * betaBaseVal ((n - 1) % 6) := by
  simp [betaZ, Nat.ne_of_gt hn]

/-- `betaBaseVal` 的零点判别（`r < 6`）。 -/
theorem betaBaseVal_eq_zero_iff (r : Nat) (hr : r < 6) :
    betaBaseVal r = 0 ↔ r = 2 := by
  interval_cases r <;> simp [betaBaseVal]

/-! ## §1 六个剩余类的闭式 -/

theorem betaZ_six_mul_add_one (k : Nat) :
    betaZ (6 * k + 1) = -((-27 : ℤ) ^ k) := by
  rw [betaZ_eq _ (by omega)]
  rw [show (6 * k + 1 - 1) / 6 = k from by omega,
      show (6 * k + 1 - 1) % 6 = 0 from by omega]
  simp [betaBaseVal]

theorem betaZ_six_mul_add_two (k : Nat) :
    betaZ (6 * k + 2) = (-27 : ℤ) ^ k := by
  rw [betaZ_eq _ (by omega)]
  rw [show (6 * k + 2 - 1) / 6 = k from by omega,
      show (6 * k + 2 - 1) % 6 = 1 from by omega]
  simp [betaBaseVal]

theorem betaZ_six_mul_add_three (k : Nat) :
    betaZ (6 * k + 3) = 0 := by
  rw [betaZ_eq _ (by omega)]
  rw [show (6 * k + 3 - 1) / 6 = k from by omega,
      show (6 * k + 3 - 1) % 6 = 2 from by omega]
  simp [betaBaseVal]

theorem betaZ_six_mul_add_four (k : Nat) :
    betaZ (6 * k + 4) = -3 * (-27 : ℤ) ^ k := by
  rw [betaZ_eq _ (by omega)]
  rw [show (6 * k + 4 - 1) / 6 = k from by omega,
      show (6 * k + 4 - 1) % 6 = 3 from by omega]
  simp [betaBaseVal]
  ring

theorem betaZ_six_mul_add_five (k : Nat) :
    betaZ (6 * k + 5) = 9 * (-27 : ℤ) ^ k := by
  rw [betaZ_eq _ (by omega)]
  rw [show (6 * k + 5 - 1) / 6 = k from by omega,
      show (6 * k + 5 - 1) % 6 = 4 from by omega]
  simp [betaBaseVal]
  ring

theorem betaZ_six_mul_add_six (k : Nat) :
    betaZ (6 * k + 6) = -18 * (-27 : ℤ) ^ k := by
  rw [betaZ_eq _ (by omega)]
  rw [show (6 * k + 6 - 1) / 6 = k from by omega,
      show (6 * k + 6 - 1) % 6 = 5 from by omega]
  simp [betaBaseVal]
  ring

/-! ## §2 主定理：`betaZ n = 0 ↔ n % 6 = 3` -/

/-- `β_n = 0` 当且仅当 `n ≡ 3 (mod 6)`。 -/
theorem betaZ_zero_iff (n : Nat) : betaZ n = 0 ↔ n % 6 = 3 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp [betaZ]
  · rw [betaZ_eq n hn, mul_eq_zero]
    have h27 : (-27 : ℤ) ^ ((n - 1) / 6) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [betaBaseVal_eq_zero_iff ((n - 1) % 6) (Nat.mod_lt _ (by norm_num))]
    simp only [h27, false_or]
    omega

/-- 非零判别（不需要任何界限）。 -/
theorem betaZ_ne_zero_of_mod_ne_three (n : Nat) (h : n % 6 ≠ 3) :
    betaZ n ≠ 0 :=
  fun hz => h ((betaZ_zero_iff n).mp hz)

/-! ## §3 周期性 -/

/-- **周期**：`β_{n+6} = -27 · β_n`（对 `n ≥ 1`；`n = 0` 是例外）。 -/
theorem betaZ_period (n : Nat) (hn : 0 < n) :
    betaZ (n + 6) = -27 * betaZ n := by
  rw [betaZ_eq (n + 6) (by omega), betaZ_eq n hn]
  rw [show (n + 6 - 1) / 6 = (n - 1) / 6 + 1 from by omega,
      show (n + 6 - 1) % 6 = (n - 1) % 6 from by omega, pow_succ]
  ring

/-! ## §4 三剩余类分解：转移、递归、周期（一般 n）

`AC n r = ∑_{j ≡ r (3)} (-1)^{n-j} C(n,j)`；`AC n 0` 就是
`modThreeBetaInt n`（定义上相同）。这一节是 §5 一般恒等式的核心。 -/

/-- 剩余类指示：`j % 3 = r` 时为 1。 -/
def ind (r j : Nat) : ℤ := if j % 3 = r then 1 else 0

/-- 按 `j % 3 = r` 分层的二项式交替和。 -/
def AC (n : Nat) (r : Nat) : ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : ℤ) * (-1 : ℤ) ^ (n - j) * ind r j

/-- 定义上 `AC n 0` 就是 E31 的 `modThreeBetaInt n`。 -/
theorem AC_zero_eq_modThreeBetaInt (n : Nat) : AC n 0 = modThreeBetaInt n := rfl

/-- 三个剩余类的指示函数加起来恒等于 1。 -/
theorem ind_sum_three (j : Nat) : ind 0 j + ind 1 j + ind 2 j = 1 := by
  unfold ind
  omega

/-- 指示函数与下标平移的相容性：`ind r (j+1) = ind ((r+2) % 3) j`（`r < 3`）。 -/
theorem ind_succ (r j : Nat) (hr : r < 3) :
    ind r (j + 1) = ind ((r + 2) % 3) j := by
  unfold ind
  have h : (j + 1) % 3 = r ↔ j % 3 = (r + 2) % 3 := by omega
  by_cases hj : j % 3 = (r + 2) % 3
  · have hj' : (j + 1) % 3 = r := h.mpr hj
    simp [hj, hj']
  · have hj' : ¬ ((j + 1) % 3 = r) := fun hh => hj (h.mp hh)
    simp [hj, hj']

/-- 无滤波的二项式交替和为零（n ≥ 1）：`∑ (-1)^{n-j} C(n,j) = (1-1)^n = 0`。 -/
theorem sum_alt_choose (n : Nat) (hn : 0 < n) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * (-1 : ℤ) ^ (n - j) = 0 := by
  have h := add_pow (1 : ℤ) (-1) n
  simp only [one_pow, one_mul] at h
  rw [show ((1 : ℤ) + (-1)) = 0 by ring, zero_pow (by omega)] at h
  simpa only [mul_comm] using h.symm

/-- 求和下标平移：`∑_{j<n+1} F(j+1) = ∑_{m<n+2} F m - F 0`。 -/
theorem sum_range_shift (n : Nat) (F : Nat → ℤ) :
    ∑ j ∈ Finset.range (n + 1), F (j + 1) = (∑ m ∈ Finset.range (n + 2), F m) - F 0 := by
  have h1 : ∑ j ∈ Finset.range (n + 1), F (j + 1)
      = (∑ j ∈ Finset.range n, F (j + 1)) + F (n + 1) :=
    Finset.sum_range_succ (fun j => F (j + 1)) n
  have h2 : ∑ m ∈ Finset.range (n + 2), F m
      = (∑ m ∈ Finset.range (n + 1), F m) + F (n + 1) :=
    Finset.sum_range_succ F (n + 1)
  have h3 : ∑ m ∈ Finset.range (n + 1), F m
      = (∑ k ∈ Finset.range n, F (k + 1)) + F 0 :=
    Finset.sum_range_succ' F n
  rw [h1, h2, h3]
  ring

/-- **三剩余类的转移**：`A_{n+1}(r) = -A_n(r) + A_n(r+2 mod 3)`。 -/
theorem AC_succ (n r : Nat) (hr : r < 3) :
    AC (n + 1) r = -AC n r + AC n ((r + 2) % 3) := by
  conv_lhs => unfold AC
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hsplit : ∀ j : Nat, ((Nat.choose (n + 1) (j + 1) : ℤ))
      = (Nat.choose n j : ℤ) + (Nat.choose n (j + 1) : ℤ) := by
    intro j
    rw [Nat.choose_succ_succ']
    push_cast
    ring
  simp only [hsplit, add_mul]
  rw [Finset.sum_add_distrib]
  have hchunk1 : ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℤ) * (-1 : ℤ) ^ (n + 1 - (j + 1)) * ind r (j + 1)
      = AC n ((r + 2) % 3) := by
    unfold AC
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.add_sub_add_right, ind_succ r j hr]
  rw [hchunk1]
  have hchunk2 : ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n (j + 1) : ℤ) * (-1 : ℤ) ^ (n + 1 - (j + 1)) * ind r (j + 1)
      = -AC n r - (-1 : ℤ) ^ (n + 1) * ind r 0 := by
    rw [sum_range_shift n
      (fun m => (Nat.choose n m : ℤ) * (-1 : ℤ) ^ (n + 1 - m) * ind r m)]
    have hsum : (∑ m ∈ Finset.range (n + 2),
        (Nat.choose n m : ℤ) * (-1 : ℤ) ^ (n + 1 - m) * ind r m) = -(AC n r) := by
      unfold AC
      rw [Finset.sum_range_succ]
      have hlast : (Nat.choose n (n + 1) : ℤ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        rfl
      rw [hlast]
      simp only [zero_mul, add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [show (n + 1 - j) = (n - j) + 1 from by omega, pow_succ]
      ring
    rw [hsum]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [hchunk2]
  rw [Nat.add_comm r 2]
  ring

/-- **三个剩余类之和为零**（n ≥ 1）：`A_n(0) + A_n(1) + A_n(2) = 0`。 -/
theorem AC_zero_sum (n : Nat) (hn : 0 < n) : AC n 0 + AC n 1 + AC n 2 = 0 := by
  unfold AC
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sum_alt_choose n hn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← mul_add, ← mul_add, ind_sum_three]
  ring

/-- **二阶递归**（n ≥ 1）：`A_{n+2}(0) = -3·A_{n+1}(0) - 3·A_n(0)`。

这正是 `(ω-1)² + 3(ω-1) + 3 = 0`、`(ω²-1)² + 3(ω²-1) + 3 = 0` 的整数影子。 -/
theorem AC_rec (n : Nat) (hn : 0 < n) :
    AC (n + 2) 0 = -3 * AC (n + 1) 0 - 3 * AC n 0 := by
  have hA := AC_succ n 0 (by norm_num)
  have hC := AC_succ n 2 (by norm_num)
  have hsum := AC_zero_sum n hn
  have hA2 := AC_succ (n + 1) 0 (by norm_num)
  linarith

/-- **六步周期**（n ≥ 1）：`A_{n+6}(0) = -27·A_n(0)`。 -/
theorem AC_period (n : Nat) (hn : 1 ≤ n) : AC (n + 6) 0 = -27 * AC n 0 := by
  have h2 := AC_rec n (by omega)
  have h3 := AC_rec (n + 1) (by omega)
  have h4 := AC_rec (n + 2) (by omega)
  have h5 := AC_rec (n + 3) (by omega)
  have h6 := AC_rec (n + 4) (by omega)
  linarith

/-! ## §5 一般恒等式：`modThreeBetaInt n = betaZ n`（所有 n） -/

/-- **一般恒等式**：E31 的整数交替和就是 `betaZ`，对**所有** n 成立。

证明：两边在 `n = 1..6` 上逐点相等（`decide`），且都满足
`n ≥ 1` 时的六步周期 `-27`，强归纳即可。 -/
theorem modThreeBetaInt_eq_betaZ (n : Nat) : modThreeBetaInt n = betaZ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> decide
    · have h6 : 1 ≤ n - 6 := by omega
      have hn5 : n - 6 + 6 = n := by omega
      have hA := AC_period (n - 6) h6
      rw [hn5] at hA
      have h1 : modThreeBetaInt n = -27 * modThreeBetaInt (n - 6) := hA
      have ih' := ih (n - 6) (by omega)
      have hb := betaZ_period (n - 6) h6
      rw [hn5] at hb
      rw [h1, ih', hb]

/-- `n ≤ 25` 的特例（与 E31 的机器值对照；现在是一般定理的直接推论）。 -/
theorem betaZ_eq_modThreeBetaInt_of_le_25 (n : Nat) (_hn : n ≤ 25) :
    betaZ n = modThreeBetaInt n :=
  (modThreeBetaInt_eq_betaZ n).symm

/-! ## §6 域上的推论（所有 n）

`betaZ n` 的绝对值形状是 `2^a · 3^b`（`a ≤ 1`），所以 `char F ≠ 2, 3`
时它的像是非零的。 -/

/-- 域版本：`modThreeBeta F n` 就是 `betaZ n` 的像（所有 n）。 -/
theorem modThreeBeta_eq_betaZ_cast {F : Type*} [Field F] (n : Nat) :
    modThreeBeta F n = ((betaZ n : ℤ) : F) := by
  rw [← modThreeBeta_intCast (F := F), modThreeBetaInt_eq_betaZ]

/-- 基值在域里的非零性（`r ≠ 2`，`char F ≠ 2, 3`）。 -/
theorem betaBaseVal_cast_ne_zero {F : Type*} [Field F] {r : Nat} (hr : r < 6)
    (h : r ≠ 2) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ((betaBaseVal r : ℤ) : F) ≠ 0 := by
  interval_cases r
  · simp [betaBaseVal]
  · simp [betaBaseVal]
  · exact absurd rfl h
  · rw [show betaBaseVal 3 = (-3 : ℤ) from rfl]
    push_cast
    rw [show (-3 : F) = -((3 : F) ^ 1) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 1 h3)
  · rw [show betaBaseVal 4 = (9 : ℤ) from rfl]
    push_cast
    rw [show (9 : F) = (3 : F) ^ 2 by norm_num]
    exact pow_ne_zero 2 h3
  · rw [show betaBaseVal 5 = (-18 : ℤ) from rfl]
    push_cast
    rw [show (-18 : F) = -(2 * (3 : F) ^ 2) by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero h2 (pow_ne_zero 2 h3))

/-- **`betaZ n` 在 `char F ≠ 2,3` 的域里非零（`n % 6 ≠ 3`，所有 n）**。 -/
theorem betaZ_cast_ne_zero {F : Type*} [Field F] {n : Nat}
    (h : n % 6 ≠ 3) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ((betaZ n : ℤ) : F) ≠ 0 := by
  have h27 : (-27 : F) ≠ 0 := by
    have hh : (-27 : F) = -((3 : F) ^ 3) := by norm_num
    rw [hh]
    exact neg_ne_zero.mpr (pow_ne_zero 3 h3)
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    norm_num [betaZ]
  · rw [betaZ_eq n hn]
    push_cast
    refine mul_ne_zero (pow_ne_zero _ h27) ?_
    exact betaBaseVal_cast_ne_zero (Nat.mod_lt _ (by norm_num)) (by omega) h2 h3

/-- **`n % 6 ≠ 3`、`char F ≠ 2,3` 时 `modThreeBeta F n ≠ 0`（所有 n）**。 -/
theorem modThreeBeta_ne_zero {F : Type*} [Field F] {n : Nat}
    (h : n % 6 ≠ 3) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    modThreeBeta F n ≠ 0 := by
  rw [modThreeBeta_eq_betaZ_cast n]
  exact betaZ_cast_ne_zero h h2 h3

/-- **`n ≡ 3 (mod 6)` 时 `modThreeBeta F n = 0`（任意域，所有 n）**。 -/
theorem modThreeBeta_eq_zero_of_mod_three {F : Type*} [Field F] {n : Nat}
    (h : n % 6 = 3) : modThreeBeta F n = 0 := by
  rw [modThreeBeta_eq_betaZ_cast n]
  have hz : betaZ n = 0 := (betaZ_zero_iff n).mpr h
  rw [hz]
  norm_num

/-! ## §7 回接 E31：无条件的次数下界（所有 n，`n ≢ 3 mod 6`） -/

/-- **MOD_3 的次数下界（无条件版）**：

若 `n % 6 ≠ 3` 且 `char F ≠ 2, 3`，则任何在布尔立方体上精确表示
`MOD_3` 的多项式次数至少是 `n`。不需要预先证明 `modThreeBeta F n ≠ 0`，
也没有任何 `n` 的上界。 -/
theorem modThree_degree_lower_bound_of_mod_ne_three {F : Type*} [Field F] {n : Nat}
    (h : n % 6 ≠ 3) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (p : MvPolynomial (Fin n) F)
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p
        = bit (F := F) (ACC0ModThree.modThreeFn n x)) :
    n ≤ p.totalDegree :=
  modThree_degree_lower_bound n p hp (modThreeBeta_ne_zero h h2 h3)

/-- 特例：`ℚ` 上（`char = 0`，`2, 3 ≠ 0`），所有 n。 -/
theorem rat_modThree_degree_lower_bound_of_mod_ne_three {n : Nat} (h : n % 6 ≠ 3)
    (p : MvPolynomial (Fin n) ℚ)
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => bit (F := ℚ) (x i)) p
        = bit (F := ℚ) (ACC0ModThree.modThreeFn n x)) :
    n ≤ p.totalDegree :=
  modThree_degree_lower_bound_of_mod_ne_three h (by norm_num) (by norm_num) p hp

/-! ## §8 公理足迹自检 -/

#print axioms betaZ_eq
#print axioms betaBaseVal_eq_zero_iff
#print axioms betaZ_six_mul_add_one
#print axioms betaZ_six_mul_add_two
#print axioms betaZ_six_mul_add_three
#print axioms betaZ_six_mul_add_four
#print axioms betaZ_six_mul_add_five
#print axioms betaZ_six_mul_add_six
#print axioms betaZ_zero_iff
#print axioms betaZ_ne_zero_of_mod_ne_three
#print axioms betaZ_period
#print axioms ind_sum_three
#print axioms ind_succ
#print axioms sum_alt_choose
#print axioms sum_range_shift
#print axioms AC_succ
#print axioms AC_zero_sum
#print axioms AC_rec
#print axioms AC_period
#print axioms modThreeBetaInt_eq_betaZ
#print axioms betaZ_eq_modThreeBetaInt_of_le_25
#print axioms modThreeBeta_eq_betaZ_cast
#print axioms betaBaseVal_cast_ne_zero
#print axioms betaZ_cast_ne_zero
#print axioms modThreeBeta_ne_zero
#print axioms modThreeBeta_eq_zero_of_mod_three
#print axioms modThree_degree_lower_bound_of_mod_ne_three
#print axioms rat_modThree_degree_lower_bound_of_mod_ne_three

end ModThreeBetaPeriod
end PvsNP
