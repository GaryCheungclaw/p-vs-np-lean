import PvsNP.ExactBlockOdo

/-!
# L61 · 里程表机器（`odoTM d`）整机步数的多项式上界

`NOTES_L21_ODO.md` §I.2 的口径：整机步数**恰**为

```
setup  4n+7+d
copy   odoCopyCost d n
tick   tickSum d n (n^d-1) (0^d)
wrap   (d-1)(3n+3) + n + (d+2)
```

§I.2 记的老缺口：`tickSum_le` 只给 `≈ 4dn^{d+1} + (6d+2n+6)n^d`，
压不到 §I 想要的那个漂亮常数 `4d(n+1)^{d+1}+2`。本文件**不**追漂亮常数，
只把**形状**拿到（下游 `PolyStep` 只要多项式，不要最优常数）：

```
odoTotalSteps d n ≤ 500 * (d+1)^3 * (n+1)^(d+3)      -- 无条件（d n 任意）
```

于是对每个固定 `d`，`fun n => odoTotalSteps d n` 是 `PolyStep`
（取 `C = 500(d+1)^3`、`D = d+3`），`SpaceAccount` 的 `n^D+D` 口径直接能接。

判据：零 sorry / 零假定理；只 import `ExactBlockOdo`，不改它。
-/

namespace PvsNP

/-! ## 1. 幂单调性小工具 -/

/-- `1 ≤ m ⇒ a ≤ b ⇒ m^a ≤ m^b`。 -/
theorem pow_le_pow_exp {m a b : ℕ} (hm : 1 ≤ m) (h : a ≤ b) : m ^ a ≤ m ^ b :=
  Nat.pow_le_pow_right hm h

/-- `(n+1)^2 ≤ (n+1)^(d+3)`。 -/
theorem sq_le_pow_d3 (n d : ℕ) : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 3) :=
  pow_le_pow_exp (by omega) (by omega)

/-- `n+1 ≤ (n+1)^(d+3)`。 -/
theorem lin_le_pow_d3 (n d : ℕ) : (n + 1) ^ 1 ≤ (n + 1) ^ (d + 3) :=
  pow_le_pow_exp (by omega) (by omega)

/-- `0^d - 1 = 0`（`d = 0` 时 `0^0 = 1`，也对）。 -/
theorem zero_pow_sub_one (d : ℕ) : 0 ^ d - 1 = 0 := by
  cases d with
  | zero => rfl
  | succ k => rw [Nat.zero_pow (Nat.succ_pos k)]

/-! ## 2. 信封 `E = (d+1)^2 (n+1)^2` 的基本单调事实

都用「单变量二次」证明，再用 `Nat.mul_le_mul` 相乘——避免 `nlinarith`
在大乘积上硬啃。 -/

theorem le_pow2_succ (a : ℕ) : a ≤ (a + 1) ^ 2 := by nlinarith

theorem succ_le_pow2_succ (a : ℕ) : a + 1 ≤ (a + 1) ^ 2 := by nlinarith

theorem mul_self_le_pow2_succ (a : ℕ) : a * a ≤ (a + 1) ^ 2 := by nlinarith

theorem mul_succ_le_pow2_succ (a : ℕ) : a * (a + 1) ≤ (a + 1) ^ 2 := by nlinarith

theorem one_le_pow2_succ (a : ℕ) : 1 ≤ (a + 1) ^ 2 :=
  Nat.one_le_pow 2 (a + 1) (by omega)

/-! ## 3. 复制段成本的粗界

`copyCellA d n i = 2(d-1) + 2i(n+1) + 2n + 8`（`i ≤ d`）
⇒ `≤ 14(d+1)(n+1)`（`d, n` 任意）。 -/

theorem copyCellA_le {d n i : ℕ} (hi : i ≤ d) :
    copyCellA d n i ≤ 14 * (d + 1) * (n + 1) := by
  unfold copyCellA
  have h1 : i * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right _ hi
  have h2 : d - 1 ≤ d := Nat.sub_le d 1
  nlinarith

/-- 单轮成本：`copyCoreCost d n i ≤ 40(d+1)^2(n+1)^2`（`i ≤ d`，`d, n` 任意）。 -/
theorem copyCoreCost_le {d n i : ℕ} (hi : i ≤ d) :
    copyCoreCost d n i ≤ 40 * (d + 1) ^ 2 * (n + 1) ^ 2 := by
  set E := (d + 1) ^ 2 * (n + 1) ^ 2 with hE
  have hEone : 1 ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (one_le_pow2_succ n)
    rw [hE]; simpa using this
  have hdE : d ≤ E := by
    have := Nat.mul_le_mul (le_pow2_succ d) (one_le_pow2_succ n)
    rw [hE]; simpa using this
  have hnE : n ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (le_pow2_succ n)
    rw [hE]; simpa using this
  have hdnE : d * n ≤ E := by
    have := Nat.mul_le_mul (le_pow2_succ d) (le_pow2_succ n)
    rw [hE]; simpa using this
  have hnnE : n * n ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (mul_self_le_pow2_succ n)
    rw [hE]; simpa using this
  have hn1E : n + 1 ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (succ_le_pow2_succ n)
    rw [hE]; simpa using this
  have hA : n * copyCellA d n i ≤ 14 * E := by
    have h1 : n * copyCellA d n i ≤ n * (14 * (d + 1) * (n + 1)) :=
      Nat.mul_le_mul_left n (copyCellA_le (d := d) (n := n) hi)
    have h2 : n * (n + 1) ≤ (n + 1) ^ 2 := mul_succ_le_pow2_succ n
    have h3 : (d + 1) * (n * (n + 1)) ≤ E := by
      have := Nat.mul_le_mul (succ_le_pow2_succ d) h2
      rw [hE]; simpa using this
    nlinarith
  have hni : i * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right _ hi
  have hsub : d - 1 - i ≤ d := le_trans (Nat.sub_le _ _) (Nat.sub_le d 1)
  have hsub2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  unfold copyCoreCost
  nlinarith

/-- 中段累计：`copyMidCost d n k ≤ (k+1)·41(d+1)^2(n+1)^2`（`k ≤ d-3`）。 -/
theorem copyMidCost_le {d n k : ℕ} (hk : k ≤ d - 3) :
    copyMidCost d n k ≤ (k + 1) * (41 * (d + 1) ^ 2 * (n + 1) ^ 2) := by
  induction k with
  | zero => rw [copyMidCost]; simp
  | succ k ih =>
    have hk' : k ≤ d - 3 := le_trans (Nat.le_succ k) hk
    rw [copyMidCost]
    have hik : k + 1 ≤ d := by omega
    have h1 := ih hk'
    have h2 := copyCoreCost_le (d := d) (n := n) (i := k + 1) hik
    have hd1 : d + 1 ≤ (d + 1) ^ 2 := succ_le_pow2_succ d
    have hnn : 1 ≤ (n + 1) ^ 2 := one_le_pow2_succ n
    have h3 : k + 1 ≤ (d + 1) ^ 2 * (n + 1) ^ 2 := by
      have hk1 : k + 1 ≤ d + 1 := by omega
      have h4 : (d + 1) ^ 2 ≤ (d + 1) ^ 2 * (n + 1) ^ 2 := by
        have := Nat.mul_le_mul (le_refl ((d + 1) ^ 2)) hnn
        simpa using this
      exact le_trans (le_trans hk1 hd1) h4
    nlinarith

/-- 复制段总成本：`odoCopyCost d n ≤ 200(d+1)^3(n+1)^2`（`d, n` 任意）。 -/
theorem odoCopyCost_le (d n : ℕ) :
    odoCopyCost d n ≤ 200 * (d + 1) ^ 3 * (n + 1) ^ 2 := by
  set E := (d + 1) ^ 2 * (n + 1) ^ 2 with hE
  have hEone : 1 ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (one_le_pow2_succ n)
    rw [hE]; simpa using this
  have hdE : d ≤ E := by
    have := Nat.mul_le_mul (le_pow2_succ d) (one_le_pow2_succ n)
    rw [hE]; simpa using this
  have hnE : n ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (le_pow2_succ n)
    rw [hE]; simpa using this
  have hnnE : n * n ≤ E := by
    have := Nat.mul_le_mul (one_le_pow2_succ d) (mul_self_le_pow2_succ n)
    rw [hE]; simpa using this
  have hA : n * copyCellA d n 0 ≤ 14 * E := by
    have h1 := copyCellA_le (d := d) (n := n) (i := 0) (Nat.zero_le d)
    have h2 := Nat.mul_le_mul_left n h1
    have h3 : n * (n + 1) ≤ (n + 1) ^ 2 := mul_succ_le_pow2_succ n
    have h4 : (d + 1) * (n * (n + 1)) ≤ E := by
      have := Nat.mul_le_mul (succ_le_pow2_succ d) h3
      rw [hE]; simpa using this
    nlinarith
  have hmid : copyMidCost d n (d - 3) ≤ 41 * (d + 1) * E := by
    have h := copyMidCost_le (d := d) (n := n) (k := d - 3) le_rfl
    have h1 : d - 3 + 1 ≤ d + 1 := by omega
    rw [hE]
    nlinarith
  have hcore : copyCoreCost d n (d - 2) ≤ 40 * E := by
    have h := copyCoreCost_le (d := d) (n := n) (i := d - 2) (by omega)
    rw [hE]; nlinarith
  have hsub : d + n - 1 ≤ d + n := Nat.sub_le _ _
  have hsub2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  unfold odoCopyCost
  nlinarith
