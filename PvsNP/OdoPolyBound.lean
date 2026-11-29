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

theorem succ_le_pow3_succ (a : ℕ) : a + 1 ≤ (a + 1) ^ 3 := by
  have h1 : a + 1 ≤ (a + 1) ^ 2 := succ_le_pow2_succ a
  have h2 : 1 ≤ a + 1 := by omega
  have h3 : (a + 1) ^ 2 * 1 ≤ (a + 1) ^ 2 * (a + 1) := Nat.mul_le_mul_left _ h2
  calc a + 1 ≤ (a + 1) ^ 2 := h1
    _ = (a + 1) ^ 2 * 1 := (Nat.mul_one _).symm
    _ ≤ (a + 1) ^ 2 * (a + 1) := h3
    _ = (a + 1) ^ 3 := by ring

theorem pow2_le_pow3_succ (a : ℕ) : (a + 1) ^ 2 ≤ (a + 1) ^ 3 :=
  pow_le_pow_exp (m := a + 1) (by omega) (by norm_num)

theorem le_pow3_succ (a : ℕ) : a ≤ (a + 1) ^ 3 :=
  le_trans (le_pow2_succ a) (pow2_le_pow3_succ a)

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

/-! ## 4. tick 段：`n^d - 1` 次 tick 的总上界

`tickSum_le` 给 `t·(d(4n+4) + 2n+2d+6)`；代入 `t = n^d-1` 后
`(4dn+6d+2n+6) ≤ 12(d+1)(n+1)`，于是

`tickSum ≤ 12(d+1)(n+1)·n^d ≤ 12(d+1)(n+1)^{d+3}`。

（不需要进位展开：`tickSum_le` 的逐 tick 粗界 × 次数就已经是多项式形状。） -/

theorem tickSum_odo_le {d n : ℕ} (hn : 1 ≤ n) :
    tickSum d n (n ^ d - 1) (List.replicate d 0) ≤ 12 * (d + 1) ^ 2 * (n + 1) ^ (d + 3) := by
  have hb : ∀ b ∈ List.replicate d 0, b < n := by
    intro b hmem
    obtain ⟨hb0, _⟩ := List.mem_replicate.mp hmem
    omega
  have h1 := tickSum_le (d := d) hn (n ^ d - 1) (List.replicate d 0) hb
  simp only [List.length_replicate] at h1
  have hX : d * (4 * n + 4) + (2 * n + 2 * d + 6) ≤ 12 * (d + 1) * (n + 1) := by nlinarith
  have hsub : n ^ d - 1 ≤ n ^ d := Nat.sub_le _ _
  have s1 : (n ^ d - 1) * (d * (4 * n + 4) + (2 * n + 2 * d + 6))
      ≤ n ^ d * (12 * (d + 1) * (n + 1)) :=
    le_trans (Nat.mul_le_mul_right _ hsub) (Nat.mul_le_mul_left _ hX)
  have hpd : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hP : 12 * (d + 1) * (n + 1) ^ (d + 1) ≤ 12 * (d + 1) * (n + 1) ^ (d + 3) :=
    Nat.mul_le_mul_left _ (pow_le_pow_exp (by omega) (by omega))
  calc tickSum d n (n ^ d - 1) (List.replicate d 0)
      ≤ (n ^ d - 1) * (d * (4 * n + 4) + (2 * n + 2 * d + 6)) := h1
    _ ≤ n ^ d * (12 * (d + 1) * (n + 1)) := s1
    _ = 12 * (d + 1) * (n ^ d * (n + 1)) := by ring
    _ ≤ 12 * (d + 1) * ((n + 1) ^ d * (n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpd)
    _ = 12 * (d + 1) * (n + 1) ^ (d + 1) := by rw [Nat.pow_succ]
    _ ≤ 12 * (d + 1) * (n + 1) ^ (d + 3) := hP
    _ ≤ 12 * (d + 1) ^ 2 * (n + 1) ^ (d + 3) := by
      have h : d + 1 ≤ (d + 1) ^ 2 := succ_le_pow2_succ d
      have h2 := Nat.mul_le_mul_right ((n + 1) ^ (d + 3)) h
      nlinarith

/-! ## 5. 整机步数：定义 + 多项式界 -/

/-- 整机步数的闭式（与 `odo_run_gen` 的步数式逐项相同）。 -/
def odoTotalSteps (d n : ℕ) : ℕ :=
  (4 * n + 7 + d) + odoCopyCost d n
    + tickSum d n (n ^ d - 1) (List.replicate d 0)
    + ((d - 1) * (3 * n + 3) + n + (d + 2))

/-- `odo_run_gen` 里写出来的步数式（括号形态）与 `odoTotalSteps` 相同。 -/
theorem odoTotalSteps_eq_run (d n : ℕ) :
    4 * n + 7 + d + odoCopyCost d n
        + (tickSum d n (n ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * n + 3) + n + (d + 2)))
      = odoTotalSteps d n := by
  unfold odoTotalSteps
  ring

/-- **主界**：`odoTotalSteps d n ≤ 500 (d+1)^3 (n+1)^{d+3}`（`d, n` 任意）。 -/
theorem odoTotalSteps_le (d n : ℕ) :
    odoTotalSteps d n ≤ 500 * (d + 1) ^ 3 * (n + 1) ^ (d + 3) := by
  by_cases hn : 1 ≤ n
  · have hnpos : 0 < n + 1 := by omega
    have hdpos : 0 < d + 1 := by omega
    have hEmid : (d + 1) * (n + 1) ≤ (d + 1) ^ 2 * (n + 1) :=
      Nat.mul_le_mul_right _ (succ_le_pow2_succ d)
    have hd1 : d + 1 ≤ (d + 1) * (n + 1) := by
      have h := Nat.mul_le_mul_left (d + 1) (show 1 ≤ n + 1 by omega)
      simpa only [Nat.mul_one] using h
    have hn1 : n + 1 ≤ (d + 1) * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hdpos
    have hsetup : 4 * n + 7 + d ≤ 8 * ((d + 1) ^ 2 * (n + 1)) := by nlinarith
    have hcopy : odoCopyCost d n ≤ 200 * ((d + 1) ^ 3 * (n + 1) ^ 2) := by
      have := odoCopyCost_le d n; nlinarith
    have htick := tickSum_odo_le (d := d) (n := n) hn
    have hwrap : (d - 1) * (3 * n + 3) + n + (d + 2) ≤ 6 * ((d + 1) ^ 2 * (n + 1)) := by
      have hd : d - 1 ≤ d := Nat.sub_le d 1
      have hmul : (d - 1) * (3 * n + 3) ≤ d * (3 * (n + 1)) := by
        have := Nat.mul_le_mul_right (3 * n + 3) hd
        nlinarith
      nlinarith
    have hP1 : (n + 1) ≤ (n + 1) ^ (d + 3) := by
      have := lin_le_pow_d3 n d; simpa using this
    have hP2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 3) := sq_le_pow_d3 n d
    have hA : (d + 1) ^ 2 * (n + 1) ≤ (d + 1) ^ 2 * (n + 1) ^ (d + 3) :=
      Nat.mul_le_mul_left _ hP1
    have hB : (d + 1) ^ 3 * (n + 1) ^ 2 ≤ (d + 1) ^ 3 * (n + 1) ^ (d + 3) :=
      Nat.mul_le_mul_left _ hP2
    have hsq23 : (d + 1) ^ 2 * (n + 1) ^ (d + 3) ≤ (d + 1) ^ 3 * (n + 1) ^ (d + 3) := by
      have h : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := by nlinarith
      exact Nat.mul_le_mul_right _ h
    unfold odoTotalSteps
    nlinarith
  · have hn0 : n = 0 := by omega
    subst hn0
    have hz : 0 ^ d - 1 = 0 := zero_pow_sub_one d
    have hcopy := odoCopyCost_le d 0
    have hsub : d - 1 ≤ d := Nat.sub_le d 1
    have hcube : d + 1 ≤ (d + 1) ^ 3 := succ_le_pow3_succ d
    have hR : 500 * (d + 1) ^ 3 * (0 + 1) ^ (d + 3) = 500 * (d + 1) ^ 3 := by simp
    rw [hR]
    unfold odoTotalSteps
    rw [hz, tickSum_zero]
    nlinarith

/-- `odo_run_gen` 那条步数式（不展开成 `odoTotalSteps` 的写法）也吃同一个界。 -/
theorem odoRunSteps_le (d n : ℕ) :
    4 * n + 7 + d + odoCopyCost d n
        + (tickSum d n (n ^ d - 1) (List.replicate d 0)
          + ((d - 1) * (3 * n + 3) + n + (d + 2)))
      ≤ 500 * (d + 1) ^ 3 * (n + 1) ^ (d + 3) := by
  rw [odoTotalSteps_eq_run]
  exact odoTotalSteps_le d n

/-- **下游口径**：对每个固定 `d`，步数是输入长 `n` 的多项式（`PolyStep`）。 -/
theorem odoTotalSteps_polyStep (d : ℕ) :
    PolyStep (fun n => odoTotalSteps d n) :=
  ⟨500 * (d + 1) ^ 3, d + 3, fun n => odoTotalSteps_le d n⟩

/-- 同一件事的裸写法（不需要 `PolyStep` 定义）：`∃ C D, ∀ n, … ≤ C·(n+1)^D`。 -/
theorem odoTotalSteps_exists_poly (d : ℕ) :
    ∃ C D : ℕ, ∀ n, odoTotalSteps d n ≤ C * (n + 1) ^ D :=
  ⟨500 * (d + 1) ^ 3, d + 3, fun n => odoTotalSteps_le d n⟩
