/-
S2-N27 · 规模记账的算术尾巴（把多项式塞进 `2^(c·m)`）

桥给「规模 ≤ `m^k + k`」，屏障要「规模 ≤ `2^((k+1)·m)`」。
本文件只做中间的 `Nat` 算术，外加两条 `HasDagCircuitOfSize` 的搬运。

## 公理

零 `sorry` / `admit` / 新 `axiom`；结尾 `#print axioms` 审计。
-/
import Mathlib.Tactic
import PvsNP.DagModel

namespace PvsNP.SizeArith

open PvsNP.DagModel

/-! ## §1 纯算术：`m ≤ 2^m` -/

/-- 无条件版（{ Lean } 里 `Nat` 不做 `m ≥ 1` 的限制也能证）：`m ≤ 2^m`。 -/
theorem le_two_pow_all (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 0 < 2 ^ m := by positivity
    rw [pow_succ]
    omega

/-- `m ≤ 2^m`（`m ≥ 1`）。 -/
theorem le_two_pow (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ m := by
  cases m with
  | zero => exact absurd hm (by omega)
  | succ k => exact le_two_pow_all (k + 1)

/-! ## §2 多项式塞进指数 -/

/-- `m^k ≤ 2^(k·m)`（`m ≥ 1`）：对 `k` 归纳，每步 `×m ≤ ×2^m`。 -/
theorem pow_le_two_pow_mul (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : m ^ k ≤ 2 ^ (k * m) := by
  have hm2 : m ≤ 2 ^ m := le_two_pow m hm
  induction k with
  | zero => simp
  | succ k ih =>
    calc m ^ (k + 1) = m ^ k * m := pow_succ m k
      _ ≤ 2 ^ (k * m) * 2 ^ m := by gcongr
      _ = 2 ^ (k * m + m) := (pow_add _ _ _).symm
      _ = 2 ^ ((k + 1) * m) := by rw [add_mul, one_mul]

/-- **多项式塞进指数**：`m^k + k ≤ 2^((k+1)·m)`（`m ≥ 1`）。

思路：`m^k ≤ 2^(k·m)`（§2），`k ≤ 2^k ≤ 2^(k·m)`（因为 `k·m ≥ k`），
两项相加 `= 2^(k·m) + 2^(k·m) = 2^(k·m+1) ≤ 2^((k+1)·m)`（因为 `m ≥ 1`）。 -/
theorem poly_le_two_pow (k m : ℕ) (hm : 1 ≤ m) : m ^ k + k ≤ 2 ^ ((k + 1) * m) := by
  have h1 : m ^ k ≤ 2 ^ (k * m) := pow_le_two_pow_mul m hm k
  have hkm : k ≤ k * m := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * m := Nat.mul_le_mul_left k hm
  have h2 : k ≤ 2 ^ (k * m) :=
    le_trans (le_two_pow_all k) (pow_le_pow_right' (a := 2) (by norm_num) hkm)
  have h3 : 2 ^ (k * m) + 2 ^ (k * m) = 2 ^ (k * m + 1) := by
    rw [← two_mul, mul_comm, ← pow_succ]
  calc m ^ k + k ≤ 2 ^ (k * m) + 2 ^ (k * m) := Nat.add_le_add h1 h2
    _ = 2 ^ (k * m + 1) := h3
    _ ≤ 2 ^ ((k + 1) * m) := by
        apply pow_le_pow_right' (a := 2) (by norm_num)
        rw [add_mul, one_mul]
        omega

/-! ## §3 规模单调性 -/

/-- 规模单调：`HasDagCircuitOfSize f s` 且 `s ≤ s'` ⇒ `HasDagCircuitOfSize f s'`。
`DagModel` 里已有同名定理（参数顺序为 `s ≤ s'` 在前），这里按卡上顺序再包一层。 -/
theorem hasDagCircuitOfSize_mono {n : ℕ} {f : BoolFn n} {s s' : ℕ}
    (h : HasDagCircuitOfSize f s) (hs : s ≤ s') : HasDagCircuitOfSize f s' :=
  PvsNP.DagModel.hasDagCircuitOfSize_mono hs h

/-! ## §4 零元情形：`n = 0` 的布尔函数规模恒为 1 -/

/-- `Fin 0 → Bool` 只有一个元素，所以任何 `BoolFn 0` 都是常函数，规模 1。 -/
theorem hasDag_zero_one (f : BoolFn 0) : HasDagCircuitOfSize f 1 := by
  have hpt : f = fun _ : (Fin 0 → Bool) =>
      f (fun i => (Nat.not_lt_zero i.val i.isLt).elim) := by
    funext x
    congr 1
    funext i
    exact absurd i.isLt (Nat.not_lt_zero i.val)
  rw [hpt]
  exact hasDag_const (n := 0) _

/-! ## §5 收口：多项式规模 ⇒ `2^(c·m)` 规模（`c = k+1`） -/

/-- **收口**：`n^k + k` 规模的电路自动是 `2^((k+1)·n)` 规模的。

`n ≥ 1` 走 §2 的算术 + 单调性；`n = 0` 时目标规模是 `2^0 = 1`，
而零元布尔函数（只有常 `true` / 常 `false` 两种）规模恒为 1（§4）。 -/
theorem poly_to_exp {n : ℕ} {f : BoolFn n} {k : ℕ}
    (h : HasDagCircuitOfSize f (n ^ k + k)) :
    HasDagCircuitOfSize f (2 ^ ((k + 1) * n)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    simpa using hasDag_zero_one f
  · exact hasDagCircuitOfSize_mono h (poly_le_two_pow k n (by omega))

/-! ## §6 公理审计 -/

#print axioms le_two_pow_all
#print axioms le_two_pow
#print axioms pow_le_two_pow_mul
#print axioms poly_le_two_pow
#print axioms hasDagCircuitOfSize_mono
#print axioms hasDag_zero_one
#print axioms poly_to_exp
