/-
# VerifyCore：不依赖 Mathlib 的最小验证模块

目的：给 nanoda 这类内存敏感的内核一个小导出（不拖 Mathlib）的检查对象，
证明"多内核验证流水线"在本机可行。

引理都是主线上用到的算术事实，全部只用 Lean core 证明。
-/

namespace VerifyCore

/-- 解码机步数下界的核心形式：`6m + 1 ≤ 3m² + (6m + 1)` -/
theorem three_m_sq_bound (m : Nat) : 6 * m + 1 ≤ 3 * (m * m) + (6 * m + 1) :=
  Nat.le_add_left _ _

/-- 两条链的长度和不超过两倍最大值 -/
theorem len_add_le_two_max (a b : Nat) : a + b ≤ 2 * max a b := by
  have ha : a ≤ max a b := Nat.le_max_left _ _
  have hb : b ≤ max a b := Nat.le_max_right _ _
  rw [Nat.two_mul]
  exact Nat.add_le_add ha hb

/-- 单调性：`m ≤ m² + 1` -/
theorem self_le_sq_add_one (m : Nat) : m ≤ m * m + 1 := by
  cases m with
  | zero => exact Nat.zero_le 1
  | succ k =>
      have h : k + 1 ≤ (k + 1) * (k + 1) := by
        rw [Nat.succ_mul]
        exact Nat.le_add_left _ _
      exact Nat.le_trans h (Nat.le_add_right _ 1)

end VerifyCore
