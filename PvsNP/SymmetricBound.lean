/-
  PvsNP/SymmetricBound.lean — 对称约束的代数上界（替掉 12 小时枚举）

      (E)  (n-1)·a + b ≤ c,    (O)  a + (n-1)·b ≤ c      （偶 / 奇重量各一遍的鸽笼）
  两式**相加**即得 `(n-1)a + b + a + (n-1)b = n(a+b) ≤ 2c`（n ≥ 1），一行代数，
  取代原先对 n = 4..7 逐个 `decide` 的 12 小时枚举。

  §1 主定理 `symmetric_bound`（n 任意；n=0 平凡）
  §2 ℕ 除法口径 `a+b ≤ 2c/n`（与主定理等价，不是弱化）
  §3 `c = 3·2^(n-2)` ⟹ `a+b ≤ 3·2^(n-1)/n`：n=4→6, 6→16, 7→27
  §4 `a=b` 时两式重合，`n·a = c` 则同时取等；诚实边界：n=5,c=24 时
     无精确整数解（4.8），界 `2c/n = 9` 而 `a+b = 8`，差 1

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import Mathlib.Tactic

namespace PvsNP
namespace SymmetricBound

/-! ## §1 主定理 -/
/-- `n ≥ 1` 时 `(n-1)a + b + (a + (n-1)b) = n(a+b)`（避开 `n=0` 的截断减法）。 -/
theorem sum_form (n a b : ℕ) (hn : 1 ≤ n) :
    ((n - 1) * a + b) + (a + (n - 1) * b) = n * (a + b) := by
  calc ((n - 1) * a + b) + (a + (n - 1) * b)
      = (n - 1) * (a + b) + (a + b) := by ring
    _ = ((n - 1) + 1) * (a + b) := by ring
    _ = n * (a + b) := by rw [Nat.sub_add_cancel hn]

/-- **主定理**（`n` 任意）。`n=0` 时 `n-1=0`，假设只逼出 `b ≤ c`、`a ≤ c`，结论平凡。 -/
theorem symmetric_bound (n a b c : ℕ)
    (hE : (n - 1) * a + b ≤ c) (hO : a + (n - 1) * b ≤ c) :
    n * (a + b) ≤ 2 * c := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  rw [← sum_form n a b hpos]
  omega

/-! ## §2 推论：ℕ 除法口径（等价，不是弱化） -/
theorem sym_bound_div (n a b c : ℕ) (hn : 0 < n)
    (hE : (n - 1) * a + b ≤ c) (hO : a + (n - 1) * b ≤ c) :
    a + b ≤ 2 * c / n := by
  rw [Nat.le_div_iff_mul_le hn]
  calc (a + b) * n = n * (a + b) := Nat.mul_comm (a + b) n
    _ ≤ 2 * c := symmetric_bound n a b c hE hO

/-! ## §3 代入 `c = 3·2^(n-2)` -/
theorem twice_c_eq (n : ℕ) (hn : 2 ≤ n) :
    2 * (3 * 2 ^ (n - 2)) = 3 * 2 ^ (n - 1) := by
  have h : n - 1 = (n - 2) + 1 := by omega
  rw [h, pow_succ]; ring

/-- 鸽笼界：n=4→6，n=6→16，n=7→27（n=5 给 9，真值 8，松 1 —— 见 §4 与宽度五的二阶矩）。 -/
theorem pigeonhole_bound (n a b : ℕ) (hn : 2 ≤ n)
    (hE : (n - 1) * a + b ≤ 3 * 2 ^ (n - 2))
    (hO : a + (n - 1) * b ≤ 3 * 2 ^ (n - 2)) :
    a + b ≤ 3 * 2 ^ (n - 1) / n := by
  have hpos : 0 < n := by omega
  have hmain := symmetric_bound n a b (3 * 2 ^ (n - 2)) hE hO
  rw [twice_c_eq n hn] at hmain
  rw [Nat.le_div_iff_mul_le hpos]
  calc (a + b) * n = n * (a + b) := Nat.mul_comm (a + b) n
    _ ≤ 3 * 2 ^ (n - 1) := hmain

theorem values : 3 * 2 ^ (4 - 1) / 4 = 6 ∧ 3 * 2 ^ (5 - 1) / 5 = 9 ∧
    3 * 2 ^ (6 - 1) / 6 = 16 ∧ 3 * 2 ^ (7 - 1) / 7 = 27 := by
  norm_num

/-! ## §4 对称取等与 ℕ 取整的差距 -/
theorem left_eq (n a : ℕ) (hn : 1 ≤ n) : (n - 1) * a + a = n * a := by
  calc (n - 1) * a + a = (n - 1) * a + 1 * a := by ring
    _ = ((n - 1) + 1) * a := by ring
    _ = n * a := by rw [Nat.sub_add_cancel hn]

/-- `a = b` 时两约束重合为 `n·a ≤ c`；`n·a = c` 则两者同时取等。 -/
theorem symmetric_tight (n a c : ℕ) (hn : 1 ≤ n) (h : n * a = c) :
    (n - 1) * a + a = c ∧ a + (n - 1) * a = c := by
  have hl := left_eq n a hn
  exact ⟨by rw [hl, h], by rw [Nat.add_comm a ((n - 1) * a), hl, h]⟩

/-- 整数实例：n=4, a=b=3, c=12 —— 两约束与主定理全取等。 -/
theorem tight_instance_n4 :
    (4 - 1) * 3 + 3 = 12 ∧ 3 + (4 - 1) * 3 = 12 ∧ 4 * (3 + 3) = 2 * 12 := by
  norm_num

/-- 诚实边界：n=5, c=24 无精确对称整数解；a=b=4 只让两式成立（20 ≤ 24）不紧，
    界 `2c/n = 9` 而 `a+b = 8`，差 1。 -/
theorem gap_instance_n5 :
    (¬ ∃ a : ℕ, 5 * a = 24) ∧ (5 - 1) * 4 + 4 ≤ 24 ∧ 4 + (5 - 1) * 4 ≤ 24 ∧
      ((5 - 1) * 4 + 4 ≠ 24) ∧ 2 * 24 / 5 = 9 ∧ 4 + 4 = 8 := by
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms symmetric_bound
#print axioms sym_bound_div
#print axioms pigeonhole_bound
#print axioms symmetric_tight

end SymmetricBound
end PvsNP
