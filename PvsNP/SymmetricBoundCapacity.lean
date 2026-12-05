/-
  PvsNP/SymmetricBoundCapacity.lean — `SymmetricBound` 的 n = 4,5,6,7 实例

  这是**计数层**（ℕ 上的线性约束），不替代 `Width3Capacity*` 的**电路层**定理：
  * 这里只回答「若偶/奇两遍的鸽笼约束同时成立，则 `a+b` 最大多少」；
  * 它不构造电路、不谈 3-CNF 可定义性，也不声称容量可达。
  作用只有一个：把原先对 n = 4..7 的逐点 `decide`（12 小时枚举）换成
  `SymmetricBound.pigeonhole_bound` + `norm_num` 的一行代数。

  §1 n = 4/6/7：给定 `(n-1)a+b ≤ c`、`a+(n-1)b ≤ c`、`c = 3·2^(n-2)`，
     直接推出 `a+b ≤ 6/16/27`（`capacity_bound_n4/n6/n7`）。
  §2 n = 5：同一代数只给 `a+b ≤ 9`；`gap_instance_n5` 的见证 `(a,b) = (4,4)`
     满足两约束且 `a+b = 8`，所以真值 8 必须靠
     `Width3Capacity5Eq.maxCapacity3_5_le` 的二阶矩论证（`∑ nb²` 夹逼）。
     本文件不假装代数界能替它。
  §3 交叉核对：二阶矩定理（容量 ≤ 8）与本文件的 9 相容（`le_trans`），
     且 `8 < 9` —— 代数的 n=5 界严格更弱，只作上界、不作刻画。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import Mathlib.Tactic
import PvsNP.SymmetricBound
import PvsNP.Width3Capacity5Eq

namespace PvsNP
namespace SymmetricBoundCapacity

open PvsNP.SymmetricBound (pigeonhole_bound gap_instance_n5 values)

open PvsNP.Width3Capacity5Eq (maxCapacity3_5_le)
open PvsNP.Width3Capacity5 (models Sat Odd5)

/-! ## §1 容量上界：n = 4 / 6 / 7（= 3·2^(n-1)/n） -/

/-- n = 4：`c = 3·2^2 = 12`，两条鸽笼约束逼出 `a+b ≤ 24/4 = 6`。 -/
theorem capacity_bound_n4 (a b c : ℕ) (hc : c = 3 * 2 ^ (4 - 2))
    (hE : (4 - 1) * a + b ≤ c) (hO : a + (4 - 1) * b ≤ c) :
    a + b ≤ 6 := by
  rw [hc] at hE hO
  have h := pigeonhole_bound 4 a b (by norm_num) hE hO
  norm_num at h ⊢
  exact h

/-- n = 6：`c = 3·2^4 = 48`，得 `a+b ≤ 96/6 = 16`。 -/
theorem capacity_bound_n6 (a b c : ℕ) (hc : c = 3 * 2 ^ (6 - 2))
    (hE : (6 - 1) * a + b ≤ c) (hO : a + (6 - 1) * b ≤ c) :
    a + b ≤ 16 := by
  rw [hc] at hE hO
  have h := pigeonhole_bound 6 a b (by norm_num) hE hO
  norm_num at h ⊢
  exact h

/-- n = 7：`c = 3·2^5 = 96`，得 `a+b ≤ 192/7 = 27`（ℕ 除法向下取整）。 -/
theorem capacity_bound_n7 (a b c : ℕ) (hc : c = 3 * 2 ^ (7 - 2))
    (hE : (7 - 1) * a + b ≤ c) (hO : a + (7 - 1) * b ≤ c) :
    a + b ≤ 27 := by
  rw [hc] at hE hO
  have h := pigeonhole_bound 7 a b (by norm_num) hE hO
  norm_num at h ⊢
  exact h

/-! ## §2 n = 5：代数只给 9，真值 8 要二阶矩 -/

/-- n = 5：`c = 3·2^3 = 24`，得 `a+b ≤ 48/5 = 9`。 -/
theorem capacity_bound_n5 (a b c : ℕ) (hc : c = 3 * 2 ^ (5 - 2))
    (hE : (5 - 1) * a + b ≤ c) (hO : a + (5 - 1) * b ≤ c) :
    a + b ≤ 9 := by
  rw [hc] at hE hO
  have h := pigeonhole_bound 5 a b (by norm_num) hE hO
  norm_num at h ⊢
  exact h

/-- `gap_instance_n5` 的正面内容：`(a,b) = (4,4)` 满足两条鸽笼约束且 `a+b = 8`，
    而代数界给的是 9。**故仅凭这两条线性约束推不到 8** —— 真值 8 来自
    `Width3Capacity5Eq.maxCapacity3_5_le` 的二阶矩计数，不是这里的代数。 -/
theorem n5_gap_witness :
    (4 + 4 = 8) ∧ ((5 - 1) * 4 + 4 ≤ 24) ∧ (4 + (5 - 1) * 4 ≤ 24) ∧
      (3 * 2 ^ (5 - 1) / 5 = 9) := by
  obtain ⟨-, hE, hO, -, hdiv, hsum⟩ := gap_instance_n5
  exact ⟨hsum, hE, hO, hdiv⟩

/-- 四条实例的联合签名（一张表）。 -/
theorem capacity_bounds :
    (∀ a b c : ℕ, c = 3 * 2 ^ (4 - 2) → (4 - 1) * a + b ≤ c →
        a + (4 - 1) * b ≤ c → a + b ≤ 6) ∧
    (∀ a b c : ℕ, c = 3 * 2 ^ (5 - 2) → (5 - 1) * a + b ≤ c →
        a + (5 - 1) * b ≤ c → a + b ≤ 9) ∧
    (∀ a b c : ℕ, c = 3 * 2 ^ (6 - 2) → (6 - 1) * a + b ≤ c →
        a + (6 - 1) * b ≤ c → a + b ≤ 16) ∧
    (∀ a b c : ℕ, c = 3 * 2 ^ (7 - 2) → (7 - 1) * a + b ≤ c →
        a + (7 - 1) * b ≤ c → a + b ≤ 27) :=
  ⟨capacity_bound_n4, capacity_bound_n5, capacity_bound_n6, capacity_bound_n7⟩

/-- 与 `SymmetricBound.values` 的数值表对齐：6 / 9 / 16 / 27。 -/
theorem values_match : 3 * 2 ^ (4 - 1) / 4 = 6 ∧ 3 * 2 ^ (5 - 1) / 5 = 9 ∧
    3 * 2 ^ (6 - 1) / 6 = 16 ∧ 3 * 2 ^ (7 - 1) / 7 = 27 :=
  values

/-! ## §3 与电路层二阶矩定理的对应关系（相容且严格更弱） -/

/-- 二阶矩定理 `maxCapacity3_5_le`（容量 = 8）推出本文件的 9；且 `8 < 9`，
    说明本文件的 n=5 界**严格弱于**电路层结论，只能当上界用，不能替它。 -/
theorem n5_secondMoment_stronger (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 5)
    (hodd : ∀ x < 32, Sat F x → Odd5 x) :
    (models F).card ≤ 9 ∧ 8 < 9 :=
  ⟨le_trans (maxCapacity3_5_le F hwidth hvar hodd) (by norm_num), by norm_num⟩

-- 审计：实例与交叉定理都只依赖 Mathlib 的基础公理。
#print axioms capacity_bound_n4
#print axioms capacity_bound_n5
#print axioms capacity_bound_n6
#print axioms capacity_bound_n7
#print axioms n5_gap_witness
#print axioms n5_secondMoment_stronger

end SymmetricBoundCapacity
end PvsNP
