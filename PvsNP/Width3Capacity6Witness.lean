/-
  PvsNP/Width3Capacity6Witness.lean — §GGG1 宽 3 容量（n = 6）可达 = 16 与等号

  n=6 的极值构造：坐标分 3+3 两块。取 A = {第一块重量偶 ∧ 第二块重量奇}，
  共 4·4 = 16 个点，全为奇重量。它由 8 条宽 3 clause 定义：
  对第一块的 4 个奇赋值、第二块的 4 个偶赋值各禁一条（clause 恰好排除一个全赋值）。
  桥 `definable_of_term`（Width3Capacity6）给出可定义性；上界 `maxCapacity3_6_le`
  与本文件的可达方向合并得 `maxCapacity3_6_eq`。
-/
import Mathlib.Tactic
import PvsNP.Width3Capacity6

namespace PvsNP.Width3Capacity6

/-! ## 1 显式 witness：8 条宽 3 clause -/

/-- 8 条宽 3 clause：禁第一块奇赋值 + 第二块偶赋值，模型 = {块1偶 ∧ 块2奇}。 -/
def WitnessClauses6 : Finset (Finset (Nat × Bool)) :=
  { {(0, false), (1, true), (2, true)}, {(0, true), (1, false), (2, true)},
    {(0, true), (1, true), (2, false)}, {(0, false), (1, false), (2, false)},
    {(3, true), (4, true), (5, true)}, {(3, true), (4, false), (5, false)},
    {(3, false), (4, true), (5, false)}, {(3, false), (4, false), (5, true)} }

theorem witness_models6 :
    models WitnessClauses6 =
      ({8, 11, 13, 14, 16, 19, 21, 22, 32, 35, 37, 38, 56, 59, 61, 62} : Finset Nat) := by
  decide

theorem witness_odd6 :
    ∀ x ∈ ({8, 11, 13, 14, 16, 19, 21, 22, 32, 35, 37, 38, 56, 59, 61, 62} : Finset Nat),
      Odd6 x := by
  decide

/-- **§GGG1 可达**：存在宽 ≤3 term，恰 16 个模型且全为奇重量。 -/
theorem maxCapacity3_6_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 6) ∧
    (models F).card = 16 ∧ (∀ x < 64, Sat F x → Odd6 x) := by
  refine ⟨WitnessClauses6, by decide, by decide, ?_, ?_⟩
  · rw [witness_models6]; decide
  · intro x hx64 hs
    have hm : x ∈ models WitnessClauses6 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx64, hs⟩
    rw [witness_models6] at hm
    exact witness_odd6 x hm

/-- **n=6 的宽 3 容量恰为 16**。 -/
theorem maxCapacity3_6_eq :
    (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) →
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 6) → (∀ x < 64, Sat F x → Odd6 x) →
        (models F).card ≤ 16) ∧
      ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 6) ∧ (models F).card = 16 ∧
        (∀ x < 64, Sat F x → Odd6 x) :=
  ⟨maxCapacity3_6_le, maxCapacity3_6_ge⟩

/-! ## 2 数值复核（`#eval`，与定理独立） -/

#eval OddSet6.card
#eval EvenSet6.card
#eval decide (Definable3_6 ({8, 11, 13, 14, 16, 19, 21, 22, 32, 35, 37, 38, 56, 59, 61, 62} : Finset Nat))
#eval (32 + 16 - 1) / 16

end PvsNP.Width3Capacity6
