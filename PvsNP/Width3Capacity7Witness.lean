/-
  PvsNP/Width3Capacity7Witness.lean — §OOO1 宽 3 容量（n = 7）可达 = 24

  显式见证：12 条宽 3 clause，模型恰为 24 个点，且全为奇重量。
  于是 n=7 的宽 3 容量落在区间 [24, 27]（上界 27 见 Width3Capacity7 的 `maxCapacity3_7_le`）。

  构造来源（诚实记账）：不是手算出来的，是机器搜索得到的。
  把「每个偶点被某个 A-free 的 codim ≤3 子立方覆盖」等价改写为
  「覆盖全部 64 个偶点的 codim-3 块族，最小化其奇数点并集」，在此目标上做
  模拟退火/局部搜索，最好值 24（多个独立 restart 都停在 24）；
  对 |A| = 25 / 26 做定长 swap 搜索，最好也只消到 13 / 15 个未覆盖偶点
  （离 0 很远），因此 24 很可能是真值，但本文件**只证明 ≥ 24**，
  不声称最优性。上界 27 来自鸽笼，n=7 的精确值仍未知。

  编码与 Width3Capacity7 一致：点 = Nat < 128（第 i 位 = 坐标 i）；
  clause = Finset (Nat × Bool)，字面量 (i, b) 为真 ⇔ bit i = (if b then 1 else 0)。
-/
import Mathlib.Tactic
import PvsNP.Width3Capacity7

namespace PvsNP.Width3Capacity7

set_option maxRecDepth 10000

/-! ## 1 显式 witness：12 条宽 3 clause -/

/-- 12 条宽 3 clause；其 24 个模型列在 `witness_models7`。 -/
def WitnessClauses7 : Finset (Finset (Nat × Bool)) :=
  { {(0, true), (1, true), (5, false)}, {(0, false), (1, false), (5, true)},
    {(2, true), (3, true), (4, false)}, {(2, true), (3, false), (4, true)},
    {(2, false), (3, true), (4, true)}, {(2, false), (3, false), (4, false)},
    {(0, true), (1, true), (6, true)}, {(0, false), (1, false), (6, false)},
    {(0, true), (5, false), (6, true)}, {(0, false), (5, true), (6, false)},
    {(1, true), (5, false), (6, true)}, {(1, false), (5, true), (6, false)} }

theorem witness_models7 :
    models WitnessClauses7 =
      ({1, 2, 13, 14, 21, 22, 25, 26, 35, 47, 55, 59, 64, 76, 84, 88,
        97, 98, 109, 110, 117, 118, 121, 122} : Finset Nat) := by
  decide

theorem witness_odd7 :
    ∀ x ∈ ({1, 2, 13, 14, 21, 22, 25, 26, 35, 47, 55, 59, 64, 76, 84, 88,
        97, 98, 109, 110, 117, 118, 121, 122} : Finset Nat), Odd7 x := by
  decide

/-- **§OOO1 可达**：存在宽 ≤3 term，恰 24 个模型且全为奇重量。 -/
theorem maxCapacity3_7_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) ∧
    (models F).card = 24 ∧ (∀ x < 128, Sat F x → Odd7 x) := by
  refine ⟨WitnessClauses7, by decide, by decide, ?_, ?_⟩
  · rw [witness_models7]; decide
  · intro x hx64 hs
    have hm : x ∈ models WitnessClauses7 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx64, hs⟩
    rw [witness_models7] at hm
    exact witness_odd7 x hm

/-- **n=7 的宽 3 容量区间**：24 ≤ 真值 ≤ 27。 -/
theorem maxCapacity3_7_bounds :
    (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) →
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) → (∀ x < 128, Sat F x → Odd7 x) →
        (models F).card ≤ 27) ∧
      ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) ∧ (models F).card = 24 ∧
        (∀ x < 128, Sat F x → Odd7 x) :=
  ⟨maxCapacity3_7_le, ⟨WitnessClauses7, by decide, by decide,
    by rw [witness_models7]; decide, by
      intro x hx64 hs
      have hm : x ∈ models WitnessClauses7 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx64, hs⟩
      rw [witness_models7] at hm
      exact witness_odd7 x hm⟩⟩

/-! ## 2 数值复核（`#eval`，与定理独立） -/

#eval OddSet7.card
#eval EvenSet7.card
#eval (models WitnessClauses7).card
#eval decide (Definable3_7 ({1, 2, 13, 14, 21, 22, 25, 26, 35, 47, 55, 59, 64, 76, 84,
  88, 97, 98, 109, 110, 117, 118, 121, 122} : Finset Nat))

end PvsNP.Width3Capacity7
