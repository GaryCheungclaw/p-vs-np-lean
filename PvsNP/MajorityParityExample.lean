/-
  PvsNP/MajorityParityExample.lean — §T2 的非空真实例（n=2 达到上界）

  `card_le`（`PvsNP/MajorityParity.lean`）说 `|A| ≤ 2^(n/2)`；本文件给出 n=2 的
  实例 `{p10, p01}`（两个奇点、对多数封闭）达到 `2 = 2^(2/2)`，故界不可改进。
-/
import PvsNP.MajorityParity

open PvsNP.MajorityParity

namespace PvsNP.MajorityParityExample

/-! ## §8 非空真检验（n=2 达到上界） -/

/-- `(1,0)`：奇点。 -/
def p10 : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0

/-- `(0,1)`：奇点。 -/
def p01 : Fin 2 → ZMod 2 := fun i => if i = 0 then 0 else 1

/-- **达到上界**：`{p10,p01}` 对多数封闭、都奇、`|A| = 2 = 2^(2/2)`，
    故 `card_le` 在 n=2 是紧的（界不可改进）。 -/
theorem n2_attained :
    ∃ A : Finset (Fin 2 → ZMod 2),
      A.card = 2 ^ (2 / 2) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, majZ a b c ∈ A) ∧
      (∀ a ∈ A, ∑ i, a i = 1) := by
  refine ⟨{p10, p01}, by decide, ?_, ?_⟩
  · intro a ha b hb c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> decide
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide

-- `|{p10,p01}| = 2 = 2^(2/2)`：`card_le` 的界在该实例上取等。
#eval ({p10, p01} : Finset (Fin 2 → ZMod 2)).card

end PvsNP.MajorityParityExample
