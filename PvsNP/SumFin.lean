import PvsNP.Reindex

/-!
# `Fin a ⊕ Fin b ≃ Fin (a + b)`

`TM.seq` 的复合机器状态集是 `Q₁ ⊕ Q₂`；当两边都是 `Fin` 时，需要把它换成 `Fin (a+b)`
才能变成 `SpaceDecider` 要的形状。这个 Mathlib 版本里没有现成的 `sumEquivFin`，自己写。

判据：`lake env lean PvsNP/SumFin.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

/-- 两块 `Fin` 拼成一块 `Fin`：前 `a` 个给左边，后面给右边。 -/
def sumFinEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun
    | Sum.inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩
    | Sum.inr j => ⟨a + j.val, by have := j.isLt; omega⟩
  invFun k :=
    if h : k.val < a then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - a, by have := k.isLt; omega⟩
  left_inv := by
    rintro (i | j)
    · have h : i.val < a := i.isLt
      simp [dif_pos h]
    · have h : ¬ a + j.val < a := by omega
      simp [dif_neg h]
  right_inv := by
    intro k
    by_cases h : k.val < a
    · simp [dif_pos h]
    · have h2 : a ≤ k.val := by omega
      simp [dif_neg h, h2]

/-- **给 `seq` 用的成品**：复合机器（状态集 `Fin a ⊕ Fin b`）换到 `Fin (a+b)` 之后，
判定结果与原来一致，步数上限用 `configCount (a+b) m S`。 -/
theorem acceptsInSpace_seqFin {a b m : ℕ} (M : TM (Fin a ⊕ Fin b) (Fin m))
    (x : List Bool) (S : ℕ) :
    acceptsInSpace (M.reindex (sumFinEquiv a b)) x S =
      M.acceptsInSpaceBound x S (configCount (a + b) m S) :=
  TM.acceptsInSpace_reindex (sumFinEquiv a b) M x S

end PvsNP

#print axioms PvsNP.sumFinEquiv
#print axioms PvsNP.acceptsInSpace_seqFin
