import PvsNP.StepBack

/-!
# 回锚点要用的「`s` 不出现」引理

`backToSep`（见 `StepBack.lean`）要求它走过的那一段里没有 `s`。格子区里确实没有 `s`
（`s` 只用作状态格与格子区之间的分隔符），这里把这件事证下来。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace StepBackLemmas

open PvsNP Lookup Lookup.CfgCodec

/-- 普通格子里没有 `s`。 -/
theorem s_not_mem_encCellW (W v : ℕ) : s ∉ encCellW W v := by
  simp [encCellW, z, o, w, s]

/-- 头格里没有 `s`。 -/
theorem s_not_mem_encHeadW (W v : ℕ) : s ∉ encHeadW W v := by
  simp [encHeadW, o, x, w, s]

/-- 格子串里没有 `s`。 -/
theorem s_not_mem_encCellsW (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), s ∉ encCellsW W vs
  | [] => by simp [encCellsW]
  | (v, h) :: t => by
    have ih := s_not_mem_encCellsW W t
    cases h with
    | false =>
      simp only [encCellsW, Bool.false_eq_true, if_false, List.mem_append, not_or]
      exact ⟨s_not_mem_encCellW W v, ih⟩
    | true =>
      simp only [encCellsW, if_true, List.mem_append, not_or]
      exact ⟨s_not_mem_encHeadW W v, ih⟩

/-- 反过来的写法：`encCellsW` 后面拼 `s` 才第一次出现 `s`。 -/
theorem s_not_mem_encCellsW_append_cons (W : ℕ) (vs : List (ℕ × Bool)) (b : ΓL)
    (L : List ΓL) (hb : b = s) : ∀ c ∈ encCellsW W vs, c ≠ s := by
  intro c hc hcs
  exact s_not_mem_encCellsW W vs (hcs ▸ hc)

#print axioms PvsNP.StepBackLemmas.s_not_mem_encCellsW

end StepBackLemmas
end PvsNP
