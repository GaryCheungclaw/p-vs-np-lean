/-
  PvsNP/Normalize.lean — 反驳的规范化：删除重复步骤后规模不增
  用途：Resolution 规模下界通常只需对**无重复**反驳证明。本文件把这句话形式化：
  §1 `clauseSet`（结论句集合）；§2 `proofSize_ge_distinct`（card ≤ 符号数）；
  §3 `pruneAux` / `prune`（删掉结论句已出现过的步骤）；§4 `prune_isRefutation`
  （规范化仍是反驳）；§5/§6 `prune_size_le`、`clauseSet_prune_eq`、
  `card_le_proofSize_prune`（规模不增、集合不变、且 card ≤ proofSize(prune π)）。
  ## 为什么没有 `proofSize (prune π) = (clauseSet π).card`
  `proofSize` 是**符号数**（每步 `left.length + right.length + out.length`），不是步数：
  一步 `(x₀)+(¬x₀)→[]` 的 `proofSize = 2` 却只贡献 1 个不同结论句。等式一般**为假**
  （§8 `#eval` 反例）。能证的是双边夹：
      (clauseSet π).card ≤ proofSize (prune π) ≤ proofSize π.
  于是任何对无重复反驳证的规模下界都可搬到任意反驳：`prune π` 除空句外无重复、
  仍是反驳、规模不增。
  ## 实现备注
  删重复时**空子句 `[]` 永不删**：否则最后一步（空句）可能被删，`lastOut` 变成前一步的
  结论、反驳性丢失。`prune_isRefutation` 的证明正靠这一点。零 `sorry`/`admit`/新增 `axiom`。
-/
import Mathlib.Tactic
import PvsNP.ProofAnalysis
namespace PvsNP.Normalize
open PvsNP.ProofAnalysis

/-! ## §1 一条推导里出现过的子句 -/
/-- 推导中所有**结论句**（每步的 `out`）构成的有限集合。 -/
def clauseSet (π : ResProof) : Finset Clause := (π.map ResStep.out).toFinset
theorem mem_clauseSet {π : ResProof} {c : Clause} :
    c ∈ clauseSet π ↔ ∃ s ∈ π, s.out = c := by
  unfold clauseSet
  rw [List.mem_toFinset, List.mem_map]

/-! ## §2 不同子句数 ≤ 规模 -/
/-- 一步的符号数（`proofSize` 的被加项）。 -/
def stepWeight (s : ResStep) : Nat := s.left.length + s.right.length + s.out.length
theorem proofSize_cons (s : ResStep) (rest : ResProof) :
    proofSize (s :: rest) = stepWeight s + proofSize rest := by
  simp [proofSize, stepWeight]
/-- 合法一步的左句非空（pivot 的正文字在左句里）。 -/
theorem legal_left_pos {s : ResStep} (h : s.Legal) : 0 < s.left.length := by
  have hmem : (s.pivot, true) ∈ s.left := h.1
  cases hleft : s.left with
  | nil => simp [hleft] at hmem
  | cons a t => simp
/-- 合法推导的步数 ≤ 符号数（每步至少 1 个符号）。 -/
theorem length_le_proofSize (π : ResProof) (h : ∀ s ∈ π, s.Legal) :
    π.length ≤ proofSize π := by
  induction π with
  | nil => simp [proofSize]
  | cons s rest ih =>
      have hs : s.Legal := h s (by simp)
      have hrest : ∀ t ∈ rest, t.Legal := fun t ht => h t (by simp [ht])
      have hps := proofSize_cons s rest
      have hw : 0 < stepWeight s := by
        have := legal_left_pos hs
        simp only [stepWeight]
        omega
      rw [hps, List.length_cons]
      have ih' := ih hrest
      omega
/-- **不同结论句数 ≤ 符号数**（`ValidFrom` 保证每步合法，故这里以逐点合法性为假设）。 -/
theorem proofSize_ge_distinct (π : ResProof) (h : ∀ s ∈ π, s.Legal) :
    (clauseSet π).card ≤ proofSize π := by
  have h1 : (clauseSet π).card ≤ π.length := by
    unfold clauseSet
    simpa using List.toFinset_card_le (l := π.map ResStep.out)
  exact Nat.le_trans h1 (length_le_proofSize π h)

/-! ## §3 去重：`pruneAux` / `prune` -/
/-- 从 `seen`（已出现的结论句）出发，删掉结论句已经出现过的步骤。
    **空子句永不删除**，见文件头的实现备注。 -/
def pruneAux (seen : Finset Clause) : ResProof → ResProof
  | [] => []
  | s :: rest =>
      if s.out ∈ seen ∧ s.out ≠ [] then pruneAux seen rest
      else s :: pruneAux (insert s.out seen) rest
/-- 规范化：从空集开始去重。 -/
def prune (π : ResProof) : ResProof := pruneAux ∅ π

/-! ## §4 规模不增、合法性保持 -/
theorem proofSize_pruneAux_le (π : ResProof) (seen : Finset Clause) :
    proofSize (pruneAux seen π) ≤ proofSize π := by
  induction π generalizing seen with
  | nil => simp [pruneAux, proofSize]
  | cons s rest ih =>
      by_cases h : s.out ∈ seen ∧ s.out ≠ []
      · rw [pruneAux, ite_eq_left h]
        have h1 := ih seen
        rw [proofSize_cons s rest]
        simp only [stepWeight]
        omega
      · rw [pruneAux, ite_eq_right h]
        have h1 := ih (insert s.out seen)
        rw [proofSize_cons s rest, proofSize_cons s (pruneAux (insert s.out seen) rest)]
        omega
theorem length_pruneAux_le (π : ResProof) (seen : Finset Clause) :
    (pruneAux seen π).length ≤ π.length := by
  induction π generalizing seen with
  | nil => simp [pruneAux]
  | cons s rest ih =>
      by_cases h : s.out ∈ seen ∧ s.out ≠ []
      · rw [pruneAux, ite_eq_left h]
        exact Nat.le_trans (ih seen) (Nat.le_succ _)
      · rw [pruneAux, ite_eq_right h]
        simp only [List.length_cons]
        exact Nat.succ_le_succ (ih (insert s.out seen))
/-- `pruneAux` 的每一步都来自原推导，故合法性保持。 -/
theorem legal_pruneAux (π : ResProof) (h : ∀ s ∈ π, s.Legal) (seen : Finset Clause) :
    ∀ s ∈ pruneAux seen π, s.Legal := by
  induction π generalizing seen with
  | nil => simp [pruneAux]
  | cons t rest ih =>
      have ht : t.Legal := h t (by simp)
      have hrest : ∀ u ∈ rest, u.Legal := fun u hu => h u (by simp [hu])
      by_cases hc : t.out ∈ seen ∧ t.out ≠ []
      · rw [pruneAux, ite_eq_left hc]
        exact ih hrest seen
      · rw [pruneAux, ite_eq_right hc]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ht
        · exact ih hrest (insert t.out seen) s hs'

/-! ## §5 结论句集合：去重不改变它 -/
theorem clauseSet_cons (s : ResStep) (σ : ResProof) :
    clauseSet (s :: σ) = insert s.out (clauseSet σ) := by
  unfold clauseSet
  rw [List.map_cons, List.toFinset_cons]
theorem clauseSet_pruneAux_subset (π : ResProof) (seen : Finset Clause) :
    clauseSet (pruneAux seen π) ⊆ clauseSet π ∪ seen := by
  induction π generalizing seen with
  | nil => simp [pruneAux, clauseSet]
  | cons s rest ih =>
      by_cases h : s.out ∈ seen ∧ s.out ≠ []
      · rw [pruneAux, ite_eq_left h]
        refine Finset.Subset.trans (ih seen) ?_
        intro c hc
        rcases Finset.mem_union.mp hc with h1 | h1
        · exact Finset.mem_union_left _ (by
            rw [clauseSet_cons]; exact Finset.mem_insert_of_mem h1)
        · exact Finset.mem_union_right _ h1
      · rw [pruneAux, ite_eq_right h, clauseSet_cons]
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact Finset.mem_union_left _ (by
            rw [clauseSet_cons]; exact Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp (ih (insert s.out seen) hc') with h1 | h1
          · exact Finset.mem_union_left _ (by
              rw [clauseSet_cons]; exact Finset.mem_insert_of_mem h1)
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact Finset.mem_union_left _ (by
                rw [clauseSet_cons]; exact Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _ h1'
/-- 每个原结论句要么已在 `seen` 里，要么被 `pruneAux` 保留。 -/
theorem clauseSet_subset_pruneAux (π : ResProof) (seen : Finset Clause) :
    ∀ c, c ∈ clauseSet π → c ∈ seen ∨ c ∈ clauseSet (pruneAux seen π) := by
  induction π generalizing seen with
  | nil => intro c hc; simp [clauseSet] at hc
  | cons s rest ih =>
      intro c hc
      rw [clauseSet_cons] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · by_cases h : s.out ∈ seen ∧ s.out ≠ []
        · exact Or.inl h.1
        · exact Or.inr (by
            rw [pruneAux, ite_eq_right h, clauseSet_cons]
            exact Finset.mem_insert_self _ _)
      · rcases ih seen c hc' with h | h
        · exact Or.inl h
        · by_cases hkeep : s.out ∈ seen ∧ s.out ≠ []
          · exact Or.inr (by rw [pruneAux, ite_eq_left hkeep]; exact h)
          · rcases ih (insert s.out seen) c hc' with h' | h'
            · rcases Finset.mem_insert.mp h' with rfl | h''
              · exact Or.inr (by
                  rw [pruneAux, ite_eq_right hkeep, clauseSet_cons]
                  exact Finset.mem_insert_self _ _)
              · exact Or.inl h''
            · exact Or.inr (by
                rw [pruneAux, ite_eq_right hkeep, clauseSet_cons]
                exact Finset.mem_insert_of_mem h')
/-- **去重不改变结论句集合**（作为 `Finset` 相等）。 -/
theorem clauseSet_prune_eq (π : ResProof) : clauseSet (prune π) = clauseSet π := by
  apply Finset.Subset.antisymm
  · intro c hc
    rcases Finset.mem_union.mp (clauseSet_pruneAux_subset π ∅ hc) with h | h
    · exact h
    · simp at h
  · intro c hc
    rcases clauseSet_subset_pruneAux π ∅ c hc with h | h
    · simp at h
    · exact h

/-! ## §6 反驳性保持 -/
/-- 可用集「按集合变小」时，合法性保持（`ValidFrom` 只查成员资格）。 -/
theorem ValidFrom.anti {avail avail' : CNF}
    (hsub : ∀ c ∈ avail', c ∈ avail) (steps : List ResStep) :
    ValidFrom avail' steps → ValidFrom avail steps := by
  induction steps generalizing avail avail' with
  | nil => intro _; trivial
  | cons s rest ih =>
      intro hv
      obtain ⟨hleg, hl, hr, hrest⟩ := hv
      refine ⟨hleg, hsub _ hl, hsub _ hr, ?_⟩
      exact ih (avail := avail ++ [s.out]) (avail' := avail' ++ [s.out]) (by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact List.mem_append_left _ (hsub c h)
        · rw [List.mem_singleton] at h
          subst h
          exact List.mem_append_right _ (List.mem_singleton_self _)) hrest
/-- 若 `seen` 里的子句都在 `avail` 里，去重不破坏合法性。 -/
theorem pruneAux_valid (π : ResProof) (avail : CNF) (seen : Finset Clause)
    (hseen : ∀ c ∈ seen, c ∈ avail) :
    ValidFrom avail π → ValidFrom avail (pruneAux seen π) := by
  induction π generalizing avail seen with
  | nil => intro _; exact trivial
  | cons s rest ih =>
      intro hv
      obtain ⟨hleg, hl, hr, hrest⟩ := hv
      by_cases h : s.out ∈ seen ∧ s.out ≠ []
      · rw [pruneAux, ite_eq_left h]
        have hsout : s.out ∈ avail := hseen _ h.1
        have hsub : ∀ c ∈ avail ++ [s.out], c ∈ avail := by
          intro c hc
          rcases List.mem_append.mp hc with hh | hh
          · exact hh
          · rw [List.mem_singleton] at hh
            subst hh
            exact hsout
        exact ih avail seen hseen (ValidFrom.anti hsub rest hrest)
      · rw [pruneAux, ite_eq_right h]
        refine ⟨hleg, hl, hr, ?_⟩
        exact ih (avail ++ [s.out]) (insert s.out seen) (by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ (hseen c hc')) hrest
/-- 非空尾部的 `lastOut` 传过 cons。 -/
theorem lastOut_cons_of_lastOut_eq {s : ResStep} {rest : ResProof} {c : Clause}
    (h : ResProof.lastOut rest = some c) : ResProof.lastOut (s :: rest) = some c := by
  cases rest with
  | nil => simp [ResProof.lastOut] at h
  | cons t rest' => simpa [ResProof.lastOut] using h
/-- 末句为空时，`pruneAux` 的末句仍为空（空句步骤永不被删）。 -/
theorem lastOut_pruneAux_of_lastOut_nil (π : ResProof) (seen : Finset Clause)
    (h : ResProof.lastOut π = some []) :
    ResProof.lastOut (pruneAux seen π) = some [] := by
  induction π generalizing seen with
  | nil => simp [ResProof.lastOut] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          have hs : s.out = [] := by simpa [ResProof.lastOut] using h
          by_cases hc : s.out ∈ seen ∧ s.out ≠ []
          · exact absurd hs hc.2
          · rw [pruneAux, ite_eq_right hc]
            simp [pruneAux, ResProof.lastOut, hs]
      | cons t rest' =>
          have hrest : ResProof.lastOut (t :: rest') = some [] := by
            simpa [ResProof.lastOut] using h
          by_cases hc : s.out ∈ seen ∧ s.out ≠ []
          · rw [pruneAux, ite_eq_left hc]
            exact ih seen hrest
          · rw [pruneAux, ite_eq_right hc]
            exact lastOut_cons_of_lastOut_eq (s := s) (ih (insert s.out seen) hrest)
/-- **主定理：规范化保持「是反驳」。** -/
theorem prune_isRefutation {π : ResProof} {φ : CNF} (h : IsRefutation π φ) :
    IsRefutation (prune π) φ := by
  obtain ⟨hv, hlast⟩ := h
  refine ⟨?_, ?_⟩
  · exact pruneAux_valid π φ ∅ (fun c hc => by simp at hc) hv
  · exact lastOut_pruneAux_of_lastOut_nil π ∅ hlast

/-! ## §7 规模界与诚实注记 -/
/-- **规范化不增规模。** -/
theorem prune_size_le (π : ResProof) : proofSize (prune π) ≤ proofSize π :=
  proofSize_pruneAux_le π ∅
/-- 去重后的步数不增。 -/
theorem prune_length_le (π : ResProof) : (prune π).length ≤ π.length :=
  length_pruneAux_le π ∅
/-- **`prune_size_eq_distinct` 的诚实版本**：
    去重后不同结论句数仍是规模的下界（对称于 `prune_size_le` 的另一半夹逼）。
    等式 `proofSize (prune π) = (clauseSet π).card` 对符号数口径为假，见 §8。 -/
theorem card_le_proofSize_prune (π : ResProof) (h : ∀ s ∈ π, s.Legal) :
    (clauseSet π).card ≤ proofSize (prune π) := by
  rw [← clauseSet_prune_eq]
  have h1 : (clauseSet (prune π)).card ≤ (prune π).length := by
    unfold clauseSet
    simpa using List.toFinset_card_le (l := (prune π).map ResStep.out)
  exact Nat.le_trans h1 (length_le_proofSize (prune π) (legal_pruneAux π h ∅))

/-! ## §8 可执行检查 / 反例
一步 `(x₀) ∧ (¬x₀)` 的反驳：`proofSize = 2`，但只有 1 个不同结论句 ——
所以「`proofSize = card`」的等式**不成立**，正确的结论是双边夹。 -/
-- 1 个不同结论句（空句）
#eval (clauseSet [stepUnit]).card
-- 符号数 = 1 + 1 + 0 = 2
#eval proofSize [stepUnit]
-- 规范化是恒等（没有重复可删），规模仍为 2
#eval proofSize (prune [stepUnit])
end PvsNP.Normalize
