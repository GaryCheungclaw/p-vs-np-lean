import PvsNP.TableDeckTM
import PvsNP.InlineCertCompiler
import PvsNP.CollapseCodeQuerySim

/-!
# L2 · 机器链收口：`InlineSimSpec` 实例（新文件，不动已存在文件）

本文件按 `CARD_L2_机器链收口.md` 推进：

* §1 `tabOK` / `WF` 的逐项界（把 `InlineCertCompiler.tabOK` 的 `Bool` 判定翻成 `Prop` 界）；
* §2 `tblTM_spec`（`TableDeckTM.tblTM` 的接受 ⟺ 表恰 `3*k*m` 项）。

判据：零 `sorry` / 零 `admit` / 零新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1 `chunk3` 的段数 -/

/-- `chunk3` 的段数 = 长度的三分之一（向下取整）。 -/
theorem chunk3_length : ∀ (l : List ℕ), (chunk3 l).length = l.length / 3
  | [] => rfl
  | [_] => by simp [chunk3]
  | [_, _] => by simp [chunk3]
  | a :: b :: c :: r => by
    have ih := chunk3_length r
    show ((a, b, c) :: chunk3 r).length = (a :: b :: c :: r).length / 3
    simp only [List.length_cons]
    omega

namespace InlineCertCompiler

/-- **`tabOK` 的逐项界**：`tabOK = true` ⇒ 每个三元组的三个分量都在界内
（`目标状态 < k`、`目标符号 < m`、`方向码 < 3`）。 -/
theorem tabOK_true {k m : ℕ} {flat : List ℕ} (h : tabOK k m flat = true) :
    ∀ p ∈ chunk3 flat, p.1 < k ∧ p.2.1 < m ∧ p.2.2 < 3 := by
  intro p hp
  unfold tabOK at h
  rw [List.all_eq_true] at h
  have hh := h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨h1, h2, h3⟩

/-- **`tabOK` 的逐项界（反向）**：每个三元组三个分量都在界内 ⇒ `tabOK = true`。 -/
theorem tabOK_of_forall {k m : ℕ} {flat : List ℕ}
    (h : ∀ p ∈ chunk3 flat, p.1 < k ∧ p.2.1 < m ∧ p.2.2 < 3) :
    tabOK k m flat = true := by
  unfold tabOK
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- `WF` ⇒ 平铺表恰有 `k * m` 组。 -/
theorem WF_chunk3_length {c : Cert} (h : WF c) :
    (chunk3 c.flat).length = c.k * c.m := by
  obtain ⟨-, -, -, -, -, -, -, -, hlen, -⟩ := h
  rw [PvsNP.chunk3_length, hlen]
  omega

/-- **`WF` 的逐项界**：良构证书的每一个表项的三个分量都在界内。 -/
theorem WF_chunk3_bounds {c : Cert} (h : WF c) :
    ∀ p ∈ chunk3 c.flat, p.1 < c.k ∧ p.2.1 < c.m ∧ p.2.2 < 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hok⟩ := h
  exact tabOK_true hok

/-- **`tabAt` 越界安全**：`WF` 下，第 `i` 项（越界给 `(0,0,0)`）的三个分量仍在界内。 -/
theorem WF_tabAt_bounds {c : Cert} (h : WF c) (i : ℕ) :
    (tabAt c.flat i).1 < c.k ∧ (tabAt c.flat i).2.1 < c.m ∧ (tabAt c.flat i).2.2 < 3 := by
  obtain ⟨hk, hm, -, -, -, -, -, -, hlen, hok⟩ := h
  unfold tabAt
  rcases hp : (chunk3 c.flat)[i]? with _ | p
  · exact ⟨hk, hm, by decide⟩
  · have hmem : p ∈ chunk3 c.flat := List.mem_iff_getElem?.mpr ⟨i, hp⟩
    have := tabOK_true hok p hmem
    exact this

end InlineCertCompiler

end PvsNP

#print axioms PvsNP.chunk3_length
#print axioms PvsNP.InlineCertCompiler.tabOK_true
#print axioms PvsNP.InlineCertCompiler.tabOK_of_forall
#print axioms PvsNP.InlineCertCompiler.WF_chunk3_length
#print axioms PvsNP.InlineCertCompiler.WF_chunk3_bounds
#print axioms PvsNP.InlineCertCompiler.WF_tabAt_bounds
