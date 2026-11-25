import PvsNP.PadQueryOTM

/-!
# 标记段（A 路线砖 4）：往缓冲里写 `1^i ++ [false]`

查询串 v2（`TableQuery2.q2`）最后一段是一元编号 `i`：

    q2 x S i = 1^{|x|} 0 ++ x ++ 1^S 0 ++ 1^i 0

本文件的机器干最后一段：**不动带子、不用读头**，按状态计数往缓冲里写 `i` 个 `true`，
再补一个 `false`，然后进询问态。

状态集 `Fin (i + 4)`：`0 … i-1` 逐格写 `true` 并前进一态，`i` 写 `false` 进 `i+1`（询问），
`i+2` 是接受态、`i+3` 是拒绝态（**必须分开**：oracle 答 `false` 时机器要真拒绝，
早先两者都是 `i+2` 会导致「答 false 也接受」）。

模板照 `PvsNP/TagDecide.lean` 的 `tagWriting_orun`（同一套状态计数法），只是换到 `Γ₅`、
去掉复制 x 的那段、并且带缓冲前缀 `pre`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 一元编号发射机：写 `1^i ++ [false]` 后进询问态。 -/
def tagEmitOTM (i : ℕ) : OTM (Fin (i + 4)) Γ₅ where
  start := ⟨0, by omega⟩
  accept := ⟨i + 2, by omega⟩
  reject := ⟨i + 3, by omega⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  ask := ⟨i + 1, by omega⟩
  yes := ⟨i + 2, by omega⟩
  no := ⟨i + 3, by omega⟩
  wr := fun q g =>
    if q.val < i then some true
    else if q.val = i then some false
    else none
  δ := fun q g =>
    if h : q.val < i then (⟨q.val + 1, by omega⟩, g, Dir.stay)
    else if h : q.val = i then (⟨i + 1, by omega⟩, g, Dir.stay)
    else (q, g, Dir.stay)

namespace TagEmitProof

theorem replicate_concat_true (t : ℕ) :
    List.replicate t true ++ [true] = List.replicate (t + 1) true := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, ih, Nat.succ_eq_add_one]

theorem not_halted_of_val_lt {i : ℕ} {c : OCfg (Fin (i + 4)) Γ₅}
    (h : c.cfg.state.val < i + 2) :
    ¬ (tagEmitOTM i).toTM.halted c.cfg := by
  intro hh
  simp only [TM.halted, tagEmitOTM] at hh
  rcases hh with hv | hv
  · have := congrArg Fin.val hv; simp at this; omega
  · have := congrArg Fin.val hv; simp at this; omega

/-- 计数段一步：写一个 `true`，状态加一。 -/
theorem step_true (i t : ℕ) (ht : t < i) (A : List Bool → Bool) (pre : List Bool)
    (c : OCfg (Fin (i + 4)) Γ₅) (hst : c.cfg.state.val = t)
    (hbuf : c.buf = pre ++ List.replicate t true) :
    (tagEmitOTM i).ostep A c =
      ⟨⟨⟨t + 1, by omega⟩, c.cfg.left, c.cfg.head, c.cfg.right⟩,
        pre ++ List.replicate (t + 1) true⟩ := by
  have hstFin : c.cfg.state = ⟨t, by omega⟩ := Fin.ext hst
  have hnh : ¬ (tagEmitOTM i).toTM.halted c.cfg := not_halted_of_val_lt (by omega)
  have hne : c.cfg.state ≠ (tagEmitOTM i).ask := by
    intro h
    have hv := congrArg Fin.val h
    simp only [hst, tagEmitOTM] at hv
    omega
  have hδ : (tagEmitOTM i).δ c.cfg.state c.cfg.head =
      (⟨t + 1, by omega⟩, c.cfg.head, Dir.stay) := by
    simp only [tagEmitOTM, hstFin, ht, ↓reduceDIte]
  have hwr : (tagEmitOTM i).wr c.cfg.state c.cfg.head = some true := by
    simp only [tagEmitOTM, hstFin, ht, ↓reduceIte]
  have hstep : (tagEmitOTM i).toTM.step c.cfg =
      ⟨⟨t + 1, by omega⟩, c.cfg.left, c.cfg.head, c.cfg.right⟩ := by
    simp only [TM.step, hnh, ↓reduceIte, hδ, TM.move]
  simp only [OTM.ostep, hnh, ↓reduceIte, hne, OTM.plain, hstep, hwr,
    Option.toList_some, hbuf, List.append_assoc, replicate_concat_true]

/-- 计数段：`t` 步之后缓冲是 `pre ++ 1^t`。 -/
theorem run_true (i : ℕ) (A : List Bool → Bool) (pre : List Bool) (t : ℕ) (ht : t ≤ i)
    (c : OCfg (Fin (i + 4)) Γ₅) (hst : c.cfg.state.val = 0) (hbuf : c.buf = pre) :
    (tagEmitOTM i).orun A t c =
      ⟨⟨⟨t, by omega⟩, c.cfg.left, c.cfg.head, c.cfg.right⟩,
        pre ++ List.replicate t true⟩ := by
  induction t with
  | zero =>
    have hst0 : c.cfg.state = ⟨0, by omega⟩ := Fin.ext hst
    cases c with
    | mk cf buf =>
      cases cf with
      | mk st l g r => simp_all [OTM.orun]
  | succ t ih =>
    have hc := ih (by omega)
    have hst' : (⟨t, by omega⟩ : Fin (i + 4)).val = t := rfl
    refine (OTM.orun_add (tagEmitOTM i) A t 1 c).trans ?_
    rw [hc]
    exact step_true i t (by omega) A pre _ hst' rfl

/-- 收尾一步（状态 `i`）：写 `false` 进询问态。 -/
theorem step_false (i : ℕ) (A : List Bool → Bool) (pre : List Bool)
    (c : OCfg (Fin (i + 4)) Γ₅) (hst : c.cfg.state.val = i)
    (hbuf : c.buf = pre ++ List.replicate i true) :
    (tagEmitOTM i).ostep A c =
      ⟨⟨⟨i + 1, by omega⟩, c.cfg.left, c.cfg.head, c.cfg.right⟩,
        pre ++ List.replicate i true ++ [false]⟩ := by
  have hstFin : c.cfg.state = ⟨i, by omega⟩ := Fin.ext hst
  have hnh : ¬ (tagEmitOTM i).toTM.halted c.cfg := not_halted_of_val_lt (by omega)
  have hne : c.cfg.state ≠ (tagEmitOTM i).ask := by
    intro h
    have hv := congrArg Fin.val h
    simp only [hst, tagEmitOTM] at hv
    omega
  have hδ : (tagEmitOTM i).δ c.cfg.state c.cfg.head =
      (⟨i + 1, by omega⟩, c.cfg.head, Dir.stay) := by
    simp [tagEmitOTM, hstFin]
  have hwr : (tagEmitOTM i).wr c.cfg.state c.cfg.head = some false := by
    simp [tagEmitOTM, hstFin]
  have hstep : (tagEmitOTM i).toTM.step c.cfg =
      ⟨⟨i + 1, by omega⟩, c.cfg.left, c.cfg.head, c.cfg.right⟩ := by
    simp only [TM.step, hnh, ↓reduceIte, hδ, TM.move]
  simp only [OTM.ostep, hnh, ↓reduceIte, hne, OTM.plain, hstep, hwr, hbuf,
    List.append_assoc, Option.toList_some]

/-- **主结论**：`i + 1` 步后缓冲 = `pre ++ 1^i ++ [false]`，状态 = 询问态。 -/
theorem tagEmit_run (i : ℕ) (A : List Bool → Bool) (l : List Γ₅) (g : Γ₅) (r : List Γ₅)
    (pre : List Bool) :
    (tagEmitOTM i).orun A (i + 1) ⟨⟨⟨0, by omega⟩, l, g, r⟩, pre⟩ =
      ⟨⟨⟨i + 1, by omega⟩, l, g, r⟩, pre ++ List.replicate i true ++ [false]⟩ := by
  have hc := run_true i A pre i (by omega) ⟨⟨⟨0, by omega⟩, l, g, r⟩, pre⟩ rfl rfl
  refine (OTM.orun_add (tagEmitOTM i) A i 1 ⟨⟨⟨0, by omega⟩, l, g, r⟩, pre⟩).trans ?_
  rw [hc]
  exact step_false i A pre _ rfl rfl

/-- 询问态确实是 `ask`。 -/
theorem tagEmit_ask_eq (i : ℕ) : (⟨i + 1, by omega⟩ : Fin (i + 4)) = (tagEmitOTM i).ask := rfl

end TagEmitProof

end PvsNP
