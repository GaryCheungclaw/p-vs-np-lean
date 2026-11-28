import PvsNP.BudgetLoopH3

/-!
# P30 `RoundLoop`（第九棒 B）：预算耗尽后的出口分流机 `exitSplitTM`

侦察见 `NOTES_P30_BUDGET.md`。`g` 圈循环拆三块：预算钟扣格（已交，`blh3` 一族，双向）、
圈间交接（**结构缺口**：状态段在 `blh3` 是右带、在 `roundFull` 是左带，且第 ④ 段重排
仍是两台机）、退出后分真假出口（缺一台机）。本轮交第三块。

`exitSplitTM`：三态（`0` 读、`1` 接受、`2` 拒绝），**一步决定**，带子逐字不动：

* `exitSplit_drain`：left/head/right 三条逐字不动；`g = ho ⇒ state = 1`、`g ≠ ho ⇒ state = 2`；
* `exitSplit_dichotomy` / `exitSplit_halts_one`：一步内必停，无第三个出口；
* `exitSplit_accepts_iff` / `exitSplit_rejects_iff`：双向判据（不弱化）；
* `exitSplit_cellCount`：空间零增量（`PvsNP.ChkStateH.cellCount` 口径）。

零 sorry；不改任何已绿件。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundLoop

open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)

/-! ## 1. 机器与状态名 -/

/-- 出口分流机：读头格一次。`ho`（答「是」）⇒ 接受 `1`，其余（`hz`「否」等）⇒ 拒绝 `2`。 -/
def exitSplitTM : TM (Fin 3) ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := PvsNP.HeadTM.inpB
  δ := fun q g =>
    if q = 0 then (if g = ho then (1, g, Dir.stay) else (2, g, Dir.stay))
    else (q, g, Dir.stay)

theorem exitSplit_start : exitSplitTM.start = (0 : Fin 3) := rfl
theorem exitSplit_accept : exitSplitTM.accept = (1 : Fin 3) := rfl
theorem exitSplit_reject : exitSplitTM.reject = (2 : Fin 3) := rfl
theorem exitSplit_blank : exitSplitTM.blank = hz := rfl

/-- 两个出口互斥（不做「都接受」的假机）。 -/
theorem exitSplit_ne : (1 : Fin 3) ≠ 2 := by decide

theorem exitSplit_halt_ne_start_true : (0 : Fin 3) ≠ 1 := by decide
theorem exitSplit_halt_ne_start_false : (0 : Fin 3) ≠ 2 := by decide

/-! ## 2. 转移表两条 -/

theorem exitSplit_δ_ho : exitSplitTM.δ 0 ho = ((1 : Fin 3), ho, Dir.stay) := by
  simp [exitSplitTM]

theorem exitSplit_δ_other (g : ΓH) (h : g ≠ ho) :
    exitSplitTM.δ 0 g = ((2 : Fin 3), g, Dir.stay) := by
  simp [exitSplitTM, h]

/-! ## 3. 一步：逐字出口 -/

theorem exitSplit_not_halted (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    ¬ exitSplitTM.halted ⟨(0 : Fin 3), L, g, Rr⟩ := by
  intro h
  rcases h with h | h
  · exact absurd h exitSplit_halt_ne_start_true
  · exact absurd h exitSplit_halt_ne_start_false

/-- 读到 `ho`：一步走到接受，带子不动。 -/
theorem exitSplit_step_ho (L : List ΓH) (Rr : List ΓH) :
    exitSplitTM.step ⟨(0 : Fin 3), L, ho, Rr⟩ = ⟨(1 : Fin 3), L, ho, Rr⟩ := by
  unfold TM.step
  rw [if_neg (exitSplit_not_halted L ho Rr), exitSplit_δ_ho]
  simp [TM.move]

/-- 读到非 `ho`：一步走到拒绝，带子不动。 -/
theorem exitSplit_step_other (g : ΓH) (h : g ≠ ho) (L : List ΓH) (Rr : List ΓH) :
    exitSplitTM.step ⟨(0 : Fin 3), L, g, Rr⟩ = ⟨(2 : Fin 3), L, g, Rr⟩ := by
  unfold TM.step
  rw [if_neg (exitSplit_not_halted L g Rr), exitSplit_δ_other g h]
  simp [TM.move]

theorem exitSplit_run_ho (L : List ΓH) (Rr : List ΓH) :
    exitSplitTM.run 1 ⟨(0 : Fin 3), L, ho, Rr⟩ = ⟨(1 : Fin 3), L, ho, Rr⟩ :=
  exitSplit_step_ho L Rr

theorem exitSplit_run_other (g : ΓH) (h : g ≠ ho) (L : List ΓH) (Rr : List ΓH) :
    exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩ = ⟨(2 : Fin 3), L, g, Rr⟩ :=
  exitSplit_step_other g h L Rr

/-! ## 4. 一步判据：带子逐字 + 两出口 -/

/-- **一步决定、带子逐字不动**：`ho ⇒ 接受`、`g ≠ ho ⇒ 拒绝`，`left/head/right` 三条全等。 -/
theorem exitSplit_drain (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).left = L
      ∧ (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).head = g
      ∧ (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).right = Rr
      ∧ (g = ho → (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).state = (1 : Fin 3))
      ∧ (g ≠ ho → (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).state = (2 : Fin 3)) := by
  by_cases h : g = ho
  · subst h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [exitSplit_run_ho]
    · simp [exitSplit_run_ho]
    · simp [exitSplit_run_ho]
    · intro _; simp [exitSplit_run_ho]
    · intro hh; exact absurd rfl hh
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [exitSplit_run_other g h]
    · simp [exitSplit_run_other g h]
    · simp [exitSplit_run_other g h]
    · intro hh; rw [hh] at h; exact absurd rfl h
    · intro _; simp [exitSplit_run_other g h]

/-- 一步之后必在出口上（接受或拒绝），没有第三个出口。 -/
theorem exitSplit_dichotomy (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).state = (1 : Fin 3)
      ∨ (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).state = (2 : Fin 3) := by
  by_cases h : g = ho
  · subst h; simp [exitSplit_run_ho]
  · simp [exitSplit_run_other g h]

/-- 一步之内停机（`1 decide` 的机器口径）。 -/
theorem exitSplit_halts_one (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    exitSplitTM.halted (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩) :=
  (exitSplit_dichotomy L g Rr).elim (fun h => Or.inl h) (fun h => Or.inr h)

/-! ## 5. 双向判据（不弱化） -/

/-- **接受 ⟺ 格体是 `ho`**。 -/
theorem exitSplit_accepts_iff (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    (∃ n, (exitSplitTM.run n ⟨(0 : Fin 3), L, g, Rr⟩).state = (1 : Fin 3)) ↔ g = ho := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hn exitSplit_halt_ne_start_true
    | succ k =>
      have hh : exitSplitTM.halted (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩) :=
        exitSplit_halts_one L g Rr
      have heq : exitSplitTM.run (k + 1) ⟨(0 : Fin 3), L, g, Rr⟩
          = exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩ := by
        rw [show k + 1 = 1 + k from by omega, TM.run_add]
        exact TM.run_of_halted exitSplitTM hh k
      rw [heq] at hn
      by_contra hne
      have h2 : (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).state = (2 : Fin 3) :=
        (exitSplit_drain L g Rr).2.2.2.2 hne
      exact absurd (h2 ▸ hn) (by decide)
  · intro hg
    refine ⟨1, ?_⟩
    simp [hg, exitSplit_run_ho]

/-- **拒绝 ⟺ 格体不是 `ho`**。 -/
theorem exitSplit_rejects_iff (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    (∃ n, (exitSplitTM.run n ⟨(0 : Fin 3), L, g, Rr⟩).state = (2 : Fin 3)) ↔ g ≠ ho := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hn exitSplit_halt_ne_start_false
    | succ k =>
      have hh : exitSplitTM.halted (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩) :=
        exitSplit_halts_one L g Rr
      have heq : exitSplitTM.run (k + 1) ⟨(0 : Fin 3), L, g, Rr⟩
          = exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩ := by
        rw [show k + 1 = 1 + k from by omega, TM.run_add]
        exact TM.run_of_halted exitSplitTM hh k
      rw [heq] at hn
      by_contra hh
      have h1 : (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩).state = (1 : Fin 3) :=
        (exitSplit_drain L g Rr).2.2.2.1 hh
      exact absurd (h1 ▸ hn) (by decide)
  · intro hg
    refine ⟨1, ?_⟩
    simp [exitSplit_run_other g hg]

/-! ## 6. 空间账：零增量（接 `SpaceLedger` 的口径） -/

/-- 一步之内格数不变：出口分流不写带（`cellCount` 是 `left + 1 + right`）。 -/
theorem exitSplit_cellCount (L : List ΓH) (g : ΓH) (Rr : List ΓH) :
    PvsNP.ChkStateH.cellCount (exitSplitTM.run 1 ⟨(0 : Fin 3), L, g, Rr⟩)
      = PvsNP.ChkStateH.cellCount (⟨(0 : Fin 3), L, g, Rr⟩ : Cfg (Fin 3) ΓH) := by
  by_cases h : g = ho
  · subst h; simp [PvsNP.ChkStateH.cellCount, exitSplit_run_ho]
  · simp [PvsNP.ChkStateH.cellCount, exitSplit_run_other g h]

/-! ## 7. `decide` 实例 -/

/-- 读 `ho` ⇒ 接受（一步）。 -/
theorem exitSplit_demo_ho :
    exitSplitTM.run 1 ⟨(0 : Fin 3), [hz, hx], ho, [hw]⟩
      = ⟨(1 : Fin 3), [hz, hx], ho, [hw]⟩ := by decide

/-- 读 `hz` ⇒ 拒绝（一步）。 -/
theorem exitSplit_demo_hz :
    exitSplitTM.run 1 ⟨(0 : Fin 3), [ho, hs], hz, [hw, hx]⟩
      = ⟨(2 : Fin 3), [ho, hs], hz, [hw, hx]⟩ := by decide

/-! ## 8. 公理审计 -/

#print axioms PvsNP.RoundLoop.exitSplit_start
#print axioms PvsNP.RoundLoop.exitSplit_ne
#print axioms PvsNP.RoundLoop.exitSplit_δ_other
#print axioms PvsNP.RoundLoop.exitSplit_step_ho
#print axioms PvsNP.RoundLoop.exitSplit_step_other
#print axioms PvsNP.RoundLoop.exitSplit_drain
#print axioms PvsNP.RoundLoop.exitSplit_dichotomy
#print axioms PvsNP.RoundLoop.exitSplit_halts_one
#print axioms PvsNP.RoundLoop.exitSplit_accepts_iff
#print axioms PvsNP.RoundLoop.exitSplit_rejects_iff
#print axioms PvsNP.RoundLoop.exitSplit_cellCount
#print axioms PvsNP.RoundLoop.exitSplit_demo_ho
#print axioms PvsNP.RoundLoop.exitSplit_demo_hz

end RoundLoop
end PvsNP
