import PvsNP.SetStateTMRRun
import PvsNP.ApplyTMSafe

/-!
# S7c2 回合机（镜像版）：两台走位小机 + 通用行走引理

带子布局（读头停在墙上 `hs`，状态段在读头**右边**）：

```
CL ‖ hs ‖ hz :: ho^(q+1) ++ BL ‖ hs ‖ table …
```

四段动作：`setStateTMR q'`（改状态段）→ `walkRTM`（右行撞分隔墙 `hs`）
→ `applyTM W g' Dir.right`（改表格）→ `walkLTM`（左行回墙）。

本文件给：两条「从目标字形上起步」的通用引理（`walkHitStart` / `walkHomeStart`）
及「行走中状态不变」的前缀引理（`walkStateR` / `walkStateL`），两台走位小机
`walkRTM` / `walkLTM` 及其运行、停机前一步、安全规格，外加状态段形状 `segA` 的算术。

串联与总规格在 `PvsNP/RoundTM2Run.lean`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace Round2

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetStateR

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 1. 通用：停在目标字形上起步的右行/左行 -/

/-- **右行撞 `μ`（起步就站在 `μ` 上）**：读头读 `μ`、右带 `A ++ μ :: t`（`μ ∉ A`）。
第一步按 `(s1,μ,right)` 走，之后 `|A|` 步原样右行，最后一步按 `(s',a',dd)` 收。
共 `|A| + 2` 步。 -/
theorem walkHitStart {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s s1 s' : Q)
    (a' : ΓH) (dd : Dir)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hne1 : s1 ≠ M.accept) (hne1' : s1 ≠ M.reject)
    (h0 : M.δ s μ = (s1, μ, Dir.right))
    (hstep : ∀ g, g ≠ μ → M.δ s1 g = (s1, g, Dir.right))
    (hhit : M.δ s1 μ = (s', a', dd)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, L, μ, A ++ μ :: t⟩
        = M.move s' (A.reverse ++ (μ :: L)) a' t dd
  | [], _, L, t => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s1 μ μ Dir.right hne hne' h0 L (μ :: t), mvRight,
      stepOf M s1 s' μ a' dd hne1 hne1' hhit (μ :: L) t]
  | a :: A', hA, L, t => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s1 μ μ Dir.right hne hne' h0 L (a :: (A' ++ μ :: t)), mvRight,
      walkHit M μ s1 s' a' dd hne1 hne1' hstep hhit A' hA' a ha (μ :: L) t,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **左行撞 `σ`（起步就站在 `σ` 上）**：读头读 `σ`、左带 `A ++ σ :: L`（`σ ∉ A`）。
第一步按 `(s1,σ,left)` 走，之后 `|A|` 步原样左行，最后一步按 `(s0,σ,stay)` 停在墙上。
共 `|A| + 2` 步。 -/
theorem walkHomeStart {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (s s1 s0 : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hne1 : s1 ≠ M.accept) (hne1' : s1 ≠ M.reject)
    (h0 : M.δ s σ = (s1, σ, Dir.left))
    (hstep : ∀ g, g ≠ σ → M.δ s1 g = (s1, g, Dir.left))
    (hstop : M.δ s1 σ = (s0, σ, Dir.stay)) :
    ∀ (A : List ΓH), σ ∉ A → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, A ++ (σ :: L), σ, t⟩
        = ⟨s0, L, σ, A.reverse ++ (σ :: t)⟩
  | [], _, L, t => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s1 σ σ Dir.left hne hne' h0 (σ :: L) t, mvLeft,
      stepOf M s1 s0 σ σ Dir.stay hne1 hne1' hstop L (σ :: t), mvStay]
  | a :: A', hA, L, t => by
    have ha : a ≠ σ := fun h => hA (by simp [h])
    have hA' : σ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s1 σ σ Dir.left hne hne' h0 (a :: (A' ++ σ :: L)) t, mvLeft,
      walkHomeL M σ s1 s0 hne1 hne1' hstep hstop A' hA' a ha L (σ :: t),
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 2. 通用：行走途中状态不变（停机前一步用） -/

/-- **右行途中状态不变**：`A` 里没有 `μ`，右行 `|A|` 步状态一直是 `s`。 -/
theorem walkStateR {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, g, Dir.right)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (L t : List ΓH) (x : ΓH), x ≠ μ →
      (M.run (A.length + 1) ⟨s, L, x, A ++ μ :: t⟩).state = s
  | [], hx0, L, t, x, hx => by
    simp only [List.length_nil, List.nil_append]
    rw [show (0 : ℕ) + 1 = 1 from rfl,
      stepOf M s s x x Dir.right hne hne' (hstep x hx) L (μ :: t), mvRight]
  | a :: A', hA, L, t, x, hx => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := M) 1 (A'.length + 1),
      stepOf M s s x x Dir.right hne hne' (hstep x hx) L (a :: (A' ++ μ :: t)), mvRight]
    exact walkStateR M μ s hne hne' hstep A' hA' (x :: L) t a ha

/-- **左行途中状态不变**：`A` 里没有 `μ`，左行 `|A|` 步状态一直是 `s`。 -/
theorem walkStateL {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, g, Dir.left)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (L t : List ΓH) (x : ΓH), x ≠ μ →
      (M.run (A.length + 1) ⟨s, A ++ (μ :: L), x, t⟩).state = s
  | [], hx0, L, t, x, hx => by
    simp only [List.length_nil, List.nil_append]
    rw [show (0 : ℕ) + 1 = 1 from rfl,
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (μ :: L) t, mvLeft]
  | a :: A', hA, L, t, x, hx => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := M) 1 (A'.length + 1),
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (a :: (A' ++ μ :: L)) t, mvLeft]
    exact walkStateL M μ s hne hne' hstep A' hA' L (x :: t) a ha

/-! ## 3. 状态段形状 `segA` -/

/-- 改完状态段后、走到分隔墙之前的那一段：`hz :: ho^(q'+1) ++ hz^n`。 -/
def segA (q' n : ℕ) : List ΓH := hz :: (List.replicate (q'+1) ho ++ List.replicate n hz)

theorem segA_length (q' n : ℕ) : (segA q' n).length = n + q' + 2 := by
  simp [segA]; omega

theorem segA_notMem_hs (q' n : ℕ) : hs ∉ segA q' n := by
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hs_ne_hz h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact ApplyTM.hs_ne_ho (List.eq_of_mem_replicate h2)
    · exact hs_ne_hz (List.eq_of_mem_replicate h2)

/-! ## 4. 走位机：右行撞分隔墙 -/

/-- `walkRTM` 的状态：`go`（起步，站在墙上）→ `go2`（走段中）→ `halt`（撞到分隔墙）。 -/
inductive WR : Type where
  | go
  | go2
  | halt
  deriving DecidableEq

theorem wrGoHalt : (WR.go : WR) ≠ WR.halt := by decide
theorem wrGo2Halt : (WR.go2 : WR) ≠ WR.halt := by decide

/-- 转移表：`go` 一步跨进段里；`go2` 右行，撞 `hs` 停。 -/
def wrδ : WR → ΓH → WR × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .go, g => (.go2, g, Dir.right)
  | .go2, g => if g = hs then (.halt, hs, Dir.stay) else (.go2, g, Dir.right)

/-- 走到分隔墙的小机。 -/
def walkRTM : TM WR ΓH where
  start := .go
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := wrδ

theorem dWR0 (g : ΓH) : walkRTM.δ WR.go g = (WR.go2, g, Dir.right) := rfl

theorem dWR1 (g : ΓH) (h : g ≠ hs) : walkRTM.δ WR.go2 g = (WR.go2, g, Dir.right) := by
  simp [walkRTM, wrδ, h]

theorem dWRstop : walkRTM.δ WR.go2 hs = (WR.halt, hs, Dir.stay) := by
  simp [walkRTM, wrδ]

theorem wr_ne_accept (s : WR) (h : s ≠ WR.halt) : s ≠ walkRTM.accept := h
theorem wr_ne_reject (s : WR) (h : s ≠ WR.halt) : s ≠ walkRTM.reject := h

/-- **右行撞分隔墙**：从墙上（读 `hs`）出发，跨过 `A`（`hs ∉ A`）、停在分隔墙 `hs` 上。
共 `|A| + 2` 步。 -/
theorem walkR_run (L t A : List ΓH) (hA : hs ∉ A) :
    walkRTM.run (A.length + 2) ⟨WR.go, L, hs, A ++ hs :: t⟩
      = ⟨WR.halt, A.reverse ++ (hs :: L), hs, t⟩ := by
  rw [walkHitStart walkRTM hs WR.go WR.go2 WR.halt hs Dir.stay
    (wr_ne_accept WR.go (by decide)) (wr_ne_reject WR.go (by decide))
    (wr_ne_accept WR.go2 (by decide)) (wr_ne_reject WR.go2 (by decide))
    (dWR0 hs) (fun g hg => dWR1 g hg) dWRstop A hA L t,
    mvStay]

/-- **右行撞分隔墙的前一步**：`|A| + 1` 步后还没撞上（状态 `go2`）。 -/
theorem walkR_run_prev (L t A : List ΓH) (hA : hs ∉ A) :
    (walkRTM.run (A.length + 1) ⟨WR.go, L, hs, A ++ hs :: t⟩).state = WR.go2 := by
  cases A with
  | nil =>
    simp only [List.length_nil, List.nil_append]
    rw [show (0 : ℕ) + 1 = 1 from rfl, stepOf walkRTM WR.go WR.go2 hs hs Dir.right
      (wr_ne_accept WR.go (by decide)) (wr_ne_reject WR.go (by decide)) (dWR0 hs) L (hs :: t),
      mvRight]
  | cons a A' =>
    have ha : a ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := walkRTM) 1 (A'.length + 1),
      stepOf walkRTM WR.go WR.go2 hs hs Dir.right
        (wr_ne_accept WR.go (by decide)) (wr_ne_reject WR.go (by decide)) (dWR0 hs)
        L (a :: (A' ++ hs :: t)), mvRight]
    exact walkStateR walkRTM hs WR.go2 (wr_ne_accept WR.go2 (by decide))
      (wr_ne_reject WR.go2 (by decide)) (fun g hg => dWR1 g hg) A' hA' (hs :: L) t a ha

/-- **右行撞分隔墙的安全引理**：`|A| + 2` 步之内状态一直不是 `halt`。 -/
theorem walkR_safe (L t A : List ΓH) (hA : hs ∉ A) :
    ∀ j < A.length + 2, (walkRTM.run j ⟨WR.go, L, hs, A ++ hs :: t⟩).state ≠ WR.halt := by
  have hprev := walkR_run_prev L t A hA
  have hnh : ¬ walkRTM.halted (walkRTM.run (A.length + 1) ⟨WR.go, L, hs, A ++ hs :: t⟩) := by
    unfold TM.halted
    rw [hprev]
    rintro (h3 | h3) <;> exact wrGo2Halt h3
  intro j hj
  have hle : j ≤ A.length + 1 := by omega
  have := TM.not_halted_run_le walkRTM hle hnh
  exact fun h => this (Or.inl h)

/-! ## 5. 走位机：左行回墙 -/

/-- `walkLTM` 的状态：`go`（起步，站在分隔墙上）→ `go2`（走段中）→ `halt`（撞到墙）。 -/
inductive WL : Type where
  | go
  | go2
  | halt
  deriving DecidableEq

theorem wlGo2Halt : (WL.go2 : WL) ≠ WL.halt := by decide

/-- 转移表：`go` 一步跨进段里；`go2` 左行，撞 `hs` 停在墙上。 -/
def wlδ : WL → ΓH → WL × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .go, g => (.go2, g, Dir.left)
  | .go2, g => if g = hs then (.halt, hs, Dir.stay) else (.go2, g, Dir.left)

/-- 走回墙的小机。 -/
def walkLTM : TM WL ΓH where
  start := .go
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := wlδ

theorem dWL0 (g : ΓH) : walkLTM.δ WL.go g = (WL.go2, g, Dir.left) := rfl

theorem dWL1 (g : ΓH) (h : g ≠ hs) : walkLTM.δ WL.go2 g = (WL.go2, g, Dir.left) := by
  simp [walkLTM, wlδ, h]

theorem dWLstop : walkLTM.δ WL.go2 hs = (WL.halt, hs, Dir.stay) := by
  simp [walkLTM, wlδ]

theorem wl_ne_accept (s : WL) (h : s ≠ WL.halt) : s ≠ walkLTM.accept := h
theorem wl_ne_reject (s : WL) (h : s ≠ WL.halt) : s ≠ walkLTM.reject := h

/-- **左行回墙**：从分隔墙（读 `hs`）出发，跨过 `A`（`hs ∉ A`）、停在墙上。
共 `|A| + 2` 步。 -/
theorem walkL_run (L t A : List ΓH) (hA : hs ∉ A) :
    walkLTM.run (A.length + 2) ⟨WL.go, A ++ (hs :: L), hs, t⟩
      = ⟨WL.halt, L, hs, A.reverse ++ (hs :: t)⟩ := by
  rw [walkHomeStart walkLTM hs WL.go WL.go2 WL.halt
    (wl_ne_accept WL.go (by decide)) (wl_ne_reject WL.go (by decide))
    (wl_ne_accept WL.go2 (by decide)) (wl_ne_reject WL.go2 (by decide))
    (dWL0 hs) (fun g hg => dWL1 g hg) dWLstop A hA L t]

/-- **左行回墙的前一步**：`|A| + 1` 步后还没撞上（状态 `go2`）。 -/
theorem walkL_run_prev (L t A : List ΓH) (hA : hs ∉ A) :
    (walkLTM.run (A.length + 1) ⟨WL.go, A ++ (hs :: L), hs, t⟩).state = WL.go2 := by
  cases A with
  | nil =>
    simp only [List.length_nil, List.nil_append]
    rw [show (0 : ℕ) + 1 = 1 from rfl, stepOf walkLTM WL.go WL.go2 hs hs Dir.left
      (wl_ne_accept WL.go (by decide)) (wl_ne_reject WL.go (by decide)) (dWL0 hs) (hs :: L) t,
      mvLeft]
  | cons a A' =>
    have ha : a ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := walkLTM) 1 (A'.length + 1),
      stepOf walkLTM WL.go WL.go2 hs hs Dir.left
        (wl_ne_accept WL.go (by decide)) (wl_ne_reject WL.go (by decide)) (dWL0 hs)
        (a :: (A' ++ hs :: L)) t, mvLeft]
    exact walkStateL walkLTM hs WL.go2 (wl_ne_accept WL.go2 (by decide))
      (wl_ne_reject WL.go2 (by decide)) (fun g hg => dWL1 g hg) A' hA' L (hs :: t) a ha

/-- **左行回墙的安全引理**：`|A| + 2` 步之内状态一直不是 `halt`。 -/
theorem walkL_safe (L t A : List ΓH) (hA : hs ∉ A) :
    ∀ j < A.length + 2, (walkLTM.run j ⟨WL.go, A ++ (hs :: L), hs, t⟩).state ≠ WL.halt := by
  have hprev := walkL_run_prev L t A hA
  have hnh : ¬ walkLTM.halted (walkLTM.run (A.length + 1) ⟨WL.go, A ++ (hs :: L), hs, t⟩) := by
    unfold TM.halted
    rw [hprev]
    rintro (h3 | h3) <;> exact wlGo2Halt h3
  intro j hj
  have hle : j ≤ A.length + 1 := by omega
  have := TM.not_halted_run_le walkLTM hle hnh
  exact fun h => this (Or.inl h)

end Round2
end PvsNP

#print axioms PvsNP.Round2.walkHitStart
#print axioms PvsNP.Round2.walkHomeStart
#print axioms PvsNP.Round2.walkStateR
#print axioms PvsNP.Round2.walkStateL
#print axioms PvsNP.Round2.segA_length
#print axioms PvsNP.Round2.segA_notMem_hs
#print axioms PvsNP.Round2.walkR_run
#print axioms PvsNP.Round2.walkR_run_prev
#print axioms PvsNP.Round2.walkR_safe
#print axioms PvsNP.Round2.walkL_run
#print axioms PvsNP.Round2.walkL_run_prev
#print axioms PvsNP.Round2.walkL_safe
