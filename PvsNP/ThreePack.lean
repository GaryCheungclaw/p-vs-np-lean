import PvsNP.ThreeSemantic
import PvsNP.DeviceFull
import PvsNP.ShiftOne

/-!
# T29 · 三段整趟打包（`n₃`/`s` 自动取见证）

`ThreeSemantic.lean` 的 `three_run_from_init` / `three_halted` 仍要求调用方交出
第三段的见证 `(n₃, s)`。本文件把它从 `EnumLoop.loop_decides` 的见证**自动**取出来：

1. `three_run_exists`：`InnerOK` + 「存在被拒候选」⇒ `∃ n₃ s, threeTM 整趟落
   `encR (homeAt (inr 4) s)`」（步数显式 `3S1 + 3S2 + n₃ + 2`）；
2. `three_run_accept`：同上，且额外给出**停机** + **落点状态就是 `threeTM.accept`**；
3. `three_run_accept_of_loop`：若调用方直接给 loop 级见证（`loop_decides` 左手边），
   同样自动打包。

判据：零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false
set_option maxRecDepth 200000

namespace PvsNP
namespace DevThreePack

open TM
open PvsNP.CandZone (WS)
open PvsNP.DevFourN (threeTM)

variable {Q Qb : Type} [DecidableEq Q] [DecidableEq Qb]

/-- 候选宽度：`m = |x| + 2(t+1)`（`threeTM q t B` 的候选区宽度）。 -/
def packM (x : List Bool) (t : ℕ) : ℕ := x.length + 2 * (t + 1)

/-- 三段整趟的总步数（见证 `n₃` 由内层给出）。 -/
def packSteps (x : List Bool) (t : ℕ) (n₃ : ℕ) : ℕ :=
  PvsNP.DevThree4.threeS1 x + PvsNP.DevThree4.threeS2 t x.length + n₃ + 2

/-- `loop_decides` 左手边的见证：loop 整趟落到 `inr 4`（接受）。 -/
def LoopWitness (B : TM Qb (Option Bool)) (m : ℕ) : Prop :=
  ∃ (K : ℕ) (s : List Bool),
    (PvsNP.EnumLoop.loopTM B).run K
      (PvsNP.EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false))
      = PvsNP.EnumLoop.homeAt (Sum.inr 4) s

/-- `loop_decides` 右手边的见证：存在某个候选被内层机拒绝。 -/
def RejWitness (B : TM Qb (Option Bool)) (m : ℕ) : Prop :=
  ∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
    PvsNP.Count.incN k (List.replicate m false) = some s ∧
    B.run t (PvsNP.EnumLoop.homeAt B.start s) = PvsNP.EnumLoop.homeAt B.reject s

/-- `loop_decides` 左手边的见证 ⇒ 三段整趟落 accept（`n₃`/`s` 自动）。 -/
theorem three_run_exists_of_loop (q : Q) (t : ℕ) (B : TM Qb (Option Bool)) (x : List Bool)
    {n₃ : ℕ} {s : List Bool}
    (hs : (PvsNP.EnumLoop.loopTM B).run n₃
        (PvsNP.EnumLoop.homeAt (PvsNP.EnumLoop.loopTM B).start
          (List.replicate (packM x t) false))
      = PvsNP.EnumLoop.homeAt (Sum.inr 4) s) :
    (threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)
      = PvsNP.DevStage.encR (PvsNP.EnumLoop.homeAt (Sum.inr 4) s) := by
  have hs' : (PvsNP.EnumLoop.loopTM B).run n₃
      (PvsNP.EnumLoop.homeAt (PvsNP.EnumLoop.loopTM B).start
        (List.replicate (x.length + 2 * (t + 1)) false))
      = PvsNP.EnumLoop.homeAt (Sum.inr 4) s := hs
  exact PvsNP.DevThree4.three_run_from_init q t B x n₃ s hs'

/-- **`three_run_exists`**：`InnerOK` + 存在被拒候选 ⇒ 三段整趟落 `encR (homeAt (inr 4) s)`，
`(n₃, s)` 由 `loop_decides` 自动给出，步数显式 `3S1 + 3S2 + n₃ + 2`。 -/
theorem three_run_exists (q : Q) (t : ℕ) (B : TM Qb (Option Bool)) (x : List Bool)
    {b : ℕ} (h : PvsNP.EnumLoop.InnerOK B (packM x t) b)
    (hex : RejWitness B (packM x t)) :
    ∃ (n₃ : ℕ) (s : List Bool),
      (threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)
        = PvsNP.DevStage.encR (PvsNP.EnumLoop.homeAt (Sum.inr 4) s) := by
  obtain ⟨n₃, s, hs⟩ := (PvsNP.EnumLoop.loop_decides B h).2 hex
  exact ⟨n₃, s, three_run_exists_of_loop q t B x hs⟩

/-- **`three_run_accept`**：整趟落 accept、**停机**、且**落点状态就是 `threeTM.accept`**。
见证 `(n₃, s)` 自动；步数显式。 -/
theorem three_run_accept (q : Q) (t : ℕ) (B : TM Qb (Option Bool)) (x : List Bool)
    {b : ℕ} (h : PvsNP.EnumLoop.InnerOK B (packM x t) b)
    (hex : RejWitness B (packM x t)) :
    ∃ (n₃ : ℕ) (s : List Bool),
      ((threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)
          = PvsNP.DevStage.encR (PvsNP.EnumLoop.homeAt (Sum.inr 4) s))
      ∧ (threeTM q t B).halted
          ((threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x))
      ∧ ((threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)).state
          = (threeTM q t B).accept := by
  obtain ⟨n₃, s, hs⟩ := (PvsNP.EnumLoop.loop_decides B h).2 hex
  have hrun : (threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)
      = PvsNP.DevStage.encR (PvsNP.EnumLoop.homeAt (Sum.inr 4) s) :=
    three_run_exists_of_loop q t B x hs
  have hs' : (PvsNP.EnumLoop.loopTM B).run n₃
      (PvsNP.EnumLoop.homeAt (PvsNP.EnumLoop.loopTM B).start
        (List.replicate (x.length + 2 * (t + 1)) false))
      = PvsNP.EnumLoop.homeAt (Sum.inr 4) s := hs
  refine ⟨n₃, s, hrun, PvsNP.DevThree4.three_halted q t B x n₃ s hs', ?_⟩
  rw [hrun]
  simp only [PvsNP.DevStage.encR, PvsNP.EnumLoop.homeAt_state_self]
  rfl

/-- **`three_run_accept_of_loop`**：调用方直接给 loop 级见证时的同一打包（不需要 `InnerOK`）。 -/
theorem three_run_accept_of_loop (q : Q) (t : ℕ) (B : TM Qb (Option Bool)) (x : List Bool)
    {n₃ : ℕ} {s : List Bool}
    (hs : (PvsNP.EnumLoop.loopTM B).run n₃
        (PvsNP.EnumLoop.homeAt (PvsNP.EnumLoop.loopTM B).start
          (List.replicate (packM x t) false))
      = PvsNP.EnumLoop.homeAt (Sum.inr 4) s) :
    ((threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)
        = PvsNP.DevStage.encR (PvsNP.EnumLoop.homeAt (Sum.inr 4) s))
    ∧ (threeTM q t B).halted
        ((threeTM q t B).run (packSteps x t n₃) ((threeTM q t B).init x)) := by
  have hs' : (PvsNP.EnumLoop.loopTM B).run n₃
      (PvsNP.EnumLoop.homeAt (PvsNP.EnumLoop.loopTM B).start
        (List.replicate (x.length + 2 * (t + 1)) false))
      = PvsNP.EnumLoop.homeAt (Sum.inr 4) s := hs
  exact ⟨three_run_exists_of_loop q t B x hs,
    PvsNP.DevThree4.three_halted q t B x n₃ s hs'⟩

end DevThreePack

/-! ## 第 2 件（4 段 `demoTM`）：前缀落点 = `shiftOne` 入口的 retag（已证） -/

namespace DevFourPack

open TM
open PvsNP.CandZone (WS)

variable {Q Qb : Type} [DecidableEq Q] [DecidableEq Qb]

/-- `demoTM` 的裸输入就是三层 `encL` 包住 `prefixTM.init x`（四段 `inp`/`blank` 全一致）。 -/
theorem demoTM_init (q : Q) (t : ℕ) (B : TM Qb (Option Bool)) (x : List Bool) :
    (PvsNP.DevFour.demoTM q t B).init x
      = PvsNP.DevStage.encL (PvsNP.DevStage.encL (PvsNP.DevStage.encL
          ((PvsNP.DevPrefix.prefixTM q).init x))) := by
  cases x <;> rfl

/-- **前缀落点 = `shiftOne` 入口**（T29 第 2 件的那处 retag）：
`prefixTM` 从裸 `init x` 跑 `3S1 x` 步后落 `homeAt (inl q) 1^|x|`；
接缝把它重贴成 `Sum.inr .p1` 就**逐字**是 `shiftOne` 的在家入口形
（带子不动，位置 0 的空白也在）。 -/
theorem seam_prefix_shift (q q0 : Q) (x : List Bool) :
    PvsNP.DevFour.nextCfg (PvsNP.ShiftOne.shiftOneTM q0).start
        ((PvsNP.DevPrefix.prefixTM q).run (PvsNP.DevThree4.threeS1 x)
          ((PvsNP.DevPrefix.prefixTM q).init x))
      = PvsNP.EnumLoop.homeAt (Sum.inr PvsNP.ShiftOne.WS.p1)
          (List.replicate x.length true) := by
  have hpre : (PvsNP.DevPrefix.prefixTM q).run (PvsNP.DevThree4.threeS1 x)
      ((PvsNP.DevPrefix.prefixTM q).init x)
      = PvsNP.EnumLoop.homeAt (Sum.inl q) (List.replicate x.length true) := by
    rw [PvsNP.DevThree4.threeS1]
    exact PvsNP.DevPrefix.prefix_run q x
  rw [hpre]
  cases x <;> rfl

/-- `shiftOne` 的入口就是它的 `start`（`Sum.inr .p1`），与「在家形」同带子。 -/
theorem shiftEntry_is_start (q0 : Q) (x : List Bool) :
    (PvsNP.ShiftOne.shiftOneTM q0).start = Sum.inr PvsNP.ShiftOne.WS.p1 := rfl

end DevFourPack

#print axioms PvsNP.DevThreePack.three_run_exists_of_loop
#print axioms PvsNP.DevThreePack.three_run_exists
#print axioms PvsNP.DevThreePack.three_run_accept
#print axioms PvsNP.DevThreePack.three_run_accept_of_loop
#print axioms PvsNP.DevFourPack.demoTM_init
#print axioms PvsNP.DevFourPack.seam_prefix_shift

end PvsNP
