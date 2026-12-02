/-
# L7bu · 用 `Seg` 做三方向分派（`stepDir`）　卡：`CARD_L7bu_三方向分派.md`

## 三条腿（照抄上游，不重证；出口形态对照）

| d | 上游定理 | 步数 | 出口形态 |
|---|---|---|---|
| 0 | `stepV2_run2` + `exit48_home` | 48 | `Cfg`：`rew5`、`left=[]`、头 `start`、`hd·(b v·sep)·E`（见 `exit0_shape`） |
| 1 | `stepV2_shift_right_run` | 57=48+9 | `Cfg`：`phShift`、`left=b v·start`、头 `sep`、`hd·E`（头右移一格） |
| 2 | `stepV2_shift_left_run` | 71=57+14 | 两台机两腿：57 步出口带面 = `shiftHomeL` 入口带面（`tapeΓ` 逐字），再 14 步 `Cfg`：`phShift`、`left=[]`、头 `start`、`hd·(b v·sep)·E` |

## 出口能否统一成一个谓词？——不能（`Cfg` 层）；只能统一到「带面 + 相位标签」

1. 三条腿状态类型 `St (stepV2 v s')` / `St (stepV2Shift v s')` / `St (stepV2ShiftL v s')` **互不相同**，`a = b` 都写不出来；
2. d=2 中段是右向机 → 左向机的换机，接缝只有 `tapeΓ` 相等，不是 `Cfg` 相等；`trans_blank` 也帮不上（要 Γ = `RoundFull.RG`，本文件 Γ = `Option V3Sym`，且结论单向）；
3. 故 d=2 只能包成**两个 `Seg` + 一条带面接缝**；`Seg.trans_same` / `chain` 要 `Cfg` 逐字相等，这里用不上。

能统一的最小层：**带面 `tapeΓ` + 停机相位标签**（`ExitView`）。该层 d=0 与 d=2 逐字同带（`exit_tape_zero_eq_two`），d=1 是「头挪一格」的像。

## `exit0` 的写法（今天第三次栽的坑）

`exit0` 取 `stepV2_run2` 的 `run` 项：任何「`run 48` 投影 vs 字面分量」的 `isDefEq`
都会让内核展开 48 步 `pdelta`（实测 8M heartbeats 仍超时）。取 `run` 项后
`run_eq := rfl`，形态由 `exit0_shape`（来自 `exit48_home`）与 `exit_tape_0` 给出。
-/
import PvsNP.LayeredSim
import PvsNP.StepV2Compose
import PvsNP.StepV2ComposeL
import PvsNP.StepFinal2

namespace PvsNP
namespace StepDispatch

open PvsNP (TM Cfg)
open PvsNP.LayeredSim
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepFinal2
open PvsNP.StepV2Shift
open PvsNP.StepV2ShiftL

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 三条腿的出口 -/

/-- d=0 出口：48 步 `run` 本身（字面形态见 `exit0_shape` / `exit_tape_0`）。 -/
def exit0 (v s' : ℕ) : Cfg (St (stepV2 v s')) (Option V3Sym) :=
  (phaseTM (stepV2 v s')).run 48 (PvsNP.StepV2Compose.entryV2 v s')

/-- d=1 出口：57 步后 `phShift` 相位、读头在 `sep`、`hd` 已越过整格（头右移一格）。 -/
def exit1 (v s' : ℕ) : Cfg (St (stepV2Shift v s')) (Option V3Sym) :=
  ⟨runSt PvsNP.StepV2Shift.PhS.phShift ShiftRightV3TM.tm.start,
    ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start],
    some V3Sym.sep,
    some V3Sym.hd :: PvsNP.StepV2Shift.exitTail s'⟩

/-- d=2 出口：57 步（右向）+ 14 步（左向）后 `phShift` 相位、读头在 `start`、`hd` 在整格左侧。 -/
def exit2 (v s' : ℕ) : Cfg (St (stepV2ShiftL v s')) (Option V3Sym) :=
  ⟨Sum.inr ⟨PvsNP.StepV2ShiftL.PhSL.phShift, ShiftLeftV3TM.tm.start⟩, [],
    some V3Sym.start,
    some V3Sym.hd :: (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++
      PvsNP.StepV2ShiftL.exitTailL s')⟩

/-! ## 2. 每条腿的 `run` 等式（48 / 57 / 14） -/

/-- d=0：`exit0` 按定义就是这次 `run`，等式是定义性的。 -/
theorem run48_eq_exit0 (v s' : ℕ) (_hv : v < 2) (_hs : s' < 2) :
    (phaseTM (stepV2 v s')).run 48 (PvsNP.StepV2Compose.entryV2 v s') = exit0 v s' := rfl

/-- d=0 出口的相位/状态（`exit0` 是 `run` 项，取 `stepV2_run2` 的状态分量）。 -/
theorem exit0_state (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (exit0 v s').state = runSt Ph.rew5 RewindV3TM.rewindV3TM.start := by
  rw [exit0, PvsNP.StepV2Compose.entryV2, stepV2_run2 v s' hv hs]

/-- d=0 出口的分量形态（取 `stepV2_run2` 的状态 + `exit48_home` 的带面三件）。 -/
theorem exit0_shape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (exit0 v s').left = [] ∧ (exit0 v s').head = some V3Sym.start ∧
    (exit0 v s').right = some V3Sym.hd ::
      (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ PvsNP.StepV2Shift.exitTail s') := by
  obtain ⟨hl, hh, hr⟩ := PvsNP.StepV2Compose.exit48_home v s' hv hs
  exact ⟨hl, hh, hr⟩

/-- d=1：57 步恰落 `exit1`（逐字取 `stepV2_shift_right_run`）。 -/
theorem run57_eq_exit1 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2Shift v s')).run 57 (PvsNP.StepV2Compose.entryS v s') = exit1 v s' :=
  PvsNP.StepV2Compose.stepV2_shift_right_run v s' hv hs

/-- d=2 第二腿：14 步恰落 `exit2`（逐字取 `stepV2ShiftL_run`）。 -/
theorem run14_eq_exit2 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2ShiftL v s')).run 14 (PvsNP.StepV2ShiftL.shiftHomeL v s') = exit2 v s' :=
  PvsNP.StepV2ShiftL.stepV2ShiftL_run v s' hv hs

/-- d=2 第一腿的带面接缝：57 步出口带面 = 左向入口带面（逐字，单向；见模块注释）。 -/
theorem seam57_tape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ (PvsNP.StepV2ShiftL.shiftHomeL v s')
      = ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift v s')).run 57
          (PvsNP.StepV2Compose.entryS v s')) :=
  PvsNP.StepV2ComposeL.shiftHomeL_tape_eq_57 v s' hv hs

/-! ## 3. 三个 `Seg`（d=2 拆两段） -/

/-- d=0 一段 48 步。 -/
def seg0 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : Seg (phaseTM (stepV2 v s')) :=
  ⟨48, PvsNP.StepV2Compose.entryV2 v s', exit0 v s', run48_eq_exit0 v s' hv hs⟩

/-- d=1 一段 57 步（d=2 的第一腿就是这一段，步数/入口/出口全同）。 -/
def seg1 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : Seg (phaseTM (stepV2Shift v s')) :=
  ⟨57, PvsNP.StepV2Compose.entryS v s', exit1 v s', run57_eq_exit1 v s' hv hs⟩

/-- d=2 第二段 14 步（左向机；接缝只能走带面，见 `seam57_tape`）。 -/
def seg2 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : Seg (phaseTM (stepV2ShiftL v s')) :=
  ⟨14, PvsNP.StepV2ShiftL.shiftHomeL v s', exit2 v s', run14_eq_exit2 v s' hv hs⟩

/-- d=2 的「71 步」是两个 `Seg` 的**带面**拼：57 步段（= `seg1`）再 14 步段（= `seg2`）。
不能 `Seg.trans_same`（状态类型不同），也不能 `trans_blank`（Γ 不是 `RoundFull.RG`）。 -/
theorem seg2_tape_glue (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ (seg2 v s' hv hs).entry = ShiftRightV3TM.tapeΓ
      ((phaseTM (stepV2Shift v s')).run (seg1 v s' hv hs).n
        (seg1 v s' hv hs).entry) :=
  seam57_tape v s' hv hs

/-! ## 4. 分派：`stepDir` 与三条腿的出口 -/

/-- 三方向分派：`d = 0 → 48`（原地）、`d = 1 → 57`（右移）、`d = 2 → 71`（左移，57+14）。 -/
def stepDir (d : Fin 3) : ℕ :=
  if d.val = 0 then 48 else if d.val = 1 then 57 else 71

theorem stepDir_zero : stepDir 0 = 48 := by decide

theorem stepDir_one : stepDir 1 = 57 := by decide

theorem stepDir_two : stepDir 2 = 71 := by decide

/-- `stepDir` 的每个分支就是对应那条腿的 `Seg.n`（d=2 是两段之和）。 -/
theorem stepDir_eq_seg (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDir 0 = (seg0 v s' hv hs).n ∧
    stepDir 1 = (seg1 v s' hv hs).n ∧
    stepDir 2 = (seg1 v s' hv hs).n + (seg2 v s' hv hs).n :=
  ⟨stepDir_zero, stepDir_one, by rw [stepDir_two]; rfl⟩

/-- d=0 分支：48 步出口 = `exit0`。 -/
theorem stepDir_run_zero (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDir 0 = 48 ∧
    (phaseTM (stepV2 v s')).run 48 (PvsNP.StepV2Compose.entryV2 v s') = exit0 v s' :=
  ⟨stepDir_zero, run48_eq_exit0 v s' hv hs⟩

/-- d=1 分支：57 步出口 = `exit1`。 -/
theorem stepDir_run_one (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDir 1 = 57 ∧
    (phaseTM (stepV2Shift v s')).run 57 (PvsNP.StepV2Compose.entryS v s') = exit1 v s' :=
  ⟨stepDir_one, run57_eq_exit1 v s' hv hs⟩

/-- d=2 分支：71 = 57 + 14，接口是**带面逐字**，末段 14 步出口 = `exit2`。 -/
theorem stepDir_run_two (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDir 2 = 71 ∧
    (phaseTM (stepV2Shift v s')).run 57 (PvsNP.StepV2Compose.entryS v s') = exit1 v s' ∧
    ShiftLeftV3TM.tapeΓ (PvsNP.StepV2ShiftL.shiftHomeL v s')
      = ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift v s')).run 57
          (PvsNP.StepV2Compose.entryS v s')) ∧
    (phaseTM (stepV2ShiftL v s')).run 14 (PvsNP.StepV2ShiftL.shiftHomeL v s')
      = exit2 v s' :=
  ⟨stepDir_two, run57_eq_exit1 v s' hv hs, seam57_tape v s' hv hs,
    run14_eq_exit2 v s' hv hs⟩

/-- **`stepDir_run`**：三个分支各自的「一步模拟结束」形态（**并列**，不是同一个谓词；
统一层见 `ExitView` / `exit_tape_zero_eq_two`）。 -/
theorem stepDir_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (stepDir 0 = 48 ∧ (phaseTM (stepV2 v s')).run 48
        (PvsNP.StepV2Compose.entryV2 v s') = exit0 v s') ∧
    (stepDir 1 = 57 ∧ (phaseTM (stepV2Shift v s')).run 57
        (PvsNP.StepV2Compose.entryS v s') = exit1 v s') ∧
    (stepDir 2 = 71 ∧
      ShiftLeftV3TM.tapeΓ (PvsNP.StepV2ShiftL.shiftHomeL v s')
        = ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift v s')).run 57
            (PvsNP.StepV2Compose.entryS v s')) ∧
      (phaseTM (stepV2ShiftL v s')).run 14 (PvsNP.StepV2ShiftL.shiftHomeL v s')
        = exit2 v s') :=
  ⟨stepDir_run_zero v s' hv hs, stepDir_run_one v s' hv hs,
    (stepDir_run_two v s' hv hs).1, (stepDir_run_two v s' hv hs).2.2.1,
    (stepDir_run_two v s' hv hs).2.2.2⟩

/-! ## 5. 出口对照：能统一到带面层（不统一 `Cfg`） -/

/-- d=0 出口带面（展开）。 -/
theorem exit_tape_0 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ (exit0 v s')
      = some V3Sym.start :: some V3Sym.hd ::
          (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ PvsNP.StepV2Shift.exitTail s') := by
  obtain ⟨hl, hh, hr⟩ := exit0_shape v s' hv hs
  simp [ShiftRightV3TM.tapeΓ, hl, hh, hr]

/-- d=1 出口带面（展开）：`hd` 已越过整格，落在 `sep` 之后。 -/
theorem exit_tape_1 (v s' : ℕ) :
    ShiftRightV3TM.tapeΓ (exit1 v s')
      = some V3Sym.start :: some (V3Sym.b v) :: some V3Sym.sep ::
          some V3Sym.hd :: PvsNP.StepV2Shift.exitTail s' := by
  simp [exit1, ShiftRightV3TM.tapeΓ]

/-- d=2 出口带面（展开）：与 d=0 同一形态（`hd` 在整格左侧）。 -/
theorem exit_tape_2 (v s' : ℕ) :
    ShiftLeftV3TM.tapeΓ (exit2 v s')
      = some V3Sym.start :: some V3Sym.hd ::
          (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ PvsNP.StepV2ShiftL.exitTailL s') := by
  simp [exit2, ShiftLeftV3TM.tapeΓ]

/-- **d=0 与 d=2 出口逐字同带**（两个 `emb` 都是 `List.map some`，尾部同为 `[endCfg, b s', sep, endSt]`）。 -/
theorem exit_tape_zero_eq_two (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ (exit0 v s') = ShiftLeftV3TM.tapeΓ (exit2 v s') := by
  rw [exit_tape_0 v s' hv hs, exit_tape_2]
  simp [PvsNP.StepV2Shift.exitTail, PvsNP.StepV2ShiftL.exitTailL,
    ShiftRightV3TM.emb, ShiftLeftV3TM.emb]

/-- 出口公共投影：带面 + 「在 home 相位」标志（`Cfg` 头/左带切分不进此层）。 -/
structure ExitView where
  tape : List (Option V3Sym)
  homed : Bool
  deriving DecidableEq, Repr

/-- 三条腿的 `ExitView`：`homed` 全真（都被相位逻辑吞进 `next` 相位）。 -/
def view0 (v s' : ℕ) : ExitView := ⟨ShiftRightV3TM.tapeΓ (exit0 v s'), true⟩

def view1 (v s' : ℕ) : ExitView := ⟨ShiftRightV3TM.tapeΓ (exit1 v s'), true⟩

def view2 (v s' : ℕ) : ExitView := ⟨ShiftLeftV3TM.tapeΓ (exit2 v s'), true⟩

/-- 统一层的实际内容：d=0 与 d=2 的 `ExitView` 逐字相等；d=1 只差带面（头挪一格）。 -/
theorem view0_eq_view2 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    view0 v s' = view2 v s' := by
  simp [view0, view2, exit_tape_zero_eq_two v s' hv hs]

/-! ## 6. `decide` 小测：三条腿各一次 + 分派三次 -/

example : (phaseTM (stepV2 1 1)).run 48 (PvsNP.StepV2Compose.entryV2 1 1) = exit0 1 1 := by
  decide

example : (phaseTM (stepV2Shift 1 1)).run 57 (PvsNP.StepV2Compose.entryS 1 1) = exit1 1 1 := by
  decide

example :
    (phaseTM (stepV2ShiftL 1 1)).run 14 (PvsNP.StepV2ShiftL.shiftHomeL 1 1) = exit2 1 1 := by
  decide

example : stepDir 0 = 48 ∧ stepDir 1 = 57 ∧ stepDir 2 = 71 := by decide

example : view0 1 1 = view2 1 1 := view0_eq_view2 1 1 (by decide) (by decide)

/-! ## 7. 公理表 -/

#print axioms run48_eq_exit0
#print axioms exit0_state
#print axioms exit0_shape
#print axioms seam57_tape
#print axioms seg2_tape_glue
#print axioms stepDir_run
#print axioms exit_tape_zero_eq_two
#print axioms view0_eq_view2

end StepDispatch
end PvsNP
