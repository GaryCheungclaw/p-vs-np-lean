/-
# L7bl · 左向完整一步：48 + 9（翻带）+ 14 = 71 步

交接卡：`CARD_L7bl_左向完整一步.md`。本文件只新增，不改已有文件。

## 为什么不是单机 `run 71`

48 + 9 = 57 步结束时（`stepV2_shift_right_run`）读头在 `sep` 上、
`left = b v · start`；而左挪机 `go` 是**硬性**要求读头在 `start` 上
（`ShiftLeftV3TM.step_go_bad`：`a ≠ some start ⇒ bad`）。
相位机不能把读头拨回去，所以「一台机器跑 71 步」在现有零件下不存在。
实际口径：**71 = 57 + 14**（57 本身 = 48 + 9，右向那台内部已用两次
`TM.run_add` 拼好，见 `stepV2_shift_right_run`），中段以**带面逐字相等**
换机。下面是这条 71 步链的两段。

## 出口形态

`start · hd · b v · sep · E`——`hd` 在整格左侧（左移一格、读头回位）。
-/
import PvsNP.StepV2Compose
import PvsNP.StepV2ShiftL

namespace PvsNP
namespace StepV2ComposeL

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Shift
open PvsNP.StepV2ShiftL
open PvsNP.StepV2Compose
open PvsNP.StepFinal2

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 1. 中段换带：57 步出口带面 = 左向入口带面 -/

/-- **`shiftHomeL_tape_eq_57`**：右向机 57 步（48 + 9，`TM.run_add` 已拼好）
的出口带面与左向入口 `shiftHomeL` 的带面**逐字相等**——48+9 的落点与
左向「翻带后入口」是同一张带子（`hd` 已越过整格）。 -/
theorem shiftHomeL_tape_eq_57 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ (shiftHomeL v s')
      = ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')) := by
  rw [stepV2_shift_right_run v s' hv hs, shiftHomeL_tape]
  simp [ShiftRightV3TM.tapeΓ, ShiftLeftV3TM.emb, ShiftRightV3TM.emb, exitTail,
    exitTailL]

/-! ## 2. 71 步全链：57 换带 + 14 左移 -/

/-- **`stepV2_shift_left_run`（71 = 57 + 14，57 = 48 + 9）**：老入口起，
前 57 步（老系统 48 + 翻带 9）落左向入口带面，再 14 步左挪一格。
出口：`start · hd · b v · sep · E`。 -/
theorem stepV2_shift_left_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ (shiftHomeL v s')
        = ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')) ∧
      ShiftLeftV3TM.tapeΓ ((phaseTM (stepV2ShiftL v s')).run 14 (shiftHomeL v s'))
        = some V3Sym.start ::
            (some V3Sym.hd ::
              (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')) :=
  ⟨shiftHomeL_tape_eq_57 v s' hv hs, stepV2ShiftL_run_tape v s' hv hs⟩

/-- 步数口径：`71 = 57 + 14`，其中 `57 = 48 + 9`。 -/
theorem left_steps : (48 + 9) + 14 = 71 := by norm_num

/-- 只取末段状态（左挪机回位）：14 步后相位 `phShift`、子机 `start`。 -/
theorem stepV2_shift_left_run_state (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2ShiftL v s')).run 14 (shiftHomeL v s')).state
      = Sum.inr ⟨PhSL.phShift, ShiftLeftV3TM.tm.start⟩ := by
  rw [stepV2ShiftL_run v s' hv hs]

/-! ## 3. `decide` 小测 -/

/-- 小测：`v = s' = 1`，57 步出口带面 = 左向入口带面（逐字）。 -/
example :
    ShiftLeftV3TM.tapeΓ (shiftHomeL 1 1)
      = ShiftRightV3TM.tapeΓ ((phaseTM (stepV2Shift 1 1)).run 57 (entryS 1 1)) := by
  decide

/-- 小测：14 步后 `hd` 在整格左侧（=`start` 后第一枚就是 `hd`）。 -/
example :
    ShiftLeftV3TM.tapeΓ ((phaseTM (stepV2ShiftL 1 1)).run 14 (shiftHomeL 1 1))
      = some V3Sym.start ::
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b 1, V3Sym.sep] ++ exitTailL 1)) := by
  decide

/-! ## 4. 公理表 -/

#print axioms shiftHomeL_tape_eq_57
#print axioms stepV2_shift_left_run
#print axioms stepV2_shift_left_run_state

end StepV2ComposeL
end PvsNP
