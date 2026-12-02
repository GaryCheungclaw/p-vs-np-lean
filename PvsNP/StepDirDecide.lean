/-
# L7ci · 真分派表：`stepDirDecide`（49 / 58 / 75，全部真停机）

交接卡：`CARD_L7ci_真分派表.md`。只新增，不改已有文件。

## 旧数字作废

`StepDispatch.stepDir` 那套只算到「出口」（48 / 57 / 71，其中 71 = 57 + 14 是两腿带面拼）。
真停机要再接「挪头 → 回首页 → 左挪 → 接受」的相位链，今天三条独立订正：

| d | 真停机步数 | 上游定理 | 拆解 |
|---|---|---|---|
| 0 | **49** | `stepV2Decide_48_halt` | 48 + 1（`StepV2DecideEmbed`） |
| 1 | **58** | `stepV2DecideShift_run` | 48 + 9 + 1（`StepV2DecideShift`） |
| 2 | **75** | `stepV2DecideLeft_run` | 48 + 9 + 3 + 14 + 1（`StepV2DecideLeft`） |

75 不是 72：翻带腿走完读头停在 `sep`，而左挪机 `go` 要求在 `start`，
故补 3 步回首页腿（`RewindV3TM`）。

## 三条腿状态类型不同（`411e6b9` 已证）

`St (stepV2Wire v s')` / `St (stepV2DecideShift v s')` / `St (stepV2DecideLeft v s')`
互不相同，**三条停机等式只能并列，不能写成同一个谓词**。本文件照此拆成三个 helper，
再在某处合成一个并列的 `∧`，不试图统一 `Cfg`。

## 统一层：带面 + 停机标签（`ExitView` 那条线仍待 L7ch）

三条停机态的状态分量都是「接受标签」（`Sum.inl PhD.phAcc` 的同构像），
真正能逐字比较的只有带面 `tapeΓ`：本文件证 d=0 与 d=2 的**停机带面逐字相等**，
d=1 是「头挪一格」的像（`start·b v·sep·hd·E`），不与前两者相等。
把三条统一成一个 `ExitView`（halt 版）留 L7ch，本文件只落可证的那一半。
-/
import PvsNP.StepV2DecideEmbed
import PvsNP.StepV2DecideShift
import PvsNP.StepV2DecideLeft

namespace PvsNP
namespace StepDirDecide

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepV2DecideWire (phaseTMW haltAccW haltAccW_halted)
open PvsNP.StepV2DecideEmbed (embCfg stepV2Decide_48_halt)
open PvsNP.StepV2DecideShift (phaseTME entryE haltAccE haltAccE_halted stepV2DecideShift_run)
open PvsNP.StepV2DecideLeft (phaseTML entryL haltAccL haltAccL_halted stepV2DecideLeft_run)
open PvsNP.StepV2Compose (entryV2)
open PvsNP.StepV2Shift (exitTail)
open PvsNP.StepV2ShiftL (exitTailL)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

abbrev G : Type := Option V3Sym

/-! ## 1. 步数函数：按方向取值 -/

/-- 真分派：`d = 0 → 49`（原地）、`d = 1 → 58`（右移）、`d = 2 → 75`（左移）。 -/
def stepDirDecide (d : Fin 3) : ℕ :=
  if d.val = 0 then 49 else if d.val = 1 then 58 else 75

theorem stepDirDecide_zero : stepDirDecide 0 = 49 := by decide

theorem stepDirDecide_one : stepDirDecide 1 = 58 := by decide

theorem stepDirDecide_two : stepDirDecide 2 = 75 := by decide

/-- **`stepDirDecide_steps`**：按方向取值的步数表（三值并列）。 -/
theorem stepDirDecide_steps :
    stepDirDecide 0 = 49 ∧ stepDirDecide 1 = 58 ∧ stepDirDecide 2 = 75 :=
  ⟨stepDirDecide_zero, stepDirDecide_one, stepDirDecide_two⟩

/-! ## 2. 三条腿各自真停机（并列，类型不同不统一）

每条直接引用上游 `*_run` / `*_halt`，不重证 49 / 58 / 75。 -/

/-- d=0：49 步落 `haltAccW`（真停机接受构型；`stepV2Decide_48_halt` 逐字）。 -/
theorem stepDirDecide_run_zero (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDirDecide 0 = 49 ∧
    (phaseTMW v s').halted ((phaseTMW v s').run 49 (embCfg v s' (entryV2 v s'))) ∧
    (phaseTMW v s').run 49 (embCfg v s' (entryV2 v s'))
      = haltAccW v s' []
          (some V3Sym.hd ::
            (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s'))
          (some V3Sym.start) := by
  refine ⟨stepDirDecide_zero, ?_, stepV2Decide_48_halt v s' hv hs⟩
  rw [stepV2Decide_48_halt v s' hv hs]
  exact haltAccW_halted v s' [] _ (some V3Sym.start)

/-- d=1：58 步落 `haltAccE`（真停机；`stepV2DecideShift_run` 逐字）。 -/
theorem stepDirDecide_run_one (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDirDecide 1 = 58 ∧
    (phaseTME v s').halted ((phaseTME v s').run 58 (entryE v s')) ∧
    (phaseTME v s').run 58 (entryE v s')
      = haltAccE v s'
          (ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start])
          (some V3Sym.hd :: exitTail s') (some V3Sym.sep) := by
  refine ⟨stepDirDecide_one, ?_, stepV2DecideShift_run v s' hv hs⟩
  rw [stepV2DecideShift_run v s' hv hs]
  exact haltAccE_halted v s' _ _ (some V3Sym.sep)

/-- d=2：75 步落 `haltAccL`（真停机；`stepV2DecideLeft_run` 逐字）。 -/
theorem stepDirDecide_run_two (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDirDecide 2 = 75 ∧
    (phaseTML v s').halted ((phaseTML v s').run 75 (entryL v s')) ∧
    (phaseTML v s').run 75 (entryL v s')
      = haltAccL v s' []
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s'))
          (some V3Sym.start) := by
  refine ⟨stepDirDecide_two, ?_, stepV2DecideLeft_run v s' hv hs⟩
  rw [stepV2DecideLeft_run v s' hv hs]
  exact haltAccL_halted v s' [] _ (some V3Sym.start)

/-- **`stepDirDecide_run`**：三方向「真停机」并列成一句（**不是同一个谓词**；
统一层见第 3 节）。每条：步数对、落点确实 `halted`、落点构型逐字给出。 -/
theorem stepDirDecide_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (stepDirDecide 0 = 49 ∧
      (phaseTMW v s').halted ((phaseTMW v s').run 49 (embCfg v s' (entryV2 v s'))) ∧
      (phaseTMW v s').run 49 (embCfg v s' (entryV2 v s'))
        = haltAccW v s' []
            (some V3Sym.hd ::
              (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s'))
            (some V3Sym.start)) ∧
    (stepDirDecide 1 = 58 ∧
      (phaseTME v s').halted ((phaseTME v s').run 58 (entryE v s')) ∧
      (phaseTME v s').run 58 (entryE v s')
        = haltAccE v s'
            (ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start])
            (some V3Sym.hd :: exitTail s') (some V3Sym.sep)) ∧
    (stepDirDecide 2 = 75 ∧
      (phaseTML v s').halted ((phaseTML v s').run 75 (entryL v s')) ∧
      (phaseTML v s').run 75 (entryL v s')
        = haltAccL v s' []
            (some V3Sym.hd ::
              (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s'))
            (some V3Sym.start)) :=
  ⟨stepDirDecide_run_zero v s' hv hs,
   stepDirDecide_run_one v s' hv hs,
   stepDirDecide_run_two v s' hv hs⟩

/-! ## 3. 出口在「统一层」上的关系

`Cfg` 层不可统一（三状态类型不同，`411e6b9`）。可比较的最小层是**带面 `tapeΓ`**：
d=0 与 d=2 停机带面逐字相等（下面 `halt_tape_zero_eq_two`），d=1 是「头挪一格」的像。
把三条统一成一个 halt 版 `ExitView` 待 L7ch；本文件不新造统一谓词。 -/

/-- d=0 停机带面（展开）：`start · hd · (b v · sep) · E`。 -/
theorem halt_tape_zero (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ ((phaseTMW v s').run 49 (embCfg v s' (entryV2 v s')))
      = some V3Sym.start :: some V3Sym.hd ::
          (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s') := by
  rw [stepV2Decide_48_halt v s' hv hs]
  simp [haltAccW, ShiftRightV3TM.tapeΓ]

/-- d=2 停机带面（展开）：`start · hd · (b v · sep) · E`（与 d=0 同形）。 -/
theorem halt_tape_two (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ ((phaseTML v s').run 75 (entryL v s'))
      = some V3Sym.start :: some V3Sym.hd ::
          (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s') := by
  rw [stepV2DecideLeft_run v s' hv hs]
  simp [haltAccL, ShiftLeftV3TM.tapeΓ]

/-- **d=0 与 d=2 停机带面逐字相等**（两个 `emb` 都是 `List.map some`，尾同为
`[endCfg, b s', sep, endSt]`）。这是「统一层」在本方向对上能拿到的全部。 -/
theorem halt_tape_zero_eq_two (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ ((phaseTMW v s').run 49 (embCfg v s' (entryV2 v s')))
      = ShiftLeftV3TM.tapeΓ ((phaseTML v s').run 75 (entryL v s')) := by
  rw [halt_tape_zero v s' hv hs, halt_tape_two v s' hv hs]
  simp [PvsNP.StepV2Shift.exitTail, PvsNP.StepV2ShiftL.exitTailL,
    ShiftRightV3TM.emb, ShiftLeftV3TM.emb]

/-- d=1 停机带面（展开）：`start · b v · sep · hd · E`（头右挪一格，不与 d=0/d=2 相等）。 -/
theorem halt_tape_one (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ ((phaseTME v s').run 58 (entryE v s'))
      = some V3Sym.start :: some (V3Sym.b v) :: some V3Sym.sep ::
          (some V3Sym.hd :: exitTail s') := by
  rw [stepV2DecideShift_run v s' hv hs]
  simp [haltAccE, ShiftRightV3TM.tapeΓ]

/-! ## 4. `decide` 小测：分派表 + 三腿各一次 -/

example : stepDirDecide 0 = 49 ∧ stepDirDecide 1 = 58 ∧ stepDirDecide 2 = 75 := by decide

example : (phaseTMW 1 1).run 49 (embCfg 1 1 (entryV2 1 1))
    = haltAccW 1 1 []
        (some V3Sym.hd ::
          (ShiftRightV3TM.emb [V3Sym.b 1, V3Sym.sep] ++ exitTail 1))
        (some V3Sym.start) :=
  stepV2Decide_48_halt 1 1 (by decide) (by decide)

example : (phaseTME 1 1).run 58 (entryE 1 1)
    = haltAccE 1 1
        (ShiftRightV3TM.emb [V3Sym.b 1] ++ [some V3Sym.start])
        (some V3Sym.hd :: exitTail 1) (some V3Sym.sep) :=
  stepV2DecideShift_run 1 1 (by decide) (by decide)

example : (phaseTML 1 1).run 75 (entryL 1 1)
    = haltAccL 1 1 []
        (some V3Sym.hd ::
          (ShiftLeftV3TM.emb [V3Sym.b 1, V3Sym.sep] ++ exitTailL 1))
        (some V3Sym.start) :=
  stepV2DecideLeft_run 1 1 (by decide) (by decide)

/-! ## 5. 公理表 -/

#print axioms stepDirDecide_steps
#print axioms stepDirDecide_run
#print axioms halt_tape_zero_eq_two
#print axioms halt_tape_one

end StepDirDecide
end PvsNP
