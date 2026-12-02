/-
# L7ch · `ExitView`：三方向的统一出口层　卡：`CARD_L7ch_ExitView层.md`

三条腿（`stepDir` 的 48 / 57 / 71）在 `Cfg` 层不能统一（状态类型 `St (…)` 互不相同），
上一线给出的最小公共层是「带面 + 停机相位标签」（`PvsNP.StepDispatch.ExitView`，只有
`tape` + `homed : Bool`）。本文件把它做成正式层，补上**读头相对位置**，并把三条腿的出口
各映进来：

| d | 步数 | 出口 `Cfg` 形态 | `ExitView` |
|---|---|---|---|
| 0 | 48 | `left=[]`、读头 `start`、`hd·b v·sep·E` | `tape` 见 `toView0`、`headPos=0` |
| 1 | 57 | `left=b v·start`、读头 `sep`、`hd·E` | `tape` 见 `toView1`、`headPos=2` |
| 2 | 71 | `left=[]`、读头 `start`、`hd·b v·sep·E` | 与 d=0 逐字相同（`view0_eq_view2`） |

关键事实（沿 `StepDispatch.exit_tape_zero_eq_two`）：
* d=0 与 d=2 出口 `ExitView` **完全相等**；
* d=1 是 d=0 的「挪一格」像（`hd` 越过整格 `b v · sep`，读头 `start → sep`）。
-/
import PvsNP.StepDispatch

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 出口公共层 -/

/-- 停机相位标签：三条腿跑完后统一记为「已归位」。
（d=0 的机器内部相位是 `rew5`、d=1/d=2 内部是 `phShift`——细相位类型互不相同、
无法共享，这正是 `Cfg` 层不能统一成谓词的原因；统一层只保留「已停机归位」这一个标签。） -/
inductive HaltPhase where
  | settled
  deriving DecidableEq, Repr

/-- 出口公共层：整条带面（`tapeΓ`，含读头格）+ 停机相位标签 + 读头相对位置（左侧格数）。
三条腿的差异只剩 `tape` 与 `headPos` 两处，不多不少。 -/
structure ExitView where
  tape : List (Option V3Sym)
  haltLabel : HaltPhase
  headPos : ℕ
  deriving DecidableEq, Repr

/-! ## 2. 三条腿各映到 `ExitView` -/

/-- d=0（48 步，原地归位）出口 → `ExitView`。 -/
def toView0 (v s' : ℕ) : ExitView :=
  ⟨ShiftRightV3TM.tapeΓ (StepDispatch.exit0 v s'), .settled,
    (StepDispatch.exit0 v s').left.length⟩

/-- d=1（57 步，右挪一格）出口 → `ExitView`。 -/
def toView1 (v s' : ℕ) : ExitView :=
  ⟨ShiftRightV3TM.tapeΓ (StepDispatch.exit1 v s'), .settled,
    (StepDispatch.exit1 v s').left.length⟩

/-- d=2（71 步，左挪一格后原地归位）出口 → `ExitView`。 -/
def toView2 (v s' : ℕ) : ExitView :=
  ⟨ShiftLeftV3TM.tapeΓ (StepDispatch.exit2 v s'), .settled,
    (StepDispatch.exit2 v s').left.length⟩

/-! ## 3. d=0 与 d=2：同一个 `ExitView` -/

/-- **统一层的第一半**：d=0 与 d=2 的出口 `ExitView` 逐字相等
（带面已有 `exit_tape_zero_eq_two`，读头位置两侧都是 0）。 -/
theorem view0_eq_view2 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    toView0 v s' = toView2 v s' := by
  have ht := StepDispatch.exit_tape_zero_eq_two v s' hv hs
  have hl : (StepDispatch.exit0 v s').left = [] :=
    (StepDispatch.exit0_shape v s' hv hs).1
  have hl2 : (StepDispatch.exit2 v s').left = [] := rfl
  unfold toView0 toView2
  rw [ht, hl, hl2]

/-! ## 4. d=1：d=0 的「挪一格」像 -/

/-- 「挪一格」的像：`hd` 越过整格 `b v · sep`
（`start · hd · b v · sep · E ↦ start · b v · sep · hd · E`），读头相对位置 `+2`，
标签不变。这是 d=1 相对 d=0 的差异形态。 -/
def shiftView (v : ℕ) (w : ExitView) : ExitView :=
  ⟨some V3Sym.start :: some (V3Sym.b v) :: some V3Sym.sep :: some V3Sym.hd ::
      w.tape.drop 4, w.haltLabel, w.headPos + 2⟩

/-- **统一层的第二半**：d=1 的出口 `ExitView` 恰是 d=0 出口挪一格后的像。 -/
theorem view1_eq_view0_shifted (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    toView1 v s' = shiftView v (toView0 v s') := by
  have ht0 := StepDispatch.exit_tape_0 v s' hv hs
  have hl : (StepDispatch.exit0 v s').left = [] :=
    (StepDispatch.exit0_shape v s' hv hs).1
  have hl1 : (StepDispatch.exit1 v s').left.length = 2 := rfl
  unfold toView1 toView0 shiftView
  dsimp only
  rw [StepDispatch.exit_tape_1, ht0, hl, hl1]
  rfl

/-! ## 5. `stepDir` 跑完后落哪个 `ExitView`（三分支） -/

/-- `stepDir` 的分派结果对应的出口 `ExitView`：`0 → toView0`、`1 → toView1`、`2 → toView2`。 -/
def stepDirView (d : Fin 3) (v s' : ℕ) : ExitView :=
  if d.val = 0 then toView0 v s'
  else if d.val = 1 then toView1 v s'
  else toView2 v s'

theorem stepDirView_zero (v s' : ℕ) : stepDirView 0 v s' = toView0 v s' := rfl

theorem stepDirView_one (v s' : ℕ) : stepDirView 1 v s' = toView1 v s' := rfl

theorem stepDirView_two (v s' : ℕ) : stepDirView 2 v s' = toView2 v s' := rfl

/-- **三方向统一出口**：`d=0` 与 `d=2` 的 `ExitView` 相等；`d=1` 是挪一格的像。 -/
theorem stepDirView_cases (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    stepDirView 0 v s' = stepDirView 2 v s' ∧
    stepDirView 1 v s' = shiftView v (stepDirView 0 v s') := by
  rw [stepDirView_zero, stepDirView_one, stepDirView_two]
  exact ⟨view0_eq_view2 v s' hv hs, view1_eq_view0_shifted v s' hv hs⟩

/-! ## 6. `decide` 小测 -/

example : toView0 1 1 = toView2 1 1 := view0_eq_view2 1 1 (by decide) (by decide)

example : stepDirView 0 1 1 = stepDirView 2 1 1 :=
  (stepDirView_cases 1 1 (by decide) (by decide)).1

example : stepDirView 1 1 1 = shiftView 1 (stepDirView 0 1 1) :=
  (stepDirView_cases 1 1 (by decide) (by decide)).2

/-! ## 7. 公理表 -/

#print axioms view0_eq_view2
#print axioms view1_eq_view0_shifted
#print axioms stepDirView_zero
#print axioms stepDirView_one
#print axioms stepDirView_two
#print axioms stepDirView_cases

end PvsNP
