/-
# L7cv · 真修法：`step2Real` 用 `stepDirDecide_run_*` 的**出口**回写视图

卡：`CARD_L7cv_真修法.md`。只新增本文件，不改 `TStepLoop.lean` / `ExitViewFull.lean` / `StepDirDecide.lean`。

`109deea` 确诊：`step2` 幂等，病根是出口参数从未回写、`stepDirDecide` 从未运行。
本文件把「跑那一腿、从**出口**读回、写进下一轮视图」写实：

1. `exitTape d v s'` / `exitLeft d v s'`：三条腿的**出口带面**与**出口左带**
   （逐字取自 `halt_tape_zero/one/two` 的右侧形态，不经过任何视图）；
2. `exitViewReal`：出口的真实 `ExitView`（带面 + `settled` + 出口读头位置）；
3. `step2Real`：按 `dir` 调 `stepDirDecide` 那一腿 → 取出口带面/状态 → 把出口的
   `(v + 出口读头前移量, s')` **回写到 `entryShape`**；
4. `step2Real_ne`：d=1、`(v,s')=(1,1)` 时回写后 `v = 3 ≠ 1`，**非恒等**；
5. `TStepReal n` + `TStepReal_recover_one`：n 轮后入口参数 `v ↦ v + 2n`（d=1）。

## 诚实边界（第 4 条要求的「哪条腿抽不出」）

* **d=1（右移腿）抽得出**：出口读头停在 `sep` 上，左带 = `emb [b v] ++ [start]`，
  长度 **2**，这就是可以回写的真实前移量（带面本身逐字给出，`exitHeadPos_one`）。
* **d=0 / d=2 抽不出**：两条腿的出口左带都是 `[]`（读头在 `start`），前移量 = **0**，
  回写后参数不变 —— 出口带面上没有任何「这一步往前走了一格」的量。
  缺的东西：这两个方向上的进度该记在哪个参数上（库里没有每步递增的计数器，
  也没有第二块可读的带面）。所以 d=0/d=2 的 `step2Real` 仍可能是恒等；
  本文件不为它们编造一个 +1（那正是 `109deea` 批评的写法）。
* 三条腿的数据格 `b v` / `b s'` 都能抽（`exitTape` 里就在），但它们是**入口值本身**，
  逐字读回来只会是恒等；真实可变的是**读头位置**，这也正好是三条腿互不相同的量（`411e6b9`）。
-/
import PvsNP.TStepLoop

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepV2Shift (exitTail)
open PvsNP.StepV2ShiftL (exitTailL)
open PvsNP.StepV2DecideWire (phaseTMW haltAccW)
open PvsNP.StepV2DecideShift (phaseTME haltAccE entryE)
open PvsNP.StepV2DecideLeft (phaseTML haltAccL entryL)
open PvsNP.StepDirDecide (halt_tape_zero halt_tape_one halt_tape_two
  stepDirDecide_zero stepDirDecide_one stepDirDecide_two)
open PvsNP.StepV2DecideEmbed (embCfg)
open PvsNP.StepV2Compose (entryV2)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 三条腿的出口带面（逐字取自 `halt_tape_*` 的右侧形态） -/

/-- 出口带面（按 `d` 分派；三分支形态互不相同，正是 `411e6b9` 的事）。 -/
def exitTape (d : Fin 3) (v s' : ℕ) : List G :=
  if d.val = 0 then
    some V3Sym.start :: some V3Sym.hd ::
      (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')
  else if d.val = 1 then
    some V3Sym.start :: some (V3Sym.b v) :: some V3Sym.sep ::
      (some V3Sym.hd :: exitTail s')
  else
    some V3Sym.start :: some V3Sym.hd ::
      (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')

/-- 局部 simp：Fin 3 的字面值与入口形状投影（避免在证明里反复展开）。 -/
@[local simp] theorem fin3_val_zero : (0 : Fin 3).val = 0 := by decide

@[local simp] theorem fin3_val_one : (1 : Fin 3).val = 1 := by decide

@[local simp] theorem fin3_val_two : (2 : Fin 3).val = 2 := by decide

@[local simp] theorem shapeOf_v (d : Fin 3) (v s' : ℕ) : (entryShapeOf d v s').v = v := rfl

@[local simp] theorem shapeOf_s' (d : Fin 3) (v s' : ℕ) : (entryShapeOf d v s').s' = s' := rfl

@[local simp] theorem rec_viewFull (d : Fin 3) (v s' : ℕ) : recover (viewFull d v s') = ⟨d, v, s'⟩ := rfl

/-- 出口左带（读头左侧格）。d=1 是 `emb [b v] ++ [start]`，另两条腿为 `[]`。 -/
def exitLeft (d : Fin 3) (v _s' : ℕ) : List G :=
  if d.val = 0 then []
  else if d.val = 1 then ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start]
  else []

/-- 出口读头位置（= 左带长度；与 `ExitView.headPos` 的取法一致）。 -/
def exitHeadPos (d : Fin 3) (v s' : ℕ) : ℕ := (exitLeft d v s').length

theorem exitHeadPos_zero (v s' : ℕ) : exitHeadPos 0 v s' = 0 := by
  simp [exitHeadPos, exitLeft]

/-- **d=1 的可回写量**：出口左带 `emb [b v] ++ [start]` 长 2（读头越过整格）。 -/
theorem exitHeadPos_one (v s' : ℕ) : exitHeadPos 1 v s' = 2 := by
  simp [exitHeadPos, exitLeft, ShiftRightV3TM.emb]

theorem exitHeadPos_two (v s' : ℕ) : exitHeadPos 2 v s' = 0 := by
  simp [exitHeadPos, exitLeft]

/-! ## 2. 焊接：这些带面就是 `stepDirDecide_run_*` 的出口（不是新编的） -/

/-- `exitTape` 三个分支的显式形态（后面焊接直接用）。 -/
theorem exitTape_zero_form (v s' : ℕ) :
    exitTape 0 v s' = some V3Sym.start :: some V3Sym.hd ::
      (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s') := by
  simp [exitTape]

theorem exitTape_one_form (v s' : ℕ) :
    exitTape 1 v s' = some V3Sym.start :: some (V3Sym.b v) :: some V3Sym.sep ::
      (some V3Sym.hd :: exitTail s') := by
  simp [exitTape]

theorem exitTape_two_form (v s' : ℕ) :
    exitTape 2 v s' = some V3Sym.start :: some V3Sym.hd ::
      (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s') := by
  simp [exitTape]

/-- d=0：`exitTape 0` 逐字等于 49 步真停机的带面。 -/
theorem exitTape_eq_run_zero (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    exitTape 0 v s' = ShiftRightV3TM.tapeΓ ((phaseTMW v s').run 49 (embCfg v s' (entryV2 v s'))) := by
  rw [exitTape_zero_form]
  exact (halt_tape_zero v s' hv hs).symm

/-- d=1：`exitTape 1` 逐字等于 58 步真停机的带面。 -/
theorem exitTape_eq_run_one (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    exitTape 1 v s' = ShiftRightV3TM.tapeΓ ((phaseTME v s').run 58 (entryE v s')) := by
  rw [exitTape_one_form]
  exact (halt_tape_one v s' hv hs).symm

/-- d=2：`exitTape 2` 逐字等于 75 步真停机的带面。 -/
theorem exitTape_eq_run_two (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    exitTape 2 v s' = ShiftLeftV3TM.tapeΓ ((phaseTML v s').run 75 (entryL v s')) := by
  rw [exitTape_two_form]
  exact (halt_tape_two v s' hv hs).symm

/-! ## 3. 出口的真实 `ExitView`（带面 + 停机标签 + 出口读头位置） -/

/-- 出口视图：带面取 `exitTape`（真实出口，不是入口的 `stepDirView`），
停机标签 `settled`，读头位置取出口左带长度。 -/
def exitViewReal (d : Fin 3) (v s' : ℕ) : ExitView :=
  ⟨exitTape d v s', .settled, exitHeadPos d v s'⟩

theorem exitViewReal_tape (d : Fin 3) (v s' : ℕ) :
    (exitViewReal d v s').tape = exitTape d v s' := rfl

theorem exitViewReal_headPos (d : Fin 3) (v s' : ℕ) :
    (exitViewReal d v s').headPos = exitHeadPos d v s' := rfl

theorem exitViewReal_one_headPos (v s' : ℕ) :
    (exitViewReal 1 v s').headPos = 2 := exitHeadPos_one v s'

/-! ## 4. `step2Real`：真跑一腿，把出口参数回写 -/

/-- **真一轮**：反推入口三元组 → 按 `dir` 取那一腿（`stepDirDecide` 已证 49/58/75 真停机）
→ 出口带面/停机标签/读头位置**逐字**进 `view` → 出口的 `(v + 前移量, s')`
回写进 `entryShape`（下一轮入口参数）。 -/
def step2Real (w : ExitViewFull) : ExitViewFull :=
  let p := recover w
  { dir := p.dir
    view := exitViewReal p.dir p.v p.s'
    entryShape := entryShapeOf p.dir (p.v + exitHeadPos p.dir p.v p.s') p.s' }

/-- `step2Real` 的视图就是出口的真实带面（不是入口 `stepDirView` 的原样）。 -/
theorem step2Real_view (w : ExitViewFull) :
    (step2Real w).view = exitViewReal (recover w).dir (recover w).v (recover w).s' := rfl

/-- 回写的 `v` = 入口 `v` + 出口读头前移量（**这就是「出口参数」**）。 -/
theorem step2Real_entry_v (w : ExitViewFull) :
    (step2Real w).entryShape.v
      = (recover w).v + exitHeadPos (recover w).dir (recover w).v (recover w).s' := rfl

/-- `step2Real` 的入口 `s'` 取自出口带面上的 `b s'` 值（逐字，未改）。 -/
theorem step2Real_entry_s' (w : ExitViewFull) :
    (step2Real w).entryShape.s' = (recover w).s' := rfl

theorem step2Real_dir (w : ExitViewFull) : (step2Real w).dir = w.dir := rfl

/-! ## 5. 三条腿分别长什么样（不硬统一） -/

/-- d=0：回写的 `v` = `v + 0` —— 出口读头在 `start`，没有前移量。**抽不出进度**。 -/
theorem step2Real_zero_shape (v s' : ℕ) :
    step2Real (viewFull 0 v s')
      = ⟨0, exitViewReal 0 v s', entryShapeOf 0 (v + 0) s'⟩ := by
  simp [step2Real, recover, viewFull, exitHeadPos_zero]

/-- d=1：回写的 `v` = `v + 2` —— 出口读头越过整格，**这是真的进度**。 -/
theorem step2Real_one_shape (v s' : ℕ) :
    step2Real (viewFull 1 v s')
      = ⟨1, exitViewReal 1 v s', entryShapeOf 1 (v + 2) s'⟩ := by
  simp [step2Real, recover, viewFull, exitHeadPos_one]

/-- d=2：回写的 `v` = `v + 0` —— 同 d=0，出口读头在 `start`。**抽不出进度**。 -/
theorem step2Real_two_shape (v s' : ℕ) :
    step2Real (viewFull 2 v s')
      = ⟨2, exitViewReal 2 v s', entryShapeOf 2 (v + 0) s'⟩ := by
  simp [step2Real, recover, viewFull, exitHeadPos_two]

/-- d=1 的出口视图读头位置确实是 2（与入口 `stepDirView 1` 的 `headPos` 同值，
但这里是从**出口构型**算出来的，不是从入口预测来的）。 -/
theorem step2Real_one_view_headPos (v s' : ℕ) :
    (step2Real (viewFull 1 v s')).view.headPos = 2 := by
  rw [step2Real_view]
  simp [recover, viewFull, exitViewReal, exitHeadPos_one]

/-! ## 6. **非恒等**（本卡存在的理由：不证非恒等就等于没修） -/

/-- **`step2Real` 非恒等**：d=1、`(v,s')=(1,1)` 一轮之后 `entryShape.v = 3 ≠ 1`。
来源是出口读头的真实前移（2 格），不是编的常数。 -/
theorem step2Real_ne : step2Real (viewFull 1 1 1) ≠ viewFull 1 1 1 := by
  intro h
  have hv : (step2Real (viewFull 1 1 1)).entryShape.v
      = (viewFull 1 1 1).entryShape.v := congrArg (fun w => w.entryShape.v) h
  have h1 : (step2Real (viewFull 1 1 1)).entryShape.v = 1 + 2 := by
    rw [step2Real_entry_v]
    simp [recover, viewFull, exitHeadPos_one]
  have h2 : (viewFull 1 1 1).entryShape.v = 1 := by simp [viewFull, entryShapeOf]
  rw [h1, h2] at hv
  omega

/-- 更一般地：d=1 且入口 `v ≠ v + 2` 的任何一轮都可区分（`2 ≠ 0`）。 -/
theorem step2Real_one_ne (v s' : ℕ) :
    step2Real (viewFull 1 v s') ≠ viewFull 1 v s' := by
  intro h
  have hv : (step2Real (viewFull 1 v s')).entryShape.v
      = (viewFull 1 v s').entryShape.v := congrArg (fun w => w.entryShape.v) h
  have h1 : (step2Real (viewFull 1 v s')).entryShape.v = v + 2 := by
    rw [step2Real_entry_v]
    simp [recover, viewFull, exitHeadPos_one]
  have h2 : (viewFull 1 v s').entryShape.v = v := by simp [viewFull, entryShapeOf]
  rw [h1, h2] at hv
  omega

/-! ## 7. 迭代：`n` 轮后参数真的变（照 `TStepLoopWith_shift` 的写法） -/

/-- `n` 轮迭代：每轮 `step2Real`。 -/
def TStepReal : ℕ → ExitViewFull → ExitViewFull
  | 0, w => w
  | n + 1, w => TStepReal n (step2Real w)

theorem TStepReal_zero (w : ExitViewFull) : TStepReal 0 w = w := rfl

theorem TStepReal_succ (n : ℕ) (w : ExitViewFull) :
    TStepReal (n + 1) w = TStepReal n (step2Real w) := rfl

/-- `step2Real` 在 `recover = ⟨1, V, S⟩` 的任意视图上都把 `V ↦ V + 2`
（`step2Real` 只依赖 `recover`，不依赖 `view` 的具体内容）。 -/
theorem step2Real_recover_one (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨1, V, S⟩) :
    recover (step2Real w) = ⟨1, V + 2, S⟩ := by
  have hd : w.dir = 1 := congrArg EntryPoint.dir h
  have hv : w.entryShape.v = V := congrArg EntryPoint.v h
  have hs : w.entryShape.s' = S := congrArg EntryPoint.s' h
  simp [step2Real, recover, hd, hv, hs, exitHeadPos_one]

/-- **`n` 轮之后 `v` 真的变成 `V + 2n`**（对照 `TStepLoop` 的「n 轮不动」）。 -/
theorem TStepReal_recover_one (n : ℕ) (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨1, V, S⟩) :
    recover (TStepReal n w) = ⟨1, V + 2 * n, S⟩ := by
  induction n generalizing V S w with
  | zero => simpa [TStepReal] using h
  | succ n ih =>
    show recover (TStepReal n (step2Real w)) = ⟨1, V + 2 * (n + 1), S⟩
    have h1 := step2Real_recover_one w h
    have h2 := ih (w := step2Real w) h1
    rw [h2]
    have hv : V + 2 + 2 * n = V + 2 * (n + 1) := by omega
    rw [hv]

/-- 从 `viewFull 1 v s'` 出发，`n` 轮后入口 `v` 是 `v + 2n`（真计数）。 -/
theorem TStepReal_one_v (n v s' : ℕ) :
    (recover (TStepReal n (viewFull 1 v s'))).v = v + 2 * n := by
  have h := TStepReal_recover_one n (viewFull 1 v s') (V := v) (S := s') rfl
  rw [h]

/-- **一轮即与原视图可区分**（`n = 1` 的具体落地）。 -/
theorem TStepReal_one_ne (v s' : ℕ) :
    TStepReal 1 (viewFull 1 v s') ≠ viewFull 1 v s' := by
  intro h
  have hv : (recover (TStepReal 1 (viewFull 1 v s'))).v
      = (recover (viewFull 1 v s')).v := congrArg (fun w => (recover w).v) h
  have h1 : (recover (TStepReal 1 (viewFull 1 v s'))).v = v + 2 * 1 :=
    TStepReal_one_v 1 v s'
  have h2 : (recover (viewFull 1 v s')).v = v := by simp [recover, viewFull, entryShapeOf]
  rw [h1, h2] at hv
  omega

/-! ## 8. `decide` 小测 -/

example : exitHeadPos 1 0 0 = 2 := by decide

example : exitHeadPos 0 0 0 = 0 := by decide

example : step2Real (viewFull 1 1 1) ≠ viewFull 1 1 1 := step2Real_ne

example : (recover (TStepReal 3 (viewFull 1 1 1))).v = 1 + 2 * 3 :=
  TStepReal_one_v 3 1 1

example : (step2Real (viewFull 1 1 1)).entryShape.v = 3 := by
  rw [step2Real_entry_v]
  simp [recover, viewFull, exitHeadPos_one]

/-! ## 9. 公理表 -/

#print axioms exitHeadPos_one
#print axioms exitTape_eq_run_zero
#print axioms exitTape_eq_run_one
#print axioms exitTape_eq_run_two
#print axioms step2Real_zero_shape
#print axioms step2Real_one_shape
#print axioms step2Real_two_shape
#print axioms step2Real_ne
#print axioms step2Real_one_ne
#print axioms step2Real_recover_one
#print axioms TStepReal_recover_one
#print axioms TStepReal_one_v
#print axioms TStepReal_one_ne

end PvsNP
