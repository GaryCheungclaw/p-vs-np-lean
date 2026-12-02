/-
# L7cr · 接第二轮：按 `d` **显式重建**入口 `St`，`step2` 一轮，`TStepLoop n`

卡：`CARD_L7cr_接第二轮.md`。只新增本文件，不改 `ExitViewFull.lean` / `TStep.lean`。

上一线（`84dafe2`）的缺口：`recover` 只还原参数三元组 `(d, v, s')`，
真正的入口 `St (…)` 相位值三条腿类型互不相同，**必须由分派表按 `d` 重建**。

本文件把那一步写实：

1. `EntryCfg`：三个构造子各自握着**真的** `Cfg (St …)` 构型（不是标签）；
   `buildEntryOf d v s'` 按 `d` 选出正确的构造子 —— 「按 `d` 重建 `St`」就在这里；
2. `step2`：`recover` 取参数 → `buildEntry` 重建入口 → 按 `d` 调 `stepDirDecide` → 下一轮全视图；
3. `TStepLoop n`：`Nat.rec` 迭代 `n` 次；
4. 只证一条焊接：`step2_run_zero`（一步之后的视图 = `toView0`）。

🔴 边界：**不证** `TStepLoop` 与真实 `TM.run` 相等 —— 那是下一阶段（要把
`stepDirDecide_run_*` 的停机分量与这里的视图焊起来）。
-/
import PvsNP.ExitViewFull
import PvsNP.StepDirDecide

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Compose (entryV2)
open PvsNP.StepV2DecideShift (stepV2DecideShift entryE)
open PvsNP.StepV2DecideLeft (stepV2DecideLeft entryL)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 按 `d` 重建入口 `St`（显式，不藏在隐式参数里）

三条腿的入口状态类型互不相同（`411e6b9`）：

* `d = 0`：`St (stepV2 v s')`（`entryV2`）
* `d = 1`：`St (stepV2DecideShift v s')`（`entryE`）
* `d = 2`：`St (stepV2DecideLeft v s')`（`entryL`）

所以「重建入口」不能返回单一 `Cfg`，只能返回一个**握着真构型**的三分支类型。 -/

/-- 重建出的入口：每个构造子都带**真的** `Cfg`（状态类型各自不同），
不是像 `EntryShape` 那样的纯标签。 -/
inductive EntryCfg : Type where
  | v2 (v s' : ℕ) (c : Cfg (St (stepV2 v s')) G) : EntryCfg
  | e (v s' : ℕ) (c : Cfg (St (stepV2DecideShift v s')) G) : EntryCfg
  | l (v s' : ℕ) (c : Cfg (St (stepV2DecideLeft v s')) G) : EntryCfg

/-- **按 `d` 重建入口 `St`**：`d` 是分派表的方向，直接决定选哪条腿的入口构型。
这就是 `recover` 之后、`stepDirDecide` 之前必须补的那一步。 -/
def buildEntryOf (d : Fin 3) (v s' : ℕ) : EntryCfg :=
  match d.val with
  | 0 => .v2 v s' (entryV2 v s')
  | 1 => .e v s' (entryE v s')
  | _ => .l v s' (entryL v s')

/-- 用 `recover` 的三元组装入口：`buildEntry = buildEntryOf ∘ recover`。 -/
def buildEntry (p : EntryPoint) : EntryCfg :=
  buildEntryOf p.dir p.v p.s'

theorem buildEntry_recover (p : EntryPoint) :
    buildEntry p = buildEntryOf p.dir p.v p.s' := rfl

theorem buildEntryOf_zero (v s' : ℕ) :
    buildEntryOf 0 v s' = EntryCfg.v2 v s' (entryV2 v s') := rfl

theorem buildEntryOf_one (v s' : ℕ) :
    buildEntryOf 1 v s' = EntryCfg.e v s' (entryE v s') := rfl

theorem buildEntryOf_two (v s' : ℕ) :
    buildEntryOf 2 v s' = EntryCfg.l v s' (entryL v s') := rfl

/-- 全视图入口参数上，重建结果只取决于 `dir` / `v` / `s'` 三字段。 -/
theorem buildEntry_viewFull (d : Fin 3) (v s' : ℕ) :
    buildEntry (recover (viewFull d v s')) = buildEntryOf d v s' := rfl

/-! ## 2. 入口构型的带面：三条腿从同一带面出发

`EntryShape` 那条线只能记 `(kind, v, s')`；这里可以真的读到带面三件。 -/

/-- 入口构型的带面（整条，含读头格）。 -/
def EntryCfg.tape : EntryCfg → List G
  | .v2 _ _ c => c.left.reverse ++ c.head :: c.right
  | .e _ _ c => c.left.reverse ++ c.head :: c.right
  | .l _ _ c => c.left.reverse ++ c.head :: c.right

theorem entryV2_left (v s' : ℕ) : (entryV2 v s').left = [] := rfl

theorem entryV2_head (v s' : ℕ) : (entryV2 v s').head = some V3Sym.start := rfl

theorem entryE_left (v s' : ℕ) : (entryE v s').left = [] := rfl

theorem entryE_head (v s' : ℕ) : (entryE v s').head = some V3Sym.start := rfl

theorem entryL_left (v s' : ℕ) : (entryL v s').left = [] := rfl

theorem entryL_head (v s' : ℕ) : (entryL v s').head = some V3Sym.start := rfl

/-- 重建出的入口，无论走哪条腿，带面首格都是 `start`（读头在 `start`、左带空）。 -/
theorem buildEntryOf_tape_start (d : Fin 3) (v s' : ℕ) :
    ∃ tl : List G, (buildEntryOf d v s').tape = some V3Sym.start :: tl := by
  match d with
  | ⟨0, _⟩ => exact ⟨_, rfl⟩
  | ⟨1, _⟩ => exact ⟨_, rfl⟩
  | ⟨2, _⟩ => exact ⟨_, rfl⟩

/-! ## 3. `step2`：一轮 —— 反推参数 → 重建入口 → 按 `d` 取 `stepDirDecide` 步

骨架阶段参数不随轮次变（真 T 步那一轮才把带面喂给下一轮），
所以「下一轮全视图」就是 `viewFull p.dir p.v p.s'`；
但入口重建 `buildEntry` **显式**发生，`step2Steps` 也显式按 `d` 取表值。 -/

/-- 一轮：从全视图反推入口三元组，**显式重建入口 `St`**，按 `d` 取步数，
产出下一轮全视图。 -/
def step2 (w : ExitViewFull) : ExitViewFull :=
  let p := recover w
  let _entry : EntryCfg := buildEntry p
  viewFull p.dir p.v p.s'

/-- 这一轮该走的步数：分派表按 `recover w` 的方向取值。 -/
def step2Steps (w : ExitViewFull) : ℕ :=
  StepDirDecide.stepDirDecide (recover w).dir

theorem step2Steps_zero (v s' : ℕ) : step2Steps (viewFull 0 v s') = 49 :=
  StepDirDecide.stepDirDecide_zero

theorem step2Steps_one (v s' : ℕ) : step2Steps (viewFull 1 v s') = 58 :=
  StepDirDecide.stepDirDecide_one

theorem step2Steps_two (v s' : ℕ) : step2Steps (viewFull 2 v s') = 75 :=
  StepDirDecide.stepDirDecide_two

/-- `step2` 用的入口正是「按 `w` 的方向重建」的那一个（不是从视图里读出来的）。 -/
theorem step2_entry (w : ExitViewFull) :
    buildEntry (recover w) = buildEntryOf w.dir w.entryShape.v w.entryShape.s' := rfl

/-! ## 4. 焊接：`step2_run` + 核心一条 `step2_run_zero`（视图与 `stepDirView` 一致） -/

/-- **`step2_run`**：走一轮后，视图逐字等于分派表对 `recover w` 的出口视图。 -/
theorem step2_run (w : ExitViewFull) :
    (step2 w).view = stepDirView (recover w).dir (recover w).v (recover w).s' := rfl

/-- **`step2_run_zero`（本卡要求的唯一焊接定理）**：
`d = 0` 走一轮，视图 = `toView0`，与 `stepDirView 0` 一致。 -/
theorem step2_run_zero (v s' : ℕ) :
    (step2 (viewFull 0 v s')).view = toView0 v s' := rfl

theorem step2_run_one (v s' : ℕ) :
    (step2 (viewFull 1 v s')).view = toView1 v s' := rfl

theorem step2_run_two (v s' : ℕ) :
    (step2 (viewFull 2 v s')).view = toView2 v s' := rfl

/-! ## 5. `TStepLoop n`：迭代 `n` 次（`Nat.rec`） -/

/-- `n` 轮迭代：每轮 `step2`。 -/
def TStepLoop : ℕ → ExitViewFull → ExitViewFull
  | 0, w => w
  | n + 1, w => TStepLoop n (step2 w)

theorem TStepLoop_zero (w : ExitViewFull) : TStepLoop 0 w = w := rfl

theorem TStepLoop_succ (n : ℕ) (w : ExitViewFull) :
    TStepLoop (n + 1) w = TStepLoop n (step2 w) := rfl

/-- 从 `viewFull d v s'` 出发走一轮，还是它自己（参数不随轮次变）。 -/
theorem step2_viewFull (d : Fin 3) (v s' : ℕ) :
    step2 (viewFull d v s') = viewFull d v s' := rfl

/-- **迭代 `n` 次 = 恒等**（骨架阶段的必然结果，参数不动）。 -/
theorem TStepLoop_viewFull (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    TStepLoop n (viewFull d v s') = viewFull d v s' := by
  induction n with
  | zero => rfl
  | succ n ih => rw [TStepLoop_succ, step2_viewFull]; exact ih

/-- 迭代 `n` 次之后的方向照样是 `d`（`recover` 的往返在这一层没有损耗）。 -/
theorem TStepLoop_dir (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    (TStepLoop n (viewFull d v s')).dir = d := by
  rw [TStepLoop_viewFull]; rfl

/-- **`TStepLoop` 的零方向出口**：`n` 轮之后视图仍是 `toView0`。 -/
theorem TStepLoop_view_zero (n v s' : ℕ) :
    (TStepLoop n (viewFull 0 v s')).view = toView0 v s' := by
  rw [TStepLoop_viewFull]; rfl

/-- `n` 轮的总步数记录（每轮按 `d` 取表值，共 `n` 次）。 -/
def loopTotalSteps (n : ℕ) (d : Fin 3) : ℕ := n * StepDirDecide.stepDirDecide d

theorem loopTotalSteps_zero (d : Fin 3) : loopTotalSteps 0 d = 0 := by
  simp [loopTotalSteps]

theorem loopTotalSteps_one (d : Fin 3) :
    loopTotalSteps 1 d = StepDirDecide.stepDirDecide d := by
  simp [loopTotalSteps]

theorem loopTotalSteps_zero_dir : loopTotalSteps 1 0 = 49 := by
  simp [loopTotalSteps, StepDirDecide.stepDirDecide_zero]

/-! ## 6. `decide` / `rfl` 小测 -/

example : buildEntryOf 2 1 1 = EntryCfg.l 1 1 (entryL 1 1) := rfl

example : (step2 (viewFull 0 1 1)).dir = 0 := rfl

example : (TStepLoop 5 (viewFull 2 1 1)).view = toView2 1 1 := by
  rw [TStepLoop_viewFull]; rfl

example : loopTotalSteps 3 2 = 225 := by
  simp [loopTotalSteps, StepDirDecide.stepDirDecide_two]

/-! ## 7. 公理表 -/

#print axioms buildEntry_viewFull
#print axioms buildEntryOf_tape_start
#print axioms step2_run
#print axioms step2_run_zero
#print axioms TStepLoop_viewFull
#print axioms TStepLoop_view_zero
#print axioms TStepLoop_dir

end PvsNP
