/-
# L7co · `ExitViewFull`：补「方向 + 入口形状」，三者可分、入口可反推

卡：`CARD_L7co_保信息视图.md`。只新增本文件，不改 `ExitView.lean` / `TStep.lean`。

上一线（`face784`，`PvsNP/TStep.lean`）的两条硬定理说明旧视图 `ExitView` 信息不够：

* `no_dir_recovery`：`d = 0` 与 `d = 2` 在 `(1, 1)` 上出口视图逐字相同 ⇒ 方向不可反推；
* `viewOfCfg_forgets_state`：换掉构型的状态视图不变 ⇒ 入口 `St` 状态不可恢复。

本文件把两样缺失的东西**显式补进视图**：

1. `dir : Fin 3`——本步方向（旧视图丢的第一样）；
2. `entryShape : EntryShape`——入口形状（`EntryKind` 构造子标签 + 参数 `v, s'`），
   即重建入口所需的最小信息。

核心产出 `viewFull_of_dir`：补了信息之后 `d = 0 / 1 / 2` 三条腿的全视图**两两不等**，
这正是旧视图做不到的（`no_dir_recovery` 的反面）。

## 还缺什么（诚实边界）

`entryShape` 只记「该进哪个入口构造子 + `v, s'`」。真正的入口状态值是相位系统构型
`St (…)`，三条腿的状态类型互不相同（`411e6b9`），**必须由分派表按 `d` 重建**，
不能从带面或视图读出。所以 `recover` 给出的是入口**参数三元组** `(d, v, s')`；
把三元组喂给分派表那一步是 `stepDirDecide` 的职责，不归视图。
-/
import PvsNP.TStep

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 补回的第二样：入口形状 `EntryShape` -/

/-- 入口构造子标签：`v2` = `entryV2`（d=0）、`e` = `entryE`（d=1）、`l` = `entryL`（d=2）。 -/
inductive EntryKind where
  | v2
  | e
  | l
  deriving DecidableEq, Repr

/-- 入口形状：哪个入口 + 参数。这是「重建入口 `St`」所需的最小信息。 -/
structure EntryShape where
  kind : EntryKind
  v : ℕ
  s' : ℕ
  deriving DecidableEq, Repr

/-- 方向 → 入口构造子标签（与 `stepDirView` 同一套三分支结构）。 -/
def kindOf (d : Fin 3) : EntryKind :=
  if d.val = 0 then .v2 else if d.val = 1 then .e else .l

/-- 把 `(d, v, s')` 装成入口形状。 -/
def entryShapeOf (d : Fin 3) (v s' : ℕ) : EntryShape := ⟨kindOf d, v, s'⟩

theorem kindOf_zero : kindOf 0 = .v2 := rfl

theorem kindOf_one : kindOf 1 = .e := rfl

theorem kindOf_two : kindOf 2 = .l := rfl

theorem entryShapeOf_zero (v s' : ℕ) : (entryShapeOf 0 v s').kind = .v2 := rfl

theorem entryShapeOf_one (v s' : ℕ) : (entryShapeOf 1 v s').kind = .e := rfl

theorem entryShapeOf_two (v s' : ℕ) : (entryShapeOf 2 v s').kind = .l := rfl

/-! ## 2. 全视图 `ExitViewFull` = 旧视图 + 方向 + 入口形状 -/

/-- 保信息视图：旧 `ExitView` 三字段原样保留，另加 `dir` 与 `entryShape`。 -/
structure ExitViewFull where
  dir : Fin 3
  view : ExitView
  entryShape : EntryShape
  deriving DecidableEq, Repr

/-- 由 `(d, v, s')` 构造全视图：出口视图取 `stepDirView`，入口形状取 `entryShapeOf`。 -/
def viewFull (d : Fin 3) (v s' : ℕ) : ExitViewFull :=
  ⟨d, stepDirView d v s', entryShapeOf d v s'⟩

/-- 旧视图原样保留（新层是**加**信息，不是替换）。 -/
theorem viewFull_view (d : Fin 3) (v s' : ℕ) :
    (viewFull d v s').view = stepDirView d v s' := rfl

/-- 全视图的视图分量与 `TStep.exit` 逐字一致。 -/
theorem viewFull_view_matches_tstep (d : Fin 3) (v s' : ℕ) :
    (viewFull d v s').view = (tstep d v s').exit := rfl

theorem viewFull_dir (d : Fin 3) (v s' : ℕ) : (viewFull d v s').dir = d := rfl

/-- 方向与入口形状一致（两者不是各存一份，而是同一事实的两种投影）。 -/
theorem viewFull_dir_matches_kind (d : Fin 3) (v s' : ℕ) :
    kindOf (viewFull d v s').dir = (viewFull d v s').entryShape.kind := rfl

/-! ## 3. 核心：补了信息之后三条腿两两可分（`viewFull_of_dir`） -/

/-- **本卡核心**：`d = 0 / 1 / 2` 的全视图两两不等，三个 `≠` 全部成立。
证明走 `dir` 分量：`Fin 3` 的 `0 / 1 / 2` 本就互异，旧视图缺的就是这个分量。 -/
theorem viewFull_of_dir (v s' : ℕ) :
    viewFull 0 v s' ≠ viewFull 1 v s' ∧
    viewFull 0 v s' ≠ viewFull 2 v s' ∧
    viewFull 1 v s' ≠ viewFull 2 v s' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact absurd (congrArg ExitViewFull.dir h) (by decide : (0 : Fin 3) ≠ 1)
  · intro h
    exact absurd (congrArg ExitViewFull.dir h) (by decide : (0 : Fin 3) ≠ 2)
  · intro h
    exact absurd (congrArg ExitViewFull.dir h) (by decide : (1 : Fin 3) ≠ 2)

/-- 加强版：即使把 `dir` 分量丢掉，单看 `entryShape` 三者也可分（信息是冗余一致的，
不是空中楼阁）。 -/
theorem viewFull_shape_of_dir (v s' : ℕ) :
    (viewFull 0 v s').entryShape ≠ (viewFull 1 v s').entryShape ∧
    (viewFull 0 v s').entryShape ≠ (viewFull 2 v s').entryShape ∧
    (viewFull 1 v s').entryShape ≠ (viewFull 2 v s').entryShape := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact absurd (congrArg EntryShape.kind h) (by decide : EntryKind.v2 ≠ EntryKind.e)
  · intro h
    exact absurd (congrArg EntryShape.kind h) (by decide : EntryKind.v2 ≠ EntryKind.l)
  · intro h
    exact absurd (congrArg EntryShape.kind h) (by decide : EntryKind.e ≠ EntryKind.l)

/-- 全视图在 `(d, v, s')` 上单射：从等视图能读回全部参数。 -/
theorem viewFull_inj {d d' : Fin 3} {v v' s' s'' : ℕ}
    (h : viewFull d v s' = viewFull d' v' s'') :
    d = d' ∧ v = v' ∧ s' = s'' := by
  refine ⟨congrArg ExitViewFull.dir h, ?_, ?_⟩
  · exact congrArg (fun w => w.entryShape.v) h
  · exact congrArg (fun w => w.entryShape.s') h

/-! ## 4. `recover`：全视图 → 入口参数三元组 -/

/-- 入口参数三元组。真正的 `St (…)` 由分派表按 `dir` 重建（见文件头「还缺什么」）。 -/
structure EntryPoint where
  dir : Fin 3
  v : ℕ
  s' : ℕ
  deriving DecidableEq, Repr

/-- 从全视图反推入口参数。 -/
def recover (w : ExitViewFull) : EntryPoint :=
  ⟨w.dir, w.entryShape.v, w.entryShape.s'⟩

/-- 往返：`recover` 把 `viewFull d v s'` 还原成 `(d, v, s')`。 -/
theorem recover_viewFull (d : Fin 3) (v s' : ℕ) :
    recover (viewFull d v s') = ⟨d, v, s'⟩ := rfl

/-- `recover` 的方向与 `TStep.dir` 一致（视图这一层与记录层对齐）。 -/
theorem recover_agrees_tstep (d : Fin 3) (v s' : ℕ) :
    (recover (viewFull d v s')).dir = (tstep d v s').dir := rfl

/-- `recover` 之后方向照样可读（旧视图此处是 `no_dir_recovery` 的死角）。 -/
theorem recover_dir (w : ExitViewFull) : (recover w).dir = w.dir := rfl

/-! ## 5. `decide` 小测 -/

example : (viewFull 0 1 1).dir = 0 := rfl

example : (recover (viewFull 2 1 1)).dir = 2 := rfl

example : viewFull 0 1 1 ≠ viewFull 2 1 1 := (viewFull_of_dir 1 1).2.1

example : (viewFull 1 1 1).entryShape.kind = EntryKind.e := rfl

/-! ## 6. 公理表 -/

#print axioms viewFull_of_dir
#print axioms viewFull_shape_of_dir
#print axioms viewFull_inj
#print axioms recover_viewFull
#print axioms viewFull_view_matches_tstep

end PvsNP
