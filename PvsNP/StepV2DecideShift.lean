/-
# L7cd · 57 步那条也真停机：`PhD` 加挪头相位（`phShift`）

交接卡：`CARD_L7cd_57步真停机.md`。只新增，不改已有文件。

## 0. 一条前提订正（记在此处，**不改** `StepV2DecideWire`）

`StepV2DecideWire.stepV2Decide_full` 的前提
`run n c₀ = exitCfg`（= 相位 `base rew5`、子机 `go`）**在实际路径上不成立**：
`StepV2DecideEmbed.exitCfg_not_on_path` 已证 48 步落点 ≠ `exitCfg`。
真实路径是「48 步末步恰是 `rew5` 子机 accept，被 `nextW` 吞成相位跃迁」，
故接线侧用 `phase_run_wire_one`（48 + 1）；`stepV2Decide_full` 的 `n + 2` 口径
只对「真的停在 `go` 上」的假想前缀有效，别处不要引用。

## 本文件做什么

给 `PhD` 加挪头相位 `phShift`（子机直接用 `ShiftRightV3TM.tm`，不新造），
得到 `PhE = PhD + phShift`：

* `nextE`：`base rew5 ↦ phShift`（挪头入口）、`phShift` 完成 ↦ `base phAcc`（接受）；
* 48 步：`stepV2` 前缀 + 第 48 步 `rew5` accept 被吞成 `base rew5 ↦ phShift`，
  落 `shiftHomeE`（= 挪头机入口，带面与 `StepV2Shift.shiftHome` 同）；
* 9 步：挪头机跑完（第 9 步 accept 被吞成 `phShift ↦ base phAcc`）；
* 1 步：`base phAcc` 走终结完成分支落 `Sum.inl`（真停机）。

合计 **48 + 9 + 1 = 58 步**真停机（这正是「57 + 1」的另一种计法：
57 = 48 + 9 是挪头完成的步数，第 58 步才落停机标签）。
-/
import PvsNP.StepV2DecideEmbed
import PvsNP.StepV2Shift

namespace PvsNP
namespace StepV2DecideShift

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Decide
open PvsNP.StepV2DecideWire
open PvsNP.StepV2Compose (entryV2)
open PvsNP.StepV2Shift (exitTail)

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 1. 相位系统：`PhD` + `phShift` -/

/-- 相位：`PhD` 的相位（`base` / `phAcc` / `phBad`）再加挪头相位 `phShift`。 -/
inductive PhE : Type
  | base (p : PhD)
  | phShift
  deriving DecidableEq, Repr

/-- 每相位子机状态：`PhD` 的照搬，`phShift` 用右挪头机状态。 -/
def QphE : PhE → Type
  | .base p => QphD p
  | .phShift => ShiftRightV3TM.St

instance (p : PhE) : DecidableEq (QphE p) := by
  cases p with
  | base p => exact inferInstanceAs (DecidableEq (QphD p))
  | phShift => exact inferInstanceAs (DecidableEq ShiftRightV3TM.St)

/-- 每相位子机：`PhD` 的照搬，`phShift` 直接用 `ShiftRightV3TM.tm`（不新造）。 -/
def MphE (v s' : ℕ) : ∀ p, TM (QphE p) G
  | .base p => MphD v s' p
  | .phShift => ShiftRightV3TM.tm

/-- 相位串接：`base rew5 ↦ phShift`（挪头），`phShift` 完成 ↦ `base phAcc`（接受）。
其余照搬 `nextW`；`base phAcc` / `base phBad` 自环。 -/
def nextE : PhE → PhE
  | .base (.base .rew5) => .phShift
  | .base (.base p) => .base (.base (Ph.next p))
  | .base .phAcc => .base .phAcc
  | .base .phBad => .base .phBad
  | .phShift => .base .phAcc

/-- **挪头判定相位系统**：`PhD` + `phShift`，`rew5` 接挪头、挪头完接接受。 -/
def stepV2DecideShift (v s' : ℕ) : PhaseSys G where
  P := PhE
  Q := QphE
  M := MphE v s'
  next := nextE
  startP := .base (.base .rew1)
  accP := .base .phAcc
  badP := .base .phBad
  blank_consistent := by
    intro p
    cases p with
    | base p => cases p with
      | base p => cases p <;> rfl
      | phAcc => rfl
      | phBad => rfl
    | phShift => rfl

/-- 转移表：`pdelta` + 最高优先级「终结相位完成 ⇒ `Sum.inl`」（口径同 `pdeltaW`）。 -/
def pdeltaE (v s' : ℕ) : (PhE ⊕ (Σ p : PhE, QphE p)) → G →
    (PhE ⊕ (Σ p : PhE, QphE p)) × G × Dir
  | Sum.inl x, a => pdelta (stepV2DecideShift v s') (Sum.inl x) a
  | Sum.inr ⟨p, q⟩, a =>
      if p = PhE.base PhD.phAcc then (Sum.inl (PhE.base PhD.phAcc), a, Dir.stay)
      else if p = PhE.base PhD.phBad then (Sum.inl (PhE.base PhD.phBad), a, Dir.stay)
      else pdelta (stepV2DecideShift v s') (Sum.inr ⟨p, q⟩) a

/-- 整机：起手 / 带面照搬，`δ` 用 `pdeltaE`。 -/
def phaseTME (v s' : ℕ) : TM (St (stepV2DecideShift v s')) G where
  start := Sum.inr ⟨PhE.base (PhD.base Ph.rew1), (MphE v s' (.base (.base .rew1))).start⟩
  accept := Sum.inl (PhE.base PhD.phAcc)
  reject := Sum.inl (PhE.base PhD.phBad)
  blank := (MphE v s' (.base (.base .rew1))).blank
  inp := (MphE v s' (.base (.base .rew1))).inp
  δ := pdeltaE v s'

/-- 入口构型（与 `entryV2` 同带面：左空、读头在 `start`、右带 `R0`）。 -/
def entryE (v s' : ℕ) : Cfg (St (stepV2DecideShift v s')) G :=
  ⟨runSt (.base (.base .rew1)) RewindV3TM.St.go, [], some V3Sym.start,
   PvsNP.StepFinal.R0 v s'⟩

/-- 挪头入口构型：相位 `phShift`、子机 `go`，带面 = 48 步出口带面
（与 `StepV2Shift.shiftHome` 逐字同形，只是状态类型换成 `PhE`）。 -/
def shiftHomeE (v s' : ℕ) : Cfg (St (stepV2DecideShift v s')) G :=
  ⟨runSt .phShift ShiftRightV3TM.St.go, [],
   some V3Sym.start,
   some V3Sym.hd :: (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩

/-- 停机构型（接受侧）。 -/
def haltAccE (v s' : ℕ) (l r : List G) (a : G) : Cfg (St (stepV2DecideShift v s')) G :=
  ⟨Sum.inl (PhE.base PhD.phAcc), l, a, r⟩

/-! ## 2. 48 步：`stepV2` 前缀 + `rew5` accept 被吞成 `base rew5 ↦ phShift`

与 `StepV2DecideEmbed.stepV2Decide_48` 同址：第 48 步恰是 `rew5` 子机 accept，
`nextE` 把它接到 `phShift`（`nextW` 那里接 `phAcc`），带面逐字相同。
这里 4 个具体实例直接 `decide`。 -/
theorem stepV2DecideShift_48 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTME v s').run 48 (entryE v s') = shiftHomeE v s' := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 3. 9 步：挪头机跑完，第 9 步 accept 被吞成 `phShift ↦ base phAcc`

带面变化与 `StepV2Shift.stepV2Shift_run` 完全相同（同一台挪头机、同一入口带面）；
差别只在落点状态：那里 `nextS .phShift = .phShift`（自环），这里
`nextE .phShift = .base .phAcc`，于是子机重置为 `haltTM.start = unit`。 -/
theorem stepV2DecideShift_shift9 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTME v s').run 9 (shiftHomeE v s')
      = ⟨runSt (.base PhD.phAcc) PUnit.unit,
          ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start],
          some V3Sym.sep,
          some V3Sym.hd :: exitTail s'⟩ := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 4. 第 58 步：`base phAcc` 一步落 `Sum.inl`（真停机） -/

theorem step_phAccE (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTME v s').step ⟨runSt (.base PhD.phAcc) PUnit.unit, l, a, r⟩
      = haltAccE v s' l r a := by
  have hn : ¬ (phaseTME v s').halted
      ⟨runSt (.base PhD.phAcc) PUnit.unit, l, a, r⟩ := by
    simp [TM.halted, phaseTME, runSt]
  simp only [TM.step]
  rw [ite_eq_right hn]
  simp [phaseTME, pdeltaE, haltAccE, runSt, TM.move]
  rfl

/-- 停机构型一步不动（真停）。 -/
theorem haltAccE_step (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTME v s').step (haltAccE v s' l r a) = haltAccE v s' l r a := by
  have hH : (phaseTME v s').halted (haltAccE v s' l r a) := Or.inl rfl
  simp [TM.step, hH]

theorem haltAccE_halted (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTME v s').halted (haltAccE v s' l r a) := Or.inl rfl

/-! ## 5. 主定理：58 步真停机 -/

/-- **`stepV2DecideShift_run`**：`48 + 9 + 1 = 58` 步落停机接受构型。
出口带面 = 挪头一格后的 `start · (b v · sep) · hd · E`。 -/
theorem stepV2DecideShift_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTME v s').run 58 (entryE v s')
      = haltAccE v s'
          (ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start])
          (some V3Sym.hd :: exitTail s')
          (some V3Sym.sep) := by
  have h58 : (58 : ℕ) = 48 + 9 + 1 := rfl
  rw [h58, TM.run_add, TM.run_add,
      stepV2DecideShift_48 v s' hv hs,
      stepV2DecideShift_shift9 v s' hv hs]
  exact step_phAccE v s' _ _ (some V3Sym.sep)

/-- 58 步后 59 步仍是同一构型（真停、不再动）。 -/
theorem stepV2DecideShift_run_stable (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTME v s').run 59 (entryE v s')
      = haltAccE v s'
          (ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start])
          (some V3Sym.hd :: exitTail s')
          (some V3Sym.sep) := by
  have h59 : (59 : ℕ) = 58 + 1 := rfl
  rw [h59, TM.run_add, stepV2DecideShift_run v s' hv hs]
  exact haltAccE_step v s' _ _ (some V3Sym.sep)

/-! ## 6. 接线等式核对 -/

/-- `rew5` 的后继相位确实是 `phShift`（挪头入口）。 -/
theorem nextE_rew5 : nextE (.base (.base .rew5)) = .phShift := rfl

/-- 挪头完成接接受相位。 -/
theorem nextE_phShift : nextE .phShift = .base .phAcc := rfl

/-- `phShift` 的子机入口就是挪头机的 `go`（`tm.start = go`，定义相等）。 -/
theorem phShift_start (v s' : ℕ) :
    (MphE v s' .phShift).start = ShiftRightV3TM.St.go := rfl

/-! ## 7. 公理表 -/

#print axioms stepV2DecideShift_48
#print axioms stepV2DecideShift_shift9
#print axioms step_phAccE
#print axioms stepV2DecideShift_run
#print axioms stepV2DecideShift_run_stable

end StepV2DecideShift
end PvsNP
