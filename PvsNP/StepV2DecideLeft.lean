/-
# L7cg · d=−1 那条也真停机（实为 75 步，不是 72）

交接卡：`CARD_L7cg_d负1真停机.md`。只新增，不改已有文件。
右向版见 `PvsNP/StepV2DecideShift.lean`（`575a4ae`，48 + 9 + 1 = 58）。

## 为什么不是 72（实算结论）

卡上猜的是「翻带 9 + 左挪 14」两腿。实算发现**两腿接不上**：

* 48 步出口带面 `start · hd · b v · sep · E`（`hd` 在整格左侧）；
* 翻带腿（右挪头机 9 步，`TapeMirror.mirror_bridge` 的口径）走完，
  带面确实变成 `start · b v · sep · hd · E`，但**读头停在 `sep` 上**
  （`left = b v · start`，见 `StepV2Shift.stepV2Shift_run` 的 `(l,a,r)` 拆分）；
* 而左挪头机 `go` **硬性要求读头在 `start` 上**（`ShiftLeftV3TM.δ .go`：
  `a ≠ some .start ⇒ bad`，`StepV2ComposeL` 已记此缺口）。

相位机不能把读头拨回去，故「48 + 9 + 14」的单机链在现有零件下不存在。
补一条 3 步回首页腿（`RewindV3TM`，从 `sep` 左扫 `b v` 落到 `start`：右带形如
`xs ++ start :: M`、`xs = [b v]`，`xs.length + 2 = 3`）即可把读头摆回 `start`。

## 实际相位链

`base rew5 ↦ phL1`（右挪头机翻带 **9** 步）
`↦ phLR`（回首页机 **3** 步）
`↦ phL2`（左挪头机 **14** 步）
`↦ base phAcc`。

合计 **48 + 9 + 3 + 14 + 1 = 75 步**真停机
（74 = 48 + 9 + 3 + 14 是挪头完成，第 75 步才落停机标签，口径同右向版 `58 = 57 + 1`）。

出口带面：`start · hd · b v · sep · E`（`hd` 已左移一格、读头回 `start`）。
-/
import PvsNP.StepV2DecideShift
import PvsNP.StepV2ShiftL

namespace PvsNP
namespace StepV2DecideLeft

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Decide
open PvsNP.StepV2DecideWire
open PvsNP.StepV2Compose (entryV2)
open PvsNP.StepV2Shift (exitTail)
open PvsNP.StepV2ShiftL (exitTailL)

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 1. 相位系统：`PhD` + `phL1`（翻带）+ `phLR`（回首页）+ `phL2`（左挪） -/

/-- 相位：`PhD` 的相位（`base` / `phAcc` / `phBad`）再加三腿
`phL1`（右挪头机翻带）、`phLR`（回首页机）、`phL2`（左挪头机）。 -/
inductive PhL : Type
  | base (p : PhD)
  | phL1
  | phLR
  | phL2
  deriving DecidableEq, Repr

/-- 每相位子机状态：`PhD` 的照搬，三腿各用既有机器状态。 -/
def QphL : PhL → Type
  | .base p => QphD p
  | .phL1 => ShiftRightV3TM.St
  | .phLR => RewindV3TM.St
  | .phL2 => ShiftLeftV3TM.St

instance (p : PhL) : DecidableEq (QphL p) := by
  cases p with
  | base p => exact inferInstanceAs (DecidableEq (QphD p))
  | phL1 => exact inferInstanceAs (DecidableEq ShiftRightV3TM.St)
  | phLR => exact inferInstanceAs (DecidableEq RewindV3TM.St)
  | phL2 => exact inferInstanceAs (DecidableEq ShiftLeftV3TM.St)

/-- 每相位子机：`PhD` 的照搬，三腿直接用既有机器（不新造）。 -/
def MphL (v s' : ℕ) : ∀ p, TM (QphL p) G
  | .base p => MphD v s' p
  | .phL1 => ShiftRightV3TM.tm
  | .phLR => RewindV3TM.rewindV3TM
  | .phL2 => ShiftLeftV3TM.tm

/-- 相位串接：`base rew5 ↦ phL1 ↦ phLR ↦ phL2 ↦ base phAcc`。其余照搬 `nextD`。 -/
def nextL : PhL → PhL
  | .base (.base .rew5) => .phL1
  | .base (.base p) => .base (.base (Ph.next p))
  | .base .phAcc => .base .phAcc
  | .base .phBad => .base .phBad
  | .phL1 => .phLR
  | .phLR => .phL2
  | .phL2 => .base .phAcc

/-- **左向判定相位系统**：`PhD` + 三腿，`rew5` 接翻带 → 回首页 → 左挪 → 接受。 -/
def stepV2DecideLeft (v s' : ℕ) : PhaseSys G where
  P := PhL
  Q := QphL
  M := MphL v s'
  next := nextL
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
    | phL1 => rfl
    | phLR => rfl
    | phL2 => rfl

/-- 转移表：`pdelta` + 最高优先级「终结相位完成 ⇒ `Sum.inl`」（口径同 `pdeltaE`）。
⚠ 类型写展开形式 `PhL ⊕ (Σ p : PhL, QphL p)`，写成 `St (…)` 会让模式变量
`p` 的类型留成元变量、`Decidable (p = …)` 合成失败（`StepV2DecideShift` 踩过）。 -/
def pdeltaL (v s' : ℕ) : (PhL ⊕ (Σ p : PhL, QphL p)) → G →
    (PhL ⊕ (Σ p : PhL, QphL p)) × G × Dir
  | Sum.inl x, a => pdelta (stepV2DecideLeft v s') (Sum.inl x) a
  | Sum.inr ⟨p, q⟩, a =>
      if p = PhL.base PhD.phAcc then (Sum.inl (PhL.base PhD.phAcc), a, Dir.stay)
      else if p = PhL.base PhD.phBad then (Sum.inl (PhL.base PhD.phBad), a, Dir.stay)
      else pdelta (stepV2DecideLeft v s') (Sum.inr ⟨p, q⟩) a

/-- 整机：起手 / 带面照搬，`δ` 用 `pdeltaL`。 -/
def phaseTML (v s' : ℕ) : TM (St (stepV2DecideLeft v s')) G where
  start := Sum.inr ⟨PhL.base (PhD.base Ph.rew1), (MphL v s' (.base (.base .rew1))).start⟩
  accept := Sum.inl (PhL.base PhD.phAcc)
  reject := Sum.inl (PhL.base PhD.phBad)
  blank := (MphL v s' (.base (.base .rew1))).blank
  inp := (MphL v s' (.base (.base .rew1))).inp
  δ := pdeltaL v s'

/-- 入口构型（与 `entryV2` 同带面：左空、读头在 `start`、右带 `R0`）。 -/
def entryL (v s' : ℕ) : Cfg (St (stepV2DecideLeft v s')) G :=
  ⟨runSt (.base (.base .rew1)) RewindV3TM.St.go, [], some V3Sym.start,
   PvsNP.StepFinal.R0 v s'⟩

/-- 翻带腿入口（`phL1`、子机 `go`）：带面 = 48 步出口 `start · hd · b v · sep · E`。 -/
def flipHomeL (v s' : ℕ) : Cfg (St (stepV2DecideLeft v s')) G :=
  ⟨runSt .phL1 ShiftRightV3TM.St.go, [],
   some V3Sym.start,
   some V3Sym.hd :: (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩

/-- 回首页腿入口（`phLR`、子机 `go`）：翻带完的落点，读头在 `sep`。 -/
def rewindHomeL (v s' : ℕ) : Cfg (St (stepV2DecideLeft v s')) G :=
  ⟨runSt .phLR RewindV3TM.St.go,
   ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start],
   some V3Sym.sep,
   some V3Sym.hd :: exitTail s'⟩

/-- 左挪腿入口（`phL2`、子机 `go`）：回首页后 `start · b v · sep · hd · E`。 -/
def leftHomeL (v s' : ℕ) : Cfg (St (stepV2DecideLeft v s')) G :=
  ⟨runSt .phL2 ShiftLeftV3TM.St.go, [],
   some V3Sym.start,
   ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ some V3Sym.hd :: exitTailL s'⟩

/-- 停机构型（接受侧）。 -/
def haltAccL (v s' : ℕ) (l r : List G) (a : G) : Cfg (St (stepV2DecideLeft v s')) G :=
  ⟨Sum.inl (PhL.base PhD.phAcc), l, a, r⟩

/-! ## 2. 48 步：`stepV2` 前缀 + `rew5` accept 被吞成 `base rew5 ↦ phL1`

与 `StepV2DecideShift` 同址（同一前缀、同一带面）：48 步落 `flipHomeL`。 -/
theorem stepV2DecideLeft_48 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTML v s').run 48 (entryL v s') = flipHomeL v s' := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 3. 9 步：翻带腿（右挪头机），第 9 步 accept 被吞成 `phL1 ↦ phLR`

带面变化与 `StepV2Shift.stepV2Shift_run` 完全相同（同一台右挪头机、同一入口带面）；
差别只在落点状态：那里 `nextS .phShift = .phShift`（自环），这里
`nextL .phL1 = .phLR`，于是子机重置为回首页机 `go`（读头仍在 `sep`）。 -/
theorem stepV2DecideLeft_flip9 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTML v s').run 9 (flipHomeL v s') = rewindHomeL v s' := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 4. 3 步：回首页腿（`RewindV3TM`），第 3 步 accept 被吞成 `phLR ↦ phL2`

从读头 `sep`（`xs = [b v]`、`xs.length + 2 = 3`，见 `RewindV3TM.rewindV3_run`）
左扫到 `start`；第 3 步 `go` 认出 `start` 落 `done`，被相位逻辑吞成
`nextL .phLR = .phL2`、子机重置为左挪头机 `go`。带面不变（只挪读头）。 -/
theorem stepV2DecideLeft_rewind3 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTML v s').run 3 (rewindHomeL v s') = leftHomeL v s' := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 5. 14 步：左挪腿（左挪头机），第 14 步 accept 被吞成 `phL2 ↦ base phAcc`

带面变化与 `StepV2ShiftL.stepV2ShiftL_run` 完全相同（同一台左挪头机、同一入口带面）；
差别只在落点状态：那里 `nextSL .phShift = .phShift`（自环），这里
`nextL .phL2 = .base .phAcc`，于是子机重置为 `haltTM.start = unit`。 -/
theorem stepV2DecideLeft_left14 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTML v s').run 14 (leftHomeL v s')
      = ⟨runSt (.base PhD.phAcc) PUnit.unit,
          [],
          some V3Sym.start,
          some V3Sym.hd :: (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')⟩ := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 6. 第 75 步：`base phAcc` 一步落 `Sum.inl`（真停机） -/

theorem step_phAccL (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTML v s').step ⟨runSt (.base PhD.phAcc) PUnit.unit, l, a, r⟩
      = haltAccL v s' l r a := by
  have hn : ¬ (phaseTML v s').halted
      ⟨runSt (.base PhD.phAcc) PUnit.unit, l, a, r⟩ := by
    simp [TM.halted, phaseTML, runSt]
  simp only [TM.step]
  rw [ite_eq_right hn]
  simp [phaseTML, pdeltaL, haltAccL, runSt, TM.move]
  rfl

/-- 停机构型一步不动（真停）。 -/
theorem haltAccL_step (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTML v s').step (haltAccL v s' l r a) = haltAccL v s' l r a := by
  have hH : (phaseTML v s').halted (haltAccL v s' l r a) := Or.inl rfl
  simp [TM.step, hH]

theorem haltAccL_halted (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTML v s').halted (haltAccL v s' l r a) := Or.inl rfl

/-! ## 7. 主定理：75 步真停机 -/

/-- **`stepV2DecideLeft_run`**：`48 + 9 + 3 + 14 + 1 = 75` 步落停机接受构型。
出口带面 = 左挪一格后的 `start · hd · (b v · sep) · E`。 -/
theorem stepV2DecideLeft_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTML v s').run 75 (entryL v s')
      = haltAccL v s'
          []
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s'))
          (some V3Sym.start) := by
  have h75 : (75 : ℕ) = 48 + 9 + 3 + 14 + 1 := rfl
  rw [h75, TM.run_add, TM.run_add, TM.run_add, TM.run_add,
      stepV2DecideLeft_48 v s' hv hs,
      stepV2DecideLeft_flip9 v s' hv hs,
      stepV2DecideLeft_rewind3 v s' hv hs,
      stepV2DecideLeft_left14 v s' hv hs]
  exact step_phAccL v s' _ _ (some V3Sym.start)

/-- 75 步后 76 步仍是同一构型（真停、不再动）。 -/
theorem stepV2DecideLeft_run_stable (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTML v s').run 76 (entryL v s')
      = haltAccL v s'
          []
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s'))
          (some V3Sym.start) := by
  have h76 : (76 : ℕ) = 75 + 1 := rfl
  rw [h76, TM.run_add, stepV2DecideLeft_run v s' hv hs]
  exact haltAccL_step v s' _ _ (some V3Sym.start)

/-- 出口带面（一行给读的人）：`start · hd · b v · sep · E`。 -/
theorem stepV2DecideLeft_run_tape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ ((phaseTML v s').run 75 (entryL v s'))
      = some V3Sym.start ::
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')) := by
  rw [stepV2DecideLeft_run v s' hv hs]
  simp [haltAccL, ShiftLeftV3TM.tapeΓ]

/-! ## 8. 接线等式核对 -/

/-- `rew5` 的后继相位是 `phL1`（翻带入口）。 -/
theorem nextL_rew5 : nextL (.base (.base .rew5)) = .phL1 := rfl

/-- 翻带完成接回首页腿。 -/
theorem nextL_phL1 : nextL .phL1 = .phLR := rfl

/-- 回首页完成接左挪腿。 -/
theorem nextL_phLR : nextL .phLR = .phL2 := rfl

/-- 左挪完成接接受相位。 -/
theorem nextL_phL2 : nextL .phL2 = .base .phAcc := rfl

/-- `phL1` 的子机入口就是右挪头机的 `go`。 -/
theorem phL1_start (v s' : ℕ) : (MphL v s' .phL1).start = ShiftRightV3TM.St.go := rfl

/-- `phLR` 的子机入口就是回首页机的 `go`。 -/
theorem phLR_start (v s' : ℕ) : (MphL v s' .phLR).start = RewindV3TM.St.go := rfl

/-- `phL2` 的子机入口就是左挪头机的 `go`。 -/
theorem phL2_start (v s' : ℕ) : (MphL v s' .phL2).start = ShiftLeftV3TM.St.go := rfl

/-! ## 9. 公理表 -/

#print axioms stepV2DecideLeft_48
#print axioms stepV2DecideLeft_flip9
#print axioms stepV2DecideLeft_rewind3
#print axioms stepV2DecideLeft_left14
#print axioms step_phAccL
#print axioms stepV2DecideLeft_run
#print axioms stepV2DecideLeft_run_stable
#print axioms stepV2DecideLeft_run_tape

end StepV2DecideLeft
end PvsNP
