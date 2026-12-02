/-
# L7de · 完整构型回灌：带面 + 读头 + 状态三件一起回写

卡：`CARD_L7de_完整构型.md`。只新增本文件，不改 `TStepFeedback.lean` 等任何已有文件，只 import。

`7a46a83` 钉死：`exitTape 0 v s' = exitTape 2 v s'` 对**所有** `v s'` 逐字成立，
所以只看带面永远分不开 d=0 与 d=2（`entryFromTape_cannot_separate`）。
真机上的配置 = 带面 + 读头 + 状态。本文件把「状态」这一件补上：

1. `LegSt := PhD ⊕ (PhE ⊕ PhL)`：三条腿的**真实相位类型**做不相交并
   （`411e6b9`：三者互不相同，不能糊成一个标签）；
2. `FullCfg`：`tape` + `headPos` + `st` 三件；
3. `exitFullCfg d v s'`：三条腿的出口完整构型（带面/读头取既有 `exitTape`/`exitHeadPos`，
   状态取各自停机构型的相位：`Sum.inl phAcc` / `Sum.inl (PhE.base phAcc)` /
   `Sum.inl (PhL.base phAcc)`，用 `haltAcc*_state` 与真实停机构型焊死）；
4. `entryFromFull`：方向从状态读，`v` 从带面值 + 读头位移，`s'` 从带面第二格。

## 结论

* `fullCfg_separates`：**d=0 与 d=2 的出口完整构型不相等**。带面逐字相等
  （`exitTape_zero_eq_two`），读头位置同为 0，唯一分开它们的是**状态**：
  `PhD.phAcc` vs `PhL.base PhD.phAcc`（不同相位类型的不同构造子）。
  这正是「配置三件缺一不可」在本模型里的定理形态。
* `fullCfg_roundtrip`：`entryFromFull (exitFullCfg d v s') = ⟨d, v + exitHeadPos d v s', s'⟩`；
  d=1 时 `v ↦ v + 2`（与 `entryFromTape` / `step2Real` 同值），且 d=2 的**方向不再丢**
  （带面版误读成 0，`entryFromTape_exit_two`；完整构型版读回 2）。
* `entryFromFull_v_eq_entryFromTape_v`：带面读出的 `v` 与完整构型读出的 `v` 逐字相同；
  两版唯一差别就是 d=2 的方向 —— 带面丢的正是状态那一件。
-/
import PvsNP.TStepFeedback

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepV2Decide (PhD)
open PvsNP.StepV2DecideWire (haltAccW)
open PvsNP.StepV2DecideShift (PhE haltAccE)
open PvsNP.StepV2DecideLeft (PhL haltAccL)
open PvsNP.StepDirDecide (halt_tape_zero)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 状态：三条腿的真实相位类型（不相交并，不糊标签） -/

/-- 三腿相位之和：左 = d=0 的 `PhD`，中 = d=1 的 `PhE`，右 = d=2 的 `PhL`。
这三样就是三条腿停机时状态分量的类型（`411e6b9`：类型互不相同，不能统一）。 -/
abbrev LegSt : Type := PhD ⊕ (PhE ⊕ PhL)

/-- 三条腿停机的相位值（`haltAcc*` 的 `state` 里那一件，见 §1 的焊接）。 -/
def exitSt (d : Fin 3) : LegSt :=
  if d.val = 0 then Sum.inl PhD.phAcc
  else if d.val = 1 then Sum.inr (Sum.inl (PhE.base PhD.phAcc))
  else Sum.inr (Sum.inr (PhL.base PhD.phAcc))

theorem exitSt_zero : exitSt 0 = Sum.inl PhD.phAcc := by decide

theorem exitSt_one : exitSt 1 = Sum.inr (Sum.inl (PhE.base PhD.phAcc)) := by decide

theorem exitSt_two : exitSt 2 = Sum.inr (Sum.inr (PhL.base PhD.phAcc)) := by decide

/-- d=0 停机构型的状态分量（`haltAccW` 逐字）。 -/
theorem haltAccW_state (v s' : ℕ) :
    (haltAccW v s' [] [] (some V3Sym.hd)).state = Sum.inl PhD.phAcc := rfl

/-- d=1 停机构型的状态分量（`haltAccE` 逐字）。 -/
theorem haltAccE_state (v s' : ℕ) :
    (haltAccE v s' [] [] (some V3Sym.start)).state
      = Sum.inl (PhE.base PhD.phAcc) := rfl

/-- d=2 停机构型的状态分量（`haltAccL` 逐字）。 -/
theorem haltAccL_state (v s' : ℕ) :
    (haltAccL v s' [] [] (some V3Sym.start)).state
      = Sum.inl (PhL.base PhD.phAcc) := rfl

/-- `exitSt` 就是三条腿真实停机构型的相位：三个 `= Sum.inl …` 并列。
（`Sum.inl` 是 `St` 的「无子机运行」那一侧；停机时正好这一侧。） -/
theorem exitSt_welded (v s' : ℕ) :
    (haltAccW v s' [] [] (some V3Sym.hd)).state = Sum.inl PhD.phAcc ∧
    (haltAccE v s' [] [] (some V3Sym.start)).state = Sum.inl (PhE.base PhD.phAcc) ∧
    (haltAccL v s' [] [] (some V3Sym.start)).state = Sum.inl (PhL.base PhD.phAcc) :=
  ⟨haltAccW_state v s', haltAccE_state v s', haltAccL_state v s'⟩

/-! ## 2. 完整构型：带面 + 读头 + 状态 -/

/-- 配置三件：`tape`（带面，含读头标记）、`headPos`（读头在左带上的长度）、
`st`（停机相位，三条腿各自的真实相位值）。 -/
structure FullCfg where
  tape : List G
  headPos : ℕ
  st : LegSt
  deriving DecidableEq, Repr

/-- 三条腿的出口完整构型：带面/读头逐字取既有 `exitTape`/`exitHeadPos`，状态取 `exitSt`。 -/
def exitFullCfg (d : Fin 3) (v s' : ℕ) : FullCfg :=
  ⟨exitTape d v s', exitHeadPos d v s', exitSt d⟩

@[simp] theorem exitFullCfg_tape (d : Fin 3) (v s' : ℕ) :
    (exitFullCfg d v s').tape = exitTape d v s' := rfl

@[simp] theorem exitFullCfg_headPos (d : Fin 3) (v s' : ℕ) :
    (exitFullCfg d v s').headPos = exitHeadPos d v s' := rfl

@[simp] theorem exitFullCfg_st (d : Fin 3) (v s' : ℕ) :
    (exitFullCfg d v s').st = exitSt d := rfl

/-- d=0 的出口带面就是 49 步真停机的带面（`halt_tape_zero`，逐字焊回）。 -/
theorem exitFullCfg_tape_zero_is_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (exitFullCfg 0 v s').tape
      = ShiftRightV3TM.tapeΓ
          ((StepV2DecideWire.phaseTMW v s').run 49
            (StepV2DecideEmbed.embCfg v s' (StepV2Compose.entryV2 v s'))) := by
  rw [exitFullCfg_tape, exitTape_zero_form]
  exact (halt_tape_zero v s' hv hs).symm

/-! ## 3. 从完整构型还原入口 -/

/-- 方向从**状态**读：哪条腿的相位，就是哪个方向。 -/
def dirOfFull (c : FullCfg) : Fin 3 :=
  match c.st with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- **入口从完整构型构造**：方向取状态、`v` 取带面第一数据格 + 读头位移、
`s'` 取带面第二数据格。 -/
def entryFromFull (c : FullCfg) : EntryPoint :=
  ⟨dirOfFull c, readV c.tape + c.headPos, readS' c.tape⟩

theorem dirOf_full_zero (v s' : ℕ) : dirOfFull (exitFullCfg 0 v s') = 0 := rfl

theorem dirOf_full_one (v s' : ℕ) : dirOfFull (exitFullCfg 1 v s') = 1 := rfl

theorem dirOf_full_two (v s' : ℕ) : dirOfFull (exitFullCfg 2 v s') = 2 := rfl

/-- 一般式：三腿出口构型的方向逐字还原（d=2 也还原，这是状态补回来的信息）。 -/
theorem dirOfFull_exitFullCfg (d : Fin 3) (v s' : ℕ) :
    dirOfFull (exitFullCfg d v s') = d := by
  obtain ⟨n, hn⟩ := d
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact dirOf_full_zero v s'
  · exact dirOf_full_one v s'
  · exact dirOf_full_two v s'

/-! ## 4. 带面读数的通用版（三种分支并列） -/

theorem readV_exit (d : Fin 3) (v s' : ℕ) : readV (exitTape d v s') = v := by
  obtain ⟨n, hn⟩ := d
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact readV_exit_zero v s'
  · exact readV_exit_one v s'
  · exact readV_exit_two v s'

theorem readS'_exit (d : Fin 3) (v s' : ℕ) : readS' (exitTape d v s') = s' := by
  obtain ⟨n, hn⟩ := d
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact readS'_exit_zero v s'
  · exact readS'_exit_one v s'
  · exact readS'_exit_two v s'

/-! ## 5. 往返：三条腿的回灌结果（逐字） -/

/-- **往返**：完整构型回灌给出下一步入口；`v` 加上出口读头位移，方向逐字取回。 -/
theorem fullCfg_roundtrip (d : Fin 3) (v s' : ℕ) :
    entryFromFull (exitFullCfg d v s') = ⟨d, v + exitHeadPos d v s', s'⟩ := by
  simp [entryFromFull, exitFullCfg_tape, exitFullCfg_headPos,
    dirOfFull_exitFullCfg, readV_exit, readS'_exit]

/-- d=0：方向 0、`v` 原值（读头位移 0）、`s'` 原值。 -/
theorem entryFromFull_exit_zero (v s' : ℕ) :
    entryFromFull (exitFullCfg 0 v s') = ⟨0, v, s'⟩ := by
  rw [fullCfg_roundtrip]
  simp [exitHeadPos_zero]

/-- d=1：方向 1、`v ↦ v + 2`（出口读头真实前移 2 格）、`s'` 原值。 -/
theorem entryFromFull_exit_one (v s' : ℕ) :
    entryFromFull (exitFullCfg 1 v s') = ⟨1, v + 2, s'⟩ := by
  rw [fullCfg_roundtrip]
  simp [exitHeadPos_one]

/-- d=2：方向 **2**（带面版读成 0）、`v` 原值、`s'` 原值。 -/
theorem entryFromFull_exit_two (v s' : ℕ) :
    entryFromFull (exitFullCfg 2 v s') = ⟨2, v, s'⟩ := by
  rw [fullCfg_roundtrip]
  simp [exitHeadPos_two]

/-- d=1 的 `+2` 仍在（本卡判据之一）。 -/
theorem fullCfg_roundtrip_one_v (v s' : ℕ) :
    (entryFromFull (exitFullCfg 1 v s')).v = v + 2 := by
  rw [fullCfg_roundtrip]
  simp [exitHeadPos_one]

/-! ## 6. 核心：d=0 与 d=2 的完整构型不相等（状态把它们分开） -/

/-- **本卡核心**：d=0 与 d=2 的出口完整构型**不等**。
带面相等（`exitTape_zero_eq_two`）、读头位置同为 0，唯一分开它们的是状态：
`Sum.inl phAcc` vs `Sum.inr (Sum.inr (PhL.base phAcc))`（不同构造子）。 -/
theorem fullCfg_separates (v s' : ℕ) :
    exitFullCfg 0 v s' ≠ exitFullCfg 2 v s' := by
  intro h
  have hs : exitSt 0 = exitSt 2 := by
    simpa using congrArg FullCfg.st h
  rw [exitSt_zero, exitSt_two] at hs
  cases hs

/-- 附带：d=0 与 d=1 不等（读头位置 0 vs 2 就够）。 -/
theorem fullCfg_separates_zero_one (v s' : ℕ) :
    exitFullCfg 0 v s' ≠ exitFullCfg 1 v s' := by
  intro h
  have hp : (0 : ℕ) = 2 := by
    simpa [exitHeadPos_zero, exitHeadPos_one] using congrArg FullCfg.headPos h
  omega

/-- 附带：d=1 与 d=2 不等（读头位置 2 vs 0 就够）。 -/
theorem fullCfg_separates_one_two (v s' : ℕ) :
    exitFullCfg 1 v s' ≠ exitFullCfg 2 v s' := by
  intro h
  have hp : (2 : ℕ) = 0 := by
    simpa [exitHeadPos_zero, exitHeadPos_one, exitHeadPos_two]
      using congrArg FullCfg.headPos h
  omega

/-- 三条腿完整构型两两不等。 -/
theorem fullCfg_pairwise (v s' : ℕ) :
    exitFullCfg 0 v s' ≠ exitFullCfg 1 v s' ∧
    exitFullCfg 0 v s' ≠ exitFullCfg 2 v s' ∧
    exitFullCfg 1 v s' ≠ exitFullCfg 2 v s' :=
  ⟨fullCfg_separates_zero_one v s',
   fullCfg_separates v s',
   fullCfg_separates_one_two v s'⟩

/-- **对照带面版**：完整构型读回 d=2 的方向是 2，带面版读成 0 ——
补上的正是「状态」这一件。 -/
theorem entryFromFull_two_dir (v s' : ℕ) :
    (entryFromFull (exitFullCfg 2 v s')).dir = 2 ∧
    (entryFromTape (exitTape 2 v s')).dir = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fullCfg_roundtrip]
  · rw [entryFromTape_exit_two]

/-! ## 7. 两版回灌只差方向：`v` 逐字相同 -/

theorem entryFromFull_v_eq_tape_zero (v s' : ℕ) :
    (entryFromFull (exitFullCfg 0 v s')).v
      = (entryFromTape (exitTape 0 v s')).v := by
  simp [entryFromFull, exitFullCfg_tape, exitFullCfg_headPos, dirOf_full_zero,
    readV_exit_zero, readS'_exit_zero, exitHeadPos_zero,
    entryFromTape, hdIdx_exit_zero]

theorem entryFromFull_v_eq_tape_one (v s' : ℕ) :
    (entryFromFull (exitFullCfg 1 v s')).v
      = (entryFromTape (exitTape 1 v s')).v := by
  simp [entryFromFull, exitFullCfg_tape, exitFullCfg_headPos, dirOf_full_one,
    readV_exit_one, readS'_exit_one, exitHeadPos_one,
    entryFromTape, hdIdx_exit_one]

theorem entryFromFull_v_eq_tape_two (v s' : ℕ) :
    (entryFromFull (exitFullCfg 2 v s')).v
      = (entryFromTape (exitTape 2 v s')).v := by
  simp [entryFromFull, exitFullCfg_tape, exitFullCfg_headPos, dirOf_full_two,
    readV_exit_two, readS'_exit_two, exitHeadPos_two,
    entryFromTape, hdIdx_exit_two]

/-- 一般式：带面读出与完整构型读出的 `v` 逐字相同（差别只在 d=2 的方向）。 -/
theorem entryFromFull_v_eq_entryFromTape_v (d : Fin 3) (v s' : ℕ) :
    (entryFromFull (exitFullCfg d v s')).v
      = (entryFromTape (exitTape d v s')).v := by
  obtain ⟨n, hn⟩ := d
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact entryFromFull_v_eq_tape_zero v s'
  · exact entryFromFull_v_eq_tape_one v s'
  · exact entryFromFull_v_eq_tape_two v s'

/-! ## 8. `decide` 小测 -/

example : exitFullCfg 0 1 1 ≠ exitFullCfg 2 1 1 := fullCfg_separates 1 1

example : (entryFromFull (exitFullCfg 1 1 1)).v = 3 := by
  rw [fullCfg_roundtrip_one_v]

example : (entryFromFull (exitFullCfg 2 1 1)).dir = 2 := (entryFromFull_two_dir 1 1).1

example : (exitFullCfg 0 1 1).tape = (exitFullCfg 2 1 1).tape := by
  simp [exitTape_zero_eq_two]

example : (exitFullCfg 0 1 1).headPos = (exitFullCfg 2 1 1).headPos := by
  simp [exitHeadPos_zero, exitHeadPos_two]

/-! ## 9. 公理表 -/

#print axioms exitSt_zero
#print axioms exitSt_one
#print axioms exitSt_two
#print axioms haltAccW_state
#print axioms haltAccE_state
#print axioms haltAccL_state
#print axioms exitSt_welded
#print axioms exitFullCfg_tape
#print axioms exitFullCfg_headPos
#print axioms exitFullCfg_st
#print axioms exitFullCfg_tape_zero_is_run
#print axioms dirOf_full_zero
#print axioms dirOf_full_one
#print axioms dirOf_full_two
#print axioms dirOfFull_exitFullCfg
#print axioms readV_exit
#print axioms readS'_exit
#print axioms fullCfg_roundtrip
#print axioms entryFromFull_exit_zero
#print axioms entryFromFull_exit_one
#print axioms entryFromFull_exit_two
#print axioms fullCfg_roundtrip_one_v
#print axioms fullCfg_separates
#print axioms fullCfg_separates_zero_one
#print axioms fullCfg_separates_one_two
#print axioms fullCfg_pairwise
#print axioms entryFromFull_two_dir
#print axioms entryFromFull_v_eq_entryFromTape_v

end PvsNP
