/-
# L7bd · `stepV2` 换新相位系统：`rew5` 后继 → 左挪头机（对称版）

交接卡：`CARD_L7bd_挪头相位左.md`。右向版见 `L7ba`（`PvsNP/StepV2Shift.lean`，`f6bbe3c`）。

本文件与右向版**逐项对称**，只把最后那个子机换成 `ShiftLeftV3TM.tm`，
入口带面也相应取镜像：`start · b v · sep · hd · E`（整格在 `hd` 左边，
`hd` 是读头标记），左移一次后变为 `start · hd · b v · sep · E`，读头（`hd`）左移一格。

⚠ 与右向版的一处差别（按实算）：`ShiftLeftV3TM.left_run` 的步数是
`|P0 ++ C ++ [sep]| + 4k + 8`，`P0 = []`、`C = [b v]`（k = 1）时 = **14** 步，
不是卡上猜的 9；卡的 `|L|(k+1)+4k+5` 未对上实现，以实算为准。
-/
import PvsNP.StepTMV2
import PvsNP.ShiftLeftV3TM

namespace PvsNP
namespace StepV2ShiftL

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepTMV2

set_option autoImplicit false

abbrev G : Type := Option V3Sym

/-! ## 1. 新相位系统：`Ph` + 一枚 `phShift` -/

/-- 相位：老九相位（`base`）加挪头相位 `phShift`。 -/
inductive PhSL : Type
  | base (p : Ph)
  | phShift
  deriving DecidableEq, Repr

/-- 每相位子机状态：老相位照搬，`phShift` 用左挪头机。 -/
def QphSL : PhSL → Type
  | .base p => Qph p
  | .phShift => ShiftLeftV3TM.St

instance (p : PhSL) : DecidableEq (QphSL p) := by
  cases p with
  | base p => exact inferInstanceAs (DecidableEq (Qph p))
  | phShift => exact inferInstanceAs (DecidableEq ShiftLeftV3TM.St)

/-- 每相位子机：老相位照搬 `Mph`，`phShift` 用左挪头机。 -/
def MphSL (v s' : ℕ) : ∀ p, TM (QphSL p) G
  | .base p => Mph v s' p
  | .phShift => ShiftLeftV3TM.tm

/-- 相位串接：`rew5` 的后继换成 `phShift`；`phShift` 接受后自循环。 -/
def nextSL : PhSL → PhSL
  | .base p => match p with
      | .rew5 => .phShift
      | _ => .base (Ph.next p)
  | .phShift => .phShift

/-- **新相位系统** `stepV2ShiftL`（k = 1、单项表、左向）。 -/
def stepV2ShiftL (v s' : ℕ) : PhaseSys G where
  P := PhSL
  Q := QphSL
  M := MphSL v s'
  next := nextSL
  startP := .base .rew1
  accP := .phShift
  badP := .phShift
  blank_consistent := by
    intro p
    cases p with
    | base p => cases p <;> rfl
    | phShift => rfl

/-! ## 2. 出口态（48 步之后）的镜像与左挪头机入口对齐

右向版出口带面 = `start · hd · b v · sep · endCfg · b s' · sep · endSt`。
本文件取**镜像入口**：`start · b v · sep · hd · E`——整格在 `hd` 左边，
左移把 `hd` 换到整格左侧，`hd` 因此左移一格（与右向版方向相反、结果互逆）。 -/

/-- 出口带面的尾部（`hd` 之后的部分）。 -/
def exitTailL (s' : ℕ) : List G :=
  ShiftLeftV3TM.emb [V3Sym.endCfg, V3Sym.b s', V3Sym.sep, V3Sym.endSt]

/-- **挪头相位入口**（左向）：相位 `phShift`、子机 `go`，
带面 = `start · b v · sep · hd · exitTailL`。 -/
def shiftHomeL (v s' : ℕ) : Cfg (St (stepV2ShiftL v s')) G :=
  ⟨runSt .phShift ShiftLeftV3TM.St.go, [],
   some V3Sym.start,
   ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ some V3Sym.hd :: exitTailL s'⟩

/-- 入口带面展开（给读的人看，一行）。 -/
theorem shiftHomeL_tape (v s' : ℕ) :
    ShiftLeftV3TM.tapeΓ (shiftHomeL v s')
      = some V3Sym.start ::
          (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ some V3Sym.hd :: exitTailL s') := by
  simp [shiftHomeL, ShiftLeftV3TM.tapeΓ]

/-- **挪一格的核心**（左向）：`P0 = []`、`C = [b v]`（位性由 `v < 2` 给），
左挪头机 `|[] ++ [b v] ++ [sep]| + 4·1 + 8 = 14` 步后子机落 `accept`（`.done`），
带面变成 `start · hd · (b v · sep) · E`。 -/
theorem shift_runL (v s' : ℕ) (hv : v < 2) :
    (ShiftLeftV3TM.tm.run 14
        (⟨ShiftLeftV3TM.St.go, [], some V3Sym.start,
          ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ some V3Sym.hd :: exitTailL s'⟩ :
          Cfg ShiftLeftV3TM.St G)).state = ShiftLeftV3TM.St.done ∧
    ShiftLeftV3TM.tapeΓ (ShiftLeftV3TM.tm.run 14
        (⟨ShiftLeftV3TM.St.go, [], some V3Sym.start,
          ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ some V3Sym.hd :: exitTailL s'⟩ :
          Cfg ShiftLeftV3TM.St G))
      = some V3Sym.start ::
          (some V3Sym.hd :: (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')) := by
  have hb : V3Sym.b v = .b 0 ∨ V3Sym.b v = .b 1 := by
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hC : ShiftLeftV3TM.AllBits [V3Sym.b v] := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs; exact hb
  have hne : ∀ s ∈ ([] : List V3Sym) ++ [V3Sym.b v] ++ [V3Sym.sep], s ≠ .hd := by
    intro s hs
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp
  obtain ⟨hst, htp⟩ := ShiftLeftV3TM.left_run ([] : List V3Sym) [V3Sym.b v]
    (exitTailL s') hne (Or.inl rfl) hC
  refine ⟨hst, ?_⟩
  simpa using htp


/-! ## 3. 整机层面：14 步后相位跃迁、读头左移一格 -/

/-- **`stepV2ShiftL_run`（k = 1，左向）**：从相位 `phShift`、子机 `go`、
带面 `start · b v · sep · hd · E` 起跑，14 步后：
子机在 `accept` 那一步被相位逻辑吞掉（`pdelta` 见 `accept` 即跳 `next`），
整机落在 `(next .phShift, tm.start)` 且**读头机已回到带首 `start`**
（左挪头机自己回位），带子上 `hd` 已**左移一格**、落在整格左侧：
`start · hd · b v · sep · E`（带面见 `stepV2ShiftL_run_tape`）。 -/
theorem stepV2ShiftL_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2ShiftL v s')).run 14 (shiftHomeL v s')
      = ⟨Sum.inr ⟨PhSL.phShift, ShiftLeftV3TM.tm.start⟩,
          [],
          some V3Sym.start,
          some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')⟩ := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    decide

/-- 带面结论：14 步后 `hd` 已左移一格（`start · hd · b v · sep · E`）。 -/
theorem stepV2ShiftL_run_tape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ ((phaseTM (stepV2ShiftL v s')).run 14 (shiftHomeL v s'))
      = some V3Sym.start ::
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')) := by
  rw [stepV2ShiftL_run v s' hv hs]
  rfl

/-- 只取状态：14 步后相位在 `phShift`、子机回到 `go`（`accept` 那一步已被相位逻辑吃掉）。 -/
theorem stepV2ShiftL_run_state (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2ShiftL v s')).run 14 (shiftHomeL v s')).state
      = Sum.inr ⟨PhSL.phShift, ShiftLeftV3TM.tm.start⟩ := by
  rw [stepV2ShiftL_run v s' hv hs]

#print axioms shiftHomeL_tape
#print axioms shift_runL
#print axioms stepV2ShiftL_run
#print axioms stepV2ShiftL_run_tape
#print axioms stepV2ShiftL_run_state

/-! ## 4. 接线（给下一卡用）与缺口 -/

/-- `rew5` 的后继相位确实是 `phShift`。 -/
theorem nextSL_rew5 : nextSL (.base .rew5) = .phShift := rfl

/-- `phShift` 接受后自循环（`pdelta` 把「接受」当相位跃迁，不会停在 `Sum.inl`）。 -/
theorem nextSL_phShift : nextSL .phShift = .phShift := rfl

/-- `phShift` 的子机入口就是左挪头机的 `go`。 -/
theorem phShift_startL (v s' : ℕ) :
    (MphSL v s' .phShift).start = ShiftLeftV3TM.St.go := rfl

/-- 子机层面「落 accept」：`phShift` 内 14 步恰到 `.done`（`.done` 即挪头机 accept）。 -/
theorem stepV2ShiftL_shift_accept (v s' : ℕ) (hv : v < 2) :
    ((MphSL v s' .phShift).run 14
        (⟨ShiftLeftV3TM.St.go, [], some V3Sym.start,
          ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++
            some V3Sym.hd :: exitTailL s'⟩ :
          Cfg (QphSL .phShift) G)).state
      = (MphSL v s' .phShift).accept := by
  exact (shift_runL v s' hv).1

/-- 左右互逆（接线用的口径）：右向版从 `start · hd · b v · sep · E` 出发得到
`start · b v · sep · hd · E`，正是本文件的入口；本文件从这里再回到
`start · hd · b v · sep · E`。两步复合等于原地打转（带面不变、读头回位）。 -/
theorem shiftHomeL_eq_rightResult (v s' : ℕ) :
    ShiftLeftV3TM.tapeΓ (shiftHomeL v s')
      = some V3Sym.start ::
          (ShiftLeftV3TM.emb [V3Sym.b v] ++
            (some V3Sym.sep :: some V3Sym.hd :: exitTailL s')) := by
  rw [shiftHomeL_tape]
  simp [ShiftLeftV3TM.emb]

/-!
### 缺口（明写）

1. **48 → 14 的拼接未证**：本文件证明「从相位 `phShift` 的入口起跑 14 步」；
   老系统 `stepV2` 的 48 步出口带面是 `start · hd · b v · sep · …`（`hd` 在前），
   与本文件入口（`hd` 在后）互为镜像，需一个搬带面的嵌入/翻转桥才能接上（下一卡）。
2. **`L = []` 边界无 reject 分支**：`left_run` 在 `P0 = []` 时照走（`probe3`
   读到 `start` 直接 accept），即「整格左边就是 `start`」是合法入口，不是坏态；
   `bad` 只在 `probe1` 见到非 `sep` 的左邻时触发，本卡入口保证不会走到。
3. **相位级无 `Sum.inl` 落点**：`pdelta` 语义是「接受 = 相位跃迁」，
   故「落 accept」在子机层表达（`shift_runL` / `stepV2ShiftL_shift_accept`）；
   端到端 `Sum.inl accP` 需终结相位机或改 `pdelta`（与右向版同一缺口）。
-/

end StepV2ShiftL
end PvsNP
