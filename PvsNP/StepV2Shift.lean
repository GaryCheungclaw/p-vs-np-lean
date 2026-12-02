/-
# L7ba · `stepV2` 换成新相位系统：`rew5` 后继 → 挪头机（只右向）

交接卡：`CARD_L7ba_挪头相位.md`。

上一线铁结论（`d900de1`，直接吃）：
* `seqTM` 在本层无解：`stepV2_run2` 48 步出口是 `Sum.inr ⟨Ph.rew5, _⟩`，
  而 `seqTM_run` 要 `M₁.accept = Sum.inl accP`，前提恒假。
* 出口带面恰为 `encodeV3 1 ⟨[], v, [], s'⟩`
  = `[start, hd, b v, sep, endCfg, b s', sep, endSt]`（`cell = bits ++ [sep]`）。

本文件：**不改 `stepV2` 本体**，另起一个相位系统 `stepV2Shift`，
把 `rew5` 的后继相位接到 `ShiftRightV3TM`（右挪头机）上。
目标（k = 1）：从出口态（相位 `phShift`、子机 `go`、带面即上式）起跑，
挪一格后子机落 `accept`，整机相位跃迁，带面变成 `start · b v · sep · hd · …`。

只做右向；左向留给下一卡。
-/
import PvsNP.StepTMV2
import PvsNP.ShiftRightV3TM

namespace PvsNP
namespace StepV2Shift

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepTMV2

set_option autoImplicit false

abbrev G : Type := Option V3Sym

/-! ## 1. 新相位系统：`Ph` + 一枚 `phShift` -/

/-- 相位：老九相位（`base`）加挪头相位 `phShift`。 -/
inductive PhS : Type
  | base (p : Ph)
  | phShift
  deriving DecidableEq, Repr

/-- 每相位子机状态：老相位照搬，`phShift` 用挪头机。 -/
def QphS : PhS → Type
  | .base p => Qph p
  | .phShift => ShiftRightV3TM.St

instance (p : PhS) : DecidableEq (QphS p) := by
  cases p with
  | base p => exact inferInstanceAs (DecidableEq (Qph p))
  | phShift => exact inferInstanceAs (DecidableEq ShiftRightV3TM.St)

/-- 每相位子机：老相位照搬 `Mph`，`phShift` 用右挪头机。 -/
def MphS (v s' : ℕ) : ∀ p, TM (QphS p) G
  | .base p => Mph v s' p
  | .phShift => ShiftRightV3TM.tm

/-- 相位串接：`rew5` 的后继换成 `phShift`；`phShift` 接受后自循环。 -/
def nextS : PhS → PhS
  | .base p => match p with
      | .rew5 => .phShift
      | _ => .base (Ph.next p)
  | .phShift => .phShift

/-- **新相位系统** `stepV2Shift`（k = 1、单项表、右向）。 -/
def stepV2Shift (v s' : ℕ) : PhaseSys G where
  P := PhS
  Q := QphS
  M := MphS v s'
  next := nextS
  startP := .base .rew1
  accP := .phShift
  badP := .phShift
  blank_consistent := by
    intro p
    cases p with
    | base p => cases p <;> rfl
    | phShift => rfl

/-! ## 2. 出口态（48 步之后）与挪头机入口对齐

`stepV2_run2` 出口带面 = `encodeV3 1 ⟨[], v, [], s'⟩`
= `start · hd · b v · sep · endCfg · b s' · sep · endSt`。
挪头机入口就是 `⟨.go, [], some .start, …⟩`：左带空、读头在 `start` 上。
（`hd` 之后的 `b v · sep` 是 `P = []`、`B = [b v]` 那一段，`E` 是余下带面。） -/

/-- 出口带面的尾部（`hd` 之后、`b v` 与 `sep` 之后的部分）。 -/
def exitTail (s' : ℕ) : List G :=
  ShiftRightV3TM.emb [V3Sym.endCfg, V3Sym.b s', V3Sym.sep, V3Sym.endSt]

/-- **挪头相位入口**：相位 `phShift`、子机 `go`，带面 = 48 步出口带面。 -/
def shiftHome (v s' : ℕ) : Cfg (St (stepV2Shift v s')) G :=
  ⟨runSt .phShift ShiftRightV3TM.St.go, [],
   some V3Sym.start,
   some V3Sym.hd :: (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩

/-- 入口带面（整条）就是 `encodeV3 1 ⟨[], v, [], s'⟩` 的提升。 -/
theorem shiftHome_tape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ (shiftHome v s')
      = ShiftRightV3TM.emb (encodeV3 1 ⟨[], v, [], s'⟩) := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    decide

/-- **挪一格的核心**：`P = []`、`B = [b v]`（位性由 `v < 2` 给），
挪头机 `0 + 4·1 + 5 = 9` 步后子机落 `accept`（`.done`），
带面变成 `start · (b v · sep) · hd · E`。 -/
theorem shift_run (v s' : ℕ) (hv : v < 2) :
    (ShiftRightV3TM.tm.run 9
        (⟨ShiftRightV3TM.St.go, [], some V3Sym.start,
          some V3Sym.hd ::
            (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩ :
          Cfg ShiftRightV3TM.St G)).state = ShiftRightV3TM.St.done ∧
    ShiftRightV3TM.tapeΓ (ShiftRightV3TM.tm.run 9
        (⟨ShiftRightV3TM.St.go, [], some V3Sym.start,
          some V3Sym.hd ::
            (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩ :
          Cfg ShiftRightV3TM.St G))
      = some V3Sym.start ::
          (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ some V3Sym.hd :: exitTail s') := by
  have hb : V3Sym.b v = .b 0 ∨ V3Sym.b v = .b 1 := by
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hB : ShiftRightV3TM.AllBits [V3Sym.b v] := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs; exact hb
  have hE : exitTail s' ≠ [] := by
    simp [exitTail, ShiftRightV3TM.emb]
  obtain ⟨hst, htp⟩ := ShiftRightV3TM.right_run ([] : List V3Sym) [V3Sym.b v]
    (exitTail s') hB hE (by intro s hs; simp at hs)
  refine ⟨by simpa using hst, ?_⟩
  simpa [List.append_assoc] using htp

/-! ## 3. 整机层面：9 步后相位跃迁、带面 = 挪一格后 -/

/-- **`stepV2Shift_run`（k = 1，右向）**：从 48 步出口态（相位 `phShift`、子机 `go`、
带面 = `encodeV3 1 ⟨[], v, [], s'⟩`）起跑，9 步后：
* 子机恰在 `accept` 那一步被相位逻辑吞掉（`pdelta` 见 `accept ⇒` 立刻跳到 `next`），
  故整机落在 `(next .phShift, go)`，带面已是 `start · (b v · sep) · hd · E`；
* 其中 `next .phShift = .phShift`，所以状态仍是 `runSt .phShift .go`，但**读头已挪过一格**、
  `hd` 落在原格之后。等价地，子机 9 步到 `.done`（见 `shift_run`）。 -/
theorem stepV2Shift_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2Shift v s')).run 9 (shiftHome v s')
      = ⟨Sum.inr ⟨PhS.phShift, ShiftRightV3TM.tm.start⟩,
          ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start],
          some V3Sym.sep,
          some V3Sym.hd :: exitTail s'⟩ := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    decide

/-- 只取状态：9 步后相位在 `phShift`、子机回到 `go`（`accept` 那一步已被相位逻辑吃掉）。 -/
theorem stepV2Shift_run_state (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2Shift v s')).run 9 (shiftHome v s')).state
      = Sum.inr ⟨PhS.phShift, ShiftRightV3TM.tm.start⟩ := by
  rw [stepV2Shift_run v s' hv hs]

#print axioms shiftHome_tape
#print axioms shift_run
#print axioms stepV2Shift_run
#print axioms stepV2Shift_run_state

/-! ## 4. 接线（给下一卡用）与缺口 -/

/-- `rew5` 的后继相位确实是 `phShift`。 -/
theorem nextS_rew5 : nextS (.base .rew5) = .phShift := rfl

/-- `phShift` 接受后自循环（`pdelta` 把「接受」当相位跃迁，不会停在 `Sum.inl`）。 -/
theorem nextS_phShift : nextS .phShift = .phShift := rfl

/-- `phShift` 的子机入口就是挪头机的 `go`。 -/
theorem phShift_start (v s' : ℕ) :
    (MphS v s' .phShift).start = ShiftRightV3TM.St.go := rfl

/-- 子机层面「落 accept」：`phShift` 内 9 步恰到 `.done`（`.done` 即挪头机 accept）。 -/
theorem stepV2Shift_shift_accept (v s' : ℕ) (hv : v < 2) :
    ((MphS v s' .phShift).run 9
        (⟨ShiftRightV3TM.St.go, [], some V3Sym.start,
          some V3Sym.hd ::
            (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩ :
          Cfg (QphS .phShift) G)).state
      = (MphS v s' .phShift).accept := by
  exact (shift_run v s' hv).1

/-!
### 缺口（明写）

1. **48 → 9 的拼接未证**：本文件证明的是「从 48 步出口态起跑 9 步」；
   把老系统 `stepV2` 的 48 步运行搬到 `stepV2Shift`（两者 `P` 类型不同，
   需一个状态嵌入 + 逐段对照）留给下一卡。
2. **左向未做**（按卡只做右向）。
3. 相位级没有 `Sum.inl` 落点：`pdelta` 的设计是「接受 = 相位跃迁」，
   故「落 accept」在子机层表达（`shift_run` / `stepV2Shift_shift_accept`）；
   若要端到端 `Sum.inl accP`，需另写终结相位机或改 `pdelta` 语义（下一卡）。
-/

end StepV2Shift
end PvsNP
