/-
# L7bh · 镜像搬带桥：48 步出口 → 左向挪头入口

交接卡：`CARD_L7bh_镜像搬带.md`。

**结论：不用造新机。** 48 步出口带面是

  `start · hd · b v · sep · E`   （`hd` 在整格左边）

而左向入口（`StepV2ShiftL.shiftHomeL`）要的是

  `start · b v · sep · hd · E`   （`hd` 在整格右边）

两者只差「`hd` 越过整格 `(b v · sep)`」这一步，而这正好是既有
`ShiftRightV3TM.right_run` 的形态（`P = []`、`B = [b v]`、`k = 1`）：
`0 + 4·1 + 5 = 9` 步搬完，带面**逐字相等**。

为什么不能只「改入口等式」：左挪头机 `left_run` 的入口形态硬性要求
`hd` 在整格右侧（`emb P0 ++ emb C ++ sep ++ hd :: E`），`go`/`scan`
阶段见到 `hd` 就停，所以 `start · hd · b v · sep` 进不去（会落 `bad`）；
入口等式无法改写成同一台机器能吃的形状。但「搬带」本身不需要新机器——
右挪头机已是现成的翻转器，9 步即可，且步数 ≤ 左向那 14 步。
-/
import PvsNP.StepV2Compose
import PvsNP.StepV2ShiftL

namespace PvsNP
namespace TapeMirror

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepV2Compose
open PvsNP.StepV2Shift
open PvsNP.StepV2ShiftL
open PvsNP.StepTMV2

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 0. 两条尾部逐字相同 -/

/-- 右向出口尾部与左向出口尾部是同一串符号（两个 `emb` 都是 `List.map some`）。 -/
theorem exitTail_eq_exitTailL (s' : ℕ) : exitTail s' = exitTailL s' := rfl

/-! ## 1. 桥本体：9 步把 `hd` 搬到整格右侧 -/

/-- **镜像搬带桥**：从 48 步出口带面 `start · hd · b v · sep · E`
起跑既有右挪头机（`P = []`、`B = [b v]`），9 步后子机落 `done`，
带面变成左向入口形态 `start · b v · sep · hd · E`，与
`ShiftLeftV3TM.tapeΓ (shiftHomeL v s')` **逐字相等**。 -/
theorem mirror_bridge (v s' : ℕ) (hv : v < 2) :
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
      = ShiftLeftV3TM.tapeΓ (shiftHomeL v s') := by
  have hb : V3Sym.b v = .b 0 ∨ V3Sym.b v = .b 1 := by
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hB : ShiftRightV3TM.AllBits [V3Sym.b v] := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs; exact hb
  have hE : exitTail s' ≠ [] := by simp [exitTail]
  have hne : ∀ s ∈ ([] : List V3Sym), s ≠ V3Sym.hd := by simp
  obtain ⟨hst, htp⟩ := ShiftRightV3TM.right_run ([] : List V3Sym) [V3Sym.b v]
    (exitTail s') hB hE hne
  have hlen : (9 : ℕ) = ([] : List V3Sym).length + 4 * [V3Sym.b v].length + 5 := by simp
  refine ⟨?_, ?_⟩
  · rw [hlen]; exact hst
  · rw [hlen]
    refine htp.trans ?_
    rw [shiftHomeL_tape]
    simp [ShiftRightV3TM.emb, ShiftLeftV3TM.emb, exitTail, exitTailL]

/-- 步数口径：`P = []`、`B = [b v]`（`k = 1`）时 `0 + 4·1 + 5 = 9`。 -/
theorem mirror_steps : ([] : List V3Sym).length + 4 * [V3Sym.b 0].length + 5 = 9 := by
  simp

/-! ## 2. 接到真实 48 步出口 -/

/-- **`mirror_bridge_exit48`**：直接把桥接到 `exit48_home` 的真实出口上——
老相位系统 48 步出口（左带空、读头在 `start`、右带 `hd · (b v · sep) · E`）
经 9 步右挪头机翻带后，带面与左向入口 `shiftHomeL` **逐字相等**。 -/
theorem mirror_bridge_exit48 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftRightV3TM.tapeΓ
      (ShiftRightV3TM.tm.run 9
        (⟨ShiftRightV3TM.St.go, [],
          ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).head,
          ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).right⟩ :
          Cfg ShiftRightV3TM.St G))
      = ShiftLeftV3TM.tapeΓ (shiftHomeL v s') := by
  obtain ⟨-, h2, h3⟩ := exit48_home v s' hv hs
  have h := (mirror_bridge v s' hv).2
  simpa [h2, h3] using h

/-- 出口左带为空、读头在 `start`（`exit48_home` 的另两条，搬带的前提）。 -/
theorem exit48_shape (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).left = [] ∧
    ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).head = some V3Sym.start := by
  obtain ⟨h1, h2, -⟩ := exit48_home v s' hv hs
  exact ⟨h1, h2⟩

/-- **拼图口径（48 + 9 + 14）**：48 步出口经 9 步翻带落左向入口，
再按 `stepV2ShiftL_run` 跑 14 步，`hd` 已左移一格、回到带首 `start`。 -/
theorem bridge_then_left_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ShiftLeftV3TM.tapeΓ ((phaseTM (stepV2ShiftL v s')).run 14 (shiftHomeL v s'))
      = some V3Sym.start ::
          (some V3Sym.hd ::
            (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTailL s')) :=
  stepV2ShiftL_run_tape v s' hv hs

#print axioms exitTail_eq_exitTailL
#print axioms mirror_bridge
#print axioms mirror_bridge_exit48
#print axioms exit48_shape
#print axioms bridge_then_left_run

end TapeMirror
end PvsNP
