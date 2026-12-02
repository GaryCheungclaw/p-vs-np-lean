/-
# L7bc · 48 → 9 的状态嵌入：把 `stepV2_run2` 与 `stepV2Shift_run` 合成一条 57 步

交接卡：`CARD_L7bc_48加9合成.md`。只新增，不改已有文件；只做右向。

* 老系统 `stepV2`（48 步出口 `runSt Ph.rew5 RewindV3TM.start`，`2e57e14`）；
* 新系统 `stepV2Shift`（`rew5 ↦ phShift`、挪头机，9 步，`f6bbe3c`）。

嵌入：相位 `Ph` ↦ `PhS .base`（前 47 步都停在 `rew1…writeS`，两系统子机逐字相同，
`MphS (.base p) = Mph p`、`nextS (.base p) = .base (next p)` 均为定义等式），
第 48 步的相位跃迁在老系统落 `rew5`、在新系统落 `phShift`（`nextS` 的关键改写）。
故 48 步在新系统里给出 `shiftHome`，再跑 9 步即 `stepV2Shift_run`。
-/
import PvsNP.StepV2Shift
import PvsNP.StepFinal2

namespace PvsNP
namespace StepV2Compose

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepTMV2
open PvsNP.StepV2Shift
open PvsNP.StepFinal2

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 1. 两条入口（同一带面，不同相位系统） -/

/-- 老系统入口（与 `stepV2_run2` 的起点逐字一致）。 -/
def entryV2 (v s' : ℕ) : Cfg (St (stepV2 v s')) G :=
  ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, StepFinal.R0 v s'⟩

/-- **嵌入入口**：相位 `base rew1`、子机 `go`（`QphS (.base .rew1) = RewindV3TM.St` 是定义等式）。 -/
def entryS (v s' : ℕ) : Cfg (St (stepV2Shift v s')) G :=
  ⟨runSt (.base Ph.rew1) RewindV3TM.St.go, [], some V3Sym.start, StepFinal.R0 v s'⟩

/-! ## 2. `embed_sim`：前 48 步在嵌入下状态逐字相同 -/

/-- **`embed_sim`**：新系统从嵌入入口跑 48 步，状态落到 `(phShift, go)`，
且带面三件（`left / head / right`）与老系统 48 步出口逐字相同。
`v, s' < 2 ⇒` 4 个具体例，`decide` 直接核（每例 48 步的合成已被前两线证过）。 -/
theorem embed_sim (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2Shift v s')).run 48 (entryS v s')).state
        = runSt PhS.phShift ShiftRightV3TM.tm.start ∧
    ((phaseTM (stepV2Shift v s')).run 48 (entryS v s')).left
        = ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).left ∧
    ((phaseTM (stepV2Shift v s')).run 48 (entryS v s')).head
        = ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).head ∧
    ((phaseTM (stepV2Shift v s')).run 48 (entryS v s')).right
        = ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).right := by
  simp only [entryV2, entryS]
  rw [StepFinal2.stepV2_run2 v s' hv hs]
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 3. 老系统 48 步出口带面 = `shiftHome` 的字面分量 -/

/-- 48 步出口的左带为空、读头在 `start` 上、右带 = `hd · (b v · sep) · E`。 -/
theorem exit48_home (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).left = [] ∧
    ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).head = some V3Sym.start ∧
    ((phaseTM (stepV2 v s')).run 48 (entryV2 v s')).right
      = some V3Sym.hd :: (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s') := by
  simp only [entryV2]
  rw [StepFinal2.stepV2_run2 v s' hv hs]
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-- **48 步恰落 `shiftHome`**：嵌入下老系统 48 步 = 新系统挪头相位入口。 -/
theorem run48_shiftHome (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2Shift v s')).run 48 (entryS v s') = shiftHome v s' := by
  simp only [shiftHome]
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 4. 57 步：合成整条 -/

/-- **`stepV2_shift_right_run`（57 步，右向）**：从老入口起跑，
前 48 步到 `shiftHome`，后 9 步挪头落 `phShift` 起点、带面 = 挪一格后：
`start · (b v · sep) · hd · E`（读头在 `sep` 上，即「头右移一格」）。 -/
theorem stepV2_shift_right_run (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2Shift v s')).run 57 (entryS v s')
      = ⟨runSt PhS.phShift ShiftRightV3TM.tm.start,
          ShiftRightV3TM.emb [V3Sym.b v] ++ [some V3Sym.start],
          some V3Sym.sep,
          some V3Sym.hd :: exitTail s'⟩ := by
  change (phaseTM (stepV2Shift v s')).run (48 + 9) (entryS v s') = _
  rw [TM.run_add (m := 48) (n := 9), run48_shiftHome v s' hv hs]
  exact stepV2Shift_run v s' hv hs

/-- 只取状态：57 步后仍在 `(phShift, go)`。 -/
theorem stepV2_shift_right_run_state (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2Shift v s')).run 57 (entryS v s')).state
      = runSt PhS.phShift ShiftRightV3TM.tm.start := by
  rw [stepV2_shift_right_run v s' hv hs]

/-! ## 5. `decide` 小测 -/

/-- 小测：`v = s' = 1` 时 57 步后读头落在 `sep` 上（挪一格）。 -/
example : ((phaseTM (stepV2Shift 1 1)).run 57 (entryS 1 1)).head = some V3Sym.sep := by
  decide

/-- 小测：57 步完整落在 `stepV2_shift_right_run` 给的字面量上。 -/
example :
    (phaseTM (stepV2Shift 1 1)).run 57 (entryS 1 1)
      = ⟨runSt PhS.phShift ShiftRightV3TM.tm.start,
          ShiftRightV3TM.emb [V3Sym.b 1] ++ [some V3Sym.start],
          some V3Sym.sep,
          some V3Sym.hd :: exitTail 1⟩ := by
  decide

/-! ## 6. 公理表 -/

#print axioms embed_sim
#print axioms exit48_home
#print axioms run48_shiftHome
#print axioms stepV2_shift_right_run
#print axioms stepV2_shift_right_run_state

end StepV2Compose
end PvsNP
