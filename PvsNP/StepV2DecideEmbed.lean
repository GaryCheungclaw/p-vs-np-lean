/-
# L7bz · 前缀嵌入：`stepV2` 前 47 步 → `stepV2Wire` 的 base 相位（48 步落接线）

交接卡：`CARD_L7bz_前缀嵌入.md`。只新增，不改已有文件。

现状：`StepV2DecideWire` 已接「出口 → `phAcc` → 停机」，但把 48 步前缀当**前提**收下。
本文件补嵌入，并订正一个计数细节：

* 状态嵌入 `embSt`：`inl p ↦ inl (base p)`、`inr ⟨p,q⟩ ↦ inr ⟨base p,q⟩`
  （`QphD (.base p) = Qph p` 是定义等式）；
* **前 47 步逐字相同**（`base_sim47`）：第 48 步才是分叉点——
  `stepV2_run2` 的 48 步末尾正好是 `rew5` 子机 accept 那一步：老系统
  `Ph.next rew5 = rew5` 自环回 `(rew5, go)`，接线系统 `nextW rew5 = phAcc`
  直接跃迁。故**接线机第 48 步就落 `⟨phAcc, unit⟩`**（`stepV2Decide_48`），
  第 49 步真停机（`stepV2Decide_48_halt`），不是「48 + 2」。

57 步差异：57 那套是 `stepV2Shift`（相位 `PhS`，多 `phShift`、9 步挪头机），
状态类型与 `PhD` 不同且 `phShift` 在 `PhD` 里无对应物，需另做嵌入，留给孩子。
-/
import PvsNP.StepV2DecideWire
import PvsNP.StepV2Compose

namespace PvsNP
namespace StepV2DecideEmbed

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Decide
open PvsNP.StepV2DecideWire
open PvsNP.StepV2Compose
open PvsNP.StepV2Shift (exitTail)

set_option autoImplicit false
set_option maxRecDepth 40000

abbrev G : Type := Option V3Sym

/-! ## 1. 状态嵌入：九相位 ↦ `base` 半边 -/

/-- 状态嵌入：相位 `p ↦ base p`，子机状态原样（`QphD (.base p)` 就是 `Qph p`）。 -/
def embSt (v s' : ℕ) : St (stepV2 v s') → St (stepV2Wire v s')
  | Sum.inl p => Sum.inl (PhD.base p)
  | Sum.inr ⟨p, q⟩ => Sum.inr ⟨PhD.base p, q⟩

/-- 构型嵌入（带面三件不动）。 -/
def embCfg (v s' : ℕ) (c : Cfg (St (stepV2 v s')) G) : Cfg (St (stepV2Wire v s')) G :=
  ⟨embSt v s' c.state, c.left, c.head, c.right⟩

/-- 运行态上的嵌入就是 `runSt (base p)`。 -/
@[simp] theorem embSt_runSt (v s' : ℕ) (p : Ph) (q : Qph p) :
    embSt v s' (runSt p q) = runSt (PhD.base p) q := rfl

/-! ## 2. 前 47 步逐字相同

`MphD (.base p) = Mph p`、`nextW (.base p) = .base (Ph.next p)`（`p ≠ rew5`）都是
定义等式，故 47 步里每一步两机同 `δ`、同 `move`。第 48 步是 `rew5` 子机 accept：
老系统自环、接线系统跃迁，分叉从这里开始（被接线吞成 `phAcc`）。 -/
theorem base_sim47 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTMW v s').run 47 (embCfg v s' (entryV2 v s'))
      = embCfg v s' ((phaseTM (stepV2 v s')).run 47 (entryV2 v s')) := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## 3. 第 48 步：`rew5` accept ⇒ 接线机直接跃迁 `phAcc`

`stepV2_run2` 的 48 步末端（`rew5 / go`、带面 `start · hd · (b v · sep) · E`）
在老系统恰是「`rew5` 子机 accept 后自环」的构型；接线机同一位置把这次 accept
吞成 `rew5 ↦ phAcc`，故 48 步直接落 `⟨phAcc, unit⟩`（带面相同）。 -/
theorem stepV2Decide_48 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTMW v s').run 48 (embCfg v s' (entryV2 v s'))
      = ⟨runSt PhD.phAcc PUnit.unit, [], some V3Sym.start,
          some V3Sym.hd ::
            (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s')⟩ := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-- 48 步后不停机（状态仍是 `inr`）。 -/
theorem stepV2Decide_48_not_halted (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ¬ (phaseTMW v s').halted
        ((phaseTMW v s').run 48 (embCfg v s' (entryV2 v s'))) := by
  rw [stepV2Decide_48 v s' hv hs]
  simp [TM.halted, phaseTMW, runSt]

/-! ## 4. 主定理：48 + 1 步真停机 -/

/-- **`stepV2Decide_48_halt`**：48 步到 `⟨phAcc, unit⟩`，再 1 步落 `Sum.inl`
（`phase_run_wire_one`）。合计 **49 步**停机。 -/
theorem stepV2Decide_48_halt (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTMW v s').run 49 (embCfg v s' (entryV2 v s'))
      = haltAccW v s' []
          (some V3Sym.hd ::
            (ShiftRightV3TM.emb [V3Sym.b v, V3Sym.sep] ++ exitTail s'))
          (some V3Sym.start) := by
  have h49 : (49 : ℕ) = 48 + 1 := rfl
  rw [h49, TM.run_add, stepV2Decide_48 v s' hv hs]
  exact phase_run_wire_one v s' _ _ (some V3Sym.start)

/-- `phase_run_wire` 的出口口径核对：若把第 47 步的状态当成「出口前一步」，
其相位是 `base rew5`、子机在 `rew5` 中途（不是 `go`），故本嵌入用 48 步落 `phAcc`
直接对接，无需经过 `exitCfg`。 -/
theorem exitCfg_not_on_path (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTMW v s').run 48 (embCfg v s' (entryV2 v s')) ≠ exitCfg v s' [] [] := by
  rw [stepV2Decide_48 v s' hv hs]
  simp [exitCfg, runSt]

/-! ## 5. 57 步差异（明写，留给下一卡） -/

/-!
57 步那条走 `stepV2Shift`：状态 `St (stepV2Shift)` 的相位是 `PhS = Ph + phShift`，
第 48 步跃迁落 `phShift`（挪头机 9 步）。与 `PhD` 的对应只能是
`PhS.base p ↦ PhD.base p`，而 `phShift` 无对应物：`phAcc` 是停机标签
（`nextW` 接 `Sum.inl`），`phShift` 还要再跑 9 步。要表达「48 + 9」得先给 `PhD`
加 `phShift` 相位并重证接线——另一套嵌入。
-/

/-! ## 6. 公理表 -/

#print axioms embSt_runSt
#print axioms base_sim47
#print axioms stepV2Decide_48
#print axioms stepV2Decide_48_halt

end StepV2DecideEmbed
end PvsNP
