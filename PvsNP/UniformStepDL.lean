import PvsNP.UniformStepWire
import PvsNP.PhaseNoHaltD
import PvsNP.PatchStateTM

/-!
# P33 C3：`stay` / `left` 的整步主规格 + 闸门 + 与旧机一致性

起点 `5763b0e`，接 `UniformStepWire`（它只做了 `Dir.right`）。本文件只**新增**。

交付（`Dir.stay` 与 `Dir.left` 各一套，全部零参数、吃 `PhaseNoHaltD` 的闸门）：

1. `gate_stay` / `gate_left`：`patchSymFrom` 相位跑到 `halt` 之前不停机
   （把 `PhaseNoHaltD.patchSymFrom_noHalt_stay/_left` 搬到 `hw :: regionRight` 布局上，
   上界与主规格步数同一个数：没有填充步）；
2. `stepRTM_run_stay` / `stepRTM_run_left`：整步机 `stepRTM`（= `patchSymFrom ▸ 换相 ▸
   setStateFrom`）入口带形 → 出口带形**逐字**，闭式步数 `N1 + 1 + (2q'+2q+12)`；
3. `stepRTM_noHalt_stay` / `_left`：`N1 + 1 + (2q'+2q+10)` 步内不停机
   （`+10` 不是 `+12`：`setStateFrom_run` 末 2 步是 `donePad`）；
4. `agree_patchState_stay` / `_left`：与旧机 `patchStateTM q' W g' d` 的**逐字一致性**
   （同一段带子、`q'` 与 `W` 显式在带上）。

带形（`stay` / `left` 的出口载荷与 `right` 不同——头标落在**本格**（`stay`，符号改 `g'`）
或**左邻格**（`left`，`headcell W w`），不再是 `rtPayload`）：

```
stay 出口: cellsOf vsL ++ headcell W g' ++ cell W u ++ cellsOf vsR
left 出口: cellsOf vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf vsR
```

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace UniformStepDL

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.UniformStep
open PvsNP.UniformStepWire
open PvsNP.UniformState.SetStateFrom
open PvsNP.PatchState (patchStateTM patchState_run_stay patchState_run_left)
open PvsNP.PrepSeqH (NoHaltG)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## 0. 步数与出口载荷 -/

/-- `Dir.stay` 第一步（`patchSymFrom`）的步数（与 `patchSymFrom_stay` 同一个数）。 -/
abbrev stepsPSD (W g' q' v u : ℕ) (vsL vsR : List ℕ) : ℕ :=
  2 * (rtCellsIn W v u vsL vsR).length + 2 * (W + g' + q' + 5)
    + 2 * (cellsOf W vsL).length + 2 * W + 9

/-- `Dir.left` 第一步的步数（与 `patchSymFrom_left` 同一个数）。 -/
abbrev stepsPSL (W g' q' v u w : ℕ) (vsL' vsR : List ℕ) : ℕ :=
  2 * (rtCellsIn W v u (vsL' ++ [w]) vsR).length + 2 * (W + g' + q' + 5)
    + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9

/-- `stay` 出口载荷：符号改在**同一格**上（旧头标格变成 `headcell W g'`）。 -/
abbrev rtPayloadStay (W g' u : ℕ) (vsL vsR : List ℕ) : List ΓH :=
  cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR

/-- `left` 出口载荷：头标挪到**左邻格**（`headcell W w`），`g'` 写在本格。 -/
abbrev rtPayloadLeft (W g' u w : ℕ) (vsL' vsR : List ℕ) : List ΓH :=
  cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf W vsR

/-! ## 1. 闸门：`stay` / `left` 跑到 `halt` 之前不停机 -/

/-- **闸门（`stay`）**。 -/
theorem gate_stay (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    ∀ t, t < stepsPSD W g' q' v u vsL vsR →
      (patchSymFrom.run t
        (⟨PS.pre, entryL n q q', hs,
          rtCellsIn W v u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ : Cfg PS ΓH)).state
        ≠ PS.halt := by
  have hnh := PvsNP.PhaseNoHaltD.patchSymFrom_noHalt_stay W g' q' v u vsL vsR
    (entryL n q q') rest hW hWg hv hg1 hq1
  have e : (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR
          ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩ : Cfg PS ΓH)
      = (⟨PS.pre, entryL n q q', hs,
          rtCellsIn W v u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ : Cfg PS ΓH) := by
    rw [PvsNP.PhaseNoHaltD.pRegion_bridge W g' q' Dir.stay rest (by omega) hg1 hq1]
  have hnh' : NoHaltG patchSymFrom (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR
          ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ : Cfg PS ΓH)
      (stepsPSD W g' q' v u vsL vsR) := NoHaltG.congr e hnh
  intro t ht h
  exact hnh' t ht (Or.inl h)

/-- **闸门（`left`）**。 -/
theorem gate_left (n q q' W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W) (hne0 : vsL' ≠ [])
    (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    ∀ t, t < stepsPSL W g' q' v u w vsL' vsR →
      (patchSymFrom.run t
        (⟨PS.pre, entryL n q q', hs,
          rtCellsIn W v u (vsL' ++ [w]) vsR
            ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ : Cfg PS ΓH)).state
        ≠ PS.halt := by
  have hnh := PvsNP.PhaseNoHaltD.patchSymFrom_noHalt_left W g' q' v u w vsL' vsR
    (entryL n q q') rest hW hWg hv hvw hne0 hg1 hq1
  have e : (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR
          ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩ : Cfg PS ΓH)
      = (⟨PS.pre, entryL n q q', hs,
          rtCellsIn W v u (vsL' ++ [w]) vsR
            ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ : Cfg PS ΓH) := by
    rw [PvsNP.PhaseNoHaltD.pRegion_bridge W g' q' Dir.left rest (by omega) hg1 hq1]
  have hnh' : NoHaltG patchSymFrom (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR
          ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ : Cfg PS ΓH)
      (stepsPSL W g' q' v u w vsL' vsR) := NoHaltG.congr e hnh
  intro t ht h
  exact hnh' t ht (Or.inl h)

/-! ## 2. 主规格（`stay`） -/

/-- **整步（`d = stay`）主规格**：符号改在**同一格**，头标留原位，状态段 `entryL → exitL`。

步数 **`N1 + 1 + (2q' + 2q + 12)`**（`N1 = stepsPSD`；`+12` 含末 2 步 `donePad`）。 -/
theorem stepRTM_run_stay (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    stepRTM.run (stepsPSD W g' q' v u vsL vsR + 1 + stepsSSt q q')
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      = ⟨Sum.inr SSt.done, exitL n q q', hs,
          rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ := by
  refine stepRTM_run_glue (stepsPSD W g' q' v u vsL vsR)
    (⟨PS.pre, entryL n q q', hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ : Cfg PS ΓH)
    (⟨PS.halt, entryL n q q', hs,
      rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
      Cfg PS ΓH)
    (fun t ht => gate_stay n q q' W g' v u vsL vsR rest hW hWg hv hg1 hq1 t ht)
    (patchSymFrom_stay W g' q' v u vsL vsR (entryL n q q') rest hW hWg hv hg1 hq1)
    rfl (stepsSSt q q')
    (⟨SSt.done, exitL n q q', hs,
      rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
      Cfg SSt ΓH)
    (⟨SSt.s0, entryL n q q', hs,
      rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
      Cfg SSt ΓH)
    (setStateFrom_run n q q' hn hq1
      (rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest)) rfl

/-! ## 3. 主规格（`left`） -/

/-- **整步（`d = left`）主规格**：头标挪到左邻格 `w`，`g'` 写在本格。

步数 **`N1 + 1 + (2q' + 2q + 12)`**（`N1 = stepsPSL`）。 -/
theorem stepRTM_run_left (n q q' W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    stepRTM.run (stepsPSL W g' q' v u w vsL' vsR + 1 + stepsSSt q q')
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      = ⟨Sum.inr SSt.done, exitL n q q', hs,
          rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ := by
  refine stepRTM_run_glue (stepsPSL W g' q' v u w vsL' vsR)
    (⟨PS.pre, entryL n q q', hs,
      rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
      Cfg PS ΓH)
    (⟨PS.halt, entryL n q q', hs,
      rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
      Cfg PS ΓH)
    (fun t ht => gate_left n q q' W g' v u w vsL' vsR rest hW hWg hv hvw hne0 hg1 hq1 t ht)
    (patchSymFrom_left W g' q' v u w vsL' vsR (entryL n q q') rest hW hWg hv hvw hne0 hg1 hq1)
    rfl (stepsSSt q q')
    (⟨SSt.done, exitL n q q', hs,
      rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
      Cfg SSt ΓH)
    (⟨SSt.s0, entryL n q q', hs,
      rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
      Cfg SSt ΓH)
    (setStateFrom_run n q q' hn hq1
      (rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest)) rfl

/-! ## 4. 全程不停机（`stay` / `left`） -/

/-- **整步（`stay`）全程不停机**：`N1 + 1 + (2q' + 2q + 10)` 步内从未落到 `inr SSt.done`。 -/
theorem stepRTM_noHalt_stay (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    NoHaltG stepRTM
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      (stepsPSD W g' q' v u vsL vsR + 1 + stepsSStReal q q') := by
  have hg : ∀ t, t < stepsPSD W g' q' v u vsL vsR →
      (patchSymFrom.run t (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
        Cfg PS ΓH)).state ≠ PS.halt :=
    fun t ht => gate_stay n q q' W g' v u vsL vsR rest hW hWg hv hg1 hq1 t ht
  have hA : NoHaltG stepRTM
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      (stepsPSD W g' q' v u vsL vsR) := by
    intro j hj
    rw [run_inl j ⟨PS.pre, entryL n q q', hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      (fun t ht => hg t (by omega))]
    rintro (e | e) <;> exact inl_ne_done _ e
  have he1 : stepRTM.run (stepsPSD W g' q' v u vsL vsR)
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      = ⟨Sum.inl PS.halt, entryL n q q', hs,
          rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ := by
    rw [run_inl _ _ hg,
      patchSymFrom_stay W g' q' v u vsL vsR (entryL n q q') rest hW hWg hv hg1 hq1]
  have hB : NoHaltG stepRTM
      ⟨Sum.inl PS.halt, entryL n q q', hs,
        rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rintro (e | e) <;> exact inl_ne_done PS.halt e
  have hC : NoHaltG stepRTM
      ⟨Sum.inr SSt.s0, entryL n q q', hs,
        rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      (stepsSStReal q q') := by
    intro j hj
    have hr : stepRTM.run j
        (⟨Sum.inr SSt.s0, entryL n q q', hs,
          rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
          Cfg (PS ⊕ SSt) ΓH)
        = ⟨Sum.inr (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
            Cfg SSt ΓH).state,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
            Cfg SSt ΓH).left,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
            Cfg SSt ΓH).head,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
            Cfg SSt ΓH).right⟩ :=
      run_inr j ⟨SSt.s0, entryL n q q', hs,
        rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
    rw [hr]
    have hnh := PvsNP.PhaseNoHalt.StateSeg.setStateFrom_noHalt n q q' hn hq1
      (rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest)
    rintro (e | e)
    · exact hnh j hj (Or.inl (Sum.inr.inj e))
    · exact hnh j hj (Or.inr (Sum.inr.inj e))
  have he2 : stepRTM.run (stepsPSD W g' q' v u vsL vsR + 1)
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      = ⟨Sum.inr SSt.s0, entryL n q q', hs,
          rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ := by
    rw [TM.run_add (M := stepRTM) (stepsPSD W g' q' v u vsL vsR) 1, he1,
      show stepRTM.run 1
          (⟨Sum.inl PS.halt, entryL n q q', hs,
            rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
            Cfg (PS ⊕ SSt) ΓH)
        = stepRTM.step
          (⟨Sum.inl PS.halt, entryL n q q', hs,
            rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ :
            Cfg (PS ⊕ SSt) ΓH) from rfl,
      step_switch]
  exact NoHaltG.add (NoHaltG.add hA he1 hB) he2 hC

/-- **整步（`left`）全程不停机**：`N1 + 1 + (2q' + 2q + 10)` 步内从未落到 `inr SSt.done`。 -/
theorem stepRTM_noHalt_left (n q q' W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    NoHaltG stepRTM
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      (stepsPSL W g' q' v u w vsL' vsR + 1 + stepsSStReal q q') := by
  have hg : ∀ t, t < stepsPSL W g' q' v u w vsL' vsR →
      (patchSymFrom.run t (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
        Cfg PS ΓH)).state ≠ PS.halt :=
    fun t ht => gate_left n q q' W g' v u w vsL' vsR rest hW hWg hv hvw hne0 hg1 hq1 t ht
  have hA : NoHaltG stepRTM
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      (stepsPSL W g' q' v u w vsL' vsR) := by
    intro j hj
    rw [run_inl j ⟨PS.pre, entryL n q q', hs,
      rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      (fun t ht => hg t (by omega))]
    rintro (e | e) <;> exact inl_ne_done _ e
  have he1 : stepRTM.run (stepsPSL W g' q' v u w vsL' vsR)
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      = ⟨Sum.inl PS.halt, entryL n q q', hs,
          rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ := by
    rw [run_inl _ _ hg,
      patchSymFrom_left W g' q' v u w vsL' vsR (entryL n q q') rest hW hWg hv hvw hne0 hg1 hq1]
  have hB : NoHaltG stepRTM
      ⟨Sum.inl PS.halt, entryL n q q', hs,
        rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rintro (e | e) <;> exact inl_ne_done PS.halt e
  have hC : NoHaltG stepRTM
      ⟨Sum.inr SSt.s0, entryL n q q', hs,
        rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      (stepsSStReal q q') := by
    intro j hj
    have hr : stepRTM.run j
        (⟨Sum.inr SSt.s0, entryL n q q', hs,
          rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
          Cfg (PS ⊕ SSt) ΓH)
        = ⟨Sum.inr (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
            Cfg SSt ΓH).state,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
            Cfg SSt ΓH).left,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
            Cfg SSt ΓH).head,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
            Cfg SSt ΓH).right⟩ :=
      run_inr j ⟨SSt.s0, entryL n q q', hs,
        rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
    rw [hr]
    have hnh := PvsNP.PhaseNoHalt.StateSeg.setStateFrom_noHalt n q q' hn hq1
      (rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest)
    rintro (e | e)
    · exact hnh j hj (Or.inl (Sum.inr.inj e))
    · exact hnh j hj (Or.inr (Sum.inr.inj e))
  have he2 : stepRTM.run (stepsPSL W g' q' v u w vsL' vsR + 1)
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      = ⟨Sum.inr SSt.s0, entryL n q q', hs,
          rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ := by
    rw [TM.run_add (M := stepRTM) (stepsPSL W g' q' v u w vsL' vsR) 1, he1,
      show stepRTM.run 1
          (⟨Sum.inl PS.halt, entryL n q q', hs,
            rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
            Cfg (PS ⊕ SSt) ΓH)
        = stepRTM.step
          (⟨Sum.inl PS.halt, entryL n q q', hs,
            rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ :
            Cfg (PS ⊕ SSt) ΓH) from rfl,
      step_switch]
  exact NoHaltG.add (NoHaltG.add hA he1 hB) he2 hC

/-! ## 5. 与旧机的逐字一致性（`stay` / `left`） -/

/-- 旧机 `patchStateTM q' W g' stay` 在「同一段带子、`q'` 与 `W` 显式在带上」的一步：
出口右带 = `rtPayloadStay ++ hm :: hw :: regionRight …`（与 `stepRTM` **同一个表达式**）。 -/
theorem agree_patchState_stay (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hn : q' + 1 ≤ n) :
    (patchStateTM q' W g' Dir.stay).run
        (2 * (cellsOf W vsL).length + 2 * W + 4 + 1 + (2 * q + 2 * q' + 14))
      ⟨Sum.inl ApplyTM.St.scan,
        List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]), hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      = ⟨Sum.inr SetStateTM.St.halt,
          List.reverse (List.replicate (n + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz]),
          hs, rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ := by
  dsimp only [rtCellsIn, rtPayloadStay]
  simpa using (patchState_run_stay q q' W g' v u (List.replicate n hz) vsL vsR
    (hw :: regionRight W g' q' Dir.stay rest)
    (fun b hb => List.eq_of_mem_replicate hb) (by simpa using hn) hW hWg hv)

/-- 旧机 `patchStateTM q' W g' left` 在「同一段带子」上的一步（出口右带与 `stepRTM` 同一个表达式）。 -/
theorem agree_patchState_left (n q q' W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W) (hne0 : vsL' ≠ [])
    (hn : q' + 1 ≤ n) :
    (patchStateTM q' W g' Dir.left).run
        (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4 + 1 + (2 * q + 2 * q' + 14))
      ⟨Sum.inl ApplyTM.St.scan,
        List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]), hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      = ⟨Sum.inr SetStateTM.St.halt,
          List.reverse (List.replicate (n + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz]),
          hs, rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ := by
  dsimp only [rtCellsIn, rtPayloadLeft]
  simpa using (patchState_run_left q q' W g' v u w (List.replicate n hz) vsL' vsR
    (hw :: regionRight W g' q' Dir.left rest)
    (fun b hb => List.eq_of_mem_replicate hb) (by simpa using hn) hW hWg hv hvw hne0)

end UniformStepDL
end PvsNP

/-! ## 6. 审计 -/

#print axioms PvsNP.UniformStepDL.gate_stay
#print axioms PvsNP.UniformStepDL.gate_left
#print axioms PvsNP.UniformStepDL.stepRTM_run_stay
#print axioms PvsNP.UniformStepDL.stepRTM_run_left
#print axioms PvsNP.UniformStepDL.stepRTM_noHalt_stay
#print axioms PvsNP.UniformStepDL.stepRTM_noHalt_left
#print axioms PvsNP.UniformStepDL.agree_patchState_stay
#print axioms PvsNP.UniformStepDL.agree_patchState_left
