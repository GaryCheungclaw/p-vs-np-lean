import PvsNP.UniformStepFetch
import PvsNP.StepHSafe

/-!
# P33 C4：`stepFetch` 出口 ⇄ 旧 `stepHTM` 出口的逐字对齐

起点 `4872350` + 本棒 `UniformStepFetch`。本文件只**新增**。

## 对齐的两端

* 新机（本棒）：`stepFetchTM`（读表 ▸ 换相 ▸ `stepRTM`），出口
  `⟨inr (inr SSt.done), exitL n q q', hs, rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' d rest⟩`；
* 旧机（`StepHSafe.stepHTM_run`，`d = right`），出口
  `⟨inr (inr (inr SetStateTM.St.halt)), reverse(hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz]), hs,
    cellsOf vsL ++ cell W g' ++ headcell W u ++ cellsOf vsR ++ hm :: (trace ++ hd :: rest)⟩`。

## 结论（前提写明，不声称无条件）

1. **左带**：`exitL n q q'` = 旧机的左带，只要「同一带子」把 `q'`、`n` 显式给死：
   `BL.length = n + q' + 1`（这就是「状态段前有 `n` 格空白、`n ≥ q'+1`」的记账）。
2. **右带载荷**：`rtPayload W g' u vsL vsR` **逐字就是**旧机那段
   `cellsOf vsL ++ cell W g' ++ headcell W u ++ cellsOf vsR`（定义相等，`rfl`）。
3. **尾巴**：新机把参数区 `hw :: regionRight W g' q' d rest` 留在 `hm` 之后，旧机把
   `δ` 里的读痕 `trace ++ hd :: rest` 留在那儿；两侧相等当且仅当
   `hw :: regionRight W g' q' d rest = trace ++ hd :: rest`（**显式前提**，不声称无条件）。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace UniformStepAlign

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 0. 跨状态类型的带串 -/

/-- 带串（状态无关）：左带倒序 ++ 读头 :: 右带。`tapeBits` 只吃 `Cfg ℕ ΓH`，这里要跨类型用。 -/
def tstr (L : List ΓH) (a : ΓH) (R : List ΓH) : List ΓH := L.reverse ++ a :: R

/-- 旧 `stepHTM` 的状态类型。 -/
abbrev QH : Type := ((ℕ ⊕ ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St))

/-! ## 1. 左带：新机出口 = 旧机出口 -/

/-- **左带逐字对齐**：给定「状态段前有 `n` 格空白且 `q'` 写在带上」的记账
`BL.length = n + q' + 1`，新机的 `exitL n q q'` 就是旧机的 `reverse(hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz])`。 -/
theorem exitL_align (n q q' : ℕ) (BL : List ΓH) (hBL : BL.length = n + q' + 1) :
    exitL n q q'
      = List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q' + 1) ho ++ [hz]) := by
  have h : BL.length + q - q' = n + q + 1 := by omega
  have hrep : List.replicate n hz ++ List.replicate (q + 1) hz
      = List.replicate (n + q + 1) hz := by
    rw [show n + q + 1 = n + (q + 1) from by omega]
    exact (List.replicate_add n (q + 1) hz).symm
  dsimp only [exitL]
  rw [h, ← hrep]

/-! ## 2. 右带载荷：三向都逐字是旧机那段 -/

/-- `right`：新机载荷 = 旧机载荷（定义相等）。 -/
theorem payload_align (W g' u : ℕ) (vsL vsR : List ℕ) :
    rtPayload W g' u vsL vsR
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
        ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR := rfl

/-- `stay`：同上（头标留在本格）。 -/
theorem payload_stay_align (W g' u : ℕ) (vsL vsR : List ℕ) :
    rtPayloadStay W g' u vsL vsR
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W g'
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR := rfl

/-- `left`：同上（头标挪到左邻格 `w`）。 -/
theorem payload_left_align (W g' u w : ℕ) (vsL' vsR : List ℕ) :
    rtPayloadLeft W g' u w vsL' vsR
      = PvsNP.ApplyTM.cellsOf W vsL' ++ PvsNP.ApplyTM.headcell W w
        ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.cell W u
        ++ PvsNP.ApplyTM.cellsOf W vsR := rfl

/-! ## 3. 整条带子的逐字对齐 -/

/-- **出口带串逐字一致**（新机 `d = right` 的出口 vs 旧 `stepHTM` 的出口）。

前提（全部显式）：
* `hBL : BL.length = n + q' + 1`——同一带子、状态段前 `n` 格空白、`q'` 显式在带上；
* `hrest : hw :: regionRight W g' q' Dir.right rest = trace ++ hd :: rest`——`hm` 之后那段
  （新机：常驻参数区；旧机：`δ` 读痕）逐字同一。

结论：两侧的「左带倒序 ++ 读头 :: 右带」**同一个表达式**（跨状态类型逐字）。 -/
theorem align_exit_tape (n q q' W g' u : ℕ) (vsL vsR : List ℕ) (BL : List ΓH)
    (hBL : BL.length = n + q' + 1) (trace : List ΓH) (hd : ΓH) (rest : List ΓH)
    (hrest : hw :: regionRight W g' q' Dir.right rest = trace ++ hd :: rest) :
    tstr (exitL n q q') hs
        (rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)
      = tstr (List.reverse (List.replicate (BL.length + q - q') hz
            ++ List.replicate (q' + 1) ho ++ [hz])) hs
          (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
            ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR
            ++ hm :: (trace ++ hd :: rest)) := by
  have hL := exitL_align n q q' BL hBL
  have hR := payload_align W g' u vsL vsR
  simp only [tstr, hL, hR, hrest, List.reverse_reverse, List.append_assoc]

/-! ## 4. 状态与步数的记账 -/

/-- 新机接受态 = 执行半边的接受态（旧机的 `inr(inr(inr SetStateTM.St.halt))` 里同一台机）。 -/
theorem accept_align : stepFetchTM.accept = Sum.inr (Sum.inr SSt.done) := rfl

-- 步数记账：新机整步 = 读表段 `N₁` + 换相 1 步 + 执行段 `stepsPS + 1 + stepsSSt`
-- （`stepFetch_run_right` 的闭式）；旧机 `stepHTM_run` 是一段 `stepHSteps … + 4`。
-- 两侧计数口径不同（新机把参数读进带上的代价摊在读表段/执行段里），本文件不换算。

end UniformStepAlign
end PvsNP

/-! ## 5. 审计 -/

#print axioms PvsNP.UniformStepAlign.exitL_align
#print axioms PvsNP.UniformStepAlign.payload_align
#print axioms PvsNP.UniformStepAlign.payload_stay_align
#print axioms PvsNP.UniformStepAlign.payload_left_align
#print axioms PvsNP.UniformStepAlign.align_exit_tape
#print axioms PvsNP.UniformStepAlign.accept_align
