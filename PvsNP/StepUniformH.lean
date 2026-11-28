import PvsNP.UniformStep
import PvsNP.ChkStateH
import PvsNP.SpaceBoundTM

/-!
# 一次完整仿真步的一致版（`StepUniformH`）

起点 `d5972a1`（`UniformStep` 三向主规格全绿）。本文件只**新增**，不动任何旧文件。

## 这一棒补什么

`UniformStep.patchSymFrom_right/stay/left` 的入口/出口把参数区写成「首符号当读头」的
`regionRight` 形态（`hw :: regionRight …`）。本文件把它们落成**物理带形态**
（`pRegion … ++ hz :: rest`，桥 = `pRegion_phys`），并补上 `cellCount` 空间账与
小机 `decide` 实例 —— 这才是「一次完整仿真步」在带子上长什么样：

```
入口（物理带；读头在格区左端的 hs）：
  L1                                             ← 左侧带（任意；可放跳表段/表段，整步不动）
  ++ cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
  ++ hm :: pRegion W g' q' d ++ hz :: rest
出口（同一台机、同一段步数）：
  L1 ++ cellsOf W vsL' ++ （新头标格） ++ …      ← 符号已改、头已按 d 摆好
  ++ hm :: pRegion W g' q' d ++ hz :: rest       ← 参数区逐字原样（含状态段 hw^q'）
```

## 参数区三段各是什么（「状态段」的落点）

`pRegion W g' q' d = hw^W ++ [ho] ++ hw^g' ++ [ho] ++ hw^q' ++ [ho] ++ dblk d`

* `hw^W`：格宽 `W`（下一回合写格体还要它）；
* `hw^g'`：本回合写进格体的**新符号号**；
* `hw^q'`：本回合的**新状态号** —— 「状态段已换成 q'」说的就是它（本机状态计数器读完
  就随 `halt` 收束；区里这一段就是下一回合的 `q`）；
* `dblk d`：方向两符号块（`ho::hw` 左、`hw::ho` 右、`ho::ho` 原地）。

本机对参数区**只读不写**（`.pre → .rW/.rG/.rQ/.rD0/.rD1 → .back` 一路写回原符号），
所以出口与入口这一段逐字相同，下一回合照同一布局读。

## 跳表段

机器从 `hs` 起一律右行（`.pre` 撞 `hm` 才转 `rW`），左侧带 `L1` 是**任意**表：
把跳表段/表段放在 `L1` 里，整步一个符号都不碰（`demo_table_untouched` 是实例）。

## 未覆盖

* 真正的「旧状态段改写成新状态段」在 `UniformState.setStateFrom`，它的入口布局是
  `hz^n | ho^(q+1) | hz | hw^q' | hz | hs | cells`，与本布局不同；衔接需要一台改形机，
  本文件不做。
* 参数区读机的空块（`g' = 0` / `q' = 0`）尚未放开（`UniformStep` 主规格要求 `1 ≤ g'`、`1 ≤ q'`）。
* 空间只给「初值 + 步数」粗界，没有证带长不变（`patchSymFrom` 实为长度不变）。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace StepUniformH

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.UniformStep
open PvsNP.ChkStateH (cellCount)

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 1. 桥：物理带形态 ⇄ 首符号当读头形态 -/

/-- `pRegion W g' q' d ++ hz :: rest = hw :: regionRight W g' q' d rest`
（三段一元块各 `1 ≤`，也就是 `pRegion_*_form` 的三条按方向打包）。 -/
theorem pRegion_phys (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (d : Dir) (rest : List ΓH) :
    pRegion W g' q' d ++ hz :: rest = hw :: regionRight W g' q' d rest := by
  cases d
  · simp only [regionRight]; exact pRegion_left_form W g' q' hW hg hq rest
  · simp only [regionRight]; exact pRegion_right_form W g' q' hW hg hq rest
  · simp only [regionRight]; exact pRegion_stay_form W g' q' hW hg hq rest

/-! ## 2. 一次完整仿真步：三向（物理带形态） -/

/-- **`d = right`**：入口物理带 `格区 ++ hm :: pRegion W g' q' right ++ hz :: rest`；
出口 = 格体符号换成 `g'`、头标摆到右邻格、参数区逐字原样。 -/
theorem stepUniform_run_right (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
      ⟨PS.pre, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨PS.halt, L1, hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ := by
  rw [pRegion_phys W g' q' (by omega) hg1 hq1 Dir.right rest]
  exact patchSymFrom_right W g' q' v u vsL vsR L1 rest hW hWg hv hg1 hq1

/-- **`d = stay`**：同形；头标原地（占位格改成头标），步数比 `right` 少 1。 -/
theorem stepUniform_run_stay (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9)
      ⟨PS.pre, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩
      = ⟨PS.halt, L1, hs,
        cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩ := by
  rw [pRegion_phys W g' q' (by omega) hg1 hq1 Dir.stay rest]
  exact patchSymFrom_stay W g' q' v u vsL vsR L1 rest hW hWg hv hg1 hq1

/-- **`d = left`**：同形；头标摆到左邻格（`vsL' ++ [w]` 里末格 `w` 变头标，
原占位格 `v` 变 `cell W g'`），步数同 `stay`。 -/
theorem stepUniform_run_left (W g' q' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W) (hne0 : vsL' ≠ [])
    (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9)
      ⟨PS.pre, L1, hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩
      = ⟨PS.halt, L1, hs,
        cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩ := by
  rw [pRegion_phys W g' q' (by omega) hg1 hq1 Dir.left rest]
  exact patchSymFrom_left W g' q' v u w vsL' vsR L1 rest hW hWg hv hvw hne0 hg1 hq1

/-! ## 3. 空间：`cellCount` 的步数形状粗界（`≤ 初值 + 步数`） -/

/-- 通用：跑 `t` 步，格数 `≤ 初值 + t`（`cellCount` 与 `Cfg.space` 是同一个定义）。 -/
theorem run_cellCount_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    cellCount (M.run t c) ≤ cellCount c + t := by
  have h := PvsNP.run_space_le_add M t c
  simpa only [cellCount, PvsNP.Cfg.space] using h

/-- **`stepUniform_space_right`**：一次完整步之后格数 `≤ 初值 + 步数`。 -/
theorem stepUniform_space_right (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH) :
    cellCount
        (patchSymFrom.run
          (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          ⟨PS.pre, L1, hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩)
      ≤ cellCount
          (⟨PS.pre, L1, hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ : Cfg PS ΓH)
        + (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10) :=
  run_cellCount_le patchSymFrom _ _

/-- **`stepUniform_space_stay`**：同上（`stay`）。 -/
theorem stepUniform_space_stay (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH) :
    cellCount
        (patchSymFrom.run
          (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9)
          ⟨PS.pre, L1, hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩)
      ≤ cellCount
          (⟨PS.pre, L1, hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩ : Cfg PS ΓH)
        + (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9) :=
  run_cellCount_le patchSymFrom _ _

/-- **`stepUniform_space_left`**：同上（`left`）。 -/
theorem stepUniform_space_left (W g' q' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH) :
    cellCount
        (patchSymFrom.run
          (2 * (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9)
          ⟨PS.pre, L1, hs,
            cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩)
      ≤ cellCount
          (⟨PS.pre, L1, hs,
            cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩ : Cfg PS ΓH)
        + (2 * (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9) :=
  run_cellCount_le patchSymFrom _ _

/-! ## 3.5 状态段：读完参数区，机器的状态计数器**就是** `q'`

三段一元块的步数是 `(W+1) + (g'+1) + (q'+1)`；读完落在 `PS.rD0 W g' q'` ——
`q'` 这个「新状态号」是从带上数出来的，不是烧进 `δ` 的。 -/

/-- 读区的状态账（步数 `(W+1)+(g'+1)+(q'+1)`，区尾任意 `y :: ys`）。 -/
theorem read_state_WGQ (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (L : List ΓH) (y : ΓH) (ys : List ΓH) :
    (patchSymFrom.run ((W + 1) + ((g' + 1) + (q' + 1)))
        ⟨PS.rW 0, L, hw,
          List.replicate (W - 1) hw
            ++ (ho :: (hw :: (List.replicate (g' - 1) hw
              ++ (ho :: (hw :: (List.replicate (q' - 1) hw ++ (ho :: (y :: ys))))))))⟩).state
      = PS.rD0 W g' q' := by
  have h1 := rWstep 0 (W - 1) L hw
    (List.replicate (g' - 1) hw
      ++ (ho :: (hw :: (List.replicate (q' - 1) hw ++ (ho :: (y :: ys))))))
  rw [show W - 1 + 2 = W + 1 from by omega,
    show 0 + (W - 1) + 1 = W from by omega,
    show W - 1 + 1 = W from by omega] at h1
  have h2 := rGstep W 0 (g' - 1) (ho :: (List.replicate W hw ++ L)) hw
    (List.replicate (q' - 1) hw ++ (ho :: (y :: ys)))
  rw [show g' - 1 + 2 = g' + 1 from by omega,
    show 0 + (g' - 1) + 1 = g' from by omega,
    show g' - 1 + 1 = g' from by omega] at h2
  have h3 := rQstep W g' 0 (q' - 1)
    (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))) y ys
  rw [show q' - 1 + 2 = q' + 1 from by omega,
    show 0 + (q' - 1) + 1 = q' from by omega] at h3
  rw [TM.run_add, TM.run_add, h1, h2, h3]

/-- **状态段 = `q'`**：整段区（`regionRight …`）读完，状态计数器是 `rD0 W g' q'` ——
`q'` 是从带上数出来的新状态号，不是烧进 `δ` 的常量。 -/
theorem stepUniform_state_is_q (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (L rest : List ΓH) (d : Dir) :
    (patchSymFrom.run ((W + 1) + ((g' + 1) + (q' + 1)))
        ⟨PS.rW 0, L, hw, regionRight W g' q' d rest⟩).state
      = PS.rD0 W g' q' := by
  cases d
  · simp only [regionRight]
    exact read_state_WGQ W g' q' hW hg hq L ho (hw :: (hz :: rest))
  · simp only [regionRight]
    exact read_state_WGQ W g' q' hW hg hq L hw (ho :: (hz :: rest))
  · simp only [regionRight]
    exact read_state_WGQ W g' q' hW hg hq L ho (ho :: (hz :: rest))

/-! ## 4. `decide` 小机实例（真跑） -/

/-- 两格「跳表段」（`hhd :: hz`）放在左带：`.pre` 撞 `hm` 的两步一个符号都不碰。 -/
theorem demo_table_untouched :
    (patchSymFrom.run 2 ⟨PS.pre, [hhd, hz], hs, hm :: hw :: []⟩)
      = ⟨PS.rW 0, [hm, hs, hhd, hz], hw, []⟩ := by decide

/-- 参数区整段读（`W = 2, g' = 1, q' = 1, d = left`，`W+g'+q'+5 = 9` 步）：
读头落到 `hz`，左带 = `(pRegion 2 1 1 left).reverse`，状态 `back 2 1 left`。 -/
theorem demo_readRegion_left :
    (patchSymFrom.run 9
        ⟨PS.rW 0, [], hw,
          hw :: ho :: hw :: ho :: hw :: ho :: ho :: hw :: hz :: []⟩)
      = ⟨PS.back 2 1 Dir.left, [hw, ho, ho, hw, ho, hw, ho, hw, hw], hz, []⟩ := by decide

end StepUniformH
end PvsNP

#print axioms PvsNP.StepUniformH.pRegion_phys
#print axioms PvsNP.StepUniformH.stepUniform_run_right
#print axioms PvsNP.StepUniformH.stepUniform_run_stay
#print axioms PvsNP.StepUniformH.stepUniform_run_left
#print axioms PvsNP.StepUniformH.read_state_WGQ
#print axioms PvsNP.StepUniformH.stepUniform_state_is_q
#print axioms PvsNP.StepUniformH.run_cellCount_le
#print axioms PvsNP.StepUniformH.stepUniform_space_right
#print axioms PvsNP.StepUniformH.demo_table_untouched
#print axioms PvsNP.StepUniformH.demo_readRegion_left
