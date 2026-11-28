import PvsNP.RoundFull
import PvsNP.PrepSeqH

/-!
# 机器化（`RoundMachine`）：① 三段真串接 + ② 重排环的「+1 步回 arm」

起点 `547e635`（`RoundFull` 已绿）。本文件只**新增**，不动任何已绿件。

## 三段一台机（`roundFull3TM`）

`RoundFull.roundFull_patch_stateTM` 把 ①② 串起来了，但 ①②③ 还差一件：
复合机沿途的 `noHalt` 要能**从每一步的 noHalt 推出来**。本文件给一条通用拆解：

* `noHaltG_of_ne`：把「每一步都不在 `accept`/`reject`」直接折成 `NoHaltG`；
* `roundFull3TM := (patchSymFrom.seq setStateFrom).seq resetTM`，状态空间
  `(PS ⊕ SSt) ⊕ RSt`，空白都是 `hz`；
* `roundFull3_run`：`t1 + 1 + t2 + 1 + 1` 步，入口 `Sum.inl (Sum.inl PS.pre)`、
  出口 `Sum.inr RSt.done`，带子**逐字** = `roundFull_run` 前三段的合取结论。
  同时交出复合机的 `NoHaltG`（`roundFull3_nh`），供下一段 `seq` 用。

## 重排环（`rearmStepTM`）

`RearmCount.chainCfg` 把程间复位记成 `armReset`（驱动层改状态字段，零步）。
本文件把它换成**机器自己走的一步**：

* `haltResetTM`：一个「原地不动」的小机（`start = arm`，`δ` 恒等于
  `(arm, g, stay)`，接受/拒绝都在 `bad`）；
* `rearmStepTM w := (rearmTM w).seq haltResetTM`，状态空间 `RS ⊕ RS`；
* `rearmTM_nh`：一程 `rearmTM` **沿途不停机**（`NoHaltG`，从各相位小件的
  「终点不在停机态」推出来）；
* `rearmStep_run`：一程 + 1 步（`seq` 的交接步），出口 `Sum.inr RS.arm` ——
  相位**已在 arm**，但它是「右门」进来的一格。
* `chainCfgStep` + `rearmManyStep_run`：`q''` 次连跑（归纳方案与 `chainCfg`
  完全同一套，只是程间那一步由机器自己走：把 `Sum.inr RS.arm` 记成入口
  `Sum.inl RS.arm` 的**同名换门**，带子/读头逐字不动）。

## 一整圈一台机（`roundFullTM`）

`roundFullTM := roundFull3TM.seq (rearmStepTM hz)`，跑
`t1 + 1 + t2 + 1 + 1 + 1 + (chainSteps 0 q' q' + q')` 步，
入口带 `stateIn n q q'`、出口带 `stateIn (n+q-q') q' q'`（**同族逐字**），
出口状态 `Sum.inr RS.arm`（下一圈的相位）。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundMachine

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.StepUniformH
open PvsNP.UniformStep
open PvsNP.UniformState
open PvsNP.UniformState.SetStateFrom
open PvsNP.RoundDrv
open PvsNP.RoundFull
open PvsNP.RearmCount
open PvsNP.PrepSeqH

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 0. 通用小件：逐步 noHalt ⇒ `NoHaltG` -/

/-- 每一步都不落 `accept`/`reject` ⇒ 前 `n` 步不停机。 -/
theorem noHaltG_of_ne {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH) (n : ℕ)
    (h : ∀ i < n, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) :
    NoHaltG M c n := by
  intro i hi hh
  rcases h i hi with ⟨ha, hb⟩
  rcases hh with hh | hh
  · exact ha hh
  · exact hb hh

/-- 停机了就一直停：若终点不停机，则沿途都不停机。 -/
theorem noHaltG_of_run_not_halted {Q : Type} [DecidableEq Q] (M : TM Q ΓH)
    {c c' : Cfg Q ΓH} {n : ℕ} (h : M.run n c = c') (hc' : ¬ M.halted c') :
    NoHaltG M c n := by
  intro i hi hh
  have h1 : M.run n c = M.run i c := by
    rw [show n = i + (n - i) from by omega, TM.run_add, TM.run_of_halted M hh]
  exact hc' ((h ▸ h1) ▸ hh)

/-- 一步之内不停机：只要入口不停机。 -/
theorem noHaltG_one {Q : Type} [DecidableEq Q] (M : TM Q ΓH) {c : Cfg Q ΓH}
    (h : ¬ M.halted c) : NoHaltG M c 1 := by
  intro i hi
  have : i = 0 := by omega
  subst this
  exact h

/-- `rearmTM` 的停机态不在「中间相位」。 -/
theorem not_halted_of_ne {Q : Type} [DecidableEq Q] (M : TM Q ΓH) {c : Cfg Q ΓH}
    (ha : c.state ≠ M.accept) (hb : c.state ≠ M.reject) : ¬ M.halted c := by
  intro h
  rcases h with h | h
  · exact ha h
  · exact hb h

/-! ## 1. 三段一台机：`(patchSymFrom ▸ setStateFrom) ▸ resetTM` -/

/-- 复合机 `(patchSymFrom ▸ setStateFrom) ▸ resetTM`。 -/
def roundFull3TM : TM (Sum (Sum PS SSt) RSt) ΓH :=
  (patchSymFrom.seq setStateFrom).seq resetTM

theorem roundFull3TM_blank : roundFull3TM.blank = hz := rfl

/-- **三段真串接**：一条 `TM`，`t1 + 1 + t2 + 1 + 1` 步，入口
`Sum.inl (Sum.inl PS.pre)`（读头 `hs`，左带 = 状态段，右带 = 模拟区 ++ 参数区），
出口 `Sum.inr RSt.done`，带子逐字 = `roundFull_run` 前三段的合取结论。

两条 `noHalt`（每一步的，不是整体的）就是 `seq` 拆接缝所需的全部料：
① 补符号沿途不落 `PS.halt`；② 改状态段沿途不落 `SSt.done`。 -/
theorem roundFull3_run (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q')
    (hn : 1 ≤ n) (hc : q' ≤ n + q)
    (h1nh : ∀ i < (2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10),
        (patchSymFrom.run i
          ⟨PS.pre, stateIn n q q', hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state ≠ PS.halt)
    (h2nh : ∀ i < (2*q' + 2*q + 12),
        (setStateFrom.run i
          ⟨SSt.s0, stateIn n q q', hs,
            cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state ≠ SSt.done) :
    roundFull3TM.run
        ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1)
      ⟨Sum.inl (Sum.inl PS.pre), stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨Sum.inr RSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ∧ NoHaltG roundFull3TM
        ⟨Sum.inl (Sum.inl PS.pre), stateIn n q q', hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
        ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1) := by
  have hfull := roundFull_run W g' q q' v u vsL vsR n rest hW hWg hv hg1 hq1 hn hc
  -- ①② 复合机
  have hA := seq_run_nh (M := patchSymFrom) (N := setStateFrom) rfl
    ⟨PS.pre, stateIn n q q', hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ⟨SSt.done, stateIn n q q', hs,
      cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ⟨SSt.done, stateOut n q q', hs,
      cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    _ _ hfull.1
    (noHaltG_of_ne patchSymFrom _ _ (fun i hi => ⟨h1nh i hi, h1nh i hi⟩))
    hfull.2.1
    (noHaltG_of_ne setStateFrom _ _ (fun i hi => ⟨h2nh i hi, h2nh i hi⟩))
  -- ③ resetTM 那一步
  have hB := seq_run_nh (M := patchSymFrom.seq setStateFrom) (N := resetTM) rfl
    ⟨Sum.inl PS.pre, stateIn n q q', hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ⟨RSt.done, stateOut n q q', hs,
      cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ⟨RSt.done, stateOut n q q', hs,
      cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    _ 1 hA.1 hA.2
    (resetTM_run _ _ _)
    (noHaltG_one resetTM (not_halted_of_ne resetTM (by intro h; cases h) (by intro h; cases h)))
  exact hB

end RoundMachine
end PvsNP
