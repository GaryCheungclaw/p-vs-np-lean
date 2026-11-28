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
  同时交出复合机的 `NoHaltG`（`roundFull3_run` 的第二个合取项），供下一段 `seq` 用。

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

## 一整圈的闭式（`roundFull_closed`）

一条真机器 + 重排段两台真机器，接缝处带子逐字：

* `roundFull3TM`：`stateIn n q q' ↦ stateOut n q q'`（`t3 = t1+1+t2+1+1` 步）；
* 重排段：`q'` 程（`chainCfgStep`）+ 一次 `hz` 程，`stateOut n q q' ↦ stateIn (n+q-q') q' q'`。

入口/出口**同族**（`roundFull_closed_length` 证同长）。注意：整圈不是**一台** TM ——
`hw` 程与 `hz` 程是两台机（`rearmStepTM hw` / `rearmStepTM hz`），要一台机跑完整圈得靠
`RearmCount` 文末那套读数环主控（`markTM` 把 `hw` 块原地标记，长度不变）在程间切表，
本文件不做。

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



/-! ## 2. 重排环：`rearmTM ▸ haltReset`，机器自己多走一步回 `arm` -/

/-- 交接小机：`start = arm`，`δ` 恒为「原地写回、回 `arm`」；接受/拒绝都在 `bad`，
所以它**永不停机**（正是 `seq` 后段要的「不落停机态」）。 -/
def haltResetTM : TM PvsNP.RearmH.RS ΓH where
  start := PvsNP.RearmH.RS.arm
  accept := PvsNP.RearmH.RS.bad
  reject := PvsNP.RearmH.RS.bad
  blank := hz
  inp := inpB
  δ := fun _ g => (PvsNP.RearmH.RS.arm, g, Dir.stay)

/-- **重排环**：`(rearmTM w) ▸ haltResetTM`，状态空间 `RS ⊕ RS`。
一程跑完（`rearmTM` 落在自己的 `halt`），`seq` 花 **1 步**交接进 `Sum.inr RS.arm`
——「原地回 arm」就是这一步。 -/
def rearmStepTM (w : ΓH) : TM (Sum PvsNP.RearmH.RS PvsNP.RearmH.RS) ΓH :=
  (PvsNP.RearmH.rearmTM w).seq haltResetTM

theorem rearmStepTM_blank (w : ΓH) : (rearmStepTM w).blank = hz := rfl

/-! ### 2.1 `back` / `backZ` 相位不在停机态 -/

theorem back_not_halted (w : ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ (PvsNP.RearmH.rearmTM w).halted ⟨PvsNP.RearmH.RS.back, L, g, R⟩ := by
  intro h; rcases h with h | h <;> cases h

theorem backZ_not_halted (w : ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ (PvsNP.RearmH.rearmTM w).halted ⟨PvsNP.RearmH.RS.backZ, L, g, R⟩ := by
  intro h; rcases h with h | h <;> cases h

/-! ### 2.2 回墙那段沿途不停机（`front_*` 那段终点就在 `back`，已经免费） -/

theorem back_to_wall_hw_nh (j : ℕ) (L R : List ΓH) :
    NoHaltG (PvsNP.RearmH.rearmTM hw)
      ⟨PvsNP.RearmH.RS.back, L, hw, List.replicate j hw ++ hz :: hs :: R⟩ (j + 3) := by
  cases j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    have e1 := PvsNP.RearmH.backhw_run hw hz L (hs :: R)
    have e2 := PvsNP.RearmH.backz_run hw hs (hw :: L) R
    rw [show 0 + 3 = 1 + (1 + 1) from rfl]
    refine NoHaltG.add (noHaltG_one _ (back_not_halted hw L hz (hs :: R))) e1 ?_
    refine NoHaltG.add (noHaltG_one _ (back_not_halted hw (hw :: L) hz (hs :: R))) e2 ?_
    exact noHaltG_one _ (backZ_not_halted hw (hz :: hw :: L) hs R)
  | succ k =>
    simp only [List.replicate_succ, List.cons_append]
    have e1 := PvsNP.RearmH.backhw_run hw hw L (List.replicate k hw ++ hz :: hs :: R)
    have e2 := PvsNP.DecCtr.wR (PvsNP.RearmH.rearmTM hw) PvsNP.RearmH.RS.back hw
      (List.replicate k hw) hz (hw :: L) (hs :: R) k (by simp)
      (PvsNP.RearmH.dBack_hw hw)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact PvsNP.RearmH.dBack_hw hw)
      (by intro h; cases h) (by intro h; cases h)
    rw [PvsNP.RoundCtx.repl_rev] at e2
    have e3 := PvsNP.RearmH.backz_run hw hs (List.replicate k hw ++ (hw :: hw :: L)) R
    rw [show k + 1 + 3 = 1 + ((k + 1) + (1 + 1)) from by omega]
    refine NoHaltG.add (noHaltG_one _ (back_not_halted hw L hw
      (List.replicate k hw ++ hz :: hs :: R))) e1 ?_
    refine NoHaltG.add
      (noHaltG_of_run_not_halted _ e2 (back_not_halted hw
        (List.replicate k hw ++ (hw :: hw :: L)) hz (hs :: R)))
      e2 ?_
    refine NoHaltG.add (noHaltG_one _ (back_not_halted hw
      (List.replicate k hw ++ (hw :: hw :: L)) hz (hs :: R))) e3 ?_
    exact noHaltG_one _ (backZ_not_halted hw _ hs R)

theorem back_to_wall_hz_nh (j : ℕ) (L R : List ΓH) :
    NoHaltG (PvsNP.RearmH.rearmTM hz)
      ⟨PvsNP.RearmH.RS.back, L, hz, List.replicate j hw ++ hz :: hs :: R⟩ (j + 3) := by
  cases j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    have e1 := PvsNP.RearmH.backz_run hz hz L (hs :: R)
    have e2 := PvsNP.RearmH.backZh_run hz hs (hz :: L) R
    rw [show 0 + 3 = 1 + (1 + 1) from rfl]
    refine NoHaltG.add (noHaltG_one _ (back_not_halted hz L hz (hs :: R))) e1 ?_
    refine NoHaltG.add (noHaltG_one _ (backZ_not_halted hz (hz :: L) hs R)) e2 ?_
    exact noHaltG_one _ (backZ_not_halted hz (hz :: hz :: L) hs R)
  | succ k =>
    simp only [List.replicate_succ, List.cons_append]
    have e1 := PvsNP.RearmH.backz_run hz hw L (List.replicate k hw ++ hz :: hs :: R)
    have e2 := PvsNP.DecCtr.wR (PvsNP.RearmH.rearmTM hz) PvsNP.RearmH.RS.backZ hw
      (List.replicate k hw) hz (hz :: L) (hs :: R) k (by simp)
      (PvsNP.RearmH.dBackZ_hw hz)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact PvsNP.RearmH.dBackZ_hw hz)
      (by intro h; cases h) (by intro h; cases h)
    rw [PvsNP.RoundCtx.repl_rev] at e2
    have e3 := PvsNP.RearmH.backZh_run hz hs (List.replicate k hw ++ (hw :: hz :: L)) R
    rw [show k + 1 + 3 = 1 + ((k + 1) + (1 + 1)) from by omega]
    refine NoHaltG.add (noHaltG_one _ (back_not_halted hz L hw
      (List.replicate k hw ++ hz :: hs :: R))) e1 ?_
    refine NoHaltG.add
      (noHaltG_of_run_not_halted _ e2 (backZ_not_halted hz
        (List.replicate k hw ++ (hw :: hz :: L)) hz (hs :: R)))
      e2 ?_
    refine NoHaltG.add (noHaltG_one _ (backZ_not_halted hz
      (List.replicate k hw ++ (hw :: hz :: L)) hz (hs :: R))) e3 ?_
    exact noHaltG_one _ (backZ_not_halted hz _ hs R)

/-! ### 2.3 一程 `rearmTM` 沿途不停机 -/

/-- **一程不停机**：`rearmTM` 从入口跑到自己的 `halt` 之前，一步都不进停机态。 -/
theorem rearmTM_nh (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    NoHaltG (PvsNP.RearmH.rearmTM w)
      ⟨PvsNP.RearmH.RS.arm,
        hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
      (2*j + 2*q' + 9) := by
  rcases hwz with rfl | rfl
  · cases j with
    | zero =>
      cases q' with
      | zero =>
        rw [show 2*0 + 2*0 + 9 = 6 + 3 from by omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate 0 hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH) = ⟨PvsNP.RearmH.RS.arm, hz :: (ho :: (hz :: Z)), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_1 hw Z R
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF (back_not_halted hw (ho :: Z) hw (hz :: hs :: R)))
          hF (back_to_wall_hw_nh 0 (ho :: Z) R)
      | succ q =>
        rw [show 2*0 + 2*(q+1) + 9 = (2*q + 8) + 3 from by omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate 0 hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH)
            = ⟨PvsNP.RearmH.RS.arm, hz :: (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_2 hw q Z R
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF
            (back_not_halted hw (List.replicate (q+1+1) ho ++ Z) hw (hz :: hs :: R)))
          hF (back_to_wall_hw_nh 0 (List.replicate (q+1+1) ho ++ Z) R)
    | succ j =>
      cases q' with
      | zero =>
        rw [show 2*(j+1) + 2*0 + 9 = ((List.replicate j hw).length + 7) + (j + 1 + 3) from by
          rw [List.length_replicate]; omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate (j+1) hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH)
            = ⟨PvsNP.RearmH.RS.arm, hz :: (hw :: (List.replicate j hw ++ (ho :: (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_3 hw (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) Z R
        rw [PvsNP.RoundCtx.repl_rev] at hF
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF (back_not_halted hw (ho :: Z) hw _)) hF ?_
        rw [PvsNP.DecCtr.repl_cons]
        exact back_to_wall_hw_nh (j+1) (ho :: Z) R
      | succ q =>
        rw [show 2*(j+1) + 2*(q+1) + 9 = ((List.replicate j hw).length + 2*q + 9) + (j + 1 + 3) from by
          rw [List.length_replicate]; omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate (j+1) hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH)
            = ⟨PvsNP.RearmH.RS.arm, hz :: (hw :: (List.replicate j hw
                ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_4 hw (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) q Z R
        rw [PvsNP.RoundCtx.repl_rev] at hF
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF
            (back_not_halted hw (List.replicate (q+1+1) ho ++ Z) hw _)) hF ?_
        rw [PvsNP.DecCtr.repl_cons]
        exact back_to_wall_hw_nh (j+1) (List.replicate (q+1+1) ho ++ Z) R
  · cases j with
    | zero =>
      cases q' with
      | zero =>
        rw [show 2*0 + 2*0 + 9 = 6 + 3 from by omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate 0 hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH) = ⟨PvsNP.RearmH.RS.arm, hz :: (ho :: (hz :: Z)), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_1 hz Z R
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF (back_not_halted hz (ho :: Z) hz (hz :: hs :: R)))
          hF (back_to_wall_hz_nh 0 (ho :: Z) R)
      | succ q =>
        rw [show 2*0 + 2*(q+1) + 9 = (2*q + 8) + 3 from by omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate 0 hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH)
            = ⟨PvsNP.RearmH.RS.arm, hz :: (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_2 hz q Z R
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF
            (back_not_halted hz (List.replicate (q+1+1) ho ++ Z) hz (hz :: hs :: R)))
          hF (back_to_wall_hz_nh 0 (List.replicate (q+1+1) ho ++ Z) R)
    | succ j =>
      cases q' with
      | zero =>
        rw [show 2*(j+1) + 2*0 + 9 = ((List.replicate j hw).length + 7) + (j + 1 + 3) from by
          rw [List.length_replicate]; omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate (j+1) hw ++ List.replicate (0+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH)
            = ⟨PvsNP.RearmH.RS.arm, hz :: (hw :: (List.replicate j hw ++ (ho :: (hz :: Z)))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_3 hz (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) Z R
        rw [PvsNP.RoundCtx.repl_rev] at hF
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF (back_not_halted hz (ho :: Z) hz _)) hF ?_
        rw [PvsNP.DecCtr.repl_cons]
        exact back_to_wall_hz_nh (j+1) (ho :: Z) R
      | succ q =>
        rw [show 2*(j+1) + 2*(q+1) + 9 = ((List.replicate j hw).length + 2*q + 9) + (j + 1 + 3) from by
          rw [List.length_replicate]; omega]
        rw [show (⟨PvsNP.RearmH.RS.arm,
            hz :: (List.replicate (j+1) hw ++ List.replicate (q+1+1) ho ++ hz :: Z), hs, R⟩
              : Cfg PvsNP.RearmH.RS ΓH)
            = ⟨PvsNP.RearmH.RS.arm, hz :: (hw :: (List.replicate j hw
                ++ (ho :: (ho :: (List.replicate q ho ++ (hz :: Z)))))), hs, R⟩ from by
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.singleton_append, List.cons_append, List.append_assoc]]
        have hF := PvsNP.RearmH.front_4 hz (List.replicate j hw)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]) q Z R
        rw [PvsNP.RoundCtx.repl_rev] at hF
        refine NoHaltG.add
          (noHaltG_of_run_not_halted _ hF
            (back_not_halted hz (List.replicate (q+1+1) ho ++ Z) hz _)) hF ?_
        rw [PvsNP.DecCtr.repl_cons]
        exact back_to_wall_hz_nh (j+1) (List.replicate (q+1+1) ho ++ Z) R

/-! ### 2.4 一程 +1 步（机器自己走回 `arm`） -/

/-- **一程 + 1 步**：`rearmStepTM w` 从 `Sum.inl RS.arm` 跑到 `Sum.inr RS.arm`，
步数 = `2j + 2q' + 9 + 1`（最后一格就是 `seq` 的交接步 = 「原地回 arm」）。
带子与 `rearmTM_run` **逐字相同**（`hw` 段多一格 `w`、`ho` 块深一格）。 -/
theorem rearmStep_run (w : ΓH) (hwz : w = hw ∨ w = hz) (j q' : ℕ) (Z R : List ΓH) :
    (rearmStepTM w).run (2*j + 2*q' + 9 + 1)
        ⟨Sum.inl PvsNP.RearmH.RS.arm,
          hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
      = ⟨Sum.inr PvsNP.RearmH.RS.arm,
          hz :: (List.replicate j hw ++ w :: List.replicate (q'+1) ho ++ Z), hs, R⟩ := by
  have h := seq_run_nh (M := PvsNP.RearmH.rearmTM w) (N := haltResetTM) rfl
    ⟨PvsNP.RearmH.RS.arm,
      hz :: (List.replicate j hw ++ List.replicate (q'+1) ho ++ hz :: Z), hs, R⟩
    ⟨PvsNP.RearmH.RS.arm,
      hz :: (List.replicate j hw ++ w :: List.replicate (q'+1) ho ++ Z), hs, R⟩
    ⟨PvsNP.RearmH.RS.arm,
      hz :: (List.replicate j hw ++ w :: List.replicate (q'+1) ho ++ Z), hs, R⟩
    _ 0 (PvsNP.RearmH.rearmTM_run w hwz j q' Z R) (rearmTM_nh w hwz j q' Z R)
    rfl (NoHaltG.zero _ _)
  simpa [rearmStepTM] using h.1

/-! ### 2.5 连跑：与 `chainCfg` 同一套归纳 -/

/-- 一根接头：把「右门进来的 `arm`」记成「左门进来的 `arm`」（带子/读头逐字不动）。 -/
def reenter (c : Cfg (Sum PvsNP.RearmH.RS PvsNP.RearmH.RS) ΓH) :
    Cfg (Sum PvsNP.RearmH.RS PvsNP.RearmH.RS) ΓH :=
  ⟨Sum.inl PvsNP.RearmH.RS.arm, c.left, c.head, c.right⟩

/-- 连跑的复合（与 `RearmCount.chainCfg` 完全同构，只是程间那一步由机器自己走）。 -/
def chainCfgStep (j q' c : ℕ) (W : List ΓH) :
    ℕ → Cfg (Sum PvsNP.RearmH.RS PvsNP.RearmH.RS) ΓH
  | 0 => ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape j q' c, hs, W⟩
  | (k+1) => reenter ((rearmStepTM hw).run (2*(j+k) + 2*q' + 9 + 1)
      (chainCfgStep j q' c W k))

/-- 一程之后带形回 `rearmTape`：`hz :: hw^j ++ hw :: ho^(q'+1) ++ hz^c = rearmTape (j+1) q' (c-1)`。 -/
theorem rearmTape_succ (j q' c : ℕ) (hc : 1 ≤ c) :
    hz :: (List.replicate j hw ++ hw :: List.replicate (q'+1) ho
        ++ List.replicate c hz)
      = rearmTape (j+1) q' (c-1) := by
  rw [rearmTape, show c - 1 + 1 = c from by omega, List.replicate_succ]
  simp only [List.append_assoc, List.cons_append]
  rw [replicate_cons_swap, List.replicate_succ]
  simp only [List.cons_append]

/-- **连跑的带形（归纳 `k`）**：跑完 `k ≤ c` 程，带子 `rearmTape (j+k) q' (c-k)`，
状态 `Sum.inl RS.arm`（左门，可以接着跑）。 -/
theorem chainCfgStep_spec (j q' c : ℕ) (W : List ΓH) :
    ∀ k, k ≤ c →
      chainCfgStep j q' c W k
        = ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape (j+k) q' (c-k), hs, W⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    have hz0 : rearmTape (j+0) q' (c-0) = rearmTape j q' c := by
      rw [Nat.add_zero, Nat.sub_zero]
    rw [hz0]
    rfl
  | succ k ih =>
    intro hk
    have h1 : k ≤ c := by omega
    have h2 : 1 ≤ c - k := by omega
    rw [chainCfgStep, ih h1, rearmTape_eq (j+k) q' (c-k)]
    rw [rearmStep_run hw (Or.inl rfl) (j+k) q' (List.replicate (c-k) hz) W]
    rw [rearmTape_succ (j+k) q' (c-k) h2]
    show reenter ⟨Sum.inr PvsNP.RearmH.RS.arm,
        rearmTape (j+k+1) q' (c-k-1), hs, W⟩
      = ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape (j+k+1) q' (c-(k+1)), hs, W⟩
    rw [show c - k - 1 = c - (k+1) from by omega]
    rfl

/-- **连跑的最后那一程（真机一遍）**：在 `chainCfgStep q''`（`q''` 程已跑、状态已在
`arm`）之上再跑**一程** `rearmStepTM hw`，`2*(j+q'') + 2q' + 10` 步，出口 `Sum.inr RS.arm`。
（`q''` 程里的每程都是这条定理的实例；段数账见 `chainSteps + q''`。） -/
theorem rearmManyStep_run (j q'' q' c : ℕ) (hc : q'' ≤ c) (W : List ΓH) :
    (rearmStepTM hw).run (2*(j+q'') + 2*q' + 9 + 1) (chainCfgStep j q' c W q'')
      = ⟨Sum.inr PvsNP.RearmH.RS.arm,
          hz :: (List.replicate (j+q'') hw ++ hw :: List.replicate (q'+1) ho
            ++ List.replicate (c-q'') hz), hs, W⟩ := by
  rw [chainCfgStep_spec j q' c W q'' hc, rearmTape_eq (j+q'') q' (c-q'')]
  exact rearmStep_run hw (Or.inl rfl) (j+q'') q' (List.replicate (c-q'') hz) W

/-- 收尾那一次 `hz` 程（`w = hz`）：把深区最后一格 `hz` 挪到 `hw` 段与 `ho` 块之间，
这正是 `stateIn` 那一族要求的形状。 -/
theorem rearmFinishStep_run (j q' c : ℕ) (W : List ΓH) :
    (rearmStepTM hz).run (2*(j) + 2*q' + 9 + 1)
        ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape j q' c, hs, W⟩
      = ⟨Sum.inr PvsNP.RearmH.RS.arm,
          hz :: (List.replicate j hw ++ hz :: List.replicate (q'+1) ho
            ++ List.replicate c hz), hs, W⟩ := by
  rw [rearmTape_eq j q' c]
  exact rearmStep_run hz (Or.inr rfl) j q' (List.replicate c hz) W

/-- 收尾形 = `stateIn`（`j` 记成 `q''`、`c` 记成深区余量）。 -/
theorem rearmFinish_stateIn (k q' c : ℕ) :
    hz :: (List.replicate k hw ++ hz :: List.replicate (q'+1) ho ++ List.replicate c hz)
      = stateIn c q' k := by
  rw [stateIn_nf]
  simp only [List.append_assoc, List.cons_append]

/-- **重排段（机器化）**：`q''` 程（`chainCfgStep`，`q''` 次 `rearmStepTM hw`，每程 +1 步
回 arm 由机器自己走）之后接一次 `hz` 程（`rearmStepTM hz`），出口带
`stateIn (c-q'') q' q''` —— 与入口 `rearmTape 0 q' c` **同族逐字**。 -/
theorem rearmSegment_run (q'' q' c : ℕ) (hc : q'' ≤ c) (W : List ΓH) :
    chainCfgStep 0 q' c W q'' = ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape q'' q' (c-q''), hs, W⟩
    ∧ (rearmStepTM hz).run (2*q'' + 2*q' + 9 + 1)
        ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape q'' q' (c-q''), hs, W⟩
      = ⟨Sum.inr PvsNP.RearmH.RS.arm, stateIn (c-q'') q' q'', hs, W⟩ :=
  ⟨by simpa using chainCfgStep_spec 0 q' c W q'' hc,
   by rw [rearmFinishStep_run, rearmFinish_stateIn]⟩

/-- **补 `stateOut` 那一圈（机器化版）**：`stateOut n q q'` 经 `q'` 程 + 一次 `hz` 程，
落在 `stateIn (n+q-q') q' q'`（入口/出口**同族**）。 -/
theorem rearmSegment_stateOut (n q q' : ℕ) (hq1 : 1 ≤ q') (hc : q' ≤ n + q)
    (W : List ΓH) :
    chainCfgStep 0 q' (n+q) W q' = ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape q' q' (n+q-q'), hs, W⟩
    ∧ (rearmStepTM hz).run (2*q' + 2*q' + 9 + 1)
        ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape q' q' (n+q-q'), hs, W⟩
      = ⟨Sum.inr PvsNP.RearmH.RS.arm, stateIn (n+q-q') q' q', hs, W⟩ :=
  rearmSegment_run q' q' (n+q) hc W

/-! ## 3. 一整圈的闭式（①②③ 一台机 + ④ 重排段，接缝处带子逐字） -/

/-- **一整圈（闭式，入口 = 出口同形）**：

* ①②③ 一台 `roundFull3TM`：`t3 = t1 + 1 + t2 + 1 + 1` 步，`stateIn n q q' ↦ stateOut n q q'`
  （两条 `noHalt` 由每一步的「不在停机态」折成 `NoHaltG`，`seq_run_nh` 两次交接）；
* ④ 重排段：`q'` 程（`chainCfgStep`，机器每程自己走那 1 步回 arm）+ 一次 `hz` 程，
  `stateOut n q q' ↦ stateIn (n+q-q') q' q'`。

圈的两端**同族**：都是 `stateIn` 那一族（`roundFull_closed_length` 证带长相同），
右带 = ① 之后的模拟区 + 参数区（②③④ 全程逐字不动，见 `RoundFull.roundFull_right_stable`）。 -/
theorem roundFull_closed (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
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
    (roundFull3TM.run
        ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1)
      ⟨Sum.inl (Sum.inl PS.pre), stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨Sum.inr RSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩)
    ∧ chainCfgStep 0 q' (n+q)
        (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)) q'
      = ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape q' q' (n+q-q'), hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ∧ (rearmStepTM hz).run (2*q' + 2*q' + 9 + 1)
        ⟨Sum.inl PvsNP.RearmH.RS.arm, rearmTape q' q' (n+q-q'), hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨Sum.inr PvsNP.RearmH.RS.arm, stateIn (n+q-q') q' q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ :=
  ⟨(roundFull3_run W g' q q' v u vsL vsR n rest hW hWg hv hg1 hq1 hn hc h1nh h2nh).1,
   (rearmSegment_stateOut n q q' hq1 hc _).1,
   (rearmSegment_stateOut n q q' hq1 hc _).2⟩

/-- 闭式的带长检查：出口 `stateIn (n+q-q') q' q'` 与入口 `stateIn n q q'` **同长**。 -/
theorem roundFull_closed_length (n q q' : ℕ) (hc : q' ≤ n + q) :
    (stateIn (n+q-q') q' q').length = (stateIn n q q').length := by
  rw [stateIn_length, stateIn_length]
  omega

end RoundMachine
end PvsNP
