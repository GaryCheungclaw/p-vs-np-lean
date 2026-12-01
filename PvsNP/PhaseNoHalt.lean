import PvsNP.RoundSystemReal
import PvsNP.PrepSeqH
import PvsNP.UniformState
import PvsNP.UniformStep
import PvsNP.ApplyTM
import PvsNP.ApplyTMSafe
import PvsNP.RearmLoopFull

/-!
# P30 第十五棒 B：相位账（`PhaseNoHalt`）

起点 `de5a234`。本文件只**新增**，不动任何已绿件。

## 停机定义（先把话说清）

`TM.halted c := c.state = M.accept ∨ c.state = M.reject`。所以：

* `setStateFrom`：`accept = reject = SSt.done` ⇒ 「不停机」= 「状态 ≠ `done`」；
* `patchSymFrom`：`accept = reject = PS.halt` ⇒ 「不停机」= 「状态 ≠ `halt`」。

## 本轮交付（三块，全部机器级、零 sorry）

1. **`setStateFrom_noHalt`**：八相位 `s0 → cr → bw^k → er → bk → cv^(k+1) → fin → done`
   逐段拼出 `NoHaltG`。⚠️ **如实报告：按 `setStateFrom_run` 的步数 `2q'+2q+12`，
   `done` 其实在**倒数第二**步就落地了（最后两步是 `endRun` 之后的两格 `donePad`
   填充），所以真话是 `NoHaltG … (2q'+2q+10)`，**不是** `2q'+2q+12`。
   已用 `decide` 在两个实例上核过（`n=1,q=1,q'=1`：`run 14 = done`、`run 13 = fin`；
   `n=1,q=0,q'=0`：`run 10 = done`、`run 9 = fin`）。
   ⇒ `RoundSystemReal.realR_round` 里 `h2nh` 的上界应为 `2q'+2q+10`（现写 `+12` 会
   在 `i = 2q'+2q+10` 处被 `done` 打穿 ⇒ 那条前提当前不可满足，定理空真）。
2. **`patchSymFrom_noHalt`**：`.pre → rW/rG/rQ → rD0/rD1 → back → scan → wr^W →
   (home 走位)` 的相位账，形状与 `realR_round` 的 `h1nh` **逐字相同**（`stateIn` 入口、
   `pRegion` 带、`pre` 起、`≠ PS.halt`）。这台机**没有**填充步（`halt` 正好落在第 `N`
   步），所以 `h1nh` 的上界 `N` 是对的。
   关键坑：`home` 读到 `hs` 就落 `halt`，所以「除 `halt` 外全体」对 `δ` 不封闭；
   本文件把核心段（`scan → wr → home`）单独切出来，收尾那程 `walkHomeL` 只证到
   **撞墙前一步**（状态仍是 `home`，`walkHomeL_state`），于是「核心段内部不停」成立。
3. **`rearmLoop_exit_noHalt`**：把 `RearmLoopFull.rearmLoop_exit` 证明里局部的 `nhE` / `nhZ`
   拼成一条**合取定理**导出：整趟 `NoHaltG`（`nhE` 段 + 交棒 + `nhZ` 段）+ 整趟 `run`，
   外加「整趟之内状态不踩 `RS.halt`」（`exitHand_run` 的 `hst`）。
   为此补两条抬层引理 `cLift_noHalt` / `rLift_noHalt`。
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace PvsNP
namespace PhaseNoHalt

open PvsNP.HeadTM3
open PvsNP.PrepSeqH (NoHaltG)
open PvsNP.ApplyTM (cellsOf headcell cell stepOf walkHit mvLeft mvRight)
open PvsNP.RoundMachine (noHaltG_one noHaltG_of_run_not_halted rearmTM_nh)

/-! ## 0. 通用件 -/

/-- 「第 `n` 步没停机」⇒「前 `n+1` 步都没停机」（停机后一步恒等）。 -/
theorem noHaltG_of_not_halted_at {Q : Type} [DecidableEq Q] (M : TM Q ΓH) {c : Cfg Q ΓH}
    {n : ℕ} (h : ¬ M.halted (M.run n c)) : NoHaltG M c (n + 1) :=
  fun j hj => TM.not_halted_run_le M (by omega) h

/-- 单步 ⇒ 一步不停机（终点状态不是停机态时免费）。 -/
theorem noHaltG_one_of_run {Q : Type} [DecidableEq Q] (M : TM Q ΓH) {c c' : Cfg Q ΓH}
    (e : M.run 1 c = c') (h : ¬ M.halted c') : NoHaltG M c 1 :=
  noHaltG_of_run_not_halted M e h

/-! ## 1. `setStateFrom` 的相位账

八相位：`s0 → cr → bw^k → er → bk → cv^(k+1) → fin → done`。
`done` 在第 `2q'+2q+10` 步落地（`setStateFrom_run` 的第 `+12` 里有 2 步是 `donePad`）。 -/

namespace StateSeg

open PvsNP.UniformState.SetStateFrom

/-- `setStateFrom` 只在 `done` 上停机。 -/
theorem sf_not_halted (q : SSt) (h : q ≠ SSt.done) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ setStateFrom.halted ⟨q, L, g, R⟩ := by
  intro hh
  rcases hh with h' | h'
  · exact h h'
  · exact h h'

/-- **`setStateFrom` 八相位：跑到 `done` 之前不停机**（上界 `2q'+2q+10`）。

入口与 `setStateFrom_run` 逐字相同（`stateIn`、读头 `hs`、右带 `cells`）。 -/
theorem setStateFrom_noHalt (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q') (cells : List ΓH) :
    NoHaltG setStateFrom ⟨SSt.s0, PvsNP.RoundDrv.stateIn n q q', hs, cells⟩
      (2*q' + 2*q + 10) := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = k + 1 := ⟨q' - 1, by omega⟩
  -- 输入左带展开成近邻优先
  have hL0 : PvsNP.RoundDrv.stateIn n q (k + 1)
      = hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)) := by
    simp [PvsNP.RoundDrv.stateIn, List.reverse_append, List.reverse_replicate,
      List.append_assoc]
  -- 相位 1：`.s0` 在 `hs` 上左移
  have e1 : setStateFrom.run 1
      ⟨SSt.s0, hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)), hs, cells⟩
      = ⟨SSt.cr, List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz), hz, hs :: cells⟩ := by
    rw [stepOf setStateFrom SSt.s0 SSt.cr hs hs Dir.left s0_ne s0_ne' (dS0 hs)
      (hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz))) cells, mvLeft]
  -- 相位 2：`.cr` 跨过块尾 `hz`
  have e2 : setStateFrom.run 1
      ⟨SSt.cr, List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hz, hs :: cells⟩
      = ⟨SSt.bw, List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hw, hz :: hs :: cells⟩ := by
    rw [show List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)
        = hw :: (List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)) from by
      rw [List.replicate_succ, List.cons_append],
      stepOf setStateFrom SSt.cr SSt.bw hz hz Dir.left cr_ne cr_ne' (dCr hz)
        (hw :: (List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz))) (hs :: cells), mvLeft]
  -- 相位 3：`.bw` 跨 `hw^k` 撞旧段尾 `hz`、改写成 `ho`（`.er`）
  have e3 : setStateFrom.run (k + 2)
      ⟨SSt.bw, List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hw, hz :: hs :: cells⟩
      = ⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
          ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells)⟩ := by
    rw [show List.replicate (q + 1) ho ++ List.replicate n hz
        = ho :: (List.replicate q ho ++ List.replicate n hz) from by
      rw [List.replicate_succ, List.cons_append]]
    exact bwWalk k (List.replicate q ho ++ List.replicate n hz) (hz :: hs :: cells)
      hz ho hz_ne_hw
  -- 相位 4：`.er` 左行擦旧段（`ho^q`），撞 `hz` 停（`.bk`）
  have hsplit : List.replicate n hz = hz :: List.replicate (n - 1) hz := by
    have hn0 : 0 < n := by omega
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hn0]
    rw [List.replicate_succ]
    congr 1
  have e4 : setStateFrom.run (q + 2)
      ⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
        ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells)⟩
      = ⟨SSt.bk, List.replicate (n - 1) hz, hz,
          List.replicate (q + 1) hz
            ++ (ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells))⟩ := by
    rw [hsplit,
      show q + 2 = (List.replicate q ho).length + 2 from by simp,
      PvsNP.SetStateTM.eraseLeft setStateFrom hz hz SSt.er SSt.bk er_ne er_ne'
        (fun g hg => dErOther g hg) dErStop
        (List.replicate q ho) (PvsNP.SetStateTM.notMem_replicate_of_ne hz_ne_ho q)
        ho (fun h => hz_ne_ho h.symm) (List.replicate (n - 1) hz)
        (ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells)),
      List.length_replicate]
  -- 相位 5：`.bk` 右行撞新块首 `ho`（`.cv`）
  have e5 : setStateFrom.run (q + 3)
      ⟨SSt.bk, List.replicate (n - 1) hz, hz,
          List.replicate (q + 1) hz
            ++ (ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells))⟩
      = ⟨SSt.cv,
          ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)),
          hw, List.replicate k hw ++ hz :: hs :: cells⟩ := by
    rw [show q + 3 = (List.replicate (q + 1) hz).length + 2 from by simp,
      walkHit setStateFrom ho SSt.bk SSt.cv ho Dir.right bk_ne bk_ne'
        (fun g hg => dBkOther g hg) dBkHo
        (List.replicate (q + 1) hz)
        (PvsNP.SetStateTM.notMem_replicate_of_ne (fun h => hz_ne_ho h.symm) (q + 1))
        hz hz_ne_ho (List.replicate (n - 1) hz)
        (List.replicate (k + 1) hw ++ hz :: hs :: cells),
      show List.replicate (k + 1) hw = hw :: List.replicate k hw from by
        rw [List.replicate_succ],
      List.cons_append, mvRight, List.reverse_replicate]
  -- 相位 6：`.cv` 把新块 `hw^k` 改写成 `ho`
  have e6 : setStateFrom.run (k + 1)
      ⟨SSt.cv,
          ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)),
          hw, List.replicate k hw ++ hz :: hs :: cells⟩
      = ⟨SSt.cv,
          List.replicate (k + 1) ho
            ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz))),
          hz, hs :: cells⟩ :=
    convRun k (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)))
      hz hz_ne_hw (hs :: cells)
  -- 相位 7：`.cv` 在块尾 `hz` 上 → 右移进 `hs`，落 `.fin`
  have e7 : setStateFrom.run 1
      ⟨SSt.cv,
          List.replicate (k + 1) ho
            ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz))),
          hz, hs :: cells⟩
      = ⟨SSt.fin,
          hz :: (List.replicate (k + 1) ho
            ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)))),
          hs, cells⟩ := by
    rw [stepOf setStateFrom SSt.cv SSt.fin hz hz Dir.right cv_ne cv_ne'
      (dCvOther hz hz_ne_hw)
      (List.replicate (k + 1) ho
        ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz))))
      (hs :: cells), mvRight]
  -- 每段的 `NoHaltG`（终点不是 `done` ⇒ 免费）
  have n1 : NoHaltG setStateFrom
      ⟨SSt.s0, hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)), hs, cells⟩ 1 :=
    noHaltG_of_run_not_halted _ e1 (sf_not_halted _ (by decide) _ _ _)
  have n2 : NoHaltG setStateFrom
      ⟨SSt.cr, List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hz, hs :: cells⟩ 1 :=
    noHaltG_of_run_not_halted _ e2 (sf_not_halted _ (by decide) _ _ _)
  have n3 : NoHaltG setStateFrom
      ⟨SSt.bw, List.replicate k hw ++ hz :: (List.replicate (q + 1) ho
        ++ List.replicate n hz), hw, hz :: hs :: cells⟩ (k + 2) :=
    noHaltG_of_run_not_halted _ e3 (sf_not_halted _ (by decide) _ _ _)
  have n4 : NoHaltG setStateFrom
      ⟨SSt.er, List.replicate q ho ++ List.replicate n hz, ho,
        ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells)⟩ (q + 2) :=
    noHaltG_of_run_not_halted _ e4 (sf_not_halted _ (by decide) _ _ _)
  have n5 : NoHaltG setStateFrom
      ⟨SSt.bk, List.replicate (n - 1) hz, hz,
          List.replicate (q + 1) hz
            ++ (ho :: (List.replicate (k + 1) hw ++ hz :: hs :: cells))⟩ (q + 3) :=
    noHaltG_of_run_not_halted _ e5 (sf_not_halted _ (by decide) _ _ _)
  have n6 : NoHaltG setStateFrom
      ⟨SSt.cv,
          ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)),
          hw, List.replicate k hw ++ hz :: hs :: cells⟩ (k + 1) :=
    noHaltG_of_run_not_halted _ e6 (sf_not_halted _ (by decide) _ _ _)
  have n7 : NoHaltG setStateFrom
      ⟨SSt.cv,
          List.replicate (k + 1) ho
            ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz))),
          hz, hs :: cells⟩ 1 :=
    noHaltG_of_run_not_halted _ e7 (sf_not_halted _ (by decide) _ _ _)
  -- 串起来（`fin` 也在 `done` 之前，所以还差最后一格 `fin` 的「不停」）
  have s1 := NoHaltG.chain n1 e1 n2 e2
  have s2 := NoHaltG.chain s1.1 s1.2 n3 e3
  have s3 := NoHaltG.chain s2.1 s2.2 n4 e4
  have s4 := NoHaltG.chain s3.1 s3.2 n5 e5
  have s5 := NoHaltG.chain s4.1 s4.2 n6 e6
  have s6 := NoHaltG.chain s5.1 s5.2 n7 e7
  -- `fin` 状态（`run` 落点）不停机 ⇒ 再多一格
  have hfin : NoHaltG setStateFrom
      ⟨SSt.fin,
          hz :: (List.replicate (k + 1) ho
            ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)))),
          hs, cells⟩ 1 :=
    noHaltG_one _ (sf_not_halted _ (by decide) _ _ _)
  -- 相位链总长：`1+1+(k+2)+(q+2)+(q+3)+(k+1)+1 = 2k+2q+11`（末相位 `fin`）
  have hsum : (1 + 1 + (k + 2) + (q + 2) + (q + 3) + (k + 1) + 1 : ℕ)
      = 2*k + 2*q + 11 := by omega
  have s6' : NoHaltG setStateFrom
      ⟨SSt.s0, hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)), hs, cells⟩
      (2*k + 2*q + 11) := hsum ▸ s6.1
  have e6 : setStateFrom.run (2*k + 2*q + 11)
      ⟨SSt.s0, hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)), hs, cells⟩
      = ⟨SSt.fin,
          hz :: (List.replicate (k + 1) ho
            ++ (ho :: (List.replicate (q + 1) hz ++ (hz :: List.replicate (n - 1) hz)))),
          hs, cells⟩ := hsum ▸ s6.2
  have s7 : NoHaltG setStateFrom
      ⟨SSt.s0, hz :: (List.replicate (k + 1) hw ++ hz :: (List.replicate (q + 1) ho
          ++ List.replicate n hz)), hs, cells⟩
      ((2*k + 2*q + 11) + 1) :=
    NoHaltG.add (n1 := 2*k + 2*q + 11) (n2 := 1) s6' e6 hfin
  rw [hL0, show 2*(k + 1) + 2*q + 10 = (2*k + 2*q + 11) + 1 from by omega]
  exact s7

end StateSeg

/-! ## 2. 交接那半边：`rearmLoop_exit` 的整趟相位账（`nhE` + `nhZ` 拼成一条） -/

namespace Realm

open PvsNP.RearmLoopFull
open PvsNP.RearmCountLoop
open PvsNP.RearmH
open PvsNP.RearmCount (rearmTape rearmTape_eq)

/-- **抬层不停机（`Sum.inl` 那半边）**：`cntTripTM` 不停 ⇒ 闭环机不停。 -/
theorem cLift_noHalt (w : ΓH) (c : Cfg CS ΓH) (n : ℕ)
    (h : NoHaltG PvsNP.RearmCountLoop.cntTripTM c n) :
    NoHaltG (cntRearmTM w) (cLift c) n := by
  intro j hj
  rw [cLift_run w c j (fun i hi => (NoHaltG.not_acc_not_rej h i (by omega)).1)]
  exact cntRearm_not_halted_inl w _ _ _ _

/-- **抬层不停机（`Sum.inr` 那半边）**：`rearmTM w` 不停 ⇒ 闭环机不停。 -/
theorem rLift_noHalt (w : ΓH) (c : Cfg RS ΓH) (n : ℕ)
    (h : NoHaltG (rearmTM w) c n) :
    NoHaltG (cntRearmTM w) (rLift c) n := by
  intro j hj
  rw [rLift_run w c j (fun i hi => (NoHaltG.not_acc_not_rej h i (by omega)).1)]
  exact cntRearm_not_halted_inr w _ _ _ _ (NoHaltG.not_acc_not_rej h j hj).2

/-- **整趟不停机**：`rearmLoop_exit` 那趟（`cntTrip_empty_run` + 交棒 + `rearm_pass_tape_hz`）
的 `nhE` 与 `nhZ` 拼成一条 `NoHaltG`，步数正好是 `rearmLoop_exit` 的总步数。

注意终点是 `Sum.inr RS.halt`，它**不是**闭环机的停机态（停机态是 `Sum.inr RS.bad` /
`Sum.inl CS.done`），所以这里**不用**扣掉最后一格。 -/
theorem rearmLoop_exit_noHalt (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (_hc : q'' ≤ n + q) :
    NoHaltG (cntRearmTM hz)
      (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)) := by
  have nhE := cntTrip_empty_nh W g' q'' d cells rest (rearmTape q'' q' (n + q - q''))
    hmc hsc h1q
  have he := cntTrip_empty_run W g' q'' d cells rest (rearmTape q'' q' (n + q - q''))
    hmc hsc h1q
  have e1 : (cntRearmTM hz).run (2*(cells.length + W + g') + 9)
      (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    (cLift_run hz _ _ (fun j hj => (NoHaltG.not_acc_not_rej nhE j hj).1)).trans
      (congrArg cLift he)
  have k1 : NoHaltG (cntRearmTM hz)
      (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      (2*(cells.length + W + g') + 9) := cLift_noHalt hz _ _ nhE
  have e2 : (cntRearmTM hz).run 1
      (cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = rLift ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    cntRearm_step_hand hz _ hs _
  have k2 : NoHaltG (cntRearmTM hz)
      (cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩) 1 :=
    noHaltG_of_run_not_halted _ e2
      (cntRearm_not_halted_inr hz RS.arm _ _ _ (by intro hh; cases hh))
  have nhZ : NoHaltG (rearmTM hz)
      ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩
      (2*q'' + 2*q' + 9) := by
    rw [rearmTape_eq]
    exact rearmTM_nh hz (Or.inr rfl) q'' q' (List.replicate (n + q - q'') hz) _
  have ep := rearm_pass_tape_hz q'' q' (n + q - q'')
    (cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest))
  have e3 : (cntRearmTM hz).run (2*q'' + 2*q' + 9)
      (rLift ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = rLift ⟨RS.halt, PvsNP.RoundDrv.stateIn (n + q - q'') q' q'', hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    (rLift_run hz _ _ (fun j hj => (NoHaltG.not_acc_not_rej nhZ j hj).1)).trans
      (congrArg rLift ep)
  have k3 : NoHaltG (cntRearmTM hz)
      (rLift ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      (2*q'' + 2*q' + 9) := rLift_noHalt hz _ _ nhZ
  have ch1 := NoHaltG.chain k1 e1 k2 e2
  have ch2 := NoHaltG.chain ch1.1 ch1.2 k3 e3
  exact ch2.1

/-- **整趟之内状态不踩 `RS.halt`**（`exitHand_run` 的 `hst`）：三段分别来自
「`inl` 半边 / 交棒那一格 / `nhZ` 的 `≠ accept`」。 -/
theorem rearmLoop_exit_state_ne_halt (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (_hc : q'' ≤ n + q) :
    ∀ i < (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)),
      ((cntRearmTM hz).run i
        (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)).state
        ≠ (Sum.inr RS.halt : Sum CS RS) := by
  have nhE := cntTrip_empty_nh W g' q'' d cells rest (rearmTape q'' q' (n + q - q''))
    hmc hsc h1q
  have he := cntTrip_empty_run W g' q'' d cells rest (rearmTape q'' q' (n + q - q''))
    hmc hsc h1q
  have e1 : (cntRearmTM hz).run (2*(cells.length + W + g') + 9)
      (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    (cLift_run hz _ _ (fun j hj => (NoHaltG.not_acc_not_rej nhE j hj).1)).trans
      (congrArg cLift he)
  have nhZ : NoHaltG (rearmTM hz)
      ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩
      (2*q'' + 2*q' + 9) := by
    rw [rearmTape_eq]
    exact rearmTM_nh hz (Or.inr rfl) q'' q' (List.replicate (n + q - q'') hz) _
  intro i hi
  have e2 : (cntRearmTM hz).run 1
      (cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = rLift ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    cntRearm_step_hand hz _ hs _
  rcases lt_or_ge i (2*(cells.length + W + g') + 9) with hlt | hge
  · -- 第一段：`run i` 抬自 `cntTripTM`，状态在 `Sum.inl` 里
    rw [cLift_run hz _ i (fun j hj => (NoHaltG.not_acc_not_rej nhE j (by omega)).1)]
    intro hh
    exact (nomatch (show (Sum.inl _ : Sum CS RS) = Sum.inr RS.halt from hh))
  · rcases lt_or_ge i (2*(cells.length + W + g') + 9 + 1) with hlt2 | hge2
    · -- 交棒那一格：`run N1 = cLift ⟨done,…⟩`，状态在 `Sum.inl` 里
      have hi1 : i = 2*(cells.length + W + g') + 9 := by omega
      subst hi1
      rw [e1]
      intro hh
      exact (nomatch (show (Sum.inl _ : Sum CS RS) = Sum.inr RS.halt from hh))
    · -- 第三段：抬自 `rearmTM hz`，`nhZ` 的 `≠ accept` 正是 `≠ RS.halt`
      obtain ⟨m, rfl⟩ : ∃ m, i = (2*(cells.length + W + g') + 9 + 1) + m :=
        ⟨i - (2*(cells.length + W + g') + 9 + 1), by omega⟩
      have hm3 : m < 2*q'' + 2*q' + 9 := by omega
      have hno : ∀ j < m, ((rearmTM hz).run j ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
            cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩).state ≠ RS.halt :=
        fun j hj => (NoHaltG.not_acc_not_rej nhZ j (by omega)).1
      rw [show (2*(cells.length + W + g') + 9 + 1) + m
            = (2*(cells.length + W + g') + 9) + (1 + m) from by omega,
        TM.run_add, e1,
        TM.run_add (m := 1) (n := m), e2,
        rLift_run hz _ _ hno]
      intro hh
      exact (NoHaltG.not_acc_not_rej nhZ m hm3).1 (Sum.inr.inj hh)

end Realm

/-! ## 3. `patchSymFrom` 的相位账（`pre → 读参数区 → back → scan → wr^W → home`）

**坑**：`home` 读到 `hs` 就落 `halt`（`accept = reject = halt`），所以「除 `halt` 外全体」
对 `δ` **不封闭**。本段把核心段单独切出来：收尾那程 `walkHomeL` 只证到**撞墙前一步**
（状态仍是 `home`，`walkHomeL_state`），因此「核心段内部不停」成立；最后那一格
`home --(hs)--> halt` 正好落在 `N` 步之外。

⚠️ 与 `setStateFrom` 不同，这台机**没有填充步**：`halt` 正好在第 `N` 步落地，
所以 `∀ i < N` 是**真的**（`h1nh` 的上界 `N` 不用改）。 -/

namespace PatchSeg

open PvsNP.ApplyTM

/-- `PvsNP.UniformStep.patchSymFrom` 只在 `halt` 上停机。 -/
theorem ps_not_halted (q : PvsNP.UniformStep.PS) (hq : q ≠ PvsNP.UniformStep.PS.halt) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ PvsNP.UniformStep.patchSymFrom.halted ⟨q, L, g, R⟩ := by
  intro hh
  rcases hh with h' | h'
  · exact hq h'
  · exact hq h'

/-- **`PvsNP.UniformStep.patchSymFrom` 相位账：跑到 `halt` 之前（含第 `N-1` 步、不含最后一格）不停机**。

形状与 `RoundSystemReal.realR_round` 的 `h1nh` 逐字相同（`PvsNP.UniformStep.PS.pre` 起、`stateIn` 左带、
`PvsNP.UniformStep.pRegion` 参数区、上界 `N`）。 -/
theorem patchSymFrom_noHalt (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (_hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    NoHaltG PvsNP.UniformStep.patchSymFrom
      ⟨PvsNP.UniformStep.PS.pre, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: (PvsNP.UniformStep.pRegion W g' q' Dir.right ++ hz :: rest)⟩
      (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10) := by
  set A : List ΓH := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR with hA
  have hmem : hm ∉ A := PvsNP.UniformStep.hm_notMem_cells W v u vsL vsR
  have hhs : hs ∉ A := PvsNP.UniformStep.hs_notMem_cells W v u vsL vsR
  -- 入口的 `PvsNP.UniformStep.pRegion` 形式 = `hw :: PvsNP.UniformStep.regionRight` 形式
  have hrep : ∀ m : ℕ, 1 ≤ m → hw :: List.replicate (m - 1) hw = List.replicate m hw := by
    intro m hm1
    rw [show m = (m - 1) + 1 from by omega, List.replicate_succ]
    simp
  have hbridge : hm :: (PvsNP.UniformStep.pRegion W g' q' Dir.right ++ hz :: rest)
      = hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest := by
    simp only [PvsNP.UniformStep.pRegion, PvsNP.UniformStep.dblk, PvsNP.UniformStep.regionRight]
    rw [← hrep W (by omega), ← hrep g' hg1, ← hrep q' hq1]
    simp [List.append_assoc]
  -- 相位 1：`.pre` 右行撞 `hm`（读参数区入口）
  have p1 : PvsNP.UniformStep.patchSymFrom.run (A.length + 2)
      ⟨PvsNP.UniformStep.PS.pre, L1, hs, A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩
      = ⟨PvsNP.UniformStep.PS.rW 0, hm :: (A.reverse ++ (hs :: L1)), hw,
          PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩ := by
    rw [show A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest
        = A ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest) from rfl,
      walkHit PvsNP.UniformStep.patchSymFrom hm PvsNP.UniformStep.PS.pre (PvsNP.UniformStep.PS.rW 0) hm Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => PvsNP.UniformStep.dPre_other g hg) PvsNP.UniformStep.dPre_hit A hmem hs hs_ne_hm L1
        (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest),
      mvRight]
  -- 相位 2：读参数区 `W / g' / q'` 三段 + 方向块
  have p2 : PvsNP.UniformStep.patchSymFrom.run (W + g' + q' + 5)
      ⟨PvsNP.UniformStep.PS.rW 0, hm :: (A.reverse ++ (hs :: L1)), hw,
        PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩
      = ⟨PvsNP.UniformStep.PS.back W g' Dir.right,
          (PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: (A.reverse ++ (hs :: L1))), hz, rest⟩ :=
    PvsNP.UniformStep.readRegion_right W g' q' (show 1 ≤ W by omega) hg1 hq1
      (hm :: (A.reverse ++ (hs :: L1))) rest
  -- 相位 3：`back` 左行回 `hs`（状态仍是 `back`）
  have p3 : PvsNP.UniformStep.patchSymFrom.run
      (((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)).length + 2)
      ⟨PvsNP.UniformStep.PS.back W g' Dir.right,
        ((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)) ++ (hs :: L1), hz, rest⟩
      = ⟨PvsNP.UniformStep.PS.scan W g' Dir.right, L1, hs,
          A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩ := by
    rw [walkHomeL PvsNP.UniformStep.patchSymFrom hs (PvsNP.UniformStep.PS.back W g' Dir.right) (PvsNP.UniformStep.PS.scan W g' Dir.right)
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => PvsNP.UniformStep.dBack_other W g' Dir.right g hg) (PvsNP.UniformStep.dBack_hs W g' Dir.right)
      ((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse))
      (PvsNP.UniformStep.hs_notMem_regionRev W g' q' Dir.right A.reverse (fun h => hhs (List.mem_reverse.mp h)))
      hz (fun h => hs_ne_hz h.symm) L1 rest,
      show ((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse
          ++ (hm :: A.reverse)).reverse ++ (hz :: rest)
        = A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest from by
        simp only [PvsNP.UniformStep.pRegion, PvsNP.UniformStep.dblk,
          PvsNP.UniformStep.regionRight]
        rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
          show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
          show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
        simp [List.reverse_append, List.reverse_reverse, List.append_assoc,
          List.cons_append]]
  -- 核心段（写格体）：`.scan` 撞 `hhd` → `.wr (W-1)`
  have hne : ∀ c : ℕ, 1 ≤ c → (PvsNP.UniformStep.PS.wr W g' Dir.right) c ≠ PvsNP.UniformStep.patchSymFrom.accept := by
    intro c _ h
    cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have c1 : PvsNP.UniformStep.patchSymFrom.run ((cellsOf W vsL).length + 2)
      ⟨PvsNP.UniformStep.PS.scan W g' Dir.right, L1, hs,
        A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩
      = ⟨(PvsNP.UniformStep.PS.wr W g' Dir.right) (W - 1),
          hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩ := by
    rw [show A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest
        = cellsOf W vsL
          ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)) from by
      simp [hA, headcell],
      walkHit PvsNP.UniformStep.patchSymFrom hhd (PvsNP.UniformStep.PS.scan W g' Dir.right) ((PvsNP.UniformStep.PS.wr W g' Dir.right) (W - 1))
        (aph Dir.right) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => PvsNP.UniformStep.dScanOther W g' Dir.right g hg) (PvsNP.UniformStep.dScanHit W g' Dir.right)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest))]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    simp [aph]
  -- 核心段：`.wr (W-1)` 右行覆写格体 → `.wr 0`
  have c2 : PvsNP.UniformStep.patchSymFrom.run (W - 1)
      ⟨(PvsNP.UniformStep.PS.wr W g' Dir.right) (W - 1),
        hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩
      = ⟨(PvsNP.UniformStep.PS.wr W g' Dir.right) 0,
          written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length
        = (W - 1) - 1 := by
      simp
      omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR
            ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat PvsNP.UniformStep.patchSymFrom (wsym W g') (PvsNP.UniformStep.PS.wr W g' Dir.right) hne hne
        (fun c g hc => PvsNP.UniformStep.dWrPos W g' Dir.right c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest))]
  -- 核心段：`.wr 0` 一步（`hz → hhd`、右移）→ `.home`
  have c3 : PvsNP.UniformStep.patchSymFrom.run 1
      ⟨(PvsNP.UniformStep.PS.wr W g' Dir.right) 0,
          written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩
      = ⟨PvsNP.UniformStep.PS.home,
          hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))), ho,
          List.replicate u ho ++ List.replicate (W - (u + 2)) hz
            ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩ := by
    rw [stepOf PvsNP.UniformStep.patchSymFrom ((PvsNP.UniformStep.PS.wr W g' Dir.right) 0) PvsNP.UniformStep.PS.home hz hhd Dir.right
        (by intro h; cases h) (by intro h; cases h) (PvsNP.UniformStep.dWrZeroRight W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest))]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
  -- 收尾那程：`.home` 左行到撞墙**前一步**（状态仍是 `home`，还没读 `hs`）
  have hnotmem : hs ∉ (hhd :: (written (wsym W g') (W - 1)
      ++ (hz :: (cellsOf W vsL).reverse))) := by
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · exact hs_ne_hhd h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact written_notMem (wsym W g') hs hsw (W - 1) h2
      · rcases List.mem_cons.mp h2 with h3 | h3
        · exact hs_ne_hz h3
        · exact hs_notMem_cellsOf W vsL (List.mem_reverse.mp h3)
  have hlenA : (hhd :: (written (wsym W g') (W - 1)
      ++ (hz :: (cellsOf W vsL).reverse))).length
      = W + (cellsOf W vsL).length + 1 := by
    simp [written_length]
    omega
  have c4 : (PvsNP.UniformStep.patchSymFrom.run ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 1)
      ⟨PvsNP.UniformStep.PS.home, hhd :: (written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))), ho,
        List.replicate u ho ++ List.replicate (W - (u + 2)) hz
          ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩).state
      = PvsNP.UniformStep.PS.home := by
    rw [show hhd :: (written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        = (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse)))
          ++ (hs :: L1) from by
      simp [List.append_assoc]]
    exact walkHomeL_state PvsNP.UniformStep.patchSymFrom hs PvsNP.UniformStep.PS.home (by intro h; cases h) (by intro h; cases h)
      (fun g hg => PvsNP.UniformStep.dHomeOther g hg)
      (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))) hnotmem
      ho (fun h => hs_ne_ho h.symm) L1
      (List.replicate u ho ++ List.replicate (W - (u + 2)) hz
        ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest))
  -- 前六段拼成 `run` 方程
  have r1 : PvsNP.UniformStep.patchSymFrom.run ((A.length + 2)
        + ((W + g' + q' + 5)
          + (((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)).length + 2)))
      ⟨PvsNP.UniformStep.PS.pre, L1, hs, A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩
      = ⟨PvsNP.UniformStep.PS.scan W g' Dir.right, L1, hs,
          A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩ := by
    rw [TM.run_add, TM.run_add, p1, p2,
      show (PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: (A.reverse ++ (hs :: L1)))
        = ((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)) ++ (hs :: L1) from by
        simp [List.append_assoc],
      p3]
  have r2 : PvsNP.UniformStep.patchSymFrom.run (((cellsOf W vsL).length + 2) + ((W - 1) + 1))
      ⟨PvsNP.UniformStep.PS.scan W g' Dir.right, L1, hs,
        A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩
      = ⟨PvsNP.UniformStep.PS.home, hhd :: (written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))), ho,
        List.replicate u ho ++ List.replicate (W - (u + 2)) hz
          ++ cellsOf W vsR ++ hm :: (hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest)⟩ := by
    rw [TM.run_add, TM.run_add, c1, c2, c3]
  -- 总长 `N-1`（最后一格 `home → halt` 不算）
  have hprev : (PvsNP.UniformStep.patchSymFrom.run
      (((A.length + 2) + ((W + g' + q' + 5)
          + (((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)).length + 2)))
        + (((cellsOf W vsL).length + 2) + ((W - 1) + 1)
          + ((hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: (cellsOf W vsL).reverse))).length + 1)))
      ⟨PvsNP.UniformStep.PS.pre, L1, hs, A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩).state
      = PvsNP.UniformStep.PS.home := by
    rw [TM.run_add, r1, TM.run_add, r2, c4]
  -- `N` 步版本：第 `N-1` 步还没停机 ⇒ 前面都没停
  rw [hbridge]
  have hlast : ¬ PvsNP.UniformStep.patchSymFrom.halted
      (PvsNP.UniformStep.patchSymFrom.run
        (((A.length + 2) + ((W + g' + q' + 5)
            + (((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse
                ++ (hm :: A.reverse)).length + 2)))
          + (((cellsOf W vsL).length + 2) + ((W - 1) + 1)
            + ((hhd :: (written (wsym W g') (W - 1)
              ++ (hz :: (cellsOf W vsL).reverse))).length + 1)))
        ⟨PvsNP.UniformStep.PS.pre, L1, hs,
          A ++ hm :: hw :: PvsNP.UniformStep.regionRight W g' q' Dir.right rest⟩) := by
    intro hh
    unfold TM.halted at hh
    rw [hprev] at hh
    rcases hh with h | h <;> exact (nomatch h)
  have hN := noHaltG_of_not_halted_at PvsNP.UniformStep.patchSymFrom hlast
  rw [show 2 * A.length + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10
      = (((A.length + 2) + ((W + g' + q' + 5)
            + (((PvsNP.UniformStep.pRegion W g' q' Dir.right).reverse
                ++ (hm :: A.reverse)).length + 2)))
          + (((cellsOf W vsL).length + 2) + ((W - 1) + 1)
            + ((hhd :: (written (wsym W g') (W - 1)
              ++ (hz :: (cellsOf W vsL).reverse))).length + 1))) + 1 from by
    simp [PvsNP.UniformStep.pRegion_length, written_length]
    omega]
  exact hN

end PatchSeg

/-! ## 4. 交接卡：`realR_round` 的 `h1nh` / `h2nh` 的**成品替换形**

`h1nh`（`patchSymFrom`）**上界不用改**：`N` 步之内（含第 `N-1` 步、不含最后一格
`home → halt`）状态一直 `≠ PS.halt`。

`h2nh`（`setStateFrom`）**上界必须改**：`2q'+2q+12` 里最后两格是 `donePad`，
`done` 在 `2q'+2q+10` 步就落地，所以真命题是 `i < 2q'+2q+10`
（原 `i < 2q'+2q+12` 不可满足 ⇒ `realR_round` 现在是空真）。 -/

namespace Handoff

open PvsNP.UniformStep

/-- **`h1nh` 的成品形**（与 `realR_round` 的 `h1nh` 逐字一致）。 -/
theorem patchSymFrom_noHalt_deploy (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ)
    (rest : List ΓH) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') (_hn : 1 ≤ n) (_hc : q' ≤ n + q) :
    ∀ i < (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10),
      (PvsNP.UniformStep.patchSymFrom.run i
        ⟨PvsNP.UniformStep.PS.pre, PvsNP.RoundDrv.stateIn n q q', hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: (PvsNP.UniformStep.pRegion W g' q' Dir.right ++ hz :: rest)⟩).state
        ≠ PvsNP.UniformStep.PS.halt := by
  have nh := PvsNP.PhaseNoHalt.PatchSeg.patchSymFrom_noHalt W g' q' v u vsL vsR
    (PvsNP.RoundDrv.stateIn n q q') rest hW hWg hv hg1 hq1
  intro i hi h
  exact nh i hi (Or.inl h)

/-- **`h2nh` 的成品形（上界已改正：`2q'+2q+10`）**。 -/
theorem setStateFrom_noHalt_deploy (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ)
    (rest : List ΓH) (_hW : 2 ≤ W) (_hWg : g' + 3 ≤ W) (_hv : v + 2 ≤ W) (_hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') (hn : 1 ≤ n) (_hc : q' ≤ n + q) :
    ∀ i < (2*q' + 2*q + 10),
      (PvsNP.UniformState.SetStateFrom.setStateFrom.run i
        ⟨PvsNP.UniformState.SetStateFrom.SSt.s0, PvsNP.RoundDrv.stateIn n q q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (PvsNP.UniformStep.pRegion W g' q' Dir.right ++ hz :: rest)⟩).state
        ≠ PvsNP.UniformState.SetStateFrom.SSt.done := by
  have nh := PvsNP.PhaseNoHalt.StateSeg.setStateFrom_noHalt n q q' hn hq1
    (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
      ++ hm :: (PvsNP.UniformStep.pRegion W g' q' Dir.right ++ hz :: rest))
  intro i hi h
  exact nh i hi (Or.inl h)

end Handoff
end PhaseNoHalt
end PvsNP


/-! ## 5. 审计 -/

#print axioms PvsNP.PhaseNoHalt.noHaltG_of_not_halted_at
#print axioms PvsNP.PhaseNoHalt.StateSeg.setStateFrom_noHalt
#print axioms PvsNP.PhaseNoHalt.Realm.cLift_noHalt
#print axioms PvsNP.PhaseNoHalt.Realm.rLift_noHalt
#print axioms PvsNP.PhaseNoHalt.Realm.rearmLoop_exit_noHalt
#print axioms PvsNP.PhaseNoHalt.Realm.rearmLoop_exit_state_ne_halt
#print axioms PvsNP.PhaseNoHalt.PatchSeg.patchSymFrom_noHalt
#print axioms PvsNP.PhaseNoHalt.Handoff.patchSymFrom_noHalt_deploy
#print axioms PvsNP.PhaseNoHalt.Handoff.setStateFrom_noHalt_deploy
