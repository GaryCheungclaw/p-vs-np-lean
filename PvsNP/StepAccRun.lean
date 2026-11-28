import PvsNP.StepAcc
import PvsNP.SimIterate
import PvsNP.SimBound

/-!
# E1 两出口机的五段主规格与端到端仿真

`StepAcc.stepAccTM` 与 `stepDynTM` 只在停机闸门那一步不同（`Sum.inr 0` = 接受、
`Sum.inr 1` = 拒绝 vs `.halt`）。本文件把 `StepDynRun` 的五段结果原样搬过来：

* `stepAcc_run_acc` / `stepAcc_run_rej`：一步进 `Sum.inr 0` / `Sum.inr 1`，带子不动；
* `stepAcc_run_right` / `stepAcc_run_stay` / `stepAcc_run_left`：陈述与
  `stepDyn_run_*` 逐字一致（机器换 `stepAccTM`，状态包 `Sum.inl`），
  证明走 `run_transfer_acc` + `StepDynRun.noHaltEntry_round`（不重抄五段）；
* `acc_rep_round_*` / `sim_round_acc` / `sim_iterate_acc`：`Rep` 版的一轮与 `n` 轮迭代；
* `sim_acc` / `sim_rej`：被仿真机进接受/拒绝 ⇒ 本机 `ΣcostOf + 1` 步进对应出口
  （`sim_rej` 多一条 `M.accept ≠ M.reject`：闸门先查接受，两态重合时拒绝出口不可达）；
* `sim_init_acc` / `sim_init_rej`：从输入 `x` 出发的同一结论（照 `sim_init_halts2` 改出口）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepAcc

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn
open PvsNP.SimRel
open PvsNP.SimIterate
open PvsNP.SimBound

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

variable {k K : ℕ}

/-! ## 1. 两个出口：一步停机 -/

/-- **接受出口**：被仿真机在 `M.accept` ⇒ 一步进 `Sum.inr 0`，带子原样。 -/
theorem stepAcc_run_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (v : Fin K) (L1 T : List ΓH) :
    (stepAccTM M dflt W n').run 1 ⟨Sum.inl (StR.entry M.accept v), L1, hs, T⟩
      = ⟨Sum.inr 0, L1, hs, T⟩ := by
  have hnh : ¬ (stepAccTM M dflt W n').halted
      (⟨Sum.inl (StR.entry M.accept v), L1, hs, T⟩ : Cfg (StA k K) ΓH) := by
    unfold TM.halted
    rintro (hx | hx) <;> exact Sum.inl_ne_inr hx
  rw [show (stepAccTM M dflt W n').run 1 ⟨Sum.inl (StR.entry M.accept v), L1, hs, T⟩
        = (stepAccTM M dflt W n').step
            ⟨Sum.inl (StR.entry M.accept v), L1, hs, T⟩ from rfl,
    stepAccTM_step_eq M dflt W n' _ hnh, stepAccδ_acc M dflt W v hs]
  rfl

/-- **拒绝出口**：被仿真机在 `M.reject`（且不在 `M.accept`）⇒ 一步进 `Sum.inr 1`。 -/
theorem stepAcc_run_rej (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (L1 T : List ΓH)
    (h1 : q ≠ M.accept) (h2 : q = M.reject) :
    (stepAccTM M dflt W n').run 1 ⟨Sum.inl (StR.entry q v), L1, hs, T⟩
      = ⟨Sum.inr 1, L1, hs, T⟩ := by
  have hnh : ¬ (stepAccTM M dflt W n').halted
      (⟨Sum.inl (StR.entry q v), L1, hs, T⟩ : Cfg (StA k K) ΓH) := by
    unfold TM.halted
    rintro (hx | hx) <;> exact Sum.inl_ne_inr hx
  rw [show (stepAccTM M dflt W n').run 1 ⟨Sum.inl (StR.entry q v), L1, hs, T⟩
        = (stepAccTM M dflt W n').step ⟨Sum.inl (StR.entry q v), L1, hs, T⟩ from rfl,
    stepAccTM_step_eq M dflt W n' _ hnh, stepAccδ_rej M dflt W q v hs h1 h2]
  rfl

/-! ## 2. 三方向主规格（陈述逐字照 `stepDyn_run_*`，只换机器与嵌入） -/

theorem stepAcc_run_right {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', Dir.right)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    (stepAccTM M dflt W n').run
      ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length
                + 2 * u + 10 + 1)))))
      ⟨Sum.inl (StR.entry q v), L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨Sum.inl (StR.entry q' ⟨u, huK⟩), L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL ++ cell W g'.val ++ headcell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  have hnh := noHaltEntry_round M dflt W n' q v q' g' Dir.right L1 vsL vsR rest u
    hq1 hq2 hd he ((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
    (cellsOf W vsL ++ cell W g'.val ++ headcell W u ++ cellsOf W vsR ++ hm :: rest)
    (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 + 1)
    (by rw [entryOf_mk_right]; exact phase3 M dflt W n' q v q' g' L1 vsL vsR rest u hd hW hWg hv)
    (by exact phase4 M dflt W n' q v q' g' Dir.right L1 vsL vsR rest u (cellsOf W vsL ++ cell W g'.val ++ headcell W u ++ cellsOf W vsR ++ hm :: rest) he)
    (by rw [entryOf_mk_right]; exact inv3_right M dflt W n' q v q' g' L1 vsL vsR rest u hW hWg hv)
    (inv4 M dflt W n' q v q' g' Dir.right L1 vsL vsR rest u
      (cellsOf W vsL ++ cell W g'.val ++ headcell W u ++ cellsOf W vsR ++ hm :: rest) he)
    (by
      intro i hi
      have htape : cellsOf W vsL ++ cell W g'.val ++ headcell W u ++ cellsOf W vsR ++ hm :: rest
          = cellsOf W (vsL ++ [g'.val]) ++ headcell W u ++ cellsOf W vsR ++ hm :: rest := by
        rw [cellsOf_append]; simp [cellsOf]
      rw [htape]
      exact inv5 M dflt W n' q v q' g' Dir.right L1 (vsL ++ [g'.val]) vsR rest u he hu i hi)
  rw [run_transfer_acc M dflt W n' _ _ hnh]
  rw [stepDyn_run_right M dflt W n' q v q' g' L1 vsL vsR rest u
    hq1 hq2 hd huK hW hWg hv hu he]

theorem stepAcc_run_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', Dir.stay)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    (stepAccTM M dflt W n').run
      ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W vsL).length + 2 * W + 4) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL).length
                + 2 * g'.val + 10 + 1)))))
      ⟨Sum.inl (StR.entry q v), L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨Sum.inl (StR.entry q' g'), L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL ++ headcell W g'.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  have hnh := noHaltEntry_round M dflt W n' q v q' g' Dir.stay L1 vsL vsR rest u
    hq1 hq2 hd he ((2 * (cellsOf W vsL).length + 2 * W + 4) + 1)
    (cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
    (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL).length + 2 * g'.val + 10 + 1)
    (by rw [entryOf_mk_stay]; exact phase3_stay M dflt W n' q v q' g' L1 vsL vsR rest u hd hW hWg hv)
    (by exact phase4 M dflt W n' q v q' g' Dir.stay L1 vsL vsR rest u (cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest) he)
    (by rw [entryOf_mk_stay]; exact inv3_stay M dflt W n' q v q' g' L1 vsL vsR rest u hW hWg hv)
    (inv4 M dflt W n' q v q' g' Dir.stay L1 vsL vsR rest u
      (cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest) he)
    (by
      intro i hi
      have htape : cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest
          = cellsOf W vsL ++ headcell W g'.val ++ cellsOf W (u :: vsR) ++ hm :: rest := by
        simp only [cellsOf_cons, List.append_assoc]
      rw [htape]
      exact inv5 M dflt W n' q v q' g' Dir.stay L1 vsL (u :: vsR) rest g'.val he (by omega) i hi)
  rw [run_transfer_acc M dflt W n' _ _ hnh]
  rw [stepDyn_run_stay M dflt W n' q v q' g' L1 vsL vsR rest u
    hq1 hq2 hd huK hW hWg hv hu he]

theorem stepAcc_run_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL' vsR : List ℕ) (rest : List ΓH) (u w : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', Dir.left)) (huK : u < K) (hwK : w < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) (he : q'.val + 1 ≤ n') :
    (stepAccTM M dflt W n').run
      ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL').length
                + 2 * w + 10 + 1)))))
      ⟨Sum.inl (StR.entry q v), L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W (vsL' ++ [w]) ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨Sum.inl (StR.entry q' ⟨w, hwK⟩), L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  have hnh := noHaltEntry_round M dflt W n' q v q' g' Dir.left L1 (vsL' ++ [w]) vsR rest u
    hq1 hq2 hd he ((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1)
    (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
    (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL').length + 2 * w + 10 + 1)
    (by rw [entryOf_mk_left]; exact phase3_left M dflt W n' q v q' g' L1 vsL' vsR rest u w hd hW hWg hv hw hne0)
    (by exact phase4 M dflt W n' q v q' g' Dir.left L1 vsL' vsR rest u (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest) he)
    (by rw [entryOf_mk_left]; exact inv3_left M dflt W n' q v q' g' L1 vsL' vsR rest u w hW hWg hv hw hne0)
    (inv4 M dflt W n' q v q' g' Dir.left L1 vsL' vsR rest u
      (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest) he)
    (by
      intro i hi
      have htape : cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u ++ cellsOf W vsR
            ++ hm :: rest
          = cellsOf W vsL' ++ headcell W w ++ cellsOf W (g'.val :: u :: vsR) ++ hm :: rest := by
        simp only [cellsOf_cons, List.append_assoc]
      rw [htape]
      exact inv5 M dflt W n' q v q' g' Dir.left L1 vsL' (g'.val :: u :: vsR) rest w he hw i hi)
  rw [run_transfer_acc M dflt W n' _ _ hnh]
  rw [stepDyn_run_left M dflt W n' q v q' g' L1 vsL' vsR rest u w
    hq1 hq2 hd huK hwK hW hWg hv hu hw hne0 he]

/-! ## 3. `Rep` 版一轮（照 `rep_round_*`，机器换成 `stepAccTM`） -/

theorem acc_rep_round_right {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W n' c L1 T)
    (hq1 : c.state ≠ M.accept) (hq2 : c.state ≠ M.reject)
    (q' : Fin k) (g' u : Fin K) (rs : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.right)) (hr : c.right = u :: rs)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : c.head.val + 2 ≤ W)
    (hu : u.val + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    ∃ T' : List ΓH,
      Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T' ∧
      (stepAccTM M dflt W n').run
        ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
          + (((n' + c.state.val + 4) + 1)
            + (((2 * (cellsOf W (lc c)).length + 2 * W + 5) + 1)
              + (((n' + c.state.val + 4) + 1)
                + (2 * (n' + c.state.val + 2)
                  + 2 * (cellsOf W (lc c ++ [g'.val])).length
                  + 2 * u.val + 10 + 1)))))
        ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
      = ⟨Sum.inl (StR.entry q' u), L1, hs, T'⟩ := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := hrep
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  have hrun : M.run 1 c = ⟨q', g' :: c.left, u, rs⟩ :=
    run_one_right M c hnh q' g' u rs hd hr
  refine ⟨hz :: (List.replicate (q'.val + 1) ho
      ++ (List.replicate (n' + c.state.val - q'.val) hz
        ++ (hs :: (cellsOf W (lc c) ++ cell W g'.val ++ headcell W u.val
          ++ cellsOf W (rs.map Fin.val) ++ hm :: rest)))), ?_, ?_⟩
  · rw [hrun]
    refine ⟨lc c ++ [g'.val], rs.map Fin.val, rest, ?_, rfl, ?_⟩
    · simp only [lc, List.map_cons, List.reverse_cons]
    · rw [enc_append]
  · rw [hT]
    simp only [rc, hr, List.map_cons]
    rw [enc_cons]
    rw [stepAcc_run_right M dflt W n' c.state c.head q' g' L1 (lc c) (rs.map Fin.val)
      rest u.val hq1 hq2 hd u.isLt hW hWg hv hu he]

theorem acc_rep_round_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W n' c L1 T)
    (hq1 : c.state ≠ M.accept) (hq2 : c.state ≠ M.reject)
    (q' : Fin k) (g' u : Fin K) (rs : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.stay)) (hr : c.right = u :: rs)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : c.head.val + 2 ≤ W)
    (hu : u.val + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    ∃ T' : List ΓH,
      Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T' ∧
      (stepAccTM M dflt W n').run
        ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
          + (((n' + c.state.val + 4) + 1)
            + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
              + (((n' + c.state.val + 4) + 1)
                + (2 * (n' + c.state.val + 2)
                  + 2 * (cellsOf W (lc c)).length
                  + 2 * g'.val + 10 + 1)))))
        ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
      = ⟨Sum.inl (StR.entry q' g'), L1, hs, T'⟩ := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := hrep
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  have hrun : M.run 1 c = ⟨q', c.left, g', c.right⟩ :=
    run_one_stay M c hnh q' g' hd
  refine ⟨hz :: (List.replicate (q'.val + 1) ho
      ++ (List.replicate (n' + c.state.val - q'.val) hz
        ++ (hs :: (cellsOf W (lc c) ++ headcell W g'.val ++ cell W u.val
          ++ cellsOf W (rs.map Fin.val) ++ hm :: rest)))), ?_, ?_⟩
  · rw [hrun, hr]
    refine ⟨lc c, u.val :: rs.map Fin.val, rest, rfl, rfl, ?_⟩
    rw [enc_cons]
  · rw [hT]
    simp only [rc, hr, List.map_cons]
    rw [enc_cons]
    rw [stepAcc_run_stay M dflt W n' c.state c.head q' g' L1 (lc c) (rs.map Fin.val)
      rest u.val hq1 hq2 hd u.isLt hW hWg hv hu he]

theorem acc_rep_round_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W n' c L1 T)
    (hq1 : c.state ≠ M.accept) (hq2 : c.state ≠ M.reject)
    (q' : Fin k) (g' u w : Fin K) (rs ls : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.left))
    (hr : c.right = u :: rs) (hl : c.left = w :: ls)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : c.head.val + 2 ≤ W)
    (hu : u.val + 2 ≤ W) (hw : w.val + 2 ≤ W)
    (hne0 : (ls.map Fin.val).reverse ≠ []) (he : q'.val + 1 ≤ n') :
    ∃ T' : List ΓH,
      Rep W (n' + c.state.val - q'.val) (M.run 1 c) L1 T' ∧
      (stepAccTM M dflt W n').run
        ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
          + (((n' + c.state.val + 4) + 1)
            + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
              + (((n' + c.state.val + 4) + 1)
                + (2 * (n' + c.state.val + 2)
                  + 2 * (cellsOf W ((ls.map Fin.val).reverse)).length
                  + 2 * w.val + 10 + 1)))))
        ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
      = ⟨Sum.inl (StR.entry q' w), L1, hs, T'⟩ := by
  obtain ⟨vsL, vsR, rest, rfl, rfl, hT⟩ := hrep
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  have hrun : M.run 1 c = ⟨q', ls, w, g' :: c.right⟩ :=
    run_one_left M c hnh q' g' w ls hd hl
  refine ⟨hz :: (List.replicate (q'.val + 1) ho
      ++ (List.replicate (n' + c.state.val - q'.val) hz
        ++ (hs :: (cellsOf W ((ls.map Fin.val).reverse) ++ headcell W w.val
          ++ cell W g'.val ++ cell W u.val
          ++ cellsOf W (rs.map Fin.val) ++ hm :: rest)))), ?_, ?_⟩
  · rw [hrun, hr]
    refine ⟨(ls.map Fin.val).reverse, g'.val :: u.val :: rs.map Fin.val, rest, rfl, rfl, ?_⟩
    rw [enc_cons2]
  · rw [hT]
    simp only [rc, hr, lc, hl, List.map_cons, List.reverse_cons]
    rw [enc_cons]
    rw [stepAcc_run_left M dflt W n' c.state c.head q' g' L1 ((ls.map Fin.val).reverse)
      (rs.map Fin.val) rest u.val w.val hq1 hq2 hd u.isLt w.isLt hW hWg hv hu hw hne0 he]

/-! ## 4. 一轮推进与 `n` 轮迭代 -/

theorem sim_round_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH)
    (hrep : Rep W (P - c.state.val) c L1 T)
    (hW : 2 ≤ W) (hok : StepOk M W P c) :
    ∃ T' : List ΓH,
      Rep W (P - (M.run 1 c).state.val) (M.run 1 c) L1 T' ∧
      (stepAccTM M dflt W (P - c.state.val)).run (costOf W P M c)
        ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
      = ⟨Sum.inl (StR.entry (M.run 1 c).state (M.run 1 c).head), L1, hs, T'⟩ := by
  rcases hd : M.δ c.state c.head with ⟨q', g', d⟩
  have hWg : g'.val + 3 ≤ W := by
    have h := hok.hWg
    rw [hd] at h
    exact h
  have he : q'.val + 1 ≤ P - c.state.val := by
    have h := hok.he
    rw [hd] at h
    exact h
  have hnh : ¬ M.halted c := by
    unfold TM.halted
    rintro (h | h)
    · exact hok.hq1 h
    · exact hok.hq2 h
  have hPn : (P - c.state.val) + c.state.val = P := by have := hok.he; omega
  cases d
  · -- `left`
    obtain ⟨u, rs, hr, hu⟩ := hok.hr
    obtain ⟨w, ls, hl, hw, hne0⟩ := hok.hl
    have hrun : M.run 1 c = ⟨q', ls, w, g' :: c.right⟩ :=
      run_one_left M c hnh q' g' w ls hd hl
    obtain ⟨T', hrep', heq⟩ :=
      acc_rep_round_left M dflt W (P - c.state.val) c L1 T hrep hok.hq1 hok.hq2 q' g' u w rs ls
        hd hr hl hW hWg hok.hv hu hw hne0 he
    refine ⟨T', ?_, ?_⟩
    · simpa [hPn, hrun] using hrep'
    · simpa [costOf_eq_left W P M c q' g' w ls hd hl, hrun] using heq
  · -- `right`
    obtain ⟨u, rs, hr, hu⟩ := hok.hr
    have hrun : M.run 1 c = ⟨q', g' :: c.left, u, rs⟩ :=
      run_one_right M c hnh q' g' u rs hd hr
    obtain ⟨T', hrep', heq⟩ :=
      acc_rep_round_right M dflt W (P - c.state.val) c L1 T hrep hok.hq1 hok.hq2 q' g' u rs
        hd hr hW hWg hok.hv hu he
    refine ⟨T', ?_, ?_⟩
    · simpa [hPn, hrun] using hrep'
    · simpa [costOf_eq_right W P M c q' g' hd, hrun, rightHead, hr] using heq
  · -- `stay`
    obtain ⟨u, rs, hr, hu⟩ := hok.hr
    have hrun : M.run 1 c = ⟨q', c.left, g', c.right⟩ :=
      run_one_stay M c hnh q' g' hd
    obtain ⟨T', hrep', heq⟩ :=
      acc_rep_round_stay M dflt W (P - c.state.val) c L1 T hrep hok.hq1 hok.hq2 q' g' u rs
        hd hr hW hWg hok.hv hu he
    refine ⟨T', ?_, ?_⟩
    · simpa [hPn, hrun] using hrep'
    · simpa [costOf_eq_stay W P M c q' g' hd, hrun] using heq

theorem sim_iterate_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH) :
    ∀ n : ℕ, Rep W (P - c.state.val) c L1 T → 2 ≤ W →
      (∀ i < n, StepOk M W P (M.run i c)) →
      ∃ T' : List ΓH,
        Rep W (P - (M.run n c).state.val) (M.run n c) L1 T' ∧
        (stepAccTM M dflt W (P - c.state.val)).run
          (∑ i ∈ Finset.range n, costOf W P M (M.run i c))
          ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
        = ⟨Sum.inl (StR.entry (M.run n c).state (M.run n c).head), L1, hs, T'⟩ := by
  intro n
  induction n with
  | zero =>
      intro hrep hW hok
      exact ⟨T, hrep, by simp [TM.run]⟩
  | succ n ih =>
      intro hrep hW hok
      obtain ⟨Tn, hrepn, heqn⟩ := ih hrep hW (fun i hi => hok i (by omega))
      obtain ⟨T', hrep', heq'⟩ :=
        sim_round_acc M dflt W P (M.run n c) L1 Tn hrepn hW (hok n (by omega))
      refine ⟨T', ?_, ?_⟩
      · rw [show M.run (n + 1) c = M.run 1 (M.run n c) from TM.run_add M n 1 c]
        exact hrep'
      · rw [Finset.sum_range_succ,
          TM.run_add (M := stepAccTM M dflt W (P - c.state.val))]
        rw [heqn]
        rw [show M.run (n + 1) c = M.run 1 (M.run n c) from TM.run_add M n 1 c]
        rw [stepAccTM_run_nirrel M dflt W (P - c.state.val) (P - (M.run n c).state.val)]
        exact heq'

/-! ## 5. 终局：进接受 / 拒绝两个出口 -/

/-- **最终定理（接受）**：被仿真机 `n` 步进 `M.accept`（前 `n` 步未停）⇒ 本机跑
`ΣcostOf + 1` 步进 `Sum.inr 0`；带子是 `M.run n c` 的编码 `T'`。 -/
theorem sim_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH) (n : ℕ)
    (hrep : Rep W (P - c.state.val) c L1 T)
    (hW : 2 ≤ W) (hok : ∀ i < n, StepOk M W P (M.run i c))
    (hstop : (M.run n c).state = M.accept) :
    ∃ T_final : List ΓH,
      (stepAccTM M dflt W (P - c.state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i c)) + 1)
        ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
      = ⟨Sum.inr 0, L1, hs, T_final⟩ := by
  obtain ⟨Tn, hrepn, heqn⟩ := sim_iterate_acc M dflt W P c L1 T n hrep hW hok
  refine ⟨Tn, ?_⟩
  rw [TM.run_add (M := stepAccTM M dflt W (P - c.state.val))]
  rw [heqn]
  rw [stepAccTM_run_nirrel M dflt W (P - c.state.val) (P - (M.run n c).state.val)]
  rw [hstop]
  exact stepAcc_run_acc M dflt W (P - (M.run n c).state.val) (M.run n c).head L1 Tn

/-- **最终定理（拒绝）**：同上，进 `Sum.inr 1`（需 `M.accept ≠ M.reject`）。 -/
theorem sim_rej (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P : ℕ)
    (c : Cfg (Fin k) (Fin K)) (L1 T : List ΓH) (n : ℕ)
    (hrep : Rep W (P - c.state.val) c L1 T)
    (hW : 2 ≤ W) (hok : ∀ i < n, StepOk M W P (M.run i c))
    (hacc : M.accept ≠ M.reject)
    (hstop : (M.run n c).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepAccTM M dflt W (P - c.state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i c)) + 1)
        ⟨Sum.inl (StR.entry c.state c.head), L1, hs, T⟩
      = ⟨Sum.inr 1, L1, hs, T_final⟩ := by
  obtain ⟨Tn, hrepn, heqn⟩ := sim_iterate_acc M dflt W P c L1 T n hrep hW hok
  refine ⟨Tn, ?_⟩
  rw [TM.run_add (M := stepAccTM M dflt W (P - c.state.val))]
  rw [heqn]
  rw [stepAccTM_run_nirrel M dflt W (P - c.state.val) (P - (M.run n c).state.val)]
  rw [hstop]
  exact stepAcc_run_rej M dflt W (P - (M.run n c).state.val) M.reject (M.run n c).head L1 Tn
    (Ne.symm hacc) rfl

/-! ## 6. 从输入出发：两个出口的端到端形式 -/

theorem sim_init_acc_core (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hstop : (M.run n (M.init x)).state = M.accept) :
    ∃ T_final : List ΓH,
      (stepAccTM M dflt W (P - (initPadR M (n + 1) x).state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨Sum.inl (StR.entry (initPadR M (n + 1) x).state (initPadR M (n + 1) x).head), [], hs,
          initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨Sum.inr 0, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPadR M (n + 1) x)).state.val)
        (M.run n (initPadR M (n + 1) x)) [] T_final ∧
      ∃ jl jr : ℕ, 1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
        Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) := by
  have hbase : Pad2 M (n + 1) (n + 1) (initPadR M (n + 1) x) (M.init x) :=
    pad2_initPadR M (n + 1) x
  have hok : ∀ i < n, StepOk M W P (M.run i (initPadR M (n + 1) x)) := by
    intro i hi
    obtain ⟨hst, hhd, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ := pad2_run_info M hbase i
    have hpad : Pad2 M jl' jr' (M.run i (initPadR M (n + 1) x)) (M.run i (M.init x)) :=
      ⟨hst, hhd, hlf, hrt⟩
    exact stepOk_pad2 M W P hpad (by omega) (by omega) hW hK hP (hnh i hi)
  obtain ⟨T', hrep', heq'⟩ :=
    sim_iterate_acc M dflt W P (initPadR M (n + 1) x) []
      (initEncR M W (P - M.start.val) (n + 1) x) n (initEncR_rep M W P n x) hW hok
  have hstn : (M.run n (initPadR M (n + 1) x)).state = (M.run n (M.init x)).state :=
    (pad2_run_info M hbase n).1
  have hstop' : (M.run n (initPadR M (n + 1) x)).state = M.accept := by rw [hstn]; exact hstop
  refine ⟨T', ?_, hrep', ?_⟩
  · rw [TM.run_add (M := stepAccTM M dflt W (P - (initPadR M (n + 1) x).state.val)), heq',
      stepAccTM_run_nirrel M dflt W (P - (initPadR M (n + 1) x).state.val)
        (P - (M.run n (initPadR M (n + 1) x)).state.val), hstop']
    exact stepAcc_run_acc M dflt W (P - (M.run n (initPadR M (n + 1) x)).state.val)
      (M.run n (initPadR M (n + 1) x)).head [] T'
  · obtain ⟨hstn', hhdn, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ := pad2_run_info M hbase n
    exact ⟨jl', jr', by omega, hjb', by omega, hjr', ⟨hstn', hhdn, hlf, hrt⟩⟩

theorem sim_init_rej_core (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hacc : M.accept ≠ M.reject)
    (hstop : (M.run n (M.init x)).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepAccTM M dflt W (P - (initPadR M (n + 1) x).state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨Sum.inl (StR.entry (initPadR M (n + 1) x).state (initPadR M (n + 1) x).head), [], hs,
          initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨Sum.inr 1, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPadR M (n + 1) x)).state.val)
        (M.run n (initPadR M (n + 1) x)) [] T_final ∧
      ∃ jl jr : ℕ, 1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
        Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) := by
  have hbase : Pad2 M (n + 1) (n + 1) (initPadR M (n + 1) x) (M.init x) :=
    pad2_initPadR M (n + 1) x
  have hok : ∀ i < n, StepOk M W P (M.run i (initPadR M (n + 1) x)) := by
    intro i hi
    obtain ⟨hst, hhd, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ := pad2_run_info M hbase i
    have hpad : Pad2 M jl' jr' (M.run i (initPadR M (n + 1) x)) (M.run i (M.init x)) :=
      ⟨hst, hhd, hlf, hrt⟩
    exact stepOk_pad2 M W P hpad (by omega) (by omega) hW hK hP (hnh i hi)
  obtain ⟨T', hrep', heq'⟩ :=
    sim_iterate_acc M dflt W P (initPadR M (n + 1) x) []
      (initEncR M W (P - M.start.val) (n + 1) x) n (initEncR_rep M W P n x) hW hok
  have hstn : (M.run n (initPadR M (n + 1) x)).state = (M.run n (M.init x)).state :=
    (pad2_run_info M hbase n).1
  have hstop' : (M.run n (initPadR M (n + 1) x)).state = M.reject := by rw [hstn]; exact hstop
  refine ⟨T', ?_, hrep', ?_⟩
  · rw [TM.run_add (M := stepAccTM M dflt W (P - (initPadR M (n + 1) x).state.val)), heq',
      stepAccTM_run_nirrel M dflt W (P - (initPadR M (n + 1) x).state.val)
        (P - (M.run n (initPadR M (n + 1) x)).state.val), hstop']
    exact stepAcc_run_rej M dflt W (P - (M.run n (initPadR M (n + 1) x)).state.val)
      M.reject (M.run n (initPadR M (n + 1) x)).head [] T' (Ne.symm hacc) rfl
  · obtain ⟨hstn', hhdn, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ := pad2_run_info M hbase n
    exact ⟨jl', jr', by omega, hjb', by omega, hjr', ⟨hstn', hhdn, hlf, hrt⟩⟩

theorem sim_init_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ) (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hstop : (M.run n (M.init x)).state = M.accept) :
    ∃ T_final : List ΓH,
      (stepAccTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨Sum.inl (StR.entry M.start (M.init x).head), [], hs,
          initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨Sum.inr 0, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPadR M (n + 1) x)).state.val)
        (M.run n (initPadR M (n + 1) x)) [] T_final ∧
      ∃ jl jr : ℕ, 1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
        Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) := by
  obtain ⟨T, h1, h2, h3⟩ := sim_init_acc_core M dflt W P n x hW hK hP hnh hstop
  exact ⟨T, by simpa [initPadR_state, initPadR_head] using h1, h2, h3⟩

theorem sim_init_rej (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ) (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hacc : M.accept ≠ M.reject)
    (hstop : (M.run n (M.init x)).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepAccTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨Sum.inl (StR.entry M.start (M.init x).head), [], hs,
          initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨Sum.inr 1, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPadR M (n + 1) x)).state.val)
        (M.run n (initPadR M (n + 1) x)) [] T_final ∧
      ∃ jl jr : ℕ, 1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
        Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) := by
  obtain ⟨T, h1, h2, h3⟩ := sim_init_rej_core M dflt W P n x hW hK hP hnh hacc hstop
  exact ⟨T, by simpa [initPadR_state, initPadR_head] using h1, h2, h3⟩

/-! ## 7. 实测（`decide`） -/

/-- 真判定机的玩具：`accept = 0`、`reject = 1`（互不相同），读什么都 `(1, 0, right)`。 -/
def demoA : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (1, 0, Dir.right)

/-- `decide` 实测（接受）：`entry 0 0`（`0 = accept`）一步进 `Sum.inr 0`，带子原样。 -/
example :
    (stepAccTM demoA 0 4 2).run 1
      ⟨Sum.inl (StR.entry 0 0), [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩
    = ⟨Sum.inr 0, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide

/-- `decide` 实测（拒绝）：`entry 1 0`（`1 = reject`，且 `≠ accept`）一步进 `Sum.inr 1`。 -/
example :
    (stepAccTM demoA 0 4 2).run 1
      ⟨Sum.inl (StR.entry 1 0), [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩
    = ⟨Sum.inr 1, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide

end StepAcc
end PvsNP

#print axioms PvsNP.StepAcc.stepAcc_run_acc
#print axioms PvsNP.StepAcc.stepAcc_run_rej
#print axioms PvsNP.StepAcc.stepAcc_run_right
#print axioms PvsNP.StepAcc.stepAcc_run_stay
#print axioms PvsNP.StepAcc.stepAcc_run_left
#print axioms PvsNP.StepAcc.acc_rep_round_right
#print axioms PvsNP.StepAcc.acc_rep_round_stay
#print axioms PvsNP.StepAcc.acc_rep_round_left
#print axioms PvsNP.StepAcc.sim_round_acc
#print axioms PvsNP.StepAcc.sim_iterate_acc
#print axioms PvsNP.StepAcc.sim_acc
#print axioms PvsNP.StepAcc.sim_rej
#print axioms PvsNP.StepAcc.sim_init_acc
#print axioms PvsNP.StepAcc.sim_init_rej
