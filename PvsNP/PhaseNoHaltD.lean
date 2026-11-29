import PvsNP.PhaseNoHalt
import PvsNP.UniformStep

/-!
# P33 C3：方向通用不停机（`patchSymFrom` 三个方向全证）

起点 `5763b0e`。本文件只**新增**，不动 `PhaseNoHalt.lean` / `UniformStep.lean`。

上一棒 `PhaseNoHalt.PatchSeg.patchSymFrom_noHalt` 只做了 `Dir.right`（入口带里写死
`pRegion W g' q' Dir.right`）。本文件把它泛化到任意方向：

* `patchSymFrom_prefix`：`.pre → rW/rG/rQ → rD0/rD1 → back` 三段，**`d` 通用**
  （方向只在 `readRegion_*` 一处分叉），出口带形 = `scan W g' d` 的入口；
* `patchSymFrom_run_prev_stay` / `_left`：核心段（扫格体 → 逐位覆写 → 方向步 → 回墙）
  跑到**停机前一步**（状态仍是 `home`），与 `ApplyTM.applyTM_run_prev_stay/_left` 同构；
* `patchSymFrom_noHalt_stay` / `_left`：拼起来得 `NoHaltG`，上界与
  `patchSymFrom_stay` / `_left` 的步数**同一个数**（这台机没有填充步）。

步数是闭式的、和主规格逐字一致：`2·|格区| + 2(W+g'+q'+5) + 2·|cellsL| + 2W + 9`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace PvsNP
namespace PhaseNoHaltD

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.UniformStep
open PvsNP.PrepSeqH (NoHaltG)

/-! ## 0. 参数区两种写法的桥（任意方向） -/

theorem repH (m : ℕ) (h : 1 ≤ m) : hw :: List.replicate (m - 1) hw = List.replicate m hw := by
  rw [show m = (m - 1) + 1 from by omega, List.replicate_succ]
  simp

/-- `pRegion d ++ hz :: rest = hw :: regionRight d rest`（三向通用）。 -/
theorem pRegion_bridge (W g' q' : ℕ) (d : Dir) (rest : List ΓH)
    (hW : 1 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    pRegion W g' q' d ++ hz :: rest = hw :: regionRight W g' q' d rest := by
  cases d with
  | left | right | stay =>
    simp only [pRegion, dblk, regionRight]
    rw [← repH W hW, ← repH g' hg1, ← repH q' hq1]
    simp [List.append_assoc]

/-! ## 1. 前缀段：`.pre → 读参数区 → back → scan`（`d` 通用） -/

/-- **前缀段**：从 `.pre`（带 = 格区 `++ hm :: pRegion d ++ hz :: rest`）跑到 `scan d`
（带 = 格区 `++ hm :: hw :: regionRight d rest`，即核心段的入口）。 -/
theorem patchSymFrom_prefix (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (d : Dir) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (((cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length + 2)
          + ((W + g' + q' + 5)
            + (((pRegion W g' q' d).reverse
                ++ (hm :: (cellsOf W vsL ++ headcell W v ++ cell W u
                  ++ cellsOf W vsR).reverse)).length + 2)))
      ⟨PS.pre, L1, hs,
        (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR)
          ++ hm :: (pRegion W g' q' d ++ hz :: rest)⟩
      = ⟨PS.scan W g' d, L1, hs,
        (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR)
          ++ hm :: hw :: regionRight W g' q' d rest⟩ := by
  set A : List ΓH := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR with hA
  have hmem : hm ∉ A := hm_notMem_cells W v u vsL vsR
  have hhs : hs ∉ A := hs_notMem_cells W v u vsL vsR
  have hbridge : hm :: (pRegion W g' q' d ++ hz :: rest)
      = hm :: hw :: regionRight W g' q' d rest :=
    congrArg (List.cons hm) (pRegion_bridge W g' q' d rest (by omega) hg1 hq1)
  -- 相位 1：`.pre` 右行撞 `hm`
  have p1 : patchSymFrom.run (A.length + 2)
      ⟨PS.pre, L1, hs, A ++ hm :: hw :: regionRight W g' q' d rest⟩
      = ⟨PS.rW 0, hm :: (A.reverse ++ (hs :: L1)), hw, regionRight W g' q' d rest⟩ := by
    rw [show A ++ hm :: hw :: regionRight W g' q' d rest
        = A ++ hm :: (hw :: regionRight W g' q' d rest) from rfl,
      walkHit patchSymFrom hm PS.pre (PS.rW 0) hm Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => PvsNP.UniformStep.dPre_other g hg) PvsNP.UniformStep.dPre_hit
        A hmem hs hs_ne_hm L1 (hw :: regionRight W g' q' d rest),
      mvRight]
  -- 相位 2：读参数区（方向只在 `readRegion_*` 一处分叉）
  have p2 : patchSymFrom.run (W + g' + q' + 5)
      ⟨PS.rW 0, hm :: (A.reverse ++ (hs :: L1)), hw, regionRight W g' q' d rest⟩
      = ⟨PS.back W g' d,
          (pRegion W g' q' d).reverse ++ (hm :: (A.reverse ++ (hs :: L1))), hz, rest⟩ := by
    cases d with
    | left => exact readRegion_left W g' q' (by omega) hg1 hq1 _ rest
    | right => exact readRegion_right W g' q' (by omega) hg1 hq1 _ rest
    | stay => exact readRegion_stay W g' q' (by omega) hg1 hq1 _ rest
  -- 相位 3：`back` 左行回 `hs`
  have p3 : patchSymFrom.run (((pRegion W g' q' d).reverse ++ (hm :: A.reverse)).length + 2)
      ⟨PS.back W g' d, ((pRegion W g' q' d).reverse ++ (hm :: A.reverse)) ++ (hs :: L1), hz, rest⟩
      = ⟨PS.scan W g' d, L1, hs, A ++ hm :: hw :: regionRight W g' q' d rest⟩ := by
    have hkey : ((pRegion W g' q' d).reverse ++ (hm :: A.reverse)).reverse ++ (hz :: rest)
        = A ++ hm :: hw :: regionRight W g' q' d rest := by
      cases d with
      | left =>
        simp only [pRegion, dblk, regionRight]
        rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
          show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
          show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
        simp [List.reverse_append, List.reverse_reverse, rev_repH, List.append_assoc,
          List.cons_append]
      | right =>
        simp only [pRegion, dblk, regionRight]
        rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
          show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
          show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
        simp [List.reverse_append, List.reverse_reverse, rev_repH, List.append_assoc,
          List.cons_append]
      | stay =>
        simp only [pRegion, dblk, regionRight]
        rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
          show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
          show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
        simp [List.reverse_append, List.reverse_reverse, rev_repH, List.append_assoc,
          List.cons_append]
    rw [walkHomeL patchSymFrom hs (PS.back W g' d) (PS.scan W g' d)
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => PvsNP.UniformStep.dBack_other W g' d g hg) (PvsNP.UniformStep.dBack_hs W g' d)
      ((pRegion W g' q' d).reverse ++ (hm :: A.reverse))
      (hs_notMem_regionRev W g' q' d A.reverse (fun h => hhs (List.mem_reverse.mp h)))
      hz (fun h => hs_ne_hz h.symm) L1 rest,
      hkey]
  rw [show (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR)
        ++ hm :: (pRegion W g' q' d ++ hz :: rest)
      = A ++ hm :: (pRegion W g' q' d ++ hz :: rest) from by rw [hA],
    hbridge, TM.run_add, TM.run_add, p1, p2,
    show (pRegion W g' q' d).reverse ++ (hm :: (A.reverse ++ (hs :: L1)))
        = ((pRegion W g' q' d).reverse ++ (hm :: A.reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc, List.cons_append],
    p3]

/-! ## 2. 核心段（`stay`）：`scan → wr → home` 跑到停机前一步 -/

theorem patchSymFrom_run_prev_stay (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (patchSymFrom.run (2 * (cellsOf W vsL).length + 2 * W + 3)
      ⟨PS.scan W g' Dir.stay, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = PS.home := by
  have hne : ∀ c : ℕ, 1 ≤ c → (PS.wr W g' Dir.stay) c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have h1 : patchSymFrom.run ((cellsOf W vsL).length + 2)
      ⟨PS.scan W g' Dir.stay, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.stay) (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit patchSymFrom hhd (PS.scan W g' Dir.stay) ((PS.wr W g' Dir.stay) (W - 1)) (aph Dir.stay) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => PvsNP.UniformStep.dScanOther W g' Dir.stay g hg)
        (PvsNP.UniformStep.dScanHit W g' Dir.stay)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  have h2 : patchSymFrom.run (W - 1)
      ⟨(PS.wr W g' Dir.stay) (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.stay) 0,
          written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat patchSymFrom (wsym W g') (PS.wr W g' Dir.stay) hne hne
        (fun c g hc => PvsNP.UniformStep.dWrPos W g' Dir.stay c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  have h3 : patchSymFrom.run 1
      ⟨(PS.wr W g' Dir.stay) 0,
        written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨PS.home,
          written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf patchSymFrom ((PS.wr W g' Dir.stay) 0) PS.home hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (PvsNP.UniformStep.dWrZeroStay W g' hz)
        (written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest),
      mvStay]
  have hA : hs ∉ (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) := by
    intro h
    rcases List.mem_append.mp h with h2' | h2'
    · exact written_notMem (wsym W g') hs hsw (W - 1) h2'
    · rcases List.mem_cons.mp h2' with h3' | h3'
      · exact hs_ne_hhd h3'
      · exact hs_notMem_cellsOf W vsL (List.mem_reverse.mp h3')
  have h4 : (patchSymFrom.run
        ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 1)
        ⟨PS.home, (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) ++ (hs :: L1), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩).state = PS.home :=
    walkHomeL_state patchSymFrom hs PS.home
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => PvsNP.UniformStep.dHomeOther g hg)
      (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) hA hz
      (fun h => hs_ne_hz h.symm) L1
      (cbody W u ++ cellsOf W vsR ++ hm :: rest)
  have hlenA : (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length
      = W + (cellsOf W vsL).length := by
    simp [written_length]; omega
  rw [show 2 * (cellsOf W vsL).length + 2 * W + 3
      = ((cellsOf W vsL).length + 2)
        + ((W - 1) + (1 + ((written (wsym W g') (W - 1)
            ++ (hhd :: (cellsOf W vsL).reverse)).length + 1))) from by rw [hlenA]; omega,
    TM.run_add (M := patchSymFrom) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((written (wsym W g') (W - 1)
        ++ (hhd :: (cellsOf W vsL).reverse)).length + 1))),
    h1,
    TM.run_add (M := patchSymFrom) (W - 1)
      (1 + ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 1)),
    h2,
    TM.run_add (M := patchSymFrom) 1
      ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 1),
    h3,
    show (written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        = (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc],
    h4]

/-! ## 3. 核心段（`left`）：`scan → wr → seekL 2W → home` 跑到停机前一步 -/

theorem patchSymFrom_run_prev_left (W g' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    (patchSymFrom.run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3)
      ⟨PS.scan W g' Dir.left, L1, hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩).state = PS.home := by
  have hne : ∀ c : ℕ, 1 ≤ c → (PS.wr W g' Dir.left) c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hneS : ∀ c : ℕ, 1 ≤ c → (PS.seekL W g' Dir.left) c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have hcl : (cell W w).length = W := PvsNP.UniformStep.cell_length W w hvw
  have hC0 : (cellsOf W (vsL' ++ [w])).length = (cellsOf W vsL').length + W := by
    rw [cellsOf_append, cellsOf_singleton, List.length_append, hcl]
  have hrev1 : (cellsOf W (vsL' ++ [w])).reverse
      = (cbody W w).reverse ++ [hz] ++ (cellsOf W vsL').reverse := by
    rw [cellsOf_append, cellsOf_singleton, cell, List.reverse_append, List.reverse_cons,
      List.append_assoc]
  have h1 : patchSymFrom.run ((cellsOf W (vsL' ++ [w])).length + 2)
      ⟨PS.scan W g' Dir.left, L1, hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.left) (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W (vsL' ++ [w]) ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit patchSymFrom hhd (PS.scan W g' Dir.left) ((PS.wr W g' Dir.left) (W - 1)) (aph Dir.left) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => PvsNP.UniformStep.dScanOther W g' Dir.left g hg)
        (PvsNP.UniformStep.dScanHit W g' Dir.left)
        (cellsOf W (vsL' ++ [w])) (hhd_notMem_cellsOf W _) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  have h2 : patchSymFrom.run (W - 1)
      ⟨(PS.wr W g' Dir.left) (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.left) 0, written (wsym W g') (W - 1)
            ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat patchSymFrom (wsym W g') (PS.wr W g' Dir.left) hne hne
        (fun c g hc => PvsNP.UniformStep.dWrPos W g' Dir.left c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  have h3 : patchSymFrom.run 1
      ⟨(PS.wr W g' Dir.left) 0, written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.seekL W g' Dir.left) (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf patchSymFrom ((PS.wr W g' Dir.left) 0) ((PS.seekL W g' Dir.left) (2 * W))
        hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (PvsNP.UniformStep.dWrZeroLeft W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest),
      mvStay]
  have h4 : patchSymFrom.run (2 * W)
      ⟨(PS.seekL W g' Dir.left) (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.seekL W g' Dir.left) 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
          cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩ := by
    have hA : (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse).length = 2 * W - 1 := by
      simp only [List.length_append, List.length_reverse, List.length_singleton, written_length,
        cbody_length W w hvw]
      omega
    have hnorm : written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse
          ++ (hs :: L1)))
        = (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse)
          ++ (hz :: ((cellsOf W vsL').reverse ++ (hs :: L1))) := by
      rw [hrev1]
      simp [List.append_assoc]
    rw [hnorm,
      writeL patchSymFrom (PS.seekL W g' Dir.left) hneS hneS
        (fun c g hc => PvsNP.UniformStep.dSeekLPos W g' Dir.left c (by omega) g) (2 * W) (by omega)
        (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse) hA
        hz ((cellsOf W vsL').reverse ++ (hs :: L1))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest) hz,
      List.reverse_append, List.reverse_append, List.reverse_singleton,
      written_wsym_rev W g' (by omega) hWg]
    simp [List.append_assoc, List.reverse_reverse, cbody]
  obtain ⟨x0, r, hx0⟩ : ∃ x0 r, (cellsOf W vsL').reverse = x0 :: r := by
    cases h : (cellsOf W vsL').reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) (PvsNP.UniformStep.cellsOf_ne_nil W vsL' hne0)
    | cons x r => exact ⟨x, r, rfl⟩
  have h5 : patchSymFrom.run 1
      ⟨(PS.seekL W g' Dir.left) 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
        cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩
      = ⟨PS.home, r ++ (hs :: L1), x0,
          hhd :: (cbody W w ++ [hz] ++ cbody W g'
            ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))⟩ := by
    have hL : (cellsOf W vsL').reverse ++ (hs :: L1) = x0 :: (r ++ (hs :: L1)) := by
      rw [hx0]; rfl
    rw [hL, stepOf patchSymFrom ((PS.seekL W g' Dir.left) 0) PS.home hz hhd Dir.left
        (by intro h; cases h) (by intro h; cases h) (PvsNP.UniformStep.dSeekLZero W g' Dir.left hz)
        (x0 :: (r ++ (hs :: L1)))
        (cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))]
    rw [mvLeft]
  have hnotmem : hs ∉ r := by
    intro h
    have hmem : hs ∈ (cellsOf W vsL').reverse := by rw [hx0]; exact List.mem_cons_of_mem x0 h
    exact hs_notMem_cellsOf W vsL' (List.mem_reverse.mp hmem)
  have hx0mem : x0 ∈ cellsOf W vsL' := by
    have hmem : x0 ∈ (cellsOf W vsL').reverse := by rw [hx0]; simp
    simpa using hmem
  have hx0ne : x0 ≠ hs := fun h => hs_notMem_cellsOf W vsL' (h ▸ hx0mem)
  have h6 : (patchSymFrom.run (r.length + 1)
      ⟨PS.home, r ++ (hs :: L1), x0,
        hhd :: (cbody W w ++ [hz] ++ cbody W g'
          ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))⟩).state = PS.home :=
    walkHomeL_state patchSymFrom hs PS.home
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => PvsNP.UniformStep.dHomeOther g hg)
      r hnotmem x0 hx0ne L1
      (hhd :: (cbody W w ++ [hz] ++ cbody W g'
        ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))))
  have hpos : 1 ≤ (cellsOf W vsL').length := by
    cases vsL' with
    | nil => exact absurd rfl hne0
    | cons v vs =>
      rw [cellsOf, List.flatMap_cons, List.length_append]
      have hv0 : 0 < (cell W v).length := by simp [cell]
      omega
  have hlenr : r.length = (cellsOf W vsL').length - 1 := by
    have h : (cellsOf W vsL').length = r.length + 1 := by
      have := congrArg List.length hx0
      simpa using this
    omega
  rw [show 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3
      = ((cellsOf W (vsL' ++ [w])).length + 2)
        + ((W - 1) + (1 + (2 * W + (1 + (r.length + 1))))) from by
      rw [hC0, hlenr]; omega,
    TM.run_add (M := patchSymFrom) ((cellsOf W (vsL' ++ [w])).length + 2)
      ((W - 1) + (1 + (2 * W + (1 + (r.length + 1))))),
    h1,
    TM.run_add (M := patchSymFrom) (W - 1) (1 + (2 * W + (1 + (r.length + 1)))),
    h2,
    TM.run_add (M := patchSymFrom) 1 (2 * W + (1 + (r.length + 1))),
    h3,
    TM.run_add (M := patchSymFrom) (2 * W) (1 + (r.length + 1)),
    h4,
    TM.run_add (M := patchSymFrom) 1 (r.length + 1),
    h5,
    h6]

/-! ## 4. 两个方向的 `NoHaltG`（上界与主规格步数同一个数） -/

/-- **`stay` 全程不停机**（上界 `2·|格区| + 2(W+g'+q'+5) + 2·|cellsL| + 2W + 9`）。 -/
theorem patchSymFrom_noHalt_stay (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    NoHaltG patchSymFrom
      ⟨PS.pre, L1, hs,
        (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR)
          ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩
      (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9) := by
  have hpre := patchSymFrom_prefix W g' q' v u vsL vsR L1 rest Dir.stay hW hWg hv hg1 hq1
  have htail := patchSymFrom_run_prev_stay W g' v u vsL vsR L1
    (hw :: regionRight W g' q' Dir.stay rest) hW hWg hv
  have hprev : (patchSymFrom.run
      ((((cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length + 2)
        + ((W + g' + q' + 5)
          + (((pRegion W g' q' Dir.stay).reverse
              ++ (hm :: (cellsOf W vsL ++ headcell W v ++ cell W u
                ++ cellsOf W vsR).reverse)).length + 2)))
        + (2 * (cellsOf W vsL).length + 2 * W + 3))
      ⟨PS.pre, L1, hs,
        (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR)
          ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩).state = PS.home := by
    rw [TM.run_add, hpre, htail]
  have hlast : ¬ patchSymFrom.halted
      (patchSymFrom.run
        ((((cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length + 2)
          + ((W + g' + q' + 5)
            + (((pRegion W g' q' Dir.stay).reverse
                ++ (hm :: (cellsOf W vsL ++ headcell W v ++ cell W u
                  ++ cellsOf W vsR).reverse)).length + 2)))
          + (2 * (cellsOf W vsL).length + 2 * W + 3))
        ⟨PS.pre, L1, hs,
          (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR)
            ++ hm :: (pRegion W g' q' Dir.stay ++ hz :: rest)⟩) := by
    intro hh
    unfold TM.halted at hh
    rw [hprev] at hh
    rcases hh with h | h <;> exact (nomatch h)
  have hN := PvsNP.PhaseNoHalt.noHaltG_of_not_halted_at patchSymFrom hlast
  have hb : ((((cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length + 2)
        + ((W + g' + q' + 5)
          + (((pRegion W g' q' Dir.stay).reverse
              ++ (hm :: (cellsOf W vsL ++ headcell W v ++ cell W u
                ++ cellsOf W vsR).reverse)).length + 2)))
        + (2 * (cellsOf W vsL).length + 2 * W + 3)) + 1
      = 2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9 := by
    simp [pRegion_length, List.length_reverse]
    omega
  exact hb ▸ hN

/-- **`left` 全程不停机**（上界 `2·|格区| + 2(W+g'+q'+5) + 2·|cellsL| + 2W + 9`）。 -/
theorem patchSymFrom_noHalt_left (W g' q' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W) (hne0 : vsL' ≠ [])
    (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    NoHaltG patchSymFrom
      ⟨PS.pre, L1, hs,
        (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR)
          ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩
      (2 * (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9) := by
  have hpre := patchSymFrom_prefix W g' q' v u (vsL' ++ [w]) vsR L1 rest Dir.left hW hWg hv hg1 hq1
  have htail := patchSymFrom_run_prev_left W g' v u w vsL' vsR L1
    (hw :: regionRight W g' q' Dir.left rest) hW hWg hv hvw hne0
  have hprev : (patchSymFrom.run
      ((((cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length + 2)
        + ((W + g' + q' + 5)
          + (((pRegion W g' q' Dir.left).reverse
              ++ (hm :: (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u
                ++ cellsOf W vsR).reverse)).length + 2)))
        + (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3))
      ⟨PS.pre, L1, hs,
        (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR)
          ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩).state = PS.home := by
    rw [TM.run_add, hpre, htail]
  have hlast : ¬ patchSymFrom.halted
      (patchSymFrom.run
        ((((cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length + 2)
          + ((W + g' + q' + 5)
            + (((pRegion W g' q' Dir.left).reverse
                ++ (hm :: (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u
                  ++ cellsOf W vsR).reverse)).length + 2)))
          + (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3))
        ⟨PS.pre, L1, hs,
          (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR)
            ++ hm :: (pRegion W g' q' Dir.left ++ hz :: rest)⟩) := by
    intro hh
    unfold TM.halted at hh
    rw [hprev] at hh
    rcases hh with h | h <;> exact (nomatch h)
  have hN := PvsNP.PhaseNoHalt.noHaltG_of_not_halted_at patchSymFrom hlast
  have hb : ((((cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u
          ++ cellsOf W vsR).length + 2)
        + ((W + g' + q' + 5)
          + (((pRegion W g' q' Dir.left).reverse
              ++ (hm :: (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u
                ++ cellsOf W vsR).reverse)).length + 2)))
        + (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3)) + 1
      = 2 * (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9 := by
    simp [pRegion_length, List.length_reverse]
    omega
  exact hb ▸ hN

end PhaseNoHaltD
end PvsNP

/-! ## 5. 审计 -/

#print axioms PvsNP.PhaseNoHaltD.pRegion_bridge
#print axioms PvsNP.PhaseNoHaltD.patchSymFrom_prefix
#print axioms PvsNP.PhaseNoHaltD.patchSymFrom_run_prev_stay
#print axioms PvsNP.PhaseNoHaltD.patchSymFrom_run_prev_left
#print axioms PvsNP.PhaseNoHaltD.patchSymFrom_noHalt_stay
#print axioms PvsNP.PhaseNoHaltD.patchSymFrom_noHalt_left
