import PvsNP.ApplyTM
import PvsNP.ClosedSafe
import PvsNP.RunSafe

/-!
# S7b `applyTM` 改格段：安全（不停机）引理

`applyTM` 的五相里**只有** `home` 读到 `hs` 才进 `halt`。所以「终点前不停机」等价于
「终点前没走到 `hs` 上」，最省力的做法照抄 S7a：

1. 把 `applyTM_right` 的分段链复制到**停机前一步**（`2·|cellsL| + 2W + 4` 步），
   该步状态是 `home`；
2. `home ≠ halt` ⇒ 停机前一步没停机，再用 `TM.not_halted_run_le` 倒推所有更早时刻。

本文件三个方向（`right` / `stay` / `left`）都做了，各自给出
`applyTM_run_prev_*`（停机前一步状态是 `home`）与 `applyTM_safe_*`（终点前不停机）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace ApplyTM

open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 左行撞墙的前一步：状态不变 -/

/-- **左行撞 `σ` 的前一步**：`walkHomeL` 的链在最后一步之前状态一直是 `s`
（`|A| + 1` 步，还差一步才读到 `σ`）。 -/
theorem walkHomeL_state {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ σ → M.δ s g = (s, g, Dir.left)) :
    ∀ (A : List ΓH), σ ∉ A → ∀ (x : ΓH), x ≠ σ → ∀ (L t : List ΓH),
      (M.run (A.length + 1) ⟨s, A ++ (σ :: L), x, t⟩).state = s
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append]
    rw [show (0 : ℕ) + 1 = 1 from rfl,
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (σ :: L) t, mvLeft]
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ σ := fun h => hA (by simp [h])
    have hA' : σ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 1 = 1 + (A'.length + 1) from by omega,
      TM.run_add (M := M) 1 (A'.length + 1),
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (a :: (A' ++ σ :: L)) t, mvLeft,
      walkHomeL_state M σ s hne hne' hstep A' hA' a ha L (x :: t)]

/-! ## 2. `Dir.right` 跑到停机前一步 -/

/-- **`right` 方向的停机前一步**：`2·|cellsL| + 2W + 4` 步后状态是 `home`
（读头正落在 `hs` 上，还没读它 ⇒ 还没停机）。 -/
theorem applyTM_run_prev_right (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ((applyTM W g' Dir.right).run (2 * (cellsOf W vsL).length + 2 * W + 4)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = St.home := by
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  -- (1) 扫到头标，写占位
  have h1 : (applyTM W g' Dir.right).run ((cellsOf W vsL).length + 2)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr (W - 1), hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit (applyTM W g' Dir.right) hhd St.scan (St.wr (W - 1)) (aph Dir.right) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.right g hg) (dScanHit W g' Dir.right)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  -- (2) 覆写格体
  have h2 : (applyTM W g' Dir.right).run (W - 1)
      ⟨St.wr (W - 1), hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hne : ∀ c : ℕ, 1 ≤ c → St.wr c ≠ (applyTM W g' Dir.right).accept := by
      intro c _ h; cases h
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat (applyTM W g' Dir.right) (wsym W g') St.wr hne hne
        (fun c g hc => dWrPos W g' Dir.right c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  -- (3) 方向步
  have h3 : (applyTM W g' Dir.right).run 1
      ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.home, hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))), ho,
          List.replicate u ho ++ List.replicate (W - (u + 2)) hz ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf (applyTM W g' Dir.right) (St.wr 0) St.home hz hhd Dir.right
        (by intro h; cases h) (by intro h; cases h) (dWrZeroRight W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
  -- (4) 回墙的前一步
  have hA : hs ∉ (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))) := by
    intro h
    rcases List.mem_cons.mp h with h1' | h1'
    · exact hs_ne_hhd h1'
    · rcases List.mem_append.mp h1' with h2' | h2'
      · exact written_notMem (wsym W g') hs hsw (W - 1) h2'
      · rcases List.mem_cons.mp h2' with h3' | h3'
        · exact hs_ne_hz h3'
        · exact hs_notMem_cellsOf W vsL (List.mem_reverse.mp h3')
  have h4 : ((applyTM W g' Dir.right).run
        ((hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))).length + 1)
        ⟨St.home, (hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: (cellsOf W vsL).reverse))) ++ (hs :: L1), ho,
          List.replicate u ho ++ List.replicate (W - (u + 2)) hz ++ cellsOf W vsR ++ hm :: rest⟩).state
      = St.home :=
    walkHomeL_state (applyTM W g' Dir.right) hs St.home
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => dHomeOther W g' Dir.right g hg)
      (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))) hA ho
      (fun h => hs_ne_ho h.symm) L1
      (List.replicate u ho ++ List.replicate (W - (u + 2)) hz ++ cellsOf W vsR ++ hm :: rest)
  -- 拼步数
  have hlenA : (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))).length
      = W + (cellsOf W vsL).length + 1 := by
    simp [written_length]; omega
  rw [show 2 * (cellsOf W vsL).length + 2 * W + 4
      = ((cellsOf W vsL).length + 2)
        + ((W - 1) + (1 + ((hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: (cellsOf W vsL).reverse))).length + 1))) from by rw [hlenA]; omega,
    TM.run_add (M := applyTM W g' Dir.right) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 1))),
    h1,
    TM.run_add (M := applyTM W g' Dir.right) (W - 1)
      (1 + ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 1)),
    h2,
    TM.run_add (M := applyTM W g' Dir.right) 1
      ((hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))).length + 1),
    h3,
    show (hhd :: (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))))
        = (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))) ++ (hs :: L1) from by
      simp [List.append_assoc],
    h4]

/-! ## 3. 安全：`right` 方向终点之前不停机 -/

/-- **`applyTM` `right` 方向的安全引理**：`2·|cellsL| + 2W + 5` 步之内（不含该步）
状态一直没有进 `halt`。 -/
theorem applyTM_safe_right (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ j < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((applyTM W g' Dir.right).run j
        ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩).state
        ≠ St.halt := by
  have hprev := applyTM_run_prev_right W g' v u vsL vsR L1 rest hW hWg hv
  have hnh : ¬ (applyTM W g' Dir.right).halted
      ((applyTM W g' Dir.right).run (2 * (cellsOf W vsL).length + 2 * W + 4)
        ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩) := by
    unfold TM.halted
    rw [hprev]
    exact fun h => h.elim (by intro hh; cases hh) (by intro hh; cases hh)
  intro j hj
  have hle : j ≤ 2 * (cellsOf W vsL).length + 2 * W + 4 := by omega
  exact fun h => TM.not_halted_run_le (applyTM W g' Dir.right) hle hnh (Or.inl h)

/-! ## 4. `Dir.stay` 跑到停机前一步 -/

/-- **`stay` 方向的停机前一步**：`2·|cellsL| + 2W + 3` 步后状态是 `home`（还没读 `hs`）。 -/
theorem applyTM_run_prev_stay (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ((applyTM W g' Dir.stay).run (2 * (cellsOf W vsL).length + 2 * W + 3)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = St.home := by
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have h1 : (applyTM W g' Dir.stay).run ((cellsOf W vsL).length + 2)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit (applyTM W g' Dir.stay) hhd St.scan (St.wr (W - 1)) (aph Dir.stay) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.stay g hg) (dScanHit W g' Dir.stay)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  have h2 : (applyTM W g' Dir.stay).run (W - 1)
      ⟨St.wr (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hne : ∀ c : ℕ, 1 ≤ c → St.wr c ≠ (applyTM W g' Dir.stay).accept := by
      intro c _ h; cases h
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat (applyTM W g' Dir.stay) (wsym W g') St.wr hne hne
        (fun c g hc => dWrPos W g' Dir.stay c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  have h3 : (applyTM W g' Dir.stay).run 1
      ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.home, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf (applyTM W g' Dir.stay) (St.wr 0) St.home hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (dWrZeroStay W g' hz)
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
  have h4 : ((applyTM W g' Dir.stay).run
        ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 1)
        ⟨St.home, (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) ++ (hs :: L1), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩).state
      = St.home :=
    walkHomeL_state (applyTM W g' Dir.stay) hs St.home
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => dHomeOther W g' Dir.stay g hg)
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
    TM.run_add (M := applyTM W g' Dir.stay) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((written (wsym W g') (W - 1)
        ++ (hhd :: (cellsOf W vsL).reverse)).length + 1))),
    h1,
    TM.run_add (M := applyTM W g' Dir.stay) (W - 1)
      (1 + ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 1)),
    h2,
    TM.run_add (M := applyTM W g' Dir.stay) 1
      ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 1),
    h3,
    show (written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        = (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc],
    h4]

/-- **`applyTM` `stay` 方向的安全引理**：`2·|cellsL| + 2W + 4` 步之内不停机。 -/
theorem applyTM_safe_stay (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ j < 2 * (cellsOf W vsL).length + 2 * W + 4,
      ((applyTM W g' Dir.stay).run j
        ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩).state
        ≠ St.halt := by
  have hprev := applyTM_run_prev_stay W g' v u vsL vsR L1 rest hW hWg hv
  have hnh : ¬ (applyTM W g' Dir.stay).halted
      ((applyTM W g' Dir.stay).run (2 * (cellsOf W vsL).length + 2 * W + 3)
        ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩) := by
    unfold TM.halted
    rw [hprev]
    exact fun h => h.elim (by intro hh; cases hh) (by intro hh; cases hh)
  intro j hj
  have hle : j ≤ 2 * (cellsOf W vsL).length + 2 * W + 3 := by omega
  exact fun h => TM.not_halted_run_le (applyTM W g' Dir.stay) hle hnh (Or.inl h)

/-! ## 5. `Dir.left` 跑到停机前一步 -/

/-- **`left` 方向的停机前一步**：`2·|cellsL| + 2W + 3` 步后状态是 `home`（还没读 `hs`）。 -/
theorem applyTM_run_prev_left (W g' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    ((applyTM W g' Dir.left).run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3)
      ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = St.home := by
  have hne : ∀ c : ℕ, 1 ≤ c → St.wr c ≠ (applyTM W g' Dir.left).accept := by
    intro c _ h; cases h
  have hneS : ∀ c : ℕ, 1 ≤ c → St.seekL c ≠ (applyTM W g' Dir.left).accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have hcl : (cell W w).length = W := cell_length W w hw
  have hC0 : (cellsOf W (vsL' ++ [w])).length = (cellsOf W vsL').length + W := by
    rw [cellsOf_append, cellsOf_singleton, List.length_append, hcl]
  have hrev1 : (cellsOf W (vsL' ++ [w])).reverse
      = (cbody W w).reverse ++ [hz] ++ (cellsOf W vsL').reverse := by
    rw [cellsOf_append, cellsOf_singleton, cell, List.reverse_append, List.reverse_cons,
      List.append_assoc]
  have h1 : (applyTM W g' Dir.left).run ((cellsOf W (vsL' ++ [w])).length + 2)
      ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      = ⟨St.wr (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W (vsL' ++ [w]) ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit (applyTM W g' Dir.left) hhd St.scan (St.wr (W - 1)) (aph Dir.left) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.left g hg) (dScanHit W g' Dir.left)
        (cellsOf W (vsL' ++ [w])) (hhd_notMem_cellsOf W _) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  have h2 : (applyTM W g' Dir.left).run (W - 1)
      ⟨St.wr (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr 0, written (wsym W g') (W - 1)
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
      writePat (applyTM W g' Dir.left) (wsym W g') St.wr hne hne
        (fun c g hc => dWrPos W g' Dir.left c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  have h3 : (applyTM W g' Dir.left).run 1
      ⟨St.wr 0, written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.seekL (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf (applyTM W g' Dir.left) (St.wr 0) (St.seekL (2 * W)) hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (dWrZeroLeft W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest),
      mvStay]
  have h4 : (applyTM W g' Dir.left).run (2 * W)
      ⟨St.seekL (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.seekL 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
          cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩ := by
    have hA : (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse).length = 2 * W - 1 := by
      simp only [List.length_append, List.length_reverse, List.length_singleton, written_length,
        cbody_length W w hw]
      omega
    have hnorm : written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse
          ++ (hs :: L1)))
        = (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse)
          ++ (hz :: ((cellsOf W vsL').reverse ++ (hs :: L1))) := by
      rw [hrev1]
      simp [List.append_assoc]
    rw [hnorm,
      writeL (applyTM W g' Dir.left) St.seekL hneS hneS
        (fun c g hc => dSeekLPos W g' Dir.left c (by omega) g) (2 * W) (by omega)
        (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse) hA
        hz ((cellsOf W vsL').reverse ++ (hs :: L1))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest) hz,
      List.reverse_append, List.reverse_append, List.reverse_singleton,
      written_wsym_rev W g' (by omega) hWg]
    simp [List.append_assoc, List.reverse_reverse, cbody]
  obtain ⟨x0, r, hx0⟩ : ∃ x0 r, (cellsOf W vsL').reverse = x0 :: r := by
    cases h : (cellsOf W vsL').reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) (cellsOf_ne_nil W vsL' hne0)
    | cons x r => exact ⟨x, r, rfl⟩
  have h5 : (applyTM W g' Dir.left).run 1
      ⟨St.seekL 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
        cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩
      = ⟨St.home, r ++ (hs :: L1), x0,
          hhd :: (cbody W w ++ [hz] ++ cbody W g'
            ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))⟩ := by
    have hL : (cellsOf W vsL').reverse ++ (hs :: L1) = x0 :: (r ++ (hs :: L1)) := by
      rw [hx0]; rfl
    rw [hL, stepOf (applyTM W g' Dir.left) (St.seekL 0) St.home hz hhd Dir.left
        (by intro h; cases h) (by intro h; cases h) (dSeekLZero W g' Dir.left hz)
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
  have h6 : ((applyTM W g' Dir.left).run (r.length + 1)
        ⟨St.home, r ++ (hs :: L1), x0,
          hhd :: (cbody W w ++ [hz] ++ cbody W g'
            ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))⟩).state
      = St.home :=
    walkHomeL_state (applyTM W g' Dir.left) hs St.home
      (by intro h; cases h) (by intro h; cases h)
      (fun g hg => dHomeOther W g' Dir.left g hg)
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
    TM.run_add (M := applyTM W g' Dir.left) ((cellsOf W (vsL' ++ [w])).length + 2)
      ((W - 1) + (1 + (2 * W + (1 + (r.length + 1))))),
    h1,
    TM.run_add (M := applyTM W g' Dir.left) (W - 1) (1 + (2 * W + (1 + (r.length + 1)))),
    h2,
    TM.run_add (M := applyTM W g' Dir.left) 1 (2 * W + (1 + (r.length + 1))),
    h3,
    TM.run_add (M := applyTM W g' Dir.left) (2 * W) (1 + (r.length + 1)),
    h4,
    TM.run_add (M := applyTM W g' Dir.left) 1 (r.length + 1),
    h5,
    h6]

/-- **`applyTM` `left` 方向的安全引理**：`2·|cellsL| + 2W + 4` 步之内不停机。 -/
theorem applyTM_safe_left (W g' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    ∀ j < 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4,
      ((applyTM W g' Dir.left).run j
        ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩).state
        ≠ St.halt := by
  have hprev := applyTM_run_prev_left W g' v u w vsL' vsR L1 rest hW hWg hv hw hne0
  have hnh : ¬ (applyTM W g' Dir.left).halted
      ((applyTM W g' Dir.left).run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3)
        ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩) := by
    unfold TM.halted
    rw [hprev]
    exact fun h => h.elim (by intro hh; cases hh) (by intro hh; cases hh)
  intro j hj
  have hle : j ≤ 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 3 := by omega
  exact fun h => TM.not_halted_run_le (applyTM W g' Dir.left) hle hnh (Or.inl h)

end ApplyTM
end PvsNP

#print axioms PvsNP.ApplyTM.walkHomeL_state
#print axioms PvsNP.ApplyTM.applyTM_run_prev_right
#print axioms PvsNP.ApplyTM.applyTM_safe_right
#print axioms PvsNP.ApplyTM.applyTM_run_prev_stay
#print axioms PvsNP.ApplyTM.applyTM_safe_stay
#print axioms PvsNP.ApplyTM.applyTM_run_prev_left
#print axioms PvsNP.ApplyTM.applyTM_safe_left
