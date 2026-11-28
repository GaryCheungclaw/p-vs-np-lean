import PvsNP.ApplyTMSafe
import PvsNP.SetStateTMSafe
import PvsNP.Seq

/-!
# S7b 回合机：`roundTM = setStateTM ▸ applyTM`

把 S7a 的改状态段与 S4 的改格段用 `TM.seq` 串成**一台**机器：先改写状态段
（`setStateTM q'`，`2q+2q'+14` 步），交带后改写当前格并挪头标
（`applyTM W g' d`，`2·|cellsL| + 2W + 5` 步）。总步数 `m1 + 1 + m2`。

主规格三个方向都给：`round_run`（`right`）、`round_run_stay`、`round_run_left`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP

open PvsNP.HeadTM3
open PvsNP.SetStateTM
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- **回合机**：改状态段 ▸ 改格段。 -/
def roundTM (q' : ℕ) (W : ℕ) (g' : ℕ) (d : Dir) : TM (SetStateTM.St ⊕ ApplyTM.St) ΓH :=
  (SetStateTM.setStateTM q').seq (ApplyTM.applyTM W g' d)

theorem roundTM_blank (q' W g' : ℕ) (d : Dir) : (roundTM q' W g' d).blank = hz := rfl

theorem roundTM_accept (q' W g' : ℕ) (d : Dir) :
    (roundTM q' W g' d).accept = Sum.inr ApplyTM.St.halt := rfl

/-- **回合机主规格（`right` 方向）**：从「状态段在 `hs` 左侧、当前格是头格 `v`」的格局
出发，`m1 + 1 + m2` 步后状态段变成 `q'`、当前格写成 `g'`、头标挪到右邻格，落在 `Sum.inr halt`。

步数闭式：`m1 = 2q + 2q' + 14`（`setState_run`），`m2 = 2·|cellsL| + 2W + 5`（`applyTM_right`）。 -/
theorem round_run (q q' W g' v u : ℕ) (BL : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (roundTM q' W g' Dir.right).run
        (2*q + 2*q' + 14 + 1 + (2 * (cellsOf W vsL).length + 2 * W + 5))
      ⟨Sum.inl SetStateTM.St.s0,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    = ⟨Sum.inr ApplyTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  rw [show roundTM q' W g' Dir.right
      = (SetStateTM.setStateTM q').seq (ApplyTM.applyTM W g' Dir.right) from rfl]
  have hbl : (SetStateTM.setStateTM q').blank = (ApplyTM.applyTM W g' Dir.right).blank := rfl
  -- 第一段：改状态（终点格局 `c'`）
  have hrun := SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
  -- 第一段安全
  have hsafe := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
  have hM : ∀ i < 2*q + 2*q' + 14,
      ((SetStateTM.setStateTM q').run i
        ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').accept
      ∧ ((SetStateTM.setStateTM q').run i
        ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  -- 第二段安全
  have hsafeR := ApplyTM.applyTM_safe_right (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]))
    rest hW hWg hv
  have hN : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((ApplyTM.applyTM W g' Dir.right).run i
        ⟨(ApplyTM.applyTM W g' Dir.right).start,
          List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.right).accept
      ∧ ((ApplyTM.applyTM W g' Dir.right).run i
        ⟨(ApplyTM.applyTM W g' Dir.right).start,
          List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.right).reject :=
    fun i hi => ⟨fun h => hsafeR i hi h, fun h => hsafeR i hi h⟩
  -- 串接
  have hmain := TM.seq_run_accept_from'
    (M := SetStateTM.setStateTM q') (N := ApplyTM.applyTM W g' Dir.right) hbl
    ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    ⟨SetStateTM.St.halt,
      List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    hrun hM rfl (2 * (cellsOf W vsL).length + 2 * W + 5) hN
  rw [hmain]
  dsimp only []
  -- 第二段：改格（终点格局）
  have happ := ApplyTM.applyTM_right (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]))
    rest hW hWg hv
  rw [show ApplyTM.St.scan = (ApplyTM.applyTM W g' Dir.right).start from rfl] at happ
  rw [happ]

/-- **回合机主规格（`stay` 方向）**：改状态段 + 当前格写 `g'`、头标留在原地（改成头格）。
步数 `m1 + 1 + m2'`，其中 `m2' = 2·|cellsL| + 2W + 4`。 -/
theorem round_run_stay (q q' W g' v u : ℕ) (BL : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (roundTM q' W g' Dir.stay).run
        (2*q + 2*q' + 14 + 1 + (2 * (cellsOf W vsL).length + 2 * W + 4))
      ⟨Sum.inl SetStateTM.St.s0,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    = ⟨Sum.inr ApplyTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
        cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  rw [show roundTM q' W g' Dir.stay
      = (SetStateTM.setStateTM q').seq (ApplyTM.applyTM W g' Dir.stay) from rfl]
  have hbl : (SetStateTM.setStateTM q').blank = (ApplyTM.applyTM W g' Dir.stay).blank := rfl
  have hrun := SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
  have hsafe := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
  have hM : ∀ i < 2*q + 2*q' + 14,
      ((SetStateTM.setStateTM q').run i
        ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').accept
      ∧ ((SetStateTM.setStateTM q').run i
        ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  have hsafeR := ApplyTM.applyTM_safe_stay (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]))
    rest hW hWg hv
  have hN : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 4,
      ((ApplyTM.applyTM W g' Dir.stay).run i
        ⟨(ApplyTM.applyTM W g' Dir.stay).start,
          List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.stay).accept
      ∧ ((ApplyTM.applyTM W g' Dir.stay).run i
        ⟨(ApplyTM.applyTM W g' Dir.stay).start,
          List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.stay).reject :=
    fun i hi => ⟨fun h => hsafeR i hi h, fun h => hsafeR i hi h⟩
  have hmain := TM.seq_run_accept_from'
    (M := SetStateTM.setStateTM q') (N := ApplyTM.applyTM W g' Dir.stay) hbl
    ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    ⟨SetStateTM.St.halt,
      List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    hrun hM rfl (2 * (cellsOf W vsL).length + 2 * W + 4) hN
  rw [hmain]
  dsimp only []
  have happ := ApplyTM.applyTM_stay (W := W) (g' := g') (v := v) (u := u)
    (vsL := vsL) (vsR := vsR)
    (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]))
    rest hW hWg hv
  rw [show ApplyTM.St.scan = (ApplyTM.applyTM W g' Dir.stay).start from rfl] at happ
  rw [happ]

/-- **回合机主规格（`left` 方向）**：改状态段 + 当前格写 `g'`、头标挪到**左邻格**（改成头格）。
要求左邻格存在（`vsL' ≠ []`）。步数 `m1 + 1 + m2''`，`m2'' = 2·|cellsL| + 2W + 4`。 -/
theorem round_run_left (q q' W g' v u w : ℕ) (BL : List ΓH) (vsL' vsR : List ℕ)
    (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) :
    (roundTM q' W g' Dir.left).run
        (2*q + 2*q' + 14 + 1 + (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4))
      ⟨Sum.inl SetStateTM.St.s0,
        List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    = ⟨Sum.inr ApplyTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
        cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩ := by
  rw [show roundTM q' W g' Dir.left
      = (SetStateTM.setStateTM q').seq (ApplyTM.applyTM W g' Dir.left) from rfl]
  have hbl : (SetStateTM.setStateTM q').blank = (ApplyTM.applyTM W g' Dir.left).blank := rfl
  have hrun := SetStateTM.setState_run (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
  have hsafe := SetStateTM.setState_safe (q := q) (q' := q') (BL := BL) hl hlen
    (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
  have hM : ∀ i < 2*q + 2*q' + 14,
      ((SetStateTM.setStateTM q').run i
        ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').accept
      ∧ ((SetStateTM.setStateTM q').run i
        ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
          cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (SetStateTM.setStateTM q').reject :=
    fun i hi => ⟨fun h => hsafe i hi h, fun h => hsafe i hi h⟩
  have hsafeR := ApplyTM.applyTM_safe_left (W := W) (g' := g') (v := v) (u := u) (w := w)
    (vsL' := vsL') (vsR := vsR)
    (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]))
    rest hW hWg hv hw hne0
  have hN : ∀ i < 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4,
      ((ApplyTM.applyTM W g' Dir.left).run i
        ⟨(ApplyTM.applyTM W g' Dir.left).start,
          List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
          cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.left).accept
      ∧ ((ApplyTM.applyTM W g' Dir.left).run i
        ⟨(ApplyTM.applyTM W g' Dir.left).start,
          List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
          cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: rest⟩).state
        ≠ (ApplyTM.applyTM W g' Dir.left).reject :=
    fun i hi => ⟨fun h => hsafeR i hi h, fun h => hsafeR i hi h⟩
  have hmain := TM.seq_run_accept_from'
    (M := SetStateTM.setStateTM q') (N := ApplyTM.applyTM W g' Dir.left) hbl
    ⟨SetStateTM.St.s0, List.reverse (BL ++ List.replicate (q+1) ho ++ [hz]), hs,
      cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    ⟨SetStateTM.St.halt,
      List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]), hs,
      cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    hrun hM rfl (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) hN
  rw [hmain]
  dsimp only []
  have happ := ApplyTM.applyTM_left (W := W) (g' := g') (v := v) (u := u) (w := w)
    (vsL' := vsL') (vsR := vsR)
    (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q'+1) ho ++ [hz]))
    rest hW hWg hv hw hne0
  rw [show ApplyTM.St.scan = (ApplyTM.applyTM W g' Dir.left).start from rfl] at happ
  rw [happ]

end PvsNP

#print axioms PvsNP.roundTM_blank
#print axioms PvsNP.round_run
#print axioms PvsNP.round_run_stay
#print axioms PvsNP.round_run_left
