import PvsNP.RoundDyn

/-!
# D3 回合机（动态版）：五段规格 + 主规格 + 安全

`roundDynTM`（见 `PvsNP/RoundDyn.lean`）的一轮：

```
entry q v → sg (setSegTM) → wR (walkRTM) → ap (applyDynTM) → wL (walkLTM) → dc (解码) → entry q' v'
```

本文件逐段给规格（`right` 方向），再拼成总规格 `roundDyn_run`：

```
(roundDynTM M dflt W n').run N
  ⟨entry q v, L1, hs, hz :: (ho^(q+1) ++ (hz^n' ++ (hs :: table)))⟩
= ⟨entry q' v', L1, hs, hz :: (ho^(q'+1) ++ (hz^(n'+q−q') ++ (hs :: table')))⟩
```

其中 `(q', g', d) = M.δ q v`；`right` 时新头格符号 `v' = u`（原右邻格的值），
`table = cellsOf W vsL ++ headcell W v' ++ cell W u ++ cellsOf W vsR ++ hm :: rest`，
`table' = cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace RoundDyn

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! ## 1. 小工具 -/

/-- 单步（`stay`）：状态与带子一次落位。 -/
theorem stepStay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (s s' : StR k K) (a a' : ΓH) (l r : List ΓH) (hne : s ≠ StR.halt)
    (h : (roundDynTM M dflt W n').δ s a = (s', a', Dir.stay)) :
    (roundDynTM M dflt W n').step ⟨s, l, a, r⟩ = ⟨s', l, a', r⟩ := by
  have hnh : ¬ (roundDynTM M dflt W n').halted ⟨s, l, a, r⟩ := by
    unfold TM.halted
    rintro (hh | hh)
    · exact hne (by rwa [show (roundDynTM M dflt W n').accept = StR.halt from rfl] at hh)
    · exact hne (by rwa [show (roundDynTM M dflt W n').reject = StR.halt from rfl] at hh)
  unfold TM.step
  rw [if_neg hnh, h]
  rfl

/-- `run 1 = step`。 -/
theorem run_one {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (StR k K) ΓH) : (roundDynTM M dflt W n').run 1 c
      = (roundDynTM M dflt W n').step c := rfl

/-- `entryOf` 在三个具体计划上的取值（`rfl`）。 -/
theorem entryOf_mk_right {k : ℕ} (q' : Fin k) (g : ℕ) :
    entryOf (⟨q', g, Dir.right⟩ : Plan k) = PvsNP.ApplyDyn.StD.scanR g := rfl

theorem entryOf_mk_stay {k : ℕ} (q' : Fin k) (g : ℕ) :
    entryOf (⟨q', g, Dir.stay⟩ : Plan k) = PvsNP.ApplyDyn.StD.scanS g := rfl

theorem entryOf_mk_left {k : ℕ} (q' : Fin k) (g : ℕ) :
    entryOf (⟨q', g, Dir.left⟩ : Plan k) = PvsNP.ApplyDyn.StD.scanL g := rfl

/-- `cellsOf` 在 `cons` 上拆开。 -/
theorem cellsOf_cons (W a : ℕ) (t : List ℕ) :
    cellsOf W (a :: t) = cell W a ++ cellsOf W t := rfl

/-! ## 2. 第一段：`entry` 派发 + 改状态段 -/

theorem phase1 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hd : M.δ q v = (q', g', d)) (he : q'.val + 1 ≤ n') :
    (roundDynTM M dflt W n').run (1 + (2*q.val + 2*q'.val + 14) + 1)
      ⟨StR.entry q v, L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨StR.wR ⟨q', g'.val, d⟩ WR.go, L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  set p : Plan k := ⟨q', g'.val, d⟩ with hp
  set table : List ΓH := cellsOf W vsL ++ headcell W v.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with ht
  have hδe : (roundDynTM M dflt W n').δ (StR.entry q v) hs
      = (StR.sg p (PvsNP.SetSeg.StSeg.s0 q'.val), hs, Dir.stay) := by
    rw [dEntry, hd]
  have h1s : (roundDynTM M dflt W n').run 1
      ⟨StR.entry q v, L1, hs, hz :: (List.replicate (q.val+1) ho
        ++ (List.replicate n' hz ++ (hs :: table)))⟩
      = ⟨StR.sg p (PvsNP.SetSeg.StSeg.s0 q'.val), L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz ++ (hs :: table)))⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.entry q v) (StR.sg p (PvsNP.SetSeg.StSeg.s0 q'.val))
      hs hs L1 _ (by intro h; cases h) hδe
  -- 搬运：setSegTM
  have hne : ∀ s, (StR.sg p s : StR k K) ≠ StR.halt := by intro s h; cases h
  have hδt : ∀ (s : PvsNP.SetSeg.StSeg) (γ : ΓH),
      s ≠ PvsNP.SetSeg.setSegTM.accept → s ≠ PvsNP.SetSeg.setSegTM.reject →
      (roundDynTM M dflt W n').δ (StR.sg p s) γ
        = (StR.sg p (PvsNP.SetSeg.setSegTM.δ s γ).1,
            (PvsNP.SetSeg.setSegTM.δ s γ).2.1, (PvsNP.SetSeg.setSegTM.δ s γ).2.2) := by
    intro s γ ha _
    exact dSg M dflt W n' p s γ (fun hh => ha hh)
  have hl : ∀ b ∈ List.replicate n' hz, b = hz := fun b hb => List.eq_of_mem_replicate hb
  have hlen : q'.val + 1 ≤ (List.replicate n' hz).length := by simpa using he
  have hsafe : ∀ i < 2*q.val + 2*q'.val + 14,
      (PvsNP.SetSeg.setSegTM.run i
        ⟨PvsNP.SetSeg.StSeg.s0 q'.val, L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz ++ (hs :: table)))⟩).state
          ≠ PvsNP.SetSeg.setSegTM.accept
      ∧ (PvsNP.SetSeg.setSegTM.run i
        ⟨PvsNP.SetSeg.StSeg.s0 q'.val, L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz ++ (hs :: table)))⟩).state
          ≠ PvsNP.SetSeg.setSegTM.reject :=
    fun i hi => ⟨PvsNP.SetSeg.setSeg_safe q.val q'.val L1 (List.replicate n' hz) (hs :: table)
        hl hlen i hi,
      PvsNP.SetSeg.setSeg_safe q.val q'.val L1 (List.replicate n' hz) (hs :: table)
        hl hlen i hi⟩
  have hrun : PvsNP.SetSeg.setSegTM.run (2*q.val + 2*q'.val + 14)
      ⟨PvsNP.SetSeg.StSeg.s0 q'.val, L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz ++ (hs :: table)))⟩
      = ⟨PvsNP.SetSeg.StSeg.halt, L1, hs,
          hz :: (List.replicate (q'.val+1) ho
            ++ (List.replicate (n' + q.val - q'.val) hz ++ (hs :: table)))⟩ := by
    rw [PvsNP.SetSeg.setSeg_run q.val q'.val L1 (List.replicate n' hz) (hs :: table) hl hlen]
    rw [List.length_replicate]
  have hm := transfer M dflt W n' PvsNP.SetSeg.setSegTM (fun s => StR.sg p s) rfl hne hδt
    (2*q.val + 2*q'.val + 14) ⟨PvsNP.SetSeg.StSeg.s0 q'.val, L1, hs,
      hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz ++ (hs :: table)))⟩ hsafe
  rw [hrun] at hm
  have hlast : (roundDynTM M dflt W n').run 1
      ⟨StR.sg p PvsNP.SetSeg.StSeg.halt, L1, hs,
        hz :: (List.replicate (q'.val+1) ho
          ++ (List.replicate (n' + q.val - q'.val) hz ++ (hs :: table)))⟩
      = ⟨StR.wR p WR.go, L1, hs,
        hz :: (List.replicate (q'.val+1) ho
          ++ (List.replicate (n' + q.val - q'.val) hz ++ (hs :: table)))⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.sg p PvsNP.SetSeg.StSeg.halt) (StR.wR p WR.go)
      hs hs L1 _ (by intro h; cases h) (dSgHalt M dflt W n' p hs)
  rw [show 1 + (2*q.val + 2*q'.val + 14) + 1
        = 1 + ((2*q.val + 2*q'.val + 14) + 1) from by omega,
    TM.run_add (M := roundDynTM M dflt W n') 1 ((2*q.val + 2*q'.val + 14) + 1),
    h1s, TM.run_add (M := roundDynTM M dflt W n') (2*q.val + 2*q'.val + 14) 1, hm, hlast]

/-! ## 3. 第二段：走到分隔墙 -/

theorem phase2 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (he : q'.val + 1 ≤ n') :
    (roundDynTM M dflt W n').run ((n' + q.val + 4) + 1)
      ⟨StR.wR ⟨q', g'.val, d⟩ WR.go, L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨StR.ap ⟨q', g'.val, d⟩ (entryOf ⟨q', g'.val, d⟩),
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  set p : Plan k := ⟨q', g'.val, d⟩ with hp
  set table : List ΓH := cellsOf W vsL ++ headcell W v.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with ht
  set A : List ΓH := segA q'.val (n' + q.val - q'.val) with hA
  have hAlen : A.length = n' + q.val + 2 := by
    rw [hA, segA_length]
    have : q'.val ≤ n' + q.val := by omega
    omega
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  have hT : hz :: (List.replicate (q'.val+1) ho
      ++ (List.replicate (n' + q.val - q'.val) hz ++ (hs :: table))) = A ++ (hs :: table) := by
    rw [hA, segA, List.cons_append, List.append_assoc]
  have hne : ∀ s, (StR.wR p s : StR k K) ≠ StR.halt := by intro s h; cases h
  have hδt : ∀ (s : WR) (γ : ΓH), s ≠ walkRTM.accept → s ≠ walkRTM.reject →
      (roundDynTM M dflt W n').δ (StR.wR p s) γ
        = (StR.wR p (walkRTM.δ s γ).1, (walkRTM.δ s γ).2.1, (walkRTM.δ s γ).2.2) := by
    intro s γ ha _
    exact dWR M dflt W n' p s γ (fun hh => ha hh)
  have hsafe : ∀ i < A.length + 2,
      (walkRTM.run i ⟨WR.go, L1, hs, A ++ (hs :: table)⟩).state ≠ walkRTM.accept
      ∧ (walkRTM.run i ⟨WR.go, L1, hs, A ++ (hs :: table)⟩).state ≠ walkRTM.reject :=
    fun i hi => ⟨walkR_safe L1 table A hAnb i hi, walkR_safe L1 table A hAnb i hi⟩
  have hwr : walkRTM.run (A.length + 2) ⟨WR.go, L1, hs, A ++ (hs :: table)⟩
      = ⟨WR.halt, A.reverse ++ (hs :: L1), hs, table⟩ := walkR_run L1 table A hAnb
  have hm := transfer M dflt W n' walkRTM (fun s => StR.wR p s) rfl hne hδt
    (A.length + 2) ⟨WR.go, L1, hs, A ++ (hs :: table)⟩ hsafe
  rw [hwr] at hm
  have hlast : (roundDynTM M dflt W n').run 1
      ⟨StR.wR p WR.halt, A.reverse ++ (hs :: L1), hs, table⟩
      = ⟨StR.ap p (entryOf p), A.reverse ++ (hs :: L1), hs, table⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.wR p WR.halt) (StR.ap p (entryOf p))
      hs hs (A.reverse ++ (hs :: L1)) _ (by intro h; cases h)
      (dWRHalt M dflt W n' p hs)
  rw [hT]
  rw [show (n' + q.val + 4) + 1 = (A.length + 2) + 1 from by rw [hAlen],
    TM.run_add (M := roundDynTM M dflt W n') (A.length + 2) 1, hm, hlast]

/-! ## 4. 第三段：写符号 + 挪头标（`right`） -/

theorem phase3 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hd : M.δ q v = (q', g', Dir.right))
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W) :
    (roundDynTM M dflt W n').run ((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
      ⟨StR.ap ⟨q', g'.val, Dir.right⟩ (PvsNP.ApplyDyn.StD.scanR g'.val),
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    = ⟨StR.wL ⟨q', g'.val, Dir.right⟩ WL.go,
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W vsL ++ cell W g'.val ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  set p : Plan k := ⟨q', g'.val, Dir.right⟩ with hp
  set table : List ΓH := cellsOf W vsL ++ headcell W v.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with ht
  set tableR : List ΓH := cellsOf W vsL ++ cell W g'.val ++ headcell W u
    ++ cellsOf W vsR ++ hm :: rest with htR
  set L2 : List ΓH := (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1) with hL2
  have hne : ∀ s, (StR.ap p s : StR k K) ≠ StR.halt := by intro s h; cases h
  have hδt : ∀ (s : PvsNP.ApplyDyn.StD) (γ : ΓH),
      s ≠ (PvsNP.ApplyDyn.applyDynTM W).accept → s ≠ (PvsNP.ApplyDyn.applyDynTM W).reject →
      (roundDynTM M dflt W n').δ (StR.ap p s) γ
        = (StR.ap p ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).1,
            ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.1,
            ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.2) := by
    intro s γ ha _
    exact dAp M dflt W n' p s γ (fun hh => ha hh)
  have hsafe : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((PvsNP.ApplyDyn.applyDynTM W).run i
        ⟨PvsNP.ApplyDyn.StD.scanR g'.val, L2, hs, table⟩).state
          ≠ (PvsNP.ApplyDyn.applyDynTM W).accept
      ∧ ((PvsNP.ApplyDyn.applyDynTM W).run i
        ⟨PvsNP.ApplyDyn.StD.scanR g'.val, L2, hs, table⟩).state
          ≠ (PvsNP.ApplyDyn.applyDynTM W).reject :=
    fun i hi => ⟨PvsNP.ApplyDyn.applyDyn_safe_right W g'.val v.val u vsL vsR L2 rest
        hW hWg hv i hi,
      PvsNP.ApplyDyn.applyDyn_safe_right W g'.val v.val u vsL vsR L2 rest hW hWg hv i hi⟩
  have hap : (PvsNP.ApplyDyn.applyDynTM W).run (2 * (cellsOf W vsL).length + 2 * W + 5)
      ⟨PvsNP.ApplyDyn.StD.scanR g'.val, L2, hs, table⟩
      = ⟨PvsNP.ApplyDyn.StD.halt, L2, hs, tableR⟩ :=
    PvsNP.ApplyDyn.applyDyn_right W g'.val v.val u vsL vsR L2 rest hW hWg hv
  have hm := transfer M dflt W n' (PvsNP.ApplyDyn.applyDynTM W) (fun s => StR.ap p s) rfl
    hne hδt (2 * (cellsOf W vsL).length + 2 * W + 5)
    ⟨PvsNP.ApplyDyn.StD.scanR g'.val, L2, hs, table⟩ hsafe
  rw [hap] at hm
  have hlast : (roundDynTM M dflt W n').run 1
      ⟨StR.ap p PvsNP.ApplyDyn.StD.halt, L2, hs, tableR⟩ = ⟨StR.wL p WL.go, L2, hs, tableR⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.ap p PvsNP.ApplyDyn.StD.halt) (StR.wL p WL.go)
      hs hs L2 _ (by intro h; cases h) (dApHalt M dflt W n' p hs)
  rw [show (2 * (cellsOf W vsL).length + 2 * W + 5) + 1
        = (2 * (cellsOf W vsL).length + 2 * W + 5) + 1 from rfl,
    TM.run_add (M := roundDynTM M dflt W n') (2 * (cellsOf W vsL).length + 2 * W + 5) 1,
    hm, hlast]

/-! ## 5. 第四段：走回墙 -/

theorem phase4 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ) (tableR : List ΓH)
    (he : q'.val + 1 ≤ n') :
    (roundDynTM M dflt W n').run ((n' + q.val + 4) + 1)
      ⟨StR.wL ⟨q', g'.val, d⟩ WL.go,
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs, tableR⟩
    = ⟨StR.dc ⟨q', g'.val, d⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
        segA q'.val (n' + q.val - q'.val) ++ (hs :: tableR)⟩ := by
  set p : Plan k := ⟨q', g'.val, d⟩ with hp
  set A : List ΓH := segA q'.val (n' + q.val - q'.val) with hA
  have hAlen : A.length = n' + q.val + 2 := by
    rw [hA, segA_length]
    have : q'.val ≤ n' + q.val := by omega
    omega
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  have hAnbR : hs ∉ A.reverse := fun h => hAnb (List.mem_reverse.mp h)
  have hne : ∀ s, (StR.wL p s : StR k K) ≠ StR.halt := by intro s h; cases h
  have hδt : ∀ (s : WL) (γ : ΓH), s ≠ walkLTM.accept → s ≠ walkLTM.reject →
      (roundDynTM M dflt W n').δ (StR.wL p s) γ
        = (StR.wL p (walkLTM.δ s γ).1, (walkLTM.δ s γ).2.1, (walkLTM.δ s γ).2.2) := by
    intro s γ ha _
    exact dWL M dflt W n' p s γ (fun hh => ha hh)
  have hsafe : ∀ i < A.reverse.length + 2,
      (walkLTM.run i ⟨WL.go, A.reverse ++ (hs :: L1), hs, tableR⟩).state ≠ walkLTM.accept
      ∧ (walkLTM.run i ⟨WL.go, A.reverse ++ (hs :: L1), hs, tableR⟩).state ≠ walkLTM.reject :=
    fun i hi => ⟨walkL_safe L1 tableR A.reverse hAnbR i hi,
      walkL_safe L1 tableR A.reverse hAnbR i hi⟩
  have hwl : walkLTM.run (A.reverse.length + 2) ⟨WL.go, A.reverse ++ (hs :: L1), hs, tableR⟩
      = ⟨WL.halt, L1, hs, A.reverse.reverse ++ (hs :: tableR)⟩ :=
    walkL_run L1 tableR A.reverse hAnbR
  have hm := transfer M dflt W n' walkLTM (fun s => StR.wL p s) rfl hne hδt
    (A.reverse.length + 2) ⟨WL.go, A.reverse ++ (hs :: L1), hs, tableR⟩ hsafe
  rw [hwl] at hm
  have hlast : (roundDynTM M dflt W n').run 1
      ⟨StR.wL p WL.halt, L1, hs, A.reverse.reverse ++ (hs :: tableR)⟩
      = ⟨StR.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
          A.reverse.reverse ++ (hs :: tableR)⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.wL p WL.halt)
      (StR.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0)) hs hs L1 _
      (by intro h; cases h) (dWLHalt M dflt W n' p hs)
  rw [show (n' + q.val + 4) + 1 = (A.reverse.length + 2) + 1 from by
      rw [List.length_reverse, hAlen],
    TM.run_add (M := roundDynTM M dflt W n') (A.reverse.length + 2) 1, hm, hlast,
    List.reverse_reverse, hA]

/-! ## 5b. 解码段的时间结构：`symsel` 不会提前到达

`decOutTM` 的出口态 `inr v` 是自环，所以「大机在 `inr` 上等着」和「小机在 `symsel` 上
死循环」是同一个东西。大机从 `inr` 真正跳回 `entry` 的那一步，只能用在**恰好**跑完
`decSymW_run` 那么多步的时候——于是需要「前面不会提前到 `symsel`」。

这一节把 `decSymW_core` 的四段按**时间**摊开：每段内部状态一直不变（`go2`/`cnt _`/
`back _`/`goW _`），所以四段的长度加起来之前不可能到 `symsel`。 -/

section Timing

open PvsNP.DecodeSymW

/-- 右行途中（任意时刻）状态不变。 -/
theorem walkStateR_all {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, g, Dir.right)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (L t : List ΓH) (x : ΓH), x ≠ μ →
      ∀ j ≤ A.length + 1, (M.run j ⟨s, L, x, A ++ μ :: t⟩).state = s
  | [], _, L, t, x, hx => by
    intro j hj
    simp only [List.length_nil] at hj
    rcases j with _ | j'
    · rfl
    · rcases j' with _ | j''
      · show (M.run 1 ⟨s, L, x, μ :: t⟩).state = s
        rw [stepOf M s s x x Dir.right hne hne' (hstep x hx) L (μ :: t), mvRight]
      · omega
  | a :: A', hA, L, t, x, hx => by
    intro j hj
    rcases j with _ | j'
    · rfl
    · have ha : a ≠ μ := fun h => hA (by simp [h])
      have hA' : μ ∉ A' := fun h => hA (by simp [h])
      simp only [List.length_cons] at hj
      rw [show j' + 1 = 1 + j' from by omega, TM.run_add (M := M) 1 j']
      show (M.run j' (M.run 1 ⟨s, L, x, a :: (A' ++ μ :: t)⟩)).state = s
      rw [stepOf M s s x x Dir.right hne hne' (hstep x hx) L (a :: (A' ++ μ :: t)), mvRight]
      exact walkStateR_all M μ s hne hne' hstep A' hA' (x :: L) t a ha j' (by omega)

/-- 左行途中（任意时刻）状态不变。 -/
theorem walkStateL_all {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, g, Dir.left)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (L t : List ΓH) (x : ΓH), x ≠ μ →
      ∀ j ≤ A.length + 1, (M.run j ⟨s, A ++ (μ :: L), x, t⟩).state = s
  | [], _, L, t, x, hx => by
    intro j hj
    simp only [List.length_nil] at hj
    rcases j with _ | j'
    · rfl
    · rcases j' with _ | j''
      · show (M.run 1 ⟨s, μ :: L, x, t⟩).state = s
        rw [stepOf M s s x x Dir.left hne hne' (hstep x hx) (μ :: L) t, mvLeft]
      · omega
  | a :: A', hA, L, t, x, hx => by
    intro j hj
    rcases j with _ | j'
    · rfl
    · have ha : a ≠ μ := fun h => hA (by simp [h])
      have hA' : μ ∉ A' := fun h => hA (by simp [h])
      simp only [List.length_cons] at hj
      rw [show j' + 1 = 1 + j' from by omega, TM.run_add (M := M) 1 j']
      show (M.run j' (M.run 1 ⟨s, a :: (A' ++ μ :: L), x, t⟩)).state = s
      rw [stepOf M s s x x Dir.left hne hne' (hstep x hx) (a :: (A' ++ μ :: L)) t, mvLeft]
      exact walkStateL_all M μ s hne hne' hstep A' hA' L (x :: t) a ha j' (by omega)

/-- `s0 → go2` 之后右行到 `hhd` 的途中：`1 ≤ j ≤ |A''|+2` 时状态是 `go2`。 -/
theorem scanStates (W : ℕ) (L : List ΓH) (A'' : List ΓH) (t0 : ΓH) (t1 : List ΓH)
    (hA : hhd ∉ A'') :
    ∀ j, 1 ≤ j → j ≤ A''.length + 2 →
      ((decSymWTM W).run j ⟨StW.s0, L, hs, hz :: (A'' ++ (hhd :: (t0 :: t1)))⟩).state
        = StW.go2 := by
  intro j hj1 hj2
  obtain ⟨m, rfl⟩ : ∃ m, j = 1 + m := ⟨j - 1, by omega⟩
  rw [TM.run_add (M := decSymWTM W) 1 m,
    stepOf (decSymWTM W) StW.s0 StW.go2 hs hs Dir.right
      (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
      (dS0 W hs) L (hz :: (A'' ++ (hhd :: (t0 :: t1)))), mvRight]
  exact walkStateR_all (decSymWTM W) hhd StW.go2
    (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
    (fun g hg => dGo2Other W g hg) A'' hA (hs :: L) (t0 :: t1) hz hz_ne_hhd' m (by omega)

/-- 数 `ho` 的途中：`j ≤ m+1` 时状态是 `cnt (c₀+j)`。 -/
theorem cntStates (W : ℕ) (c₀ : ℕ) : ∀ (m : ℕ) (Lw : List ΓH) (b : ΓH) (u : List ΓH),
    b ≠ ho → ∀ j ≤ m + 1,
      ((decSymWTM W).run j ⟨StW.cnt c₀, Lw, ho, List.replicate m ho ++ (b :: u)⟩).state
        = StW.cnt (c₀ + j)
  | 0, Lw, b, u, hb => by
    intro j hj
    rcases j with _ | j'
    · rfl
    · rcases j' with _ | j''
      · show (((decSymWTM W).run 1) ⟨StW.cnt c₀, Lw, ho, b :: u⟩).state = StW.cnt (c₀ + 1)
        rw [stepOf (decSymWTM W) (StW.cnt c₀) (StW.cnt (c₀+1)) ho ho Dir.right
          (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
          (dCntHo W c₀) Lw (b :: u), mvRight]
      · omega
  | m+1, Lw, b, u, hb => by
    intro j hj
    rcases j with _ | j'
    · rfl
    · rw [show j' + 1 = 1 + j' from by omega, TM.run_add (M := decSymWTM W) 1 j',
        show List.replicate (m+1) ho ++ (b :: u) = ho :: (List.replicate m ho ++ (b :: u))
          from rep_succ_append m ho (b :: u),
        stepOf (decSymWTM W) (StW.cnt c₀) (StW.cnt (c₀+1)) ho ho Dir.right
          (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
          (dCntHo W c₀) Lw (ho :: (List.replicate m ho ++ (b :: u))), mvRight]
      have hrec := cntStates W (c₀+1) m (ho :: Lw) b u hb j' (by omega)
      rw [hrec]
      congr 1
      omega

/-- 左行回分隔墙的途中：`j ≤ |A|` 时状态是 `back i`。 -/
theorem backStates (W : ℕ) : ∀ (A : List ΓH) (i : ℕ) (x : ΓH) (C t : List ΓH),
    hs ∉ A → x ≠ hs → ∀ j ≤ A.length,
      ((decSymWTM W).run j ⟨StW.back i, A ++ (hs :: C), x, t⟩).state = StW.back i
  | [], i, x, C, t, _, _, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst this; rfl
  | a :: A', i, x, C, t, hA, hx, j, hj => by
    rcases j with _ | j'
    · rfl
    · have ha : a ≠ hs := fun h => hA (by simp [h])
      have hA' : hs ∉ A' := fun h => hA (by simp [h])
      simp only [List.length_cons] at hj
      rw [show j' + 1 = 1 + j' from by omega, TM.run_add (M := decSymWTM W) 1 j',
        show (a :: A') ++ (hs :: C) = a :: (A' ++ (hs :: C)) from List.cons_append ..,
        stepOf (decSymWTM W) (StW.back i) (StW.back i) x x Dir.left
          (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
          (dBackOther W i x hx) (a :: (A' ++ (hs :: C))) t, mvLeft]
      exact backStates W A' i a C (x :: t) hA' ha j' (by omega)

/-- 跨分隔墙回墙的途中：`1 ≤ j ≤ |S|+1` 时状态是 `goW i`。 -/
theorem goWStates (W : ℕ) (S : List ΓH) (i : ℕ) (L t : List ΓH) (hS : hs ∉ S) :
    ∀ j, 1 ≤ j → j ≤ S.length + 1 →
      ((decSymWTM W).run j ⟨StW.back i, S.reverse ++ (hs :: L), hs, t⟩).state = StW.goW i := by
  rcases List.eq_nil_or_concat' S with rfl | ⟨S', y, rfl⟩
  · intro j hj1 hj2
    obtain ⟨m, rfl⟩ : ∃ m, j = 1 + m := ⟨j - 1, by omega⟩
    have hm : m = 0 := by simp only [List.length_nil] at hj2; omega
    subst hm
    show (((decSymWTM W).run 1) ⟨StW.back i, hs :: L, hs, t⟩).state = StW.goW i
    rw [stepOf (decSymWTM W) (StW.back i) (StW.goW i) hs hs Dir.left
      (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
      (dBackHs W i) (hs :: L) t, mvLeft]
  · intro j hj1 hj2
    obtain ⟨m, rfl⟩ : ∃ m, j = 1 + m := ⟨j - 1, by omega⟩
    have hS' : hs ∉ S' := fun h => hS (by simp [h])
    have hy : y ≠ hs := fun h => hS (by simp [h])
    have hm : m ≤ S'.reverse.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at hj2 ⊢
      omega
    rw [show (S' ++ [y]).reverse ++ (hs :: L) = y :: (S'.reverse ++ (hs :: L)) from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append],
      TM.run_add (M := decSymWTM W) 1 m,
      stepOf (decSymWTM W) (StW.back i) (StW.goW i) hs hs Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dBackHs W i) (y :: (S'.reverse ++ (hs :: L))) t, mvLeft]
    exact walkStateL_all (decSymWTM W) hs (StW.goW i)
      (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
      (fun g hg => dGoWOther W i g hg) S'.reverse (by simpa using hS') L (hs :: t) y hy m hm

/-- `decSymWTM` 中「`halt`/`fail` 都不进」的 `cellsOf` 版（`pad_decomp` 打散了 `headcell`）。 -/
theorem decSymW_safe_cells (W q n' v : ℕ) (L : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hW : v + 2 ≤ W) :
    ∀ j < 2 * (n'+q+2) + 2 * (cellsOf W vsL).length + 2 * v + 10,
      ((decSymWTM W).run j
        ⟨StW.s0, L, hs, segA q n' ++ (hs :: (cellsOf W vsL
          ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest)))))⟩).state ≠ StW.halt
      ∧ ((decSymWTM W).run j
        ⟨StW.s0, L, hs, segA q n' ++ (hs :: (cellsOf W vsL
          ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest)))))⟩).state ≠ StW.fail := by
  intro j hj
  obtain ⟨b, u, hpad, hbho, hbhs⟩ := pad_decomp W v hW vsR rest
  have hcell : headcell W v ++ (cellsOf W vsR ++ hm :: rest)
      = hhd :: (List.replicate (v+1) ho ++ (b :: u)) := by
    simp only [headcell, cbody, List.cons_append, List.append_assoc, hpad]
  have htape : segA q n' ++ (hs :: (cellsOf W vsL
        ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))
      = segA q n' ++ (hs :: (cellsOf W vsL
        ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest))))) := by rw [hcell]
  rw [← htape]
  exact decSymW_safe W q n' v L (cellsOf W vsL) b u j hj

/-- **不会提前到 `symsel`**：跑完 `decSymW_run` 的整段之前，状态都不在 `symsel` 上。 -/
theorem decSymW_noSymsel (W q n' v : ℕ) (L : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hW : v + 2 ≤ W) :
    ∀ j < 2 * (n'+q+2) + 2 * (cellsOf W vsL).length + 2 * v + 10, ∀ w,
      ((decSymWTM W).run j
        ⟨StW.s0, L, hs, segA q n' ++ (hs :: (cellsOf W vsL
          ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest)))))⟩).state ≠ StW.symsel w := by
  intro j hj w
  obtain ⟨b, u, heq, hbho, hbhs⟩ := pad_decomp W v hW vsR rest
  have hcell : headcell W v ++ (cellsOf W vsR ++ hm :: rest)
      = hhd :: (List.replicate (v+1) ho ++ (b :: u)) := by
    simp only [headcell, cbody, List.cons_append, List.append_assoc, heq]
  set B : List ΓH := cellsOf W vsL with hB
  -- 起点改写成 `B` 形式
  have hT0 : segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))
      = segA q n' ++ (hs :: (cellsOf W vsL
        ++ (headcell W v ++ (cellsOf W vsR ++ (hm :: rest))))) := by rw [hB, hcell]
  rw [← hT0]
  -- 分段
  set A'' : List ΓH := (List.replicate (q+1) ho ++ List.replicate n' hz) ++ [hs] ++ B with hA''
  set Lw : List ΓH := hhd :: (A''.reverse ++ (hz :: hs :: L)) with hLw
  set Ablk : List ΓH := List.replicate (v+1) ho ++ (hhd :: B.reverse) with hAblk
  set C : List ΓH := (List.replicate n' hz).reverse
    ++ ((List.replicate (q+1) ho).reverse ++ (hz :: hs :: L)) with hC
  set S : List ΓH := segA q n' with hS
  have hrep : List.replicate (v+1) ho ++ (b :: u) = ho :: (List.replicate v ho ++ (b :: u)) :=
    rep_succ_append v ho (b :: u)
  have hxne : hhd ∉ A'' := by
    intro h
    rw [hA''] at h
    rcases List.mem_append.mp h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact hhd_ne_ho (List.eq_of_mem_replicate h3)
        · exact hhd_ne_hz (List.eq_of_mem_replicate h3)
      · exact hhd_ne_hs (List.mem_singleton.mp h2)
    · exact (hhd_notMem_cellsOf W vsL) h1
  have hArev : A''.reverse = B.reverse
      ++ ([hs] ++ ((List.replicate n' hz).reverse ++ (List.replicate (q+1) ho).reverse)) := by
    rw [hA'', List.reverse_append, List.reverse_append, List.reverse_append,
      List.reverse_singleton]
  have htape : hz :: (A'' ++ (hhd :: (ho :: (List.replicate v ho ++ (b :: u)))))
      = segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u))))) := by
    rw [← hrep, hA'']
    simp only [segA, List.cons_append, List.append_assoc, List.nil_append,
      List.singleton_append]
  have hAblk_hs : hs ∉ Ablk := by
    rw [hAblk]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hs_ne_ho (List.eq_of_mem_replicate h1)
    · rcases List.mem_cons.mp h1 with h1 | h1
      · exact hs_ne_hhd h1
      · exact (hs_notMem_cellsOf W vsL) (List.mem_reverse.mp h1)
  have hsplit : List.replicate (v+1) ho ++ Lw = Ablk ++ (hs :: C) := by
    rw [hLw, hAblk, hC, hArev]
    simp only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append]
  have hCeq : C = S.reverse ++ (hs :: L) := by
    rw [hC, hS, segA]
    simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate, List.reverse_nil,
      List.nil_append, List.append_assoc, List.singleton_append, List.cons_append]
  -- 三个阶段的中继配置
  have hcta : (decSymWTM W).run (A''.length + 3)
      ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩
      = ⟨StW.cnt 0, Lw, ho, List.replicate v ho ++ (b :: u)⟩ := by
    rw [← htape]
    exact scanHhd W L A'' ho (List.replicate v ho ++ (b :: u)) hxne
  have hcb1 : (decSymWTM W).run ((A''.length + 3) + (v + 2))
      ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩
      = ⟨StW.back v, List.replicate (v+1) ho ++ Lw, b, u⟩ := by
    rw [TM.run_add (M := decSymWTM W) (A''.length + 3) (v+2), hcta]
    have := cntR W 0 v Lw b u hbho
    rw [Nat.zero_add] at this
    exact this
  have hcb2 : (decSymWTM W).run (((A''.length + 3) + (v + 2)) + (Ablk.length + 1))
      ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩
      = ⟨StW.back v, C, hs, Ablk.reverse ++ (b :: u)⟩ := by
    rw [TM.run_add (M := decSymWTM W) ((A''.length + 3) + (v + 2)) (Ablk.length + 1), hcb1,
      hsplit]
    exact backToSep Ablk W v b C u hAblk_hs hbhs
  -- 长度：整段 = 三个阶段 + 最后一段
  have hLen : 2 * (n'+q+2) + 2 * B.length + 2 * v + 10
      = (((A''.length + 3) + (v + 2)) + (Ablk.length + 1)) + (S.length + 2) := by
    have hAlen : A''.length = (q+1) + n' + 1 + B.length := by
      rw [hA'']
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have hAblklen : Ablk.length = (v+1) + 1 + B.length := by
      rw [hAblk]
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_replicate,
        List.length_nil]
      omega
    have hSlen : S.length = n' + q + 2 := by rw [hS, segA_length]
    rw [hAlen, hAblklen, hSlen]
    omega
  -- 五个区间
  rcases Nat.lt_or_ge j 1 with h1 | h1
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [show (0:ℕ) = 0 from rfl]
    exact fun hh => by cases hh
  · rcases Nat.lt_or_ge j (A''.length + 3) with h2 | h2
    · have hst : ((decSymWTM W).run j
          ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state
          = StW.go2 := by
        rw [← htape]
        exact scanStates W L A'' ho (List.replicate v ho ++ (b :: u)) hxne j h1 (by omega)
      intro hh
      rw [hst] at hh
      cases hh
    · rcases Nat.lt_or_ge j (((A''.length + 3) + (v + 2))) with h3 | h3
      · obtain ⟨d, rfl⟩ : ∃ d, j = (A''.length + 3) + d := ⟨j - (A''.length + 3), by omega⟩
        have hst : ((decSymWTM W).run ((A''.length + 3) + d)
            ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state
            = StW.cnt (0 + d) := by
          rw [TM.run_add (M := decSymWTM W) (A''.length + 3) d, hcta]
          exact cntStates W 0 v Lw b u hbho d (by omega)
        intro hh
        rw [hst] at hh
        cases hh
      · rcases Nat.lt_or_ge j ((((A''.length + 3) + (v + 2)) + (Ablk.length + 1))) with h4 | h4
        · obtain ⟨d, rfl⟩ : ∃ d, j = ((A''.length + 3) + (v + 2)) + d :=
            ⟨j - ((A''.length + 3) + (v + 2)), by omega⟩
          have hst : ((decSymWTM W).run (((A''.length + 3) + (v + 2)) + d)
              ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state
              = StW.back v := by
            rw [TM.run_add (M := decSymWTM W) ((A''.length + 3) + (v + 2)) d, hcb1, hsplit]
            exact backStates W Ablk v b C u hAblk_hs hbhs d (by omega)
          intro hh
          rw [hst] at hh
          cases hh
        · obtain ⟨d, rfl⟩ : ∃ d, j = (((A''.length + 3) + (v + 2)) + (Ablk.length + 1)) + d :=
            ⟨j - (((A''.length + 3) + (v + 2)) + (Ablk.length + 1)), by omega⟩
          rcases Nat.lt_or_ge d 1 with hd0 | hd1
          · have hdz : d = 0 := by omega
            subst hdz
            rw [Nat.add_zero, hcb2]
            intro hh
            cases hh
          · have hst : ((decSymWTM W).run ((((A''.length + 3) + (v + 2)) + (Ablk.length + 1)) + d)
              ⟨StW.s0, L, hs, segA q n' ++ (hs :: (B ++ (hhd :: (List.replicate (v+1) ho ++ (b :: u)))))⟩).state
              = StW.goW v := by
              rw [TM.run_add (M := decSymWTM W) (((A''.length + 3) + (v + 2)) + (Ablk.length + 1)) d,
                hcb2, hCeq]
              exact goWStates W S v L (Ablk.reverse ++ (b :: u)) (by
                  rw [hS]; exact segA_notMem_hs q n') d hd1 (by omega)
            intro hh
            rw [hst] at hh
            cases hh

end Timing


/-! ## 6. 第五段：解码新头格符号（`decOutTM` 跑完，再一步交回 `entry`） -/

open PvsNP.DecodeSymW in
theorem phase5 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (he : q'.val + 1 ≤ n') (hu : u + 2 ≤ W) (huK : u < K) :
    (roundDynTM M dflt W n').run
      (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 + 1)
      ⟨StR.dc ⟨q', g'.val, Dir.right⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
        segA q'.val (n' + q.val - q'.val)
          ++ (hs :: (cellsOf W vsL ++ cell W g'.val ++ headcell W u
            ++ cellsOf W vsR ++ hm :: rest))⟩
    = ⟨StR.entry q' ⟨u, huK⟩, L1, hs,
        segA q'.val (n' + q.val - q'.val)
          ++ (hs :: (cellsOf W vsL ++ cell W g'.val ++ headcell W u
            ++ cellsOf W vsR ++ hm :: rest))⟩ := by
  set p : Plan k := ⟨q', g'.val, Dir.right⟩ with hp
  set tableR : List ΓH := cellsOf W vsL ++ cell W g'.val ++ headcell W u
    ++ cellsOf W vsR ++ hm :: rest with htR
  set A : List ΓH := segA q'.val (n' + q.val - q'.val) with hA
  set t5 : ℕ := 2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length
    + 2 * u + 10 with ht5
  have hcelleq : cellsOf W (vsL ++ [g'.val]) = cellsOf W vsL ++ cell W g'.val := by
    rw [cellsOf_append]; simp [cellsOf]
  have htapeeq : A ++ (hs :: tableR) = segA q'.val (n' + q.val - q'.val)
      ++ (hs :: (cellsOf W (vsL ++ [g'.val]) ++ (headcell W u
        ++ (cellsOf W vsR ++ (hm :: rest))))) := by
    rw [hA, htR, hcelleq]
    simp only [List.append_assoc]
  have hlen : t5 = 2 * ((n' + q.val - q'.val) + q'.val + 2)
      + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 := by
    rw [ht5]; omega
  have hnosym : ∀ j < 2 * ((n' + q.val - q'.val) + q'.val + 2)
      + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10, ∀ w,
      ((PvsNP.DecodeSymW.decSymWTM W).run j
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
        ≠ PvsNP.DecodeSymW.StW.symsel w := by
    intro j hj w
    rw [htapeeq]
    exact decSymW_noSymsel W q'.val (n' + q.val - q'.val) u L1 (vsL ++ [g'.val])
      vsR rest hu j hj w
  have hsafe : ∀ j < 2 * ((n' + q.val - q'.val) + q'.val + 2)
      + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10,
      ((PvsNP.DecodeSymW.decSymWTM W).run j
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ PvsNP.DecodeSymW.StW.halt
      ∧ ((PvsNP.DecodeSymW.decSymWTM W).run j
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ PvsNP.DecodeSymW.StW.fail := by
    intro j hj
    rw [htapeeq]
    exact decSymW_safe_cells W q'.val (n' + q.val - q'.val) u L1 (vsL ++ [g'.val])
      vsR rest hu j hj
  have hstep : ∀ i < t5,
      (∃ s' : PvsNP.DecodeSymW.StW,
        ((decOutTM W).run i
          ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          = Sum.inl s')
      ∧ ((decOutTM W).run i
          ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ (decOutTM W).accept
      ∧ ((decOutTM W).run i
          ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ (decOutTM W).reject := by
    intro i hit
    have hi : i < 2 * ((n' + q.val - q'.val) + q'.val + 2)
        + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 := by
      rw [← hlen]; exact hit
    rw [decOut_run_track_cfg]
    have hnh : ((PvsNP.DecodeSymW.decSymWTM W).run i
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
        ≠ PvsNP.DecodeSymW.StW.halt := (hsafe i hi).1
    refine ⟨⟨_, trackf_inl _ (hnosym i hi)⟩, ?_, ?_⟩
    · intro hh; exact hnh (trackf_inl_inj hh)
    · intro hh; exact hnh (trackf_inl_inj hh)
  have hsmall : (PvsNP.DecodeSymW.decSymWTM W).run t5
      ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩
      = ⟨PvsNP.DecodeSymW.StW.symsel u, L1, hs, A ++ (hs :: tableR)⟩ := by
    rw [hlen, htapeeq]
    exact PvsNP.DecodeSymW.decSymW_run W q'.val (n' + q.val - q'.val) u L1
      (vsL ++ [g'.val]) vsR rest hu
  have hout : (decOutTM W).run t5
      ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩
      = ⟨Sum.inr u, L1, hs, A ++ (hs :: tableR)⟩ := by
    rw [decOut_run_track_cfg, hsmall]
    rfl
  have hδdc : ∀ (s : PvsNP.DecodeSymW.StW ⊕ ℕ) (γ : ΓH),
      (∃ s' : PvsNP.DecodeSymW.StW, s = Sum.inl s') →
      s ≠ (decOutTM W).accept → s ≠ (decOutTM W).reject →
      (roundDynTM M dflt W n').δ (φDc dflt p s) γ
        = (φDc dflt p ((decOutTM W).δ s γ).1, ((decOutTM W).δ s γ).2.1,
            ((decOutTM W).δ s γ).2.2) := by
    rintro s γ ⟨s', rfl⟩ _ _
    exact dDcInl M dflt W n' p s' γ
  have htr := transferP M dflt W n' (decOutTM W) (φDc dflt p)
    (fun s : PvsNP.DecodeSymW.StW ⊕ ℕ => ∃ s' : PvsNP.DecodeSymW.StW, s = Sum.inl s')
    rfl (fun s => φDc_ne_halt dflt p s) hδdc t5
    ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩ hstep
  have hmid : (roundDynTM M dflt W n').run t5
      ⟨StR.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs, A ++ (hs :: tableR)⟩
      = ⟨StR.dc p (Sum.inr u), L1, hs, A ++ (hs :: tableR)⟩ := by
    have h1 : (roundDynTM M dflt W n').run t5
        ⟨StR.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs, A ++ (hs :: tableR)⟩
        = ⟨φDc dflt p ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state,
          ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).left,
          ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).head,
          ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).right⟩ := htr
    rw [h1, hout]
    rfl
  have hexit : (roundDynTM M dflt W n').run 1
      ⟨StR.dc p (Sum.inr u), L1, hs, A ++ (hs :: tableR)⟩
      = ⟨StR.entry q' ⟨u, huK⟩, L1, hs, A ++ (hs :: tableR)⟩ := by
    rw [run_one]
    have hδe : (roundDynTM M dflt W n').δ (StR.dc p (Sum.inr u)) hs
        = (StR.entry p.q' (finOf dflt u), hs, Dir.stay) := dDcInr M dflt W n' p u hs
    rw [finOf_lt dflt u huK] at hδe
    exact stepStay M dflt W n' (StR.dc p (Sum.inr u)) (StR.entry q' ⟨u, huK⟩) hs hs L1 _
      (by intro h; cases h) hδe
  rw [TM.run_add (M := roundDynTM M dflt W n') t5 1, hmid, hexit]

/-! ## 7. 主规格（`right` 一支）：五段串起来 -/

theorem roundDyn_run {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hd : M.δ q v = (q', g', Dir.right)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    (roundDynTM M dflt W n').run
      ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length
                + 2 * u + 10 + 1)))))
      ⟨StR.entry q v, L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨StR.entry q' ⟨u, huK⟩, L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL ++ cell W g'.val ++ headcell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  have hR : segA q' (n' + q.val - q'.val)
      ++ (hs :: (cellsOf W vsL ++ cell W g'.val ++ headcell W u
        ++ cellsOf W vsR ++ hm :: rest))
      = hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
        ++ (hs :: (cellsOf W vsL ++ cell W g'.val ++ headcell W u
          ++ cellsOf W vsR ++ hm :: rest)))) := by
    rw [segA, List.cons_append, List.append_assoc]
  conv_rhs => rw [← hR]
  rw [TM.run_add (M := roundDynTM M dflt W n') (1 + (2*q.val + 2*q'.val + 14) + 1)
        (((n' + q.val + 4) + 1) + (((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
          + (((n' + q.val + 4) + 1) + (2 * (n' + q.val + 2)
            + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 + 1)))),
      phase1 M dflt W n' q v q' g' Dir.right L1 vsL vsR rest u hd he,
      TM.run_add (M := roundDynTM M dflt W n') ((n' + q.val + 4) + 1)
        (((2 * (cellsOf W vsL).length + 2 * W + 5) + 1) + (((n' + q.val + 4) + 1)
          + (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length
            + 2 * u + 10 + 1))),
      phase2 M dflt W n' q v q' g' Dir.right L1 vsL vsR rest u he,
      entryOf_mk_right q' g'.val,
      TM.run_add (M := roundDynTM M dflt W n') ((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
        (((n' + q.val + 4) + 1) + (2 * (n' + q.val + 2)
          + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 + 1)),
      phase3 M dflt W n' q v q' g' L1 vsL vsR rest u hd hW hWg hv,
      TM.run_add (M := roundDynTM M dflt W n') ((n' + q.val + 4) + 1)
        (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length + 2 * u + 10 + 1),
      phase4 M dflt W n' q v q' g' Dir.right L1 vsL vsR rest u
        (cellsOf W vsL ++ cell W g'.val ++ headcell W u ++ cellsOf W vsR ++ hm :: rest) he,
      phase5 M dflt W n' q v q' g' L1 vsL vsR rest u he hu huK]

/-! ## 8. 安全：这台机器永远不停机 -/

/-- **永不停机**：从非 `halt` 态出发，任意步数后状态都不是 `halt`。 -/
theorem roundDyn_safe {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    ∀ (j : ℕ) (c : Cfg (StR k K) ΓH), c.state ≠ StR.halt →
      ((roundDynTM M dflt W n').run j c).state ≠ StR.halt := by
  intro j c hc
  exact PvsNP.ClosedSafe.closed_invariant (roundDynTM M dflt W n')
    (fun s => s ≠ StR.halt) (fun s g hs => rdδ_ne_halt M dflt W s hs g)
    (fun s hs => hs) (fun s hs => hs) j c hc

/-- 一轮的**安全**（卡片口径）：跑完一整轮之前的每一步，状态都不在 `halt` 上。 -/
theorem roundDyn_safe_run {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hd : M.δ q v = (q', g', Dir.right)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    ∀ j < ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W (vsL ++ [g'.val])).length
                + 2 * u + 10 + 1))))),
      ((roundDynTM M dflt W n').run j
        ⟨StR.entry q v, L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
            ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩).state ≠ StR.halt := by
  intro j _
  exact roundDyn_safe M dflt W n' j _ (fun h => by cases h)

/-! ## 9. 实测：`k = K = 2`、`W = 4`、`n' = 2` 跑一轮 `right` -/

/-- 玩具被仿真机：读什么都做 `(1, 0, right)`。 -/
def demoM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (1, 0, Dir.right)

/-- `decide` 实测：一轮跑完，控制态从 `entry 0 0` 变成 `entry 1 0`（`u = 0`），带子按规格改写。 -/
example :
    (roundDynTM demoM 0 4 2).run
      ((1 + (2*0 + 2*1 + 14) + 1)
        + (((2 + 0 + 4) + 1)
          + (((2 * (cellsOf 4 ([] : List ℕ)).length + 2 * 4 + 5) + 1)
            + (((2 + 0 + 4) + 1)
              + (2 * (2 + 0 + 2) + 2 * (cellsOf 4 (([] : List ℕ) ++ [0])).length
                + 2 * 0 + 10 + 1)))))
      ⟨StR.entry 0 0, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩
    = ⟨StR.entry 1 0, [], hs,
        hz :: (List.replicate 2 ho ++ (List.replicate (2 + 0 - 1) hz
          ++ (hs :: ([] ++ cell 4 0 ++ headcell 4 0 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide

/-! ## 4b. 第三段的 `stay` / `left` 两支 -/

/-- `dir = stay`：写新值到当前格、占位改成头标（位置不动）。步数 `2·|cellsL| + 2W + 4`。 -/
theorem phase3_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hd : M.δ q v = (q', g', Dir.stay))
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W) :
    (roundDynTM M dflt W n').run ((2 * (cellsOf W vsL).length + 2 * W + 4) + 1)
      ⟨StR.ap ⟨q', g'.val, Dir.stay⟩ (PvsNP.ApplyDyn.StD.scanS g'.val),
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    = ⟨StR.wL ⟨q', g'.val, Dir.stay⟩ WL.go,
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  set p : Plan k := ⟨q', g'.val, Dir.stay⟩ with hp
  set table : List ΓH := cellsOf W vsL ++ headcell W v.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with ht
  set tableR : List ΓH := cellsOf W vsL ++ headcell W g'.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with htR
  set L2 : List ΓH := (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1) with hL2
  have hne : ∀ s, (StR.ap p s : StR k K) ≠ StR.halt := by intro s h; cases h
  have hδt : ∀ (s : PvsNP.ApplyDyn.StD) (γ : ΓH),
      s ≠ (PvsNP.ApplyDyn.applyDynTM W).accept → s ≠ (PvsNP.ApplyDyn.applyDynTM W).reject →
      (roundDynTM M dflt W n').δ (StR.ap p s) γ
        = (StR.ap p ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).1,
            ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.1,
            ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.2) := by
    intro s γ ha _
    exact dAp M dflt W n' p s γ (fun hh => ha hh)
  have hsafe : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 4,
      ((PvsNP.ApplyDyn.applyDynTM W).run i
        ⟨PvsNP.ApplyDyn.StD.scanS g'.val, L2, hs, table⟩).state
          ≠ (PvsNP.ApplyDyn.applyDynTM W).accept
      ∧ ((PvsNP.ApplyDyn.applyDynTM W).run i
        ⟨PvsNP.ApplyDyn.StD.scanS g'.val, L2, hs, table⟩).state
          ≠ (PvsNP.ApplyDyn.applyDynTM W).reject :=
    fun i hi => ⟨PvsNP.ApplyDyn.applyDyn_safe_stay W g'.val v.val u vsL vsR L2 rest
        hW hWg hv i hi,
      PvsNP.ApplyDyn.applyDyn_safe_stay W g'.val v.val u vsL vsR L2 rest hW hWg hv i hi⟩
  have hap : (PvsNP.ApplyDyn.applyDynTM W).run (2 * (cellsOf W vsL).length + 2 * W + 4)
      ⟨PvsNP.ApplyDyn.StD.scanS g'.val, L2, hs, table⟩
      = ⟨PvsNP.ApplyDyn.StD.halt, L2, hs, tableR⟩ :=
    PvsNP.ApplyDyn.applyDyn_stay W g'.val v.val u vsL vsR L2 rest hW hWg hv
  have hm := transfer M dflt W n' (PvsNP.ApplyDyn.applyDynTM W) (fun s => StR.ap p s) rfl
    hne hδt (2 * (cellsOf W vsL).length + 2 * W + 4)
    ⟨PvsNP.ApplyDyn.StD.scanS g'.val, L2, hs, table⟩ hsafe
  rw [hap] at hm
  have hlast : (roundDynTM M dflt W n').run 1
      ⟨StR.ap p PvsNP.ApplyDyn.StD.halt, L2, hs, tableR⟩ = ⟨StR.wL p WL.go, L2, hs, tableR⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.ap p PvsNP.ApplyDyn.StD.halt) (StR.wL p WL.go)
      hs hs L2 _ (by intro h; cases h) (dApHalt M dflt W n' p hs)
  rw [TM.run_add (M := roundDynTM M dflt W n') (2 * (cellsOf W vsL).length + 2 * W + 4) 1,
    hm, hlast]

/-- `dir = left`：写新值到当前格、头标左移一格。步数 `2·|cellsL| + 2W + 4`。 -/
theorem phase3_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL' vsR : List ℕ) (rest : List ΓH) (u w : ℕ)
    (hd : M.δ q v = (q', g', Dir.left))
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    (roundDynTM M dflt W n').run ((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1)
      ⟨StR.ap ⟨q', g'.val, Dir.left⟩ (PvsNP.ApplyDyn.StD.scanL g'.val),
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v.val ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
    = ⟨StR.wL ⟨q', g'.val, Dir.left⟩ WL.go,
        (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
        cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩ := by
  set p : Plan k := ⟨q', g'.val, Dir.left⟩ with hp
  set table : List ΓH := cellsOf W (vsL' ++ [w]) ++ headcell W v.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with ht
  set tableR : List ΓH := cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with htR
  set L2 : List ΓH := (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1) with hL2
  have hne : ∀ s, (StR.ap p s : StR k K) ≠ StR.halt := by intro s h; cases h
  have hδt : ∀ (s : PvsNP.ApplyDyn.StD) (γ : ΓH),
      s ≠ (PvsNP.ApplyDyn.applyDynTM W).accept → s ≠ (PvsNP.ApplyDyn.applyDynTM W).reject →
      (roundDynTM M dflt W n').δ (StR.ap p s) γ
        = (StR.ap p ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).1,
            ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.1,
            ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.2) := by
    intro s γ ha _
    exact dAp M dflt W n' p s γ (fun hh => ha hh)
  have hsafe : ∀ i < 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4,
      ((PvsNP.ApplyDyn.applyDynTM W).run i
        ⟨PvsNP.ApplyDyn.StD.scanL g'.val, L2, hs, table⟩).state
          ≠ (PvsNP.ApplyDyn.applyDynTM W).accept
      ∧ ((PvsNP.ApplyDyn.applyDynTM W).run i
        ⟨PvsNP.ApplyDyn.StD.scanL g'.val, L2, hs, table⟩).state
          ≠ (PvsNP.ApplyDyn.applyDynTM W).reject :=
    fun i hi => ⟨PvsNP.ApplyDyn.applyDyn_safe_left W g'.val v.val u w vsL' vsR L2 rest
        hW hWg hv hw hne0 i hi,
      PvsNP.ApplyDyn.applyDyn_safe_left W g'.val v.val u w vsL' vsR L2 rest
        hW hWg hv hw hne0 i hi⟩
  have hap : (PvsNP.ApplyDyn.applyDynTM W).run
        (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4)
      ⟨PvsNP.ApplyDyn.StD.scanL g'.val, L2, hs, table⟩
      = ⟨PvsNP.ApplyDyn.StD.halt, L2, hs, tableR⟩ :=
    PvsNP.ApplyDyn.applyDyn_left W g'.val v.val u w vsL' vsR L2 rest
      hW hWg hv hw hne0
  have hm := transfer M dflt W n' (PvsNP.ApplyDyn.applyDynTM W) (fun s => StR.ap p s) rfl
    hne hδt (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4)
    ⟨PvsNP.ApplyDyn.StD.scanL g'.val, L2, hs, table⟩ hsafe
  rw [hap] at hm
  have hlast : (roundDynTM M dflt W n').run 1
      ⟨StR.ap p PvsNP.ApplyDyn.StD.halt, L2, hs, tableR⟩ = ⟨StR.wL p WL.go, L2, hs, tableR⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.ap p PvsNP.ApplyDyn.StD.halt) (StR.wL p WL.go)
      hs hs L2 _ (by intro h; cases h) (dApHalt M dflt W n' p hs)
  rw [TM.run_add (M := roundDynTM M dflt W n')
      (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) 1, hm, hlast]

/-! ## 6b. 第五段的泛化版：出口表任意（解码值 `vV`、左段任意 `vL`） -/

open PvsNP.DecodeSymW in
theorem phase5d {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vL vsR : List ℕ) (rest : List ΓH) (vV : ℕ)
    (he : q'.val + 1 ≤ n') (hV : vV + 2 ≤ W) (hVK : vV < K) :
    (roundDynTM M dflt W n').run
      (2 * (n' + q.val + 2) + 2 * (cellsOf W vL).length + 2 * vV + 10 + 1)
      ⟨StR.dc ⟨q', g'.val, d⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
        segA q'.val (n' + q.val - q'.val)
          ++ (hs :: (cellsOf W vL ++ headcell W vV ++ cellsOf W vsR ++ hm :: rest))⟩
    = ⟨StR.entry q' ⟨vV, hVK⟩, L1, hs,
        segA q'.val (n' + q.val - q'.val)
          ++ (hs :: (cellsOf W vL ++ headcell W vV ++ cellsOf W vsR ++ hm :: rest))⟩ := by
  set p : Plan k := ⟨q', g'.val, d⟩ with hp
  set tableR : List ΓH := cellsOf W vL ++ headcell W vV ++ cellsOf W vsR ++ hm :: rest with htR
  set A : List ΓH := segA q'.val (n' + q.val - q'.val) with hA
  set t5 : ℕ := 2 * (n' + q.val + 2) + 2 * (cellsOf W vL).length + 2 * vV + 10 with ht5
  have hlen : t5 = 2 * ((n' + q.val - q'.val) + q'.val + 2)
      + 2 * (cellsOf W vL).length + 2 * vV + 10 := by
    rw [ht5]; omega
  have hnosym : ∀ j < 2 * ((n' + q.val - q'.val) + q'.val + 2)
      + 2 * (cellsOf W vL).length + 2 * vV + 10, ∀ w,
      ((PvsNP.DecodeSymW.decSymWTM W).run j
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
        ≠ PvsNP.DecodeSymW.StW.symsel w := by
    intro j hj w
    rw [hA, htR]
    simp only [List.append_assoc]
    exact decSymW_noSymsel W q'.val (n' + q.val - q'.val) vV L1 vL vsR rest hV j hj w
  have hsafe : ∀ j < 2 * ((n' + q.val - q'.val) + q'.val + 2)
      + 2 * (cellsOf W vL).length + 2 * vV + 10,
      ((PvsNP.DecodeSymW.decSymWTM W).run j
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ PvsNP.DecodeSymW.StW.halt
      ∧ ((PvsNP.DecodeSymW.decSymWTM W).run j
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ PvsNP.DecodeSymW.StW.fail := by
    intro j hj
    rw [hA, htR]
    simp only [List.append_assoc]
    exact decSymW_safe_cells W q'.val (n' + q.val - q'.val) vV L1 vL vsR rest hV j hj
  have hstep : ∀ i < t5,
      (∃ s' : PvsNP.DecodeSymW.StW,
        ((decOutTM W).run i
          ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          = Sum.inl s')
      ∧ ((decOutTM W).run i
          ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ (decOutTM W).accept
      ∧ ((decOutTM W).run i
          ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
          ≠ (decOutTM W).reject := by
    intro i hit
    have hi : i < 2 * ((n' + q.val - q'.val) + q'.val + 2)
        + 2 * (cellsOf W vL).length + 2 * vV + 10 := by
      rw [← hlen]; exact hit
    rw [decOut_run_track_cfg]
    have hnh : ((PvsNP.DecodeSymW.decSymWTM W).run i
        ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state
        ≠ PvsNP.DecodeSymW.StW.halt := (hsafe i hi).1
    refine ⟨⟨_, trackf_inl _ (hnosym i hi)⟩, ?_, ?_⟩
    · intro hh; exact hnh (trackf_inl_inj hh)
    · intro hh; exact hnh (trackf_inl_inj hh)
  have hsmall : (PvsNP.DecodeSymW.decSymWTM W).run t5
      ⟨PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩
      = ⟨PvsNP.DecodeSymW.StW.symsel vV, L1, hs, A ++ (hs :: tableR)⟩ := by
    rw [hlen, hA, htR]
    simp only [List.append_assoc]
    exact PvsNP.DecodeSymW.decSymW_run W q'.val (n' + q.val - q'.val) vV L1 vL vsR rest hV
  have hout : (decOutTM W).run t5
      ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩
      = ⟨Sum.inr vV, L1, hs, A ++ (hs :: tableR)⟩ := by
    rw [decOut_run_track_cfg, hsmall]
    rfl
  have hδdc : ∀ (s : PvsNP.DecodeSymW.StW ⊕ ℕ) (γ : ΓH),
      (∃ s' : PvsNP.DecodeSymW.StW, s = Sum.inl s') →
      s ≠ (decOutTM W).accept → s ≠ (decOutTM W).reject →
      (roundDynTM M dflt W n').δ (φDc dflt p s) γ
        = (φDc dflt p ((decOutTM W).δ s γ).1, ((decOutTM W).δ s γ).2.1,
            ((decOutTM W).δ s γ).2.2) := by
    rintro s γ ⟨s', rfl⟩ _ _
    exact dDcInl M dflt W n' p s' γ
  have htr := transferP M dflt W n' (decOutTM W) (φDc dflt p)
    (fun s : PvsNP.DecodeSymW.StW ⊕ ℕ => ∃ s' : PvsNP.DecodeSymW.StW, s = Sum.inl s')
    rfl (fun s => φDc_ne_halt dflt p s) hδdc t5
    ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩ hstep
  have hmid : (roundDynTM M dflt W n').run t5
      ⟨StR.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs, A ++ (hs :: tableR)⟩
      = ⟨StR.dc p (Sum.inr vV), L1, hs, A ++ (hs :: tableR)⟩ := by
    have h1 : (roundDynTM M dflt W n').run t5
        ⟨StR.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs, A ++ (hs :: tableR)⟩
        = ⟨φDc dflt p ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).state,
          ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).left,
          ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).head,
          ((decOutTM W).run t5
            ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩).right⟩ := htr
    rw [h1, hout]
    rfl
  have hexit : (roundDynTM M dflt W n').run 1
      ⟨StR.dc p (Sum.inr vV), L1, hs, A ++ (hs :: tableR)⟩
      = ⟨StR.entry q' ⟨vV, hVK⟩, L1, hs, A ++ (hs :: tableR)⟩ := by
    rw [run_one]
    have hδe : (roundDynTM M dflt W n').δ (StR.dc p (Sum.inr vV)) hs
        = (StR.entry p.q' (finOf dflt vV), hs, Dir.stay) := dDcInr M dflt W n' p vV hs
    rw [finOf_lt dflt vV hVK] at hδe
    exact stepStay M dflt W n' (StR.dc p (Sum.inr vV)) (StR.entry q' ⟨vV, hVK⟩) hs hs L1 _
      (by intro h; cases h) hδe
  rw [TM.run_add (M := roundDynTM M dflt W n') t5 1, hmid, hexit]

/-! ## 7b. 主规格（`stay` / `left` 两支） -/

/-- **主规格（`stay` 支）**：五段串起来，第三段原地写 `g'`，解码出的新头格符号就是 `g'`。 -/
theorem roundDyn_run_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hd : M.δ q v = (q', g', Dir.stay)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    (roundDynTM M dflt W n').run
      ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W vsL).length + 2 * W + 4) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL).length
                + 2 * g'.val + 10 + 1)))))
      ⟨StR.entry q v, L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨StR.entry q' g', L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL ++ headcell W g'.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  have hR : segA q' (n' + q.val - q'.val)
      ++ (hs :: (cellsOf W vsL ++ headcell W g'.val ++ cell W u
        ++ cellsOf W vsR ++ hm :: rest))
      = hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
        ++ (hs :: (cellsOf W vsL ++ headcell W g'.val ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest)))) := by
    rw [segA, List.cons_append, List.append_assoc]
  conv_rhs => rw [← hR]
  rw [TM.run_add (M := roundDynTM M dflt W n') (1 + (2*q.val + 2*q'.val + 14) + 1)
        (((n' + q.val + 4) + 1) + (((2 * (cellsOf W vsL).length + 2 * W + 4) + 1)
          + (((n' + q.val + 4) + 1) + (2 * (n' + q.val + 2)
            + 2 * (cellsOf W vsL).length + 2 * g'.val + 10 + 1)))),
      phase1 M dflt W n' q v q' g' Dir.stay L1 vsL vsR rest u hd he,
      TM.run_add (M := roundDynTM M dflt W n') ((n' + q.val + 4) + 1)
        (((2 * (cellsOf W vsL).length + 2 * W + 4) + 1) + (((n' + q.val + 4) + 1)
          + (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL).length
            + 2 * g'.val + 10 + 1))),
      phase2 M dflt W n' q v q' g' Dir.stay L1 vsL vsR rest u he,
      entryOf_mk_stay q' g'.val,
      TM.run_add (M := roundDynTM M dflt W n') ((2 * (cellsOf W vsL).length + 2 * W + 4) + 1)
        (((n' + q.val + 4) + 1) + (2 * (n' + q.val + 2)
          + 2 * (cellsOf W vsL).length + 2 * g'.val + 10 + 1)),
      phase3_stay M dflt W n' q v q' g' L1 vsL vsR rest u hd hW hWg hv,
      TM.run_add (M := roundDynTM M dflt W n') ((n' + q.val + 4) + 1)
        (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL).length + 2 * g'.val + 10 + 1),
      phase4 M dflt W n' q v q' g' Dir.stay L1 vsL vsR rest u
        (cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest) he,
      (show cellsOf W vsL ++ headcell W g'.val ++ cell W u ++ cellsOf W vsR
          = cellsOf W vsL ++ headcell W g'.val ++ cellsOf W (u :: vsR) from by
        simp only [cellsOf_cons, List.append_assoc]),
      phase5d M dflt W n' q v q' g' Dir.stay L1 vsL (u :: vsR) rest g'.val he (by omega) g'.isLt]

/-- **主规格（`left` 支）**：头标左移一格，解码出的新头格符号是左邻格的值 `w`。 -/
theorem roundDyn_run_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL' vsR : List ℕ) (rest : List ΓH) (u w : ℕ)
    (hd : M.δ q v = (q', g', Dir.left)) (huK : u < K) (hwK : w < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) (he : q'.val + 1 ≤ n') :
    (roundDynTM M dflt W n').run
      ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1)
            + (((n' + q.val + 4) + 1)
              + (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL').length
                + 2 * w + 10 + 1)))))
      ⟨StR.entry q v, L1, hs,
        hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
          ++ (hs :: (cellsOf W (vsL' ++ [w]) ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨StR.entry q' ⟨w, hwK⟩, L1, hs,
        hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
          ++ (hs :: (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  have hR : segA q' (n' + q.val - q'.val)
      ++ (hs :: (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
        ++ cellsOf W vsR ++ hm :: rest))
      = hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
        ++ (hs :: (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest)))) := by
    rw [segA, List.cons_append, List.append_assoc]
  conv_rhs => rw [← hR]
  rw [TM.run_add (M := roundDynTM M dflt W n') (1 + (2*q.val + 2*q'.val + 14) + 1)
        (((n' + q.val + 4) + 1) + (((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1)
          + (((n' + q.val + 4) + 1) + (2 * (n' + q.val + 2)
            + 2 * (cellsOf W vsL').length + 2 * w + 10 + 1)))),
      phase1 M dflt W n' q v q' g' Dir.left L1 (vsL' ++ [w]) vsR rest u hd he,
      TM.run_add (M := roundDynTM M dflt W n') ((n' + q.val + 4) + 1)
        (((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1) + (((n' + q.val + 4) + 1)
          + (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL').length
            + 2 * w + 10 + 1))),
      phase2 M dflt W n' q v q' g' Dir.left L1 (vsL' ++ [w]) vsR rest u he,
      entryOf_mk_left q' g'.val,
      TM.run_add (M := roundDynTM M dflt W n')
        ((2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1)
        (((n' + q.val + 4) + 1) + (2 * (n' + q.val + 2)
          + 2 * (cellsOf W vsL').length + 2 * w + 10 + 1)),
      phase3_left M dflt W n' q v q' g' L1 vsL' vsR rest u w hd hW hWg hv hw hne0,
      TM.run_add (M := roundDynTM M dflt W n') ((n' + q.val + 4) + 1)
        (2 * (n' + q.val + 2) + 2 * (cellsOf W vsL').length + 2 * w + 10 + 1),
      phase4 M dflt W n' q v q' g' Dir.left L1 vsL' vsR rest u
        (cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest) he,
      (show cellsOf W vsL' ++ headcell W w ++ cell W g'.val ++ cell W u ++ cellsOf W vsR
          = cellsOf W vsL' ++ headcell W w ++ cellsOf W (g'.val :: u :: vsR) from by
        simp only [cellsOf_cons, List.append_assoc]),
      phase5d M dflt W n' q v q' g' Dir.left L1 vsL' (g'.val :: u :: vsR) rest w he hw hwK]

/-! ## 9b. 实测：`stay` / `left` 各一条（`k = K = 2`、`W = 4`、`n' = 2`） -/

/-- 玩具被仿真机（`stay`）：读什么都做 `(1, 0, stay)`。 -/
def demoMS : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (1, 1, Dir.stay)

/-- 玩具被仿真机（`left`）：读什么都做 `(1, 0, left)`。 -/
def demoML : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (1, 1, Dir.left)

/-- `decide` 实测（`stay`）：控制态 `entry 0 0 → entry 1 1`，头格 `headcell 4 0` 原地变 `headcell 4 1`。 -/
example :
    (roundDynTM demoMS 0 4 2).run
      ((1 + (2*0 + 2*1 + 14) + 1)
        + (((2 + 0 + 4) + 1)
          + (((2 * (cellsOf 4 ([] : List ℕ)).length + 2 * 4 + 4) + 1)
            + (((2 + 0 + 4) + 1)
              + (2 * (2 + 0 + 2) + 2 * (cellsOf 4 ([] : List ℕ)).length
                + 2 * 1 + 10 + 1)))))
      ⟨StR.entry 0 0, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩
    = ⟨StR.entry 1 1, [], hs,
        hz :: (List.replicate 2 ho ++ (List.replicate (2 + 0 - 1) hz
          ++ (hs :: ([] ++ headcell 4 1 ++ cell 4 0 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide

/-- `decide` 实测（`left`）：控制态 `entry 0 0 → entry 1 0`，`headcell 4 0` 左移一格。 -/
example :
    (roundDynTM demoML 0 4 2).run
      ((1 + (2*0 + 2*1 + 14) + 1)
        + (((2 + 0 + 4) + 1)
          + (((2 * (cellsOf 4 ([2] ++ [0])).length + 2 * 4 + 4) + 1)
            + (((2 + 0 + 4) + 1)
              + (2 * (2 + 0 + 2) + 2 * (cellsOf 4 [2]).length
                + 2 * 0 + 10 + 1)))))
      ⟨StR.entry 0 0, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: (cellsOf 4 ([2] ++ [0]) ++ headcell 4 0 ++ cell 4 0
            ++ [] ++ hm :: []))))⟩
    = ⟨StR.entry 1 0, [], hs,
        hz :: (List.replicate 2 ho ++ (List.replicate (2 + 0 - 1) hz
          ++ (hs :: (cellsOf 4 [2] ++ headcell 4 0 ++ cell 4 1 ++ cell 4 0
            ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide
