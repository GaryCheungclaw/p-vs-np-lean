import PvsNP.StepDyn

/-!
# D4a 带闸门回合机：五段不变式 + 主规格 + 实测

`stepDynTM`（`PvsNP/StepDyn.lean`）与 `roundDynTM` 只在「被仿真机已停机的 `entry`」上
不同，所以只要能保证**一轮之内不会中途落在 halting-entry**，`roundDyn_run*` 全套结论
就可以整体搬过来（`run_transfer'`）。

本文件给：
* `stepDyn_run_halt`：`q = M.accept ∨ q = M.reject` ⇒ 一步到 `.halt`；
* 五段不变式 `inv1` / `inv2` / `inv3_*` / `inv4` / `inv5`：每一段里状态都在某个
  **非 `entry` 状态族**里（因此不是 halting-entry）；
* `noHaltEntry_round`：把五段拼成「整轮不变式」；
* `stepDyn_run_right` / `stepDyn_run_stay` / `stepDyn_run_left`：三方向主规格；
* 两条 `decide` 实测。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepDyn

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-! ## 1. 小工具 -/

/-- `entry q v` 不是 halting-entry（`q` 未停机）。 -/
theorem notHaltEntry_entry {k K : ℕ} (M : TM (Fin k) (Fin K)) (q : Fin k) (v : Fin K)
    (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) : NotHaltEntry M (StR.entry q v) := by
  intro q₀ v₀ hh
  rw [StR.entry.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  exact ⟨h1, h2⟩

/-- 一族状态（某个构造子）都不是 halting-entry。 -/
theorem notHaltEntry_of_fam {k K : ℕ} (M : TM (Fin k) (Fin K)) {s : StR k K}
    (h : ∀ q v, s ≠ StR.entry q v) : NotHaltEntry M s :=
  fun q v hh => absurd hh (h q v)

/-! ## 2. 停机闸门：一步到 `.halt` -/

/-- **主规格（停机）**：被仿真机已停机（`q` 是接受或拒绝态）⇒ 一步停在 `.halt`。 -/
theorem stepDyn_run_halt {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (L1 T : List ΓH)
    (h : q = M.accept ∨ q = M.reject) :
    (stepDynTM M dflt W n').run 1 ⟨StR.entry q v, L1, hs, T⟩
      = ⟨StR.halt, L1, hs, T⟩ := by
  have hnh : ¬ (stepDynTM M dflt W n').halted ⟨StR.entry q v, L1, hs, T⟩ := by
    unfold TM.halted
    rintro (hh | hh) <;> cases hh
  rw [show (stepDynTM M dflt W n').run 1 ⟨StR.entry q v, L1, hs, T⟩
        = (stepDynTM M dflt W n').step ⟨StR.entry q v, L1, hs, T⟩ from rfl,
    stepDynTM_step_eq M dflt W n' _ hnh, stepδ_entry_halt M dflt W q v hs h]
  rfl

/-! ## 3. 第 1 段：`entry` 派发 + 改状态段（`sg` 族，终点 `wR`） -/

theorem inv1 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', d)) (he : q'.val + 1 ≤ n') :
    ∀ i < 1 + (2*q.val + 2*q'.val + 14) + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.entry q v, L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
            ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩).state := by
  set p : Plan k := ⟨q', g'.val, d⟩ with hp
  set table : List ΓH := cellsOf W vsL ++ headcell W v.val ++ cell W u
    ++ cellsOf W vsR ++ hm :: rest with ht
  have hstep1 : (roundDynTM M dflt W n').run 1
      ⟨StR.entry q v, L1, hs, hz :: (List.replicate (q.val+1) ho
        ++ (List.replicate n' hz ++ (hs :: table)))⟩
      = ⟨StR.sg p (PvsNP.SetSeg.StSeg.s0 q'.val), L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz ++ (hs :: table)))⟩ := by
    rw [run_one]
    exact stepStay M dflt W n' (StR.entry q v) (StR.sg p (PvsNP.SetSeg.StSeg.s0 q'.val))
      hs hs L1 _ (fun hh => by cases hh) (by rw [dEntry, hd])
  intro i hi
  rcases i with _ | i'
  · exact notHaltEntry_entry M q v hq1 hq2
  · rw [show i' + 1 = 1 + i' from by omega,
      TM.run_add (M := roundDynTM M dflt W n') 1 i', hstep1]
    have hl : ∀ b ∈ List.replicate n' hz, b = hz := fun b hb => List.eq_of_mem_replicate hb
    have hlen : q'.val + 1 ≤ (List.replicate n' hz).length := by simpa using he
    have htr := transferP M dflt W n' PvsNP.SetSeg.setSegTM (fun s => StR.sg p s)
      (fun _ => True) rfl (fun s hh => by cases hh)
      (fun s γ _ h1 _ => dSg M dflt W n' p s γ (fun hh => h1 hh))
      i' ⟨PvsNP.SetSeg.StSeg.s0 q'.val, L1, hs, hz :: (List.replicate (q.val+1) ho
        ++ (List.replicate n' hz ++ (hs :: table)))⟩
      (fun k hk => ⟨trivial,
        PvsNP.SetSeg.setSeg_safe q.val q'.val L1 (List.replicate n' hz) (hs :: table) hl hlen
          k (by omega),
        PvsNP.SetSeg.setSeg_safe q.val q'.val L1 (List.replicate n' hz) (hs :: table) hl hlen
          k (by omega)⟩)
    rw [htr]
    exact fun q₀ v₀ hh => by cases hh

/-! ## 4. 第 2 段：走到分隔墙（`wR` 族） -/

theorem inv2 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (he : q'.val + 1 ≤ n') :
    ∀ i < (n' + q.val + 4) + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.wR ⟨q', g'.val, d⟩ WR.go, L1, hs,
          hz :: (List.replicate (q'.val+1) ho ++ (List.replicate (n' + q.val - q'.val) hz
            ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩).state := by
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
  intro i hi
  rw [hT]
  have htr := transferP M dflt W n' walkRTM (fun s => StR.wR p s) (fun _ => True) rfl
    (fun s hh => by cases hh) (fun s γ _ h1 _ => dWR M dflt W n' p s γ (fun hh => h1 hh))
    i ⟨WR.go, L1, hs, A ++ (hs :: table)⟩
    (fun k hk => ⟨trivial, walkR_safe L1 table A hAnb k (by rw [hAlen]; omega),
      walkR_safe L1 table A hAnb k (by rw [hAlen]; omega)⟩)
  rw [htr]
  exact fun q₀ v₀ hh => by cases hh

/-! ## 5. 第 3 段：写符号 + 挪头标（`ap` 族，三方向各一条） -/

theorem inv3_right {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W) :
    ∀ i < (2 * (cellsOf W vsL).length + 2 * W + 5) + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.ap ⟨q', g'.val, Dir.right⟩ (PvsNP.ApplyDyn.StD.scanR g'.val),
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
          cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state := by
  set p : Plan k := ⟨q', g'.val, Dir.right⟩ with hp
  set L2 : List ΓH := (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1) with hL2
  intro i hi
  have htr := transferP M dflt W n' (PvsNP.ApplyDyn.applyDynTM W) (fun s => StR.ap p s)
    (fun _ => True) rfl (fun s hh => by cases hh)
    (fun s γ _ h1 _ => dAp M dflt W n' p s γ (fun hh => h1 hh))
    i ⟨PvsNP.ApplyDyn.StD.scanR g'.val, L2, hs,
      cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    (fun k hk => ⟨trivial,
      PvsNP.ApplyDyn.applyDyn_safe_right W g'.val v.val u vsL vsR L2 rest hW hWg hv k (by omega),
      PvsNP.ApplyDyn.applyDyn_safe_right W g'.val v.val u vsL vsR L2 rest hW hWg hv k (by omega)⟩)
  rw [htr]
  exact fun q₀ v₀ hh => by cases hh

theorem inv3_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W) :
    ∀ i < (2 * (cellsOf W vsL).length + 2 * W + 4) + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.ap ⟨q', g'.val, Dir.stay⟩ (PvsNP.ApplyDyn.StD.scanS g'.val),
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
          cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state := by
  set p : Plan k := ⟨q', g'.val, Dir.stay⟩ with hp
  set L2 : List ΓH := (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1) with hL2
  intro i hi
  have htr := transferP M dflt W n' (PvsNP.ApplyDyn.applyDynTM W) (fun s => StR.ap p s)
    (fun _ => True) rfl (fun s hh => by cases hh)
    (fun s γ _ h1 _ => dAp M dflt W n' p s γ (fun hh => h1 hh))
    i ⟨PvsNP.ApplyDyn.StD.scanS g'.val, L2, hs,
      cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    (fun k hk => ⟨trivial,
      PvsNP.ApplyDyn.applyDyn_safe_stay W g'.val v.val u vsL vsR L2 rest hW hWg hv k (by omega),
      PvsNP.ApplyDyn.applyDyn_safe_stay W g'.val v.val u vsL vsR L2 rest hW hWg hv k (by omega)⟩)
  rw [htr]
  exact fun q₀ v₀ hh => by cases hh

theorem inv3_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL' vsR : List ℕ) (rest : List ΓH) (u w : ℕ)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    ∀ i < (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4) + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.ap ⟨q', g'.val, Dir.left⟩ (PvsNP.ApplyDyn.StD.scanL g'.val),
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
          cellsOf W (vsL' ++ [w]) ++ headcell W v.val ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩).state := by
  set p : Plan k := ⟨q', g'.val, Dir.left⟩ with hp
  set L2 : List ΓH := (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1) with hL2
  intro i hi
  have htr := transferP M dflt W n' (PvsNP.ApplyDyn.applyDynTM W) (fun s => StR.ap p s)
    (fun _ => True) rfl (fun s hh => by cases hh)
    (fun s γ _ h1 _ => dAp M dflt W n' p s γ (fun hh => h1 hh))
    i ⟨PvsNP.ApplyDyn.StD.scanL g'.val, L2, hs,
      cellsOf W (vsL' ++ [w]) ++ headcell W v.val ++ cell W u
        ++ cellsOf W vsR ++ hm :: rest⟩
    (fun k hk => ⟨trivial,
      PvsNP.ApplyDyn.applyDyn_safe_left W g'.val v.val u w vsL' vsR L2 rest
        hW hWg hv hw hne0 k (by omega),
      PvsNP.ApplyDyn.applyDyn_safe_left W g'.val v.val u w vsL' vsR L2 rest
        hW hWg hv hw hne0 k (by omega)⟩)
  rw [htr]
  exact fun q₀ v₀ hh => by cases hh

/-! ## 6. 第 4 段：走回墙（`wL` 族） -/

theorem inv4 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ) (tableR : List ΓH)
    (he : q'.val + 1 ≤ n') :
    ∀ i < (n' + q.val + 4) + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.wL ⟨q', g'.val, d⟩ WL.go,
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs, tableR⟩).state := by
  set p : Plan k := ⟨q', g'.val, d⟩ with hp
  set A : List ΓH := segA q'.val (n' + q.val - q'.val) with hA
  have hAlen : A.length = n' + q.val + 2 := by
    rw [hA, segA_length]
    have : q'.val ≤ n' + q.val := by omega
    omega
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  have hAnbR : hs ∉ A.reverse := fun h => hAnb (List.mem_reverse.mp h)
  intro i hi
  have htr := transferP M dflt W n' walkLTM (fun s => StR.wL p s) (fun _ => True) rfl
    (fun s hh => by cases hh) (fun s γ _ h1 _ => dWL M dflt W n' p s γ (fun hh => h1 hh))
    i ⟨WL.go, A.reverse ++ (hs :: L1), hs, tableR⟩
    (fun k hk => ⟨trivial, walkL_safe L1 tableR A.reverse hAnbR k
        (by rw [List.length_reverse, hAlen]; omega),
      walkL_safe L1 tableR A.reverse hAnbR k
        (by rw [List.length_reverse, hAlen]; omega)⟩)
  rw [htr]
  exact fun q₀ v₀ hh => by cases hh

/-! ## 7. 第 5 段：解码（`dc` 族，出口是 `entry`） -/

theorem inv5 {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vL vsR : List ℕ) (rest : List ΓH) (vV : ℕ)
    (he : q'.val + 1 ≤ n') (hV : vV + 2 ≤ W) :
    ∀ i < 2 * (n' + q.val + 2) + 2 * (cellsOf W vL).length + 2 * vV + 10 + 1,
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.dc ⟨q', g'.val, d⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
          segA q'.val (n' + q.val - q'.val)
            ++ (hs :: (cellsOf W vL ++ headcell W vV ++ cellsOf W vsR ++ hm :: rest))⟩).state := by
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
  have hδdc : ∀ (s : PvsNP.DecodeSymW.StW ⊕ ℕ) (γ : ΓH),
      (∃ s' : PvsNP.DecodeSymW.StW, s = Sum.inl s') →
      s ≠ (decOutTM W).accept → s ≠ (decOutTM W).reject →
      (roundDynTM M dflt W n').δ (φDc dflt p s) γ
        = (φDc dflt p ((decOutTM W).δ s γ).1, ((decOutTM W).δ s γ).2.1,
            ((decOutTM W).δ s γ).2.2) := by
    rintro s γ ⟨s', rfl⟩ _ _
    exact dDcInl M dflt W n' p s' γ
  intro i hi
  have htr := transferP M dflt W n' (decOutTM W) (φDc dflt p)
    (fun s : PvsNP.DecodeSymW.StW ⊕ ℕ => ∃ s' : PvsNP.DecodeSymW.StW, s = Sum.inl s')
    rfl (fun s => φDc_ne_halt dflt p s) hδdc i
    ⟨trackf PvsNP.DecodeSymW.StW.s0, L1, hs, A ++ (hs :: tableR)⟩
    (fun k hk => hstep k (by omega))
  have hc : (⟨StR.dc ⟨q', g'.val, d⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
      A ++ (hs :: tableR)⟩ : Cfg (StR k K) ΓH)
      = ⟨φDc dflt p (trackf PvsNP.DecodeSymW.StW.s0), L1, hs, A ++ (hs :: tableR)⟩ := rfl
  rw [hc, htr]
  exact fun q₀ v₀ hh => by cases hh

/-! ## 7. 整轮不变式：五段拼起来 -/

theorem noHaltEntry_round {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K) (d : Dir)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', d)) (he : q'.val + 1 ≤ n')
    (T3 : ℕ) (tableR : List ΓH) (T5 : ℕ)
    (hT3 : (roundDynTM M dflt W n').run T3
        ⟨StR.ap ⟨q', g'.val, d⟩ (entryOf ⟨q', g'.val, d⟩),
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
          cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨StR.wL ⟨q', g'.val, d⟩ WL.go,
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs, tableR⟩)
    (hT4 : (roundDynTM M dflt W n').run ((n' + q.val + 4) + 1)
        ⟨StR.wL ⟨q', g'.val, d⟩ WL.go,
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs, tableR⟩
      = ⟨StR.dc ⟨q', g'.val, d⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
          segA q'.val (n' + q.val - q'.val) ++ (hs :: tableR)⟩)
    (hp3 : ∀ i < T3, NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.ap ⟨q', g'.val, d⟩ (entryOf ⟨q', g'.val, d⟩),
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs,
          cellsOf W vsL ++ headcell W v.val ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state)
    (hp4 : ∀ i < (n' + q.val + 4) + 1, NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.wL ⟨q', g'.val, d⟩ WL.go,
          (segA q'.val (n' + q.val - q'.val)).reverse ++ (hs :: L1), hs, tableR⟩).state)
    (hp5 : ∀ i < T5, NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.dc ⟨q', g'.val, d⟩ (Sum.inl PvsNP.DecodeSymW.StW.s0), L1, hs,
          segA q'.val (n' + q.val - q'.val) ++ (hs :: tableR)⟩).state) :
    ∀ i < ((1 + (2*q.val + 2*q'.val + 14) + 1)
        + (((n' + q.val + 4) + 1)
          + (T3 + (((n' + q.val + 4) + 1) + T5)))),
      NotHaltEntry M ((roundDynTM M dflt W n').run i
        ⟨StR.entry q v, L1, hs,
          hz :: (List.replicate (q.val+1) ho ++ (List.replicate n' hz
            ++ (hs :: (cellsOf W vsL ++ headcell W v.val ++ cell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩).state := by
  intro i hi
  rcases Nat.lt_or_ge i (1 + (2*q.val + 2*q'.val + 14) + 1) with h | h
  · exact inv1 M dflt W n' q v q' g' d L1 vsL vsR rest u hq1 hq2 hd he i h
  · rcases Nat.lt_or_ge i ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1))
      with h2 | h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = (1 + (2*q.val + 2*q'.val + 14) + 1) + j :=
        ⟨i - (1 + (2*q.val + 2*q'.val + 14) + 1), by omega⟩
      rw [TM.run_add (M := roundDynTM M dflt W n')
          (1 + (2*q.val + 2*q'.val + 14) + 1) j,
        phase1 M dflt W n' q v q' g' d L1 vsL vsR rest u hd he]
      exact inv2 M dflt W n' q v q' g' d L1 vsL vsR rest u he j (by omega)
    · rcases Nat.lt_or_ge i ((1 + (2*q.val + 2*q'.val + 14) + 1)
          + ((n' + q.val + 4) + 1) + T3) with h3r | h3r
      · obtain ⟨j, rfl⟩ : ∃ j, i = ((1 + (2*q.val + 2*q'.val + 14) + 1)
            + ((n' + q.val + 4) + 1)) + j :=
          ⟨i - ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1)), by omega⟩
        rw [TM.run_add (M := roundDynTM M dflt W n')
            ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1)) j,
          TM.run_add (M := roundDynTM M dflt W n') (1 + (2*q.val + 2*q'.val + 14) + 1)
            ((n' + q.val + 4) + 1),
          phase1 M dflt W n' q v q' g' d L1 vsL vsR rest u hd he,
          phase2 M dflt W n' q v q' g' d L1 vsL vsR rest u he]
        exact hp3 j (by omega)
      · rcases Nat.lt_or_ge i ((1 + (2*q.val + 2*q'.val + 14) + 1)
            + ((n' + q.val + 4) + 1) + T3 + ((n' + q.val + 4) + 1)) with h4r | h4r
        · obtain ⟨j, rfl⟩ : ∃ j, i = ((1 + (2*q.val + 2*q'.val + 14) + 1)
              + ((n' + q.val + 4) + 1) + T3) + j :=
            ⟨i - ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1) + T3),
              by omega⟩
          rw [TM.run_add (M := roundDynTM M dflt W n')
              ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1) + T3) j,
            TM.run_add (M := roundDynTM M dflt W n')
              ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1)) T3,
            TM.run_add (M := roundDynTM M dflt W n') (1 + (2*q.val + 2*q'.val + 14) + 1)
              ((n' + q.val + 4) + 1),
            phase1 M dflt W n' q v q' g' d L1 vsL vsR rest u hd he,
            phase2 M dflt W n' q v q' g' d L1 vsL vsR rest u he, hT3]
          exact hp4 j (by omega)
        · obtain ⟨j, rfl⟩ : ∃ j, i = ((1 + (2*q.val + 2*q'.val + 14) + 1)
              + ((n' + q.val + 4) + 1) + T3 + ((n' + q.val + 4) + 1)) + j :=
            ⟨i - ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1) + T3
              + ((n' + q.val + 4) + 1)), by omega⟩
          rw [TM.run_add (M := roundDynTM M dflt W n')
              ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1) + T3
                + ((n' + q.val + 4) + 1)) j,
            TM.run_add (M := roundDynTM M dflt W n')
              ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1) + T3)
              ((n' + q.val + 4) + 1),
            TM.run_add (M := roundDynTM M dflt W n')
              ((1 + (2*q.val + 2*q'.val + 14) + 1) + ((n' + q.val + 4) + 1)) T3,
            TM.run_add (M := roundDynTM M dflt W n') (1 + (2*q.val + 2*q'.val + 14) + 1)
              ((n' + q.val + 4) + 1),
            phase1 M dflt W n' q v q' g' d L1 vsL vsR rest u hd he,
            phase2 M dflt W n' q v q' g' d L1 vsL vsR rest u he, hT3, hT4]
          exact hp5 j (by omega)

/-! ## 8. 主规格（`right`） -/

theorem stepDyn_run_right {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', Dir.right)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    (stepDynTM M dflt W n').run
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
  rw [run_transfer' M dflt W n' _ _ hnh]
  exact roundDyn_run M dflt W n' q v q' g' L1 vsL vsR rest u hd huK hW hWg hv hu he

/-! ## 9. 主规格（`stay` / `left`） -/

theorem stepDyn_run_stay {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL vsR : List ℕ) (rest : List ΓH) (u : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', Dir.stay)) (huK : u < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (he : q'.val + 1 ≤ n') :
    (stepDynTM M dflt W n').run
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
  rw [run_transfer' M dflt W n' _ _ hnh]
  exact roundDyn_run_stay M dflt W n' q v q' g' L1 vsL vsR rest u hd huK hW hWg hv hu he

theorem stepDyn_run_left {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (q' : Fin k) (g' : Fin K)
    (L1 : List ΓH) (vsL' vsR : List ℕ) (rest : List ΓH) (u w : ℕ)
    (hq1 : q ≠ M.accept) (hq2 : q ≠ M.reject)
    (hd : M.δ q v = (q', g', Dir.left)) (huK : u < K) (hwK : w < K)
    (hW : 2 ≤ W) (hWg : g'.val + 3 ≤ W) (hv : v.val + 2 ≤ W)
    (hu : u + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) (he : q'.val + 1 ≤ n') :
    (stepDynTM M dflt W n').run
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
  rw [run_transfer' M dflt W n' _ _ hnh]
  exact roundDyn_run_left M dflt W n' q v q' g' L1 vsL' vsR rest u w hd huK hwK hW hWg hv hu hw hne0 he

/-! ## 10. 实测（`k = K = 2`、`W = 4`、`n' = 2`） -/

/-- 玩具被仿真机：读什么都做 `(1, 0, right)`（`accept = reject = 1`）。 -/
def demoM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (1, 0, Dir.right)

/-- `decide` 实测（停机）：`entry 1 0`（`1 = accept`）一步到 `.halt`，带子原样。 -/
example :
    (stepDynTM demoM 0 4 2).run 1
      ⟨StR.entry 1 0, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩
    = ⟨StR.halt, [], hs,
        hz :: (List.replicate 1 ho ++ (List.replicate 2 hz
          ++ (hs :: ([] ++ headcell 4 0 ++ cell 4 0 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 100000 in
  decide

/-- `decide` 实测（走一轮）：`entry 0 0` 跑完一轮回到 `entry 1 0`，带子按规格改写。 -/
example :
    (stepDynTM demoM 0 4 2).run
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

end StepDyn
end PvsNP

#print axioms PvsNP.StepDyn.stepDyn_run_halt
#print axioms PvsNP.StepDyn.stepDyn_run_right
#print axioms PvsNP.StepDyn.stepDyn_run_stay
#print axioms PvsNP.StepDyn.stepDyn_run_left
