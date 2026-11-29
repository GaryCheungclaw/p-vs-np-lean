import PvsNP.UniformStepFetch
import PvsNP.StepHSafe

/-!
# P33 C5：读表相位的闸门 + 整步不停机（`NOTES_P31_RUNTIME_FETCH` §7 的缺口 2、3）

起点 `126bafb`（`UniformStepFetch` / `UniformStepAlign` 全绿）。本文件只**新增**，
不改任何已存在的 `.lean`（`UniformStepFetch.lean` 一个字没动）。

## 交付

1. `skipMul_noHalt_gen`：`skipMulTM` 从 `⟨1, cntRev … ++ (hctr :: L0), hz, segsH …⟩`
   起在 `cntSteps + skipSteps` 步之内一步不进停机态 `0`——**左带尾巴 `L0` 任意**
   （`StepHSafe.skipMul_noHalt` 要求尾巴里有 `hs` 哨兵，本文件把这条限制去掉，
   用的是同一个手法：`TM.not_halted_run_le` + 停前一态 = `2`）。
2. `fetchPhase_noHalt`：**`fetch3HTM`（= `skipMulTM.seq read3TM`）整段闸门**：
   `cntSteps + skipSteps + 1 + ((q'+1)+(g'+1)+(dcode+1))` 步内状态恒 `≠ fetchHalt`。
   这正是 `stepFetch_run_*` 的 `hg` 前提（`fetchHalt = fetch3HTM.accept = accept`）。
3. `stepFetch_run_right_clean` / `_stay_clean` / `_left_clean`：把
   `stepFetch_run_*` 的 `hg` 前提**删掉**（变成 `fetchPhase_noHalt` 的实例），
   只剩 `h1`（读表段跑完落在执行半边入口带形上）这一条显式前提。
4. `stepFetch_noHalt_right` / `_stay` / `_left`：**整步不停机**（缺口 3）
   ——读表相位闸门 + 换相 1 步 + `stepRTM_noHalt_*`，步数用 `stepsSStReal`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace FetchPhaseNoHalt

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch
open PvsNP.SkipDyn (hctr)
open PvsNP.PrepSeqH (NoHaltG)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 1. `skipMul` 闸门（左带尾巴任意） -/

/-- **`skipMul` 全程不停机**（`∀ i < t`）：左带尾巴 `L0` 任意。
手法与 `StepHSafe.skipMul_noHalt` 相同：算出「停前一步」的状态是 `2 ≠ 0`。 -/
theorem skipMul_noHalt_gen (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c : ℕ) (L0 : List ΓH) (rest : List ΓH) :
    ∀ i < PvsNP.SkipMul.cntSteps q m g
        + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))),
      (PvsNP.SkipMul.skipMulTM.run i
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest⟩).state ≠ 0 := by
  have hpre' : pre ≠ [] := by
    rintro rfl
    rw [List.length_nil] at hpre
    omega
  obtain ⟨vs, v, hv⟩ : ∃ vs v, pre = vs ++ [v] := by
    rcases List.eq_nil_or_concat pre with h | ⟨l, a, h⟩
    · exact absurd h hpre'
    · rw [List.concat_eq_append] at h
      exact ⟨l, a, h⟩
  have htake : pre.take (3 * (q * m + g)) = pre := by
    rw [hpre, List.take_length]
  have hSpos : 1 ≤ PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) := by
    rw [htake, hv]
    simp only [PvsNP.SkipTM.skipSteps, List.sum_append, List.length_append, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    omega
  have hT : PvsNP.SkipMul.cntSteps q m g
      + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1
      = ((PvsNP.SkipMul.cntRev q m g).length + 1)
        + (1 + (((PvsNP.SkipMul.cntRev q m g).length + 1)
          + (PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1))) := by
    have hsub : PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1 + 1
        = PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) :=
      Nat.sub_add_cancel hSpos
    simp only [PvsNP.SkipMul.cntSteps]
    omega
  have hprev : ¬ PvsNP.SkipMul.skipMulTM.halted
      (PvsNP.SkipMul.skipMulTM.run
        (PvsNP.SkipMul.cntSteps q m g
          + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1)
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest⟩) := by
    have hst : (PvsNP.SkipMul.skipMulTM.run
        (PvsNP.SkipMul.cntSteps q m g
          + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) - 1)
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest⟩).state = 2 := by
      have hCount : PvsNP.SkipMul.skipMulTM.run
          ((PvsNP.SkipMul.cntRev q m g).length + 1)
          ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
            PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest⟩
          = ⟨2 * (3 * (q * m + g)) + 1, L0, hctr,
              List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
                ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)⟩ :=
        PvsNP.SkipMul.countRun q m g L0 (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)
      have hTurn : PvsNP.SkipMul.skipMulTM.run 1
          ⟨2 * (3 * (q * m + g)) + 1, L0, hctr,
            List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
              ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)⟩
          = ⟨2 * (3 * (q * m + g)), hctr :: L0, hx,
              List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1 - 1) hx
                ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)⟩ :=
        PvsNP.SkipMul.turnRun (3 * (q * m + g))
          ((PvsNP.SkipMul.cntRev q m g).length + 1) (by omega) (by omega) L0
          (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)
      have hSub : (PvsNP.SkipMul.cntRev q m g).length + 1 - 1
          = (PvsNP.SkipMul.cntRev q m g).length := by omega
      have hCross : PvsNP.SkipMul.skipMulTM.run
          ((PvsNP.SkipMul.cntRev q m g).length + 1)
          ⟨2 * (3 * (q * m + g)), hctr :: L0, hx,
            List.replicate ((PvsNP.SkipMul.cntRev q m g).length) hx
              ++ (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)⟩
          = cfH (2 * (3 * (q * m + g)))
              (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
                ++ (hctr :: L0))
              (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest) :=
        PvsNP.SkipMul.crossGen (3 * (q * m + g)) (by omega)
          ((PvsNP.SkipMul.cntRev q m g).length) (hctr :: L0)
          (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest)
      have hPrev : (PvsNP.SkipMul.skipMulTM.run
          (PvsNP.SkipTM.skipSteps (vs ++ [v]) - 1)
          (cfH (2 * (vs ++ [v]).length)
            (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
              ++ (hctr :: L0))
            (PvsNP.SkipMul.segsH (vs ++ [v])
              ++ (PvsNP.SkipMul.segsH ([a, b, c]) ++ rest)))).state = 2 :=
        StepHSafe.skipMul_prev_state vs v
          (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx
            ++ (hctr :: L0))
          (PvsNP.SkipMul.segsH ([a, b, c]) ++ rest)
      rw [hT,
        TM.run_add (M := PvsNP.SkipMul.skipMulTM),
        TM.run_add (M := PvsNP.SkipMul.skipMulTM),
        hCount, hTurn, hSub,
        TM.run_add (M := PvsNP.SkipMul.skipMulTM)
          ((PvsNP.SkipMul.cntRev q m g).length + 1),
        hCross,
        show PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ rest
            = PvsNP.SkipMul.segsH pre
              ++ (PvsNP.SkipMul.segsH ([a, b, c]) ++ rest) from by
          rw [PvsNP.SkipMul.segsH_append, List.append_assoc],
        show 2 * (3 * (q * m + g)) = 2 * pre.length from by rw [hpre],
        htake, hv, hPrev]
    intro hh
    rcases hh with h | h
    · rw [hst, PvsNP.SkipMul.skipMulTM_accept] at h
      omega
    · rw [hst, PvsNP.SkipMul.skipMulTM_reject] at h
      omega
  intro i hi
  set s := PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) with hdef
  have hle : i ≤ PvsNP.SkipMul.cntSteps q m g + s - 1 := Nat.le_sub_one_of_lt hi
  exact fun h => TM.not_halted_run_le PvsNP.SkipMul.skipMulTM hle hprev (Or.inl h)

/-! ## 2. 读表相位闸门：`fetch3HTM` 整段不停机 -/

theorem fetch3HTM_accept_eq :
    PvsNP.Fetch3H.fetch3HTM.accept = fetchHalt := rfl

theorem fetch3HTM_reject_eq :
    PvsNP.Fetch3H.fetch3HTM.reject = fetchHalt := rfl

/-- **`fetch3HTM` 整段闸门**：从
`⟨1, cntRev … ++ (hctr :: L0), hz, segsH (pre ++ [q',g',dcode]) ++ rest⟩` 起
`cntSteps + skipSteps + 1 + ((q'+1)+(g'+1)+(dcode+1))` 步内状态恒 `≠ fetchHalt`
（`fetchHalt` 同时是接受态与拒绝态）。这就是 `stepFetch_run_*` 的 `hg` 前提。 -/
theorem fetchPhase_noHalt (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (q' g' dcode : ℕ) :
    ∀ t < PvsNP.SkipMul.cntSteps q m g
        + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) + 1
        + ((q' + 1) + (g' + 1) + (dcode + 1)),
      (PvsNP.Fetch3H.fetch3HTM.run t
        ⟨Sum.inl (1 : ℕ), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩).state ≠ fetchHalt := by
  set Ls : List ΓH := (PvsNP.SkipMul.segsH pre).reverse
      ++ (List.replicate ((PvsNP.SkipMul.cntRev q m g).length + 1) hx ++ (hctr :: L0))
    with hLs
  set N := PvsNP.SkipMul.cntSteps q m g
      + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) + 1
      + ((q' + 1) + (g' + 1) + (dcode + 1)) with hdef
  set tS := PvsNP.SkipMul.cntSteps q m g
      + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) with hSdef
  set R := (q' + 1) + (g' + 1) + (dcode + 1) with hRdef
  have htake0 : pre.take (3 * (q * m + g)) = pre := by rw [hpre, List.take_length]
  -- 跳表段出口：`skipMul` 停在状态 `0`
  set c' : Cfg ℕ ΓH := cfH 0 Ls (PvsNP.Read3TM.hwEntry q' g' dcode ++ rest) with hc'
  have hlen : 3 * (q * m + g) ≤ (pre ++ [q', g', dcode]).length := by
    rw [List.length_append, hpre]
    simp
  have htake : (pre ++ [q', g', dcode]).take (3 * (q * m + g)) = pre := by
    rw [hpre, List.take_append, List.take_length, Nat.sub_self, List.take_zero,
      List.append_nil]
  have hdrop : (pre ++ [q', g', dcode]).drop (3 * (q * m + g)) = [q', g', dcode] := by
    rw [hpre]
    exact PvsNP.Fetch3H.drop_pre_three pre q' g' dcode
  have hCfg : PvsNP.SkipMul.skipMulTM.run tS
      ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩ = c' := by
    have h := PvsNP.SkipMul.skipMulTM_run q m g hk (pre ++ [q', g', dcode]) hlen L0 rest
    rw [htake, hdrop, PvsNP.Fetch3H.segsH_three] at h
    rw [hSdef, htake0, hc', hLs]
    exact h
  -- 跳表段闸门
  have hM : ∀ i < tS,
      (PvsNP.SkipMul.skipMulTM.run i
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩).state
        ≠ PvsNP.SkipMul.skipMulTM.accept ∧
      (PvsNP.SkipMul.skipMulTM.run i
        ⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩).state
        ≠ PvsNP.SkipMul.skipMulTM.reject := by
    intro i hi
    have h := skipMul_noHalt_gen q m g hk pre hpre q' g' dcode L0 rest i (hSdef ▸ hi)
    exact ⟨h, h⟩
  -- 读三块段闸门（整段 `R` 步）
  have hRge : 1 ≤ R := by
    simp only [hRdef]
    omega
  have hR1 : R - 1 < R := by omega
  have hEta : (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩ : Cfg ℕ ΓH)
      = cfH 0 Ls (PvsNP.Read3TM.hwEntry q' g' dcode ++ rest) := by
    rw [hc', StepHSafe.cfH_left]
    exact StepHSafe.cfH_eta' 0 Ls _
  have hLast : ∀ i < R,
      (PvsNP.Read3TM.read3TM.run i
        (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩ : Cfg ℕ ΓH)).state
        ≠ 3 := by
    intro i hi
    rw [hEta]
    exact StepHSafe.read3_noHalt q' g' dcode Ls rest i hi
  have hN : ∀ i < R - 1,
      (PvsNP.Read3TM.read3TM.run i
        (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩ : Cfg ℕ ΓH)).state
        ≠ PvsNP.Read3TM.read3TM.accept ∧
      (PvsNP.Read3TM.read3TM.run i
        (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩ : Cfg ℕ ΓH)).state
        ≠ PvsNP.Read3TM.read3TM.reject := by
    intro i hi
    have hi' : i < R := by omega
    exact ⟨hLast i hi', hLast i hi'⟩
  -- 停前一步：`N - 1 = tS + 1 + (R - 1)`
  have hN1 : N - 1 = tS + 1 + (R - 1) := by
    simp only [hdef, hSdef, hRdef]
    omega
  have hrun : PvsNP.Fetch3H.fetch3HTM.run (N - 1)
      (⟨Sum.inl (1 : ℕ), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
      = ⟨Sum.inr (PvsNP.Read3TM.read3TM.run (R - 1)
          (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩
            : Cfg ℕ ΓH)).state,
          (PvsNP.Read3TM.read3TM.run (R - 1)
            (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩
              : Cfg ℕ ΓH)).left,
          (PvsNP.Read3TM.read3TM.run (R - 1)
            (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩
              : Cfg ℕ ΓH)).head,
          (PvsNP.Read3TM.read3TM.run (R - 1)
            (⟨PvsNP.Read3TM.read3TM.start, c'.left, c'.head, c'.right⟩
              : Cfg ℕ ΓH)).right⟩ := by
    rw [hN1]
    exact TM.seq_run_accept_from' (M := PvsNP.SkipMul.skipMulTM)
      (N := PvsNP.Read3TM.read3TM)
      (c := (⟨1, PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩ : Cfg ℕ ΓH))
      (c' := c') rfl hCfg hM (by rw [hc', StepHSafe.cfH_state, PvsNP.SkipMul.skipMulTM_accept]) (R - 1) hN
  -- 停前一步没停
  have hNotHalt : ¬ PvsNP.Fetch3H.fetch3HTM.halted
      (PvsNP.Fetch3H.fetch3HTM.run (N - 1)
        (⟨Sum.inl (1 : ℕ), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [q', g', dcode]) ++ rest⟩ : Cfg (ℕ ⊕ ℕ) ΓH)) := by
    intro hh
    rcases hh with h | h
    · rw [hrun, fetch3HTM_accept_eq] at h
      exact hLast (R - 1) hR1 (by injection h)
    · rw [hrun, fetch3HTM_reject_eq] at h
      exact hLast (R - 1) hR1 (by injection h)
  intro t ht
  have hle : t ≤ N - 1 := by omega
  have hnh := TM.not_halted_run_le PvsNP.Fetch3H.fetch3HTM hle hNotHalt
  intro hstate
  exact hnh (Or.inl (by rw [fetch3HTM_accept_eq]; exact hstate))


/-! ## 3. `stepFetch_run_*`：`hg` 前提删掉（换成 `fetchPhase_noHalt`） -/

/-- 读表段步数（`cntSteps + skipSteps + 1 + 读三块`）。 -/
abbrev fetchSteps (q m g : ℕ) (pre : List ℕ) (qf gf df : ℕ) : ℕ :=
  PvsNP.SkipMul.cntSteps q m g
    + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))) + 1
    + ((qf + 1) + (gf + 1) + (df + 1))

/-- 读表段入口格局。 -/
abbrev fetchIn (q m g : ℕ) (L0 : List ΓH) (pre : List ℕ) (qf gf df : ℕ)
    (rest0 : List ΓH) : Cfg (ℕ ⊕ ℕ) ΓH :=
  ⟨Sum.inl (1 : ℕ), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
    PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩

/-- 读表段闸门（`fetchIn` 形状的 `hg`）。 -/
theorem fetchIn_noHalt (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ) :
    ∀ t < fetchSteps q m g pre qf gf df,
      (PvsNP.Fetch3H.fetch3HTM.run t (fetchIn q m g L0 pre qf gf df rest0)).state
        ≠ fetchHalt :=
  fetchPhase_noHalt q m g hk pre hpre L0 rest0 qf gf df

/-- **整步（`d = right`）· 只剩 `h1`**：`hg` 已由 `fetchPhase_noHalt` 补上。 -/
theorem stepFetch_run_right_clean (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.right rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ qe) :
    stepFetchTM.run (fetchSteps q m g pre qf gf df + 1
        + (stepsPS W g' qe v u vsL vsR + 1 + stepsSSt qs qe))
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr (Sum.inr SSt.done), exitL n qs qe, hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.right rest⟩ := by
  refine stepFetch_run_right (fetchSteps q m g pre qf gf df)
    (fetchIn q m g L0 pre qf gf df rest0) n qs qe W g' v u vsL vsR rest ?_ h1
    hn hW hWg hv hg1 hq1
  intro t ht
  exact fetchIn_noHalt q m g hk pre hpre L0 rest0 qf gf df t ht

/-- **整步（`d = stay`）· 只剩 `h1`**。 -/
theorem stepFetch_run_stay_clean (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.stay rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ qe) :
    stepFetchTM.run (fetchSteps q m g pre qf gf df + 1
        + (stepsPSD W g' qe v u vsL vsR + 1 + stepsSSt qs qe))
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr (Sum.inr SSt.done), exitL n qs qe, hs,
          rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.stay rest⟩ := by
  refine stepFetch_run_stay (fetchSteps q m g pre qf gf df)
    (fetchIn q m g L0 pre qf gf df rest0) n qs qe W g' v u vsL vsR rest ?_ h1
    hn hW hWg hv hg1 hq1
  intro t ht
  exact fetchIn_noHalt q m g hk pre hpre L0 rest0 qf gf df t ht

/-- **整步（`d = left`）· 只剩 `h1`**。 -/
theorem stepFetch_run_left_clean (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs,
          rtCellsIn W v u (vsL' ++ [w]) vsR
            ++ hm :: hw :: regionRight W g' qe Dir.left rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) (hg1 : 1 ≤ g') (hq1 : 1 ≤ qe) :
    stepFetchTM.run (fetchSteps q m g pre qf gf df + 1
        + (stepsPSL W g' qe v u w vsL' vsR + 1 + stepsSSt qs qe))
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr (Sum.inr SSt.done), exitL n qs qe, hs,
          rtPayloadLeft W g' u w vsL' vsR
            ++ hm :: hw :: regionRight W g' qe Dir.left rest⟩ := by
  refine stepFetch_run_left (fetchSteps q m g pre qf gf df)
    (fetchIn q m g L0 pre qf gf df rest0) n qs qe W g' v u w vsL' vsR rest ?_ h1
    hn hW hWg hv hvw hne0 hg1 hq1
  intro t ht
  exact fetchIn_noHalt q m g hk pre hpre L0 rest0 qf gf df t ht


/-! ## 4. 缺口 3：整步不停机 -/

/-- 读表相位 + 换相一步（三向共用）：这一段跑完落在 `⟨inr stepRTM.start, entryL, hs⟩`。 -/
theorem fetchPhase_step (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe : ℕ) (pl tl : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs, pl ++ hm :: hw :: tl⟩) :
    NoHaltG stepFetchTM
        (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
          PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
          : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
        (fetchSteps q m g pre qf gf df + 1)
      ∧ stepFetchTM.run (fetchSteps q m g pre qf gf df + 1)
          (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
            PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
            : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
        = ⟨Sum.inr stepRTM.start, entryL n qs qe, hs, pl ++ hm :: hw :: tl⟩ := by
  have hg := fetchIn_noHalt q m g hk pre hpre L0 rest0 qf gf df
  have hA : NoHaltG stepFetchTM
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      (fetchSteps q m g pre qf gf df) := by
    intro j hj
    rw [run_inl_fetch j (fetchIn q m g L0 pre qf gf df rest0)
      (fun t ht => hg t (by omega))]
    rintro (e | e) <;> exact Sum.inl_ne_inr e
  have he1 : stepFetchTM.run (fetchSteps q m g pre qf gf df)
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inl fetchHalt, entryL n qs qe, hs, pl ++ hm :: hw :: tl⟩ := by
    rw [run_inl_fetch (fetchSteps q m g pre qf gf df)
      (fetchIn q m g L0 pre qf gf df rest0) hg, h1]
  constructor
  · refine NoHaltG.add hA he1 ?_
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    rintro (e | e) <;> exact Sum.inl_ne_inr e
  · rw [TM.run_add (M := stepFetchTM) (fetchSteps q m g pre qf gf df) 1, he1]
    exact UniformStepFetch.step_switch _ _ _

/-- **整步不停机（`d = right`）**：读表闸门 ▸ 换相 1 步 ▸ `stepRTM_noHalt_right`。 -/
theorem stepFetch_noHalt_right (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.right rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ qe) :
    NoHaltG stepFetchTM
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      (fetchSteps q m g pre qf gf df + 1
        + (stepsPS W g' qe v u vsL vsR + 1 + stepsSStReal qs qe)) := by
  have hfetch := fetchPhase_step q m g hk pre hpre L0 rest0 qf gf df n qs qe
    (rtCellsIn W v u vsL vsR) (regionRight W g' qe Dir.right rest) h1
  have hB : NoHaltG stepFetchTM
      ⟨Sum.inr stepRTM.start, entryL n qs qe, hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.right rest⟩
      (stepsPS W g' qe v u vsL vsR + 1 + stepsSStReal qs qe) := by
    intro j hj
    rw [run_inr_step j ⟨stepRTM.start, entryL n qs qe, hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.right rest⟩]
    have hnh := stepRTM_noHalt_right n qs qe W g' v u vsL vsR rest hn hW hWg hv hg1 hq1 j hj
    rintro (e | e)
    · exact hnh (Or.inl (by injection e))
    · exact hnh (Or.inr (by injection e))
  exact NoHaltG.add hfetch.1 hfetch.2 hB

/-- **整步不停机（`d = stay`）**。 -/
theorem stepFetch_noHalt_stay (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.stay rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ qe) :
    NoHaltG stepFetchTM
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      (fetchSteps q m g pre qf gf df + 1
        + (stepsPSD W g' qe v u vsL vsR + 1 + stepsSStReal qs qe)) := by
  have hfetch := fetchPhase_step q m g hk pre hpre L0 rest0 qf gf df n qs qe
    (rtCellsIn W v u vsL vsR) (regionRight W g' qe Dir.stay rest) h1
  have hB : NoHaltG stepFetchTM
      ⟨Sum.inr stepRTM.start, entryL n qs qe, hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.stay rest⟩
      (stepsPSD W g' qe v u vsL vsR + 1 + stepsSStReal qs qe) := by
    intro j hj
    rw [run_inr_step j ⟨stepRTM.start, entryL n qs qe, hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' qe Dir.stay rest⟩]
    have hnh := stepRTM_noHalt_stay n qs qe W g' v u vsL vsR rest hn hW hWg hv hg1 hq1 j hj
    rintro (e | e)
    · exact hnh (Or.inl (by injection e))
    · exact hnh (Or.inr (by injection e))
  exact NoHaltG.add hfetch.1 hfetch.2 hB

/-- **整步不停机（`d = left`）**。 -/
theorem stepFetch_noHalt_left (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest0 : List ΓH) (qf gf df : ℕ)
    (n qs qe W g' v u w : ℕ) (vsL' vsR : List ℕ) (rest : List ΓH)
    (h1 : PvsNP.Fetch3H.fetch3HTM.run (fetchSteps q m g pre qf gf df)
        (fetchIn q m g L0 pre qf gf df rest0)
      = ⟨fetchHalt, entryL n qs qe, hs,
          rtCellsIn W v u (vsL' ++ [w]) vsR
            ++ hm :: hw :: regionRight W g' qe Dir.left rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) (hg1 : 1 ≤ g') (hq1 : 1 ≤ qe) :
    NoHaltG stepFetchTM
      (⟨Sum.inl (Sum.inl (1 : ℕ)), PvsNP.SkipMul.cntRev q m g ++ (hctr :: L0), hz,
        PvsNP.SkipMul.segsH (pre ++ [qf, gf, df]) ++ rest0⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      (fetchSteps q m g pre qf gf df + 1
        + (stepsPSL W g' qe v u w vsL' vsR + 1 + stepsSStReal qs qe)) := by
  have hfetch := fetchPhase_step q m g hk pre hpre L0 rest0 qf gf df n qs qe
    (rtCellsIn W v u (vsL' ++ [w]) vsR) (regionRight W g' qe Dir.left rest) h1
  have hB : NoHaltG stepFetchTM
      ⟨Sum.inr stepRTM.start, entryL n qs qe, hs,
        rtCellsIn W v u (vsL' ++ [w]) vsR
          ++ hm :: hw :: regionRight W g' qe Dir.left rest⟩
      (stepsPSL W g' qe v u w vsL' vsR + 1 + stepsSStReal qs qe) := by
    intro j hj
    rw [run_inr_step j ⟨stepRTM.start, entryL n qs qe, hs,
      rtCellsIn W v u (vsL' ++ [w]) vsR
        ++ hm :: hw :: regionRight W g' qe Dir.left rest⟩]
    have hnh := stepRTM_noHalt_left n qs qe W g' v u w vsL' vsR rest hn hW hWg hv hvw hne0
      hg1 hq1 j hj
    rintro (e | e)
    · exact hnh (Or.inl (by injection e))
    · exact hnh (Or.inr (by injection e))
  exact NoHaltG.add hfetch.1 hfetch.2 hB

/-! ## 5. 审计 -/

#print axioms PvsNP.FetchPhaseNoHalt.skipMul_noHalt_gen
#print axioms PvsNP.FetchPhaseNoHalt.fetchPhase_noHalt
#print axioms PvsNP.FetchPhaseNoHalt.stepFetch_run_right_clean
#print axioms PvsNP.FetchPhaseNoHalt.stepFetch_run_stay_clean
#print axioms PvsNP.FetchPhaseNoHalt.stepFetch_run_left_clean
#print axioms PvsNP.FetchPhaseNoHalt.fetchPhase_step
#print axioms PvsNP.FetchPhaseNoHalt.stepFetch_noHalt_right
#print axioms PvsNP.FetchPhaseNoHalt.stepFetch_noHalt_stay
#print axioms PvsNP.FetchPhaseNoHalt.stepFetch_noHalt_left

end FetchPhaseNoHalt
end PvsNP
