import PvsNP.RoundTM2

/-!
# S7c2 回合机（镜像版）：四段串成一台 + 主规格 + 安全

`roundTM2 = ((setStateTMR q' ▸ walkRTM) ▸ applyTM W g' right) ▸ walkLTM`

带子布局（读头停在墙上 `hs`，状态段在读头**右边**，`BL = hz^n'`）：

```
CL ‖ hs ‖ hz :: ho^(q+1) ++ BL ‖ hs ‖ table …
```

四段与步数：

| 段 | 机器 | 步数 |
|---|---|---|
| 1 改状态段 | `setStateTMR q'` | `2q + 2q' + 14` |
| 2 走到分隔墙 | `walkRTM` | `\|A\| + 2 = \|BL\| + q + 4` |
| 3 改表格 | `applyTM W g' Dir.right` | `2·\|cellsL\| + 2W + 5` |
| 4 走回墙 | `walkLTM` | `\|A\| + 2 = \|BL\| + q + 4` |

其中 `A = hz :: ho^(q'+1) ++ hz^(|BL|+q−q')` 是改完的状态段。三段交接各 1 步，
总步数 `M = (2q+2q'+14) + (\|BL\|+q+4) + (2·\|cellsL\|+2W+5) + (\|BL\|+q+4) + 3`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace Round2

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetStateR

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 1. 状态类型与机器 -/

abbrev Q12 : Type := StR ⊕ WR
abbrev Q123 : Type := Q12 ⊕ ApplyTM.St
abbrev Q1234 : Type := Q123 ⊕ WL

/-- **回合机（镜像版）**：改状态段 ▸ 走到分隔墙 ▸ 改表格 ▸ 走回墙。 -/
def roundTM2 (q q' n' W g' : ℕ) : TM Q1234 ΓH :=
  (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).seq walkLTM

theorem roundTM2_start (q q' n' W g' : ℕ) :
    (roundTM2 q q' n' W g').start = Sum.inl (Sum.inl (Sum.inl StR.s0)) := rfl

theorem roundTM2_accept (q q' n' W g' : ℕ) :
    (roundTM2 q q' n' W g').accept = Sum.inr WL.halt := rfl

theorem roundTM2_blank (q q' n' W g' : ℕ) : (roundTM2 q q' n' W g').blank = hz := rfl

/-! ## 2. 小工具 -/

/-- 停机后永不再变：`i ≤ k`、`k` 步时状态不是 `accept` ⇒ `i` 步时也不是。 -/
theorem ne_accept_of_le {Q : Type} [DecidableEq Q] (K : TM Q ΓH)
    {c : Cfg Q ΓH} {k i : ℕ} (hi : i ≤ k) (hk : (K.run k c).state ≠ K.accept) :
    (K.run i c).state ≠ K.accept := by
  intro h
  have hh : K.halted (K.run i c) := Or.inl h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [TM.run_add, TM.run_of_halted K hh] at hk
  exact hk h

theorem sumInrGo2Halt : (Sum.inr WR.go2 : Q12) ≠ Sum.inr WR.halt :=
  fun h => wrGo2Halt (Sum.inr.inj h)

theorem sumInrHomeHalt : (Sum.inr St.home : Q123) ≠ Sum.inr St.halt := by
  intro h
  cases Sum.inr.inj h

theorem sumInrWLGo2Halt : (Sum.inr WL.go2 : Q1234) ≠ Sum.inr WL.halt :=
  fun h => wlGo2Halt (Sum.inr.inj h)

/-- 改完的状态段长度：`|A| = |BL| + q + 2`。 -/
theorem segA_succ_length (q q' : ℕ) (BL : List ΓH) (hlen : q' + 1 ≤ BL.length) :
    (segA q' (BL.length + q - q')).length = BL.length + q + 2 := by
  rw [segA_length, Nat.sub_add_cancel (show q' ≤ BL.length + q by omega)]

/-! ## 3. 阶段一 + 二：改状态段 ▸ 走到分隔墙 -/

/-- **阶段一二主规格**：`t1 + 1 + (|BL|+q+4)` 步后，头停在分隔墙 `hs` 上，
左带是「状态段倒序 ++ 墙 ++ CL」，右带剩 `table`。 -/
theorem phase12 (q q' : ℕ) (BL CL table : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length) :
    ((setStateTMR q').seq walkRTM).run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4))
      ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
    = ⟨Sum.inr WR.halt, (segA q' (BL.length + q - q')).reverse ++ (hs :: CL), hs, table⟩ := by
  set A := segA q' (BL.length + q - q') with hA
  have hAlen : A.length = BL.length + q + 2 := by rw [hA]; exact segA_succ_length q q' BL hlen
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  have hbl : (setStateTMR q').blank = walkRTM.blank := rfl
  have hrunA : (setStateTMR q').run (2*q + 2*q' + 14)
      ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
      = ⟨StR.halt, CL, hs, A ++ (hs :: table)⟩ := by
    rw [setStateR_run (q := q) (q' := q') (L1 := CL) (BL := BL) (cells := hs :: table) hl hlen,
      hA, segA, List.cons_append, List.append_assoc]
  have hM : ∀ i < 2*q + 2*q' + 14,
      ((setStateTMR q').run i
          ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
          ≠ (setStateTMR q').accept
        ∧ ((setStateTMR q').run i
          ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
          ≠ (setStateTMR q').reject :=
    fun i hi => ⟨setStateR_safe q q' CL BL (hs :: table) hl hlen i hi,
      setStateR_safe q q' CL BL (hs :: table) hl hlen i hi⟩
  have hN : ∀ i < A.length + 2,
      (walkRTM.run i ⟨WR.go, CL, hs, A ++ (hs :: table)⟩).state ≠ walkRTM.accept
        ∧ (walkRTM.run i ⟨WR.go, CL, hs, A ++ (hs :: table)⟩).state ≠ walkRTM.reject :=
    fun i hi => ⟨walkR_safe CL table A hAnb i hi, walkR_safe CL table A hAnb i hi⟩
  have hmain := TM.seq_run_accept_from' (M := setStateTMR q') (N := walkRTM) hbl
    ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
    ⟨StR.halt, CL, hs, A ++ (hs :: table)⟩ hrunA hM rfl (A.length + 2) hN
  rw [show (2*q + 2*q' + 14) + 1 + (BL.length + q + 4)
      = (2*q + 2*q' + 14) + 1 + (A.length + 2) from by rw [hAlen]]
  rw [hmain]
  dsimp only
  rw [show walkRTM.start = (WR.go : WR) from rfl, walkR_run CL table A hAnb]

/-- **阶段一二跑到交接点**：`t1 + 1` 步后交给 `walkRTM`（状态 `go`，同一格局）。 -/
theorem phase12_mid (q q' : ℕ) (BL CL table : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length) :
    ((setStateTMR q').seq walkRTM).run ((2*q + 2*q' + 14) + 1)
      ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
    = ⟨Sum.inr WR.go, CL, hs, segA q' (BL.length + q - q') ++ (hs :: table)⟩ := by
  have hrunA : (setStateTMR q').run (2*q + 2*q' + 14)
      ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
      = ⟨StR.halt, CL, hs, segA q' (BL.length + q - q') ++ (hs :: table)⟩ := by
    rw [setStateR_run (q := q) (q' := q') (L1 := CL) (BL := BL) (cells := hs :: table) hl hlen,
      segA, List.cons_append, List.append_assoc]
  have hM : ∀ i < 2*q + 2*q' + 14,
      ((setStateTMR q').run i
          ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
          ≠ (setStateTMR q').accept
        ∧ ((setStateTMR q').run i
          ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
          ≠ (setStateTMR q').reject :=
    fun i hi => ⟨setStateR_safe q q' CL BL (hs :: table) hl hlen i hi,
      setStateR_safe q q' CL BL (hs :: table) hl hlen i hi⟩
  rw [TM.run_succ,
    TM.seq_run_inl_from (M := setStateTMR q') (N := walkRTM)
      ⟨StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
      (2*q + 2*q' + 14) hM, hrunA]
  dsimp only
  exact TM.seq_step_accept (setStateTMR q') walkRTM CL hs
    (segA q' (BL.length + q - q') ++ (hs :: table))

/-- **阶段一二停机前一步的状态**：`t1 + t2`（即整段步数减一）时是 `go2`。 -/
theorem phase12_prev_state (q q' : ℕ) (BL CL table : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length) :
    (((setStateTMR q').seq walkRTM).run ((2*q + 2*q' + 14) + (BL.length + q + 4))
      ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
      = Sum.inr WR.go2 := by
  set A := segA q' (BL.length + q - q') with hA
  have hAlen : A.length = BL.length + q + 2 := by rw [hA]; exact segA_succ_length q q' BL hlen
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  have hmid := phase12_mid q q' BL CL table hl hlen
  rw [← hA] at hmid
  have hN : ∀ i < A.length + 1,
      (walkRTM.run i ⟨WR.go, CL, hs, A ++ (hs :: table)⟩).state ≠ walkRTM.accept
        ∧ (walkRTM.run i ⟨WR.go, CL, hs, A ++ (hs :: table)⟩).state ≠ walkRTM.reject :=
    fun i hi => ⟨walkR_safe CL table A hAnb i (by omega),
      walkR_safe CL table A hAnb i (by omega)⟩
  rw [show (2*q + 2*q' + 14) + (BL.length + q + 4)
      = ((2*q + 2*q' + 14) + 1) + (A.length + 1) from by rw [hAlen]; omega]
  rw [TM.run_add, hmid]
  rw [show (WR.go : WR) = walkRTM.start from rfl,
    TM.seq_run_inr (M := setStateTMR q') (N := walkRTM) rfl CL hs (A ++ (hs :: table))
      (A.length + 1) hN]
  rw [show walkRTM.start = (WR.go : WR) from rfl, walkR_run_prev CL table A hAnb]

/-- **阶段一二的安全引理**：整段 `t1 + 1 + t2` 步之内状态一直不是 `halt`。 -/
theorem phase12_safe (q q' : ℕ) (BL CL table : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length) :
    ∀ i < (2*q + 2*q' + 14) + 1 + (BL.length + q + 4),
      (((setStateTMR q').seq walkRTM).run i
          ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
        ≠ ((setStateTMR q').seq walkRTM).accept
      ∧ (((setStateTMR q').seq walkRTM).run i
          ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩).state
        ≠ ((setStateTMR q').seq walkRTM).reject := by
  intro i hi
  have hprev := phase12_prev_state q q' BL CL table hl hlen
  have hnh : ¬ ((setStateTMR q').seq walkRTM).halted
      (((setStateTMR q').seq walkRTM).run ((2*q + 2*q' + 14) + (BL.length + q + 4))
        ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩) := by
    unfold TM.halted
    rw [hprev]
    rintro (h | h) <;> exact sumInrGo2Halt h
  have hle : i ≤ (2*q + 2*q' + 14) + (BL.length + q + 4) := by omega
  exact ⟨fun h => TM.not_halted_run_le _ hle hnh (Or.inl h),
    fun h => TM.not_halted_run_le _ hle hnh (Or.inr h)⟩

/-! ## 4. 阶段一 + 二 + 三：再改表格 -/

/-- **阶段一二三主规格**：改状态段 ▸ 走到分隔墙 ▸ 改当前格并挪头标，头回到分隔墙，
左带 `A^rev ++ hs :: CL` 原样不动，右带是改完的表格。 -/
theorem phase123 (q q' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5))
      ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
        hz :: (List.replicate (q+1) ho
          ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨Sum.inr St.halt, (segA q' (BL.length + q - q')).reverse ++ (hs :: CL), hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  set A := segA q' (BL.length + q - q') with hA
  set table := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest with htable
  have h12 := phase12 q q' BL CL table hl hlen
  rw [← hA] at h12
  have hsafe := phase12_safe q q' BL CL table hl hlen
  have hbl : ((setStateTMR q').seq walkRTM).blank = (applyTM W g' Dir.right).blank := rfl
  have hN : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((applyTM W g' Dir.right).run i
          ⟨St.scan, A.reverse ++ (hs :: CL), hs, table⟩).state ≠ (applyTM W g' Dir.right).accept
        ∧ ((applyTM W g' Dir.right).run i
          ⟨St.scan, A.reverse ++ (hs :: CL), hs, table⟩).state ≠ (applyTM W g' Dir.right).reject :=
    fun i hi => ⟨applyTM_safe_right W g' v u vsL vsR (A.reverse ++ (hs :: CL)) rest hW hWg hv i hi,
      applyTM_safe_right W g' v u vsL vsR (A.reverse ++ (hs :: CL)) rest hW hWg hv i hi⟩
  have hm3 := TM.seq_run_accept_from' (M := (setStateTMR q').seq walkRTM)
    (N := applyTM W g' Dir.right) hbl
    ⟨Sum.inl StR.s0, CL, hs,
      hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
    ⟨Sum.inr WR.halt, A.reverse ++ (hs :: CL), hs, table⟩
    h12 hsafe rfl (2 * (cellsOf W vsL).length + 2 * W + 5) hN
  have happ := applyTM_right W g' v u vsL vsR (A.reverse ++ (hs :: CL)) rest hW hWg hv
  rw [show St.scan = (applyTM W g' Dir.right).start from rfl] at happ
  rw [← htable] at happ
  rw [hm3]
  dsimp only
  rw [happ]

/-- **阶段一二三跑到交接点**：`T2 + 1` 步后交给 `applyTM`（状态 `scan`，同一格局）。 -/
theorem phase123_mid (q q' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1)
      ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
        hz :: (List.replicate (q+1) ho
          ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨Sum.inr St.scan, (segA q' (BL.length + q - q')).reverse ++ (hs :: CL), hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  set A := segA q' (BL.length + q - q') with hA
  set table := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest with htable
  have h12 := phase12 q q' BL CL table hl hlen
  rw [← hA] at h12
  have hsafe := phase12_safe q q' BL CL table hl hlen
  rw [TM.run_succ,
    TM.seq_run_inl_from (M := (setStateTMR q').seq walkRTM) (N := applyTM W g' Dir.right)
      ⟨Sum.inl StR.s0, CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4)) hsafe, h12]
  dsimp only
  exact TM.seq_step_accept ((setStateTMR q').seq walkRTM) (applyTM W g' Dir.right)
    (A.reverse ++ (hs :: CL)) hs table

/-- **阶段一二三停机前一步的状态**：`T3 − 1` 时是 `home`（还没读 `hs`）。 -/
theorem phase123_prev_state (q q' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ((((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + (2 * (cellsOf W vsL).length
        + 2 * W + 5))
      ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
        hz :: (List.replicate (q+1) ho
          ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩).state
      = Sum.inr St.home := by
  set A := segA q' (BL.length + q - q') with hA
  set table := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest with htable
  have hmid := phase123_mid q q' W g' v u BL CL vsL vsR rest hl hlen hW hWg hv
  rw [← hA] at hmid
  have hN : ∀ i < 2 * (cellsOf W vsL).length + 2 * W + 4,
      ((applyTM W g' Dir.right).run i
          ⟨St.scan, A.reverse ++ (hs :: CL), hs, table⟩).state ≠ (applyTM W g' Dir.right).accept
        ∧ ((applyTM W g' Dir.right).run i
          ⟨St.scan, A.reverse ++ (hs :: CL), hs, table⟩).state
          ≠ (applyTM W g' Dir.right).reject :=
    fun i hi => ⟨applyTM_safe_right W g' v u vsL vsR (A.reverse ++ (hs :: CL)) rest hW hWg hv
        i (by omega),
      applyTM_safe_right W g' v u vsL vsR (A.reverse ++ (hs :: CL)) rest hW hWg hv i (by omega)⟩
  rw [show (2*q + 2*q' + 14) + 1 + (BL.length + q + 4)
        + (2 * (cellsOf W vsL).length + 2 * W + 5)
      = ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1)
        + (2 * (cellsOf W vsL).length + 2 * W + 4) from by omega]
  have hprevA := applyTM_run_prev_right W g' v u vsL vsR (A.reverse ++ (hs :: CL)) rest
    hW hWg hv
  rw [show (St.scan : ApplyTM.St) = (applyTM W g' Dir.right).start from rfl] at hprevA
  have hN' := hN
  rw [htable] at hN'
  rw [TM.run_add, hmid]
  rw [show (St.scan : ApplyTM.St) = (applyTM W g' Dir.right).start from rfl,
    TM.seq_run_inr (M := (setStateTMR q').seq walkRTM) (N := applyTM W g' Dir.right) rfl
      (A.reverse ++ (hs :: CL)) hs
      (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)
      (2 * (cellsOf W vsL).length + 2 * W + 4) hN']
  dsimp only
  rw [hprevA]

/-- **阶段一二三的安全引理**：`T3` 步之内状态一直不是 `halt`。 -/
theorem phase123_safe (q q' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ i < (2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5),
      ((((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).run i
          ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
            hz :: (List.replicate (q+1) ho
              ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
                ++ cellsOf W vsR ++ hm :: rest))))⟩).state
        ≠ (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).accept
      ∧ ((((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).run i
          ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
            hz :: (List.replicate (q+1) ho
              ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
                ++ cellsOf W vsR ++ hm :: rest))))⟩).state
        ≠ (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).reject := by
  intro i hi
  have hprev := phase123_prev_state q q' W g' v u BL CL vsL vsR rest hl hlen hW hWg hv
  have hnh : ¬ (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).halted
      ((((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).run
        ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + (2 * (cellsOf W vsL).length
          + 2 * W + 5))
        ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
          hz :: (List.replicate (q+1) ho
            ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩) := by
    unfold TM.halted
    rw [hprev]
    rintro (h | h) <;> exact sumInrHomeHalt h
  have hle : i ≤ (2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + (2 * (cellsOf W vsL).length
      + 2 * W + 5) := by omega
  exact ⟨fun h => TM.not_halted_run_le _ hle hnh (Or.inl h),
    fun h => TM.not_halted_run_le _ hle hnh (Or.inr h)⟩

/-! ## 5. 总规格 -/

/-- **回合机主规格（`right` 方向）**：`M` 步后，状态段改成 `q'`、当前格写成 `g'`、
头标挪到右邻格、头回到墙上；左带 `CL` **原样不动**。

步数闭式 `M = (2q+2q'+14) + (|BL|+q+4) + (2·|cellsL|+2W+5) + (|BL|+q+4) + 3`。 -/
theorem round2_run (q q' n' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hn : BL.length = n')
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (roundTM2 q q' n' W g').run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + 1 + (BL.length + q + 4))
      ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), CL, hs,
        hz :: (List.replicate (q+1) ho
          ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩
    = ⟨Sum.inr WL.halt, CL, hs,
        hz :: (List.replicate (q'+1) ho
          ++ (List.replicate (BL.length + q - q') hz
            ++ (hs :: (cellsOf W vsL ++ cell W g' ++ headcell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩ := by
  unfold roundTM2
  obtain ⟨A, hA⟩ : ∃ A : List ΓH, A = segA q' (BL.length + q - q') := ⟨_, rfl⟩
  have hAlen : A.length = BL.length + q + 2 := by rw [hA]; exact segA_succ_length q q' BL hlen
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  set table := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest with htable
  set table2 := cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest
    with htable2
  have h123 := phase123 q q' W g' v u BL CL vsL vsR rest hl hlen hW hWg hv
  rw [← hA, ← htable, ← htable2] at h123
  have hsafe := phase123_safe q q' W g' v u BL CL vsL vsR rest hl hlen hW hWg hv
  rw [← htable] at hsafe
  have hbl : (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).blank
      = walkLTM.blank := rfl
  have hAnbR : hs ∉ A.reverse := fun h => hAnb (List.mem_reverse.mp h)
  have hN : ∀ i < A.length + 2,
      (walkLTM.run i ⟨WL.go, A.reverse ++ (hs :: CL), hs, table2⟩).state ≠ walkLTM.accept
        ∧ (walkLTM.run i ⟨WL.go, A.reverse ++ (hs :: CL), hs, table2⟩).state
          ≠ walkLTM.reject :=
    fun i hi => ⟨walkL_safe CL table2 A.reverse hAnbR i (by rw [List.length_reverse]; omega),
      walkL_safe CL table2 A.reverse hAnbR i (by rw [List.length_reverse]; omega)⟩
  have hmain := TM.seq_run_accept_from' (M := ((setStateTMR q').seq walkRTM).seq
      (applyTM W g' Dir.right)) (N := walkLTM) hbl
    ⟨Sum.inl (Sum.inl StR.s0), CL, hs, hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
    ⟨Sum.inr St.halt, A.reverse ++ (hs :: CL), hs, table2⟩
    h123 hsafe rfl (A.length + 2) hN
  rw [show (2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + 1 + (BL.length + q + 4)
      = ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5)) + 1 + (A.length + 2) from by
    rw [hAlen]]
  rw [hmain]
  dsimp only
  have hLR : walkLTM.run (A.length + 2) ⟨WL.go, A.reverse ++ (hs :: CL), hs, table2⟩
      = ⟨WL.halt, CL, hs, A.reverse.reverse ++ (hs :: table2)⟩ := by
    rw [show A.length + 2 = A.reverse.length + 2 from by rw [List.length_reverse]]
    exact walkL_run CL table2 A.reverse hAnbR
  rw [show walkLTM.start = (WL.go : WL) from rfl, hLR]
  rw [show A.reverse.reverse = A from List.reverse_reverse A]
  rw [hA, segA, List.cons_append, List.append_assoc]

/-- **回合机停机前一步的状态**：`M − 1` 时是 `go2`（还没撞上墙）。 -/
theorem round2_run_prev (q q' n' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hn : BL.length = n')
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ((roundTM2 q q' n' W g').run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + (BL.length + q + 4))
      ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), CL, hs,
        hz :: (List.replicate (q+1) ho
          ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩).state
      = Sum.inr WL.go2 := by
  unfold roundTM2
  obtain ⟨A, hA⟩ : ∃ A : List ΓH, A = segA q' (BL.length + q - q') := ⟨_, rfl⟩
  have hAlen : A.length = BL.length + q + 2 := by rw [hA]; exact segA_succ_length q q' BL hlen
  have hAnb : hs ∉ A := by rw [hA]; exact segA_notMem_hs _ _
  set table := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest with htable
  set table2 := cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest
    with htable2
  have h123 := phase123 q q' W g' v u BL CL vsL vsR rest hl hlen hW hWg hv
  rw [← hA, ← htable, ← htable2] at h123
  have hbl : (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).blank
      = walkLTM.blank := rfl
  have hAnbR : hs ∉ A.reverse := fun h => hAnb (List.mem_reverse.mp h)
  have hN : ∀ i < A.length + 1,
      (walkLTM.run i ⟨WL.go, A.reverse ++ (hs :: CL), hs, table2⟩).state ≠ walkLTM.accept
        ∧ (walkLTM.run i ⟨WL.go, A.reverse ++ (hs :: CL), hs, table2⟩).state
          ≠ walkLTM.reject :=
    fun i hi => ⟨walkL_safe CL table2 A.reverse hAnbR i (by rw [List.length_reverse]; omega),
      walkL_safe CL table2 A.reverse hAnbR i (by rw [List.length_reverse]; omega)⟩
  rw [show (2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + (BL.length + q + 4)
      = ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + 1) + (A.length + 1) from by
    rw [hAlen]; omega]
  have hsafe := phase123_safe q q' W g' v u BL CL vsL vsR rest hl hlen hW hWg hv
  rw [← htable] at hsafe
  have hmid4 : ((((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right)).seq walkLTM).run
        ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
          + (2 * (cellsOf W vsL).length + 2 * W + 5) + 1)
        ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), CL, hs,
          hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
      = ⟨Sum.inr WL.go, A.reverse ++ (hs :: CL), hs, table2⟩ := by
    rw [TM.run_succ,
      TM.seq_run_inl_from (M := ((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right))
        (N := walkLTM)
        ⟨Sum.inl (Sum.inl StR.s0), CL, hs,
          hz :: (List.replicate (q+1) ho ++ (BL ++ (hs :: table)))⟩
        ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
          + (2 * (cellsOf W vsL).length + 2 * W + 5)) hsafe]
    rw [h123]
    dsimp only
    exact TM.seq_step_accept (((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right))
      walkLTM (A.reverse ++ (hs :: CL)) hs table2
  rw [TM.run_add, hmid4]
  rw [show (WL.go : WL) = walkLTM.start from rfl,
    TM.seq_run_inr (M := ((setStateTMR q').seq walkRTM).seq (applyTM W g' Dir.right))
      (N := walkLTM) rfl (A.reverse ++ (hs :: CL)) hs table2 (A.length + 1) hN]
  have hLR : (walkLTM.run (A.length + 1) ⟨WL.go, A.reverse ++ (hs :: CL), hs, table2⟩).state
      = WL.go2 := by
    rw [show A.length + 1 = A.reverse.length + 1 from by rw [List.length_reverse]]
    exact walkL_run_prev CL table2 A.reverse hAnbR
  rw [show walkLTM.start = (WL.go : WL) from rfl, hLR]

/-- **回合机安全引理**：`M` 步之内（不含第 `M` 步）状态一直不是终态。

外循环 `StepLoop.stepLoop_round_continue` 的 `hsafeR` 直接吃 `round2_not_halted`。 -/
theorem round2_safe (q q' n' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hn : BL.length = n')
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ j < (2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + 1 + (BL.length + q + 4),
      ((roundTM2 q q' n' W g').run j
        ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), CL, hs,
          hz :: (List.replicate (q+1) ho
            ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
              ++ cellsOf W vsR ++ hm :: rest))))⟩).state
        ≠ (roundTM2 q q' n' W g').accept := by
  intro j hj
  have hprev := round2_run_prev q q' n' W g' v u BL CL vsL vsR rest hn hl hlen hW hWg hv
  have hna : ((roundTM2 q q' n' W g').run
      ((2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + (BL.length + q + 4))
      ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), CL, hs,
        hz :: (List.replicate (q+1) ho
          ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest))))⟩).state
      ≠ (roundTM2 q q' n' W g').accept := by
    rw [hprev]
    intro h
    exact sumInrWLGo2Halt h
  exact ne_accept_of_le _ (by omega) hna

/-- **回合机安全引理（`halted` 版）**：`M` 步之内一直没停机。 -/
theorem round2_not_halted (q q' n' W g' v u : ℕ) (BL CL : List ΓH) (vsL vsR : List ℕ)
    (rest : List ΓH) (hn : BL.length = n')
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ j < (2*q + 2*q' + 14) + 1 + (BL.length + q + 4) + 1
        + (2 * (cellsOf W vsL).length + 2 * W + 5) + 1 + (BL.length + q + 4),
      ¬ (roundTM2 q q' n' W g').halted
        ((roundTM2 q q' n' W g').run j
          ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), CL, hs,
            hz :: (List.replicate (q+1) ho
              ++ (BL ++ (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u
                ++ cellsOf W vsR ++ hm :: rest))))⟩) := by
  intro j hj
  have h := round2_safe q q' n' W g' v u BL CL vsL vsR rest hn hl hlen hW hWg hv j hj
  unfold TM.halted
  rintro (h1 | h1) <;> exact h h1

/-! ## 6. 端到端实测（`decide`） -/

set_option maxRecDepth 100000

/-- `q = q' = 0`、`BL = [hz]`、`W = 3`：段长不变，四段接得上。 -/
example : (roundTM2 0 0 1 3 0).run 38
    ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), [], hs,
      [hz, ho, hz, hs, hhd, ho, hz, hz, ho, hz, hm]⟩
    = ⟨Sum.inr WL.halt, [], hs,
      [hz, ho, hz, hs, hz, ho, hz, hhd, ho, hz, hm]⟩ := by decide

/-- `q = q' = 1`、`BL = [hz,hz]`、`W = 3`：段长不变，`BL` 富余一格也不乱。 -/
example : (roundTM2 1 1 2 3 0).run 46
    ⟨Sum.inl (Sum.inl (Sum.inl StR.s0)), [], hs,
      [hz, ho, ho, hz, hz, hs, hhd, ho, hz, hz, ho, hz, hm]⟩
    = ⟨Sum.inr WL.halt, [], hs,
      [hz, ho, ho, hz, hz, hs, hz, ho, hz, hhd, ho, hz, hm]⟩ := by decide

end Round2
end PvsNP

#print axioms PvsNP.Round2.ne_accept_of_le
#print axioms PvsNP.Round2.phase12
#print axioms PvsNP.Round2.phase12_mid
#print axioms PvsNP.Round2.phase12_prev_state
#print axioms PvsNP.Round2.phase12_safe
#print axioms PvsNP.Round2.phase123
#print axioms PvsNP.Round2.phase123_mid
#print axioms PvsNP.Round2.phase123_prev_state
#print axioms PvsNP.Round2.phase123_safe
#print axioms PvsNP.Round2.round2_run
#print axioms PvsNP.Round2.round2_run_prev
#print axioms PvsNP.Round2.round2_safe
#print axioms PvsNP.Round2.round2_not_halted
