import PvsNP.MulVarBlockFin
import PvsNP.MulVarStationWire
import PvsNP.MulVarErasePad
import PvsNP.MulVarPolySeam
import PvsNP.MulVarPolyAssemble
import PvsNP.MulVarPolyStationFix

/-!
# L210 · 路线 B：`N+1` 补白版的 `blockSimFin` 平行件 + 终机装配

`MulVarBlockFin.blockSimFin_station` 的入口补白写死 `padCfg c N N`，而 `blockSim_run_aux`
只保证 `iF, jF ≤ N`（可能掉到 0）。把入口补白从 `N` 抬到 `N+1` 再跑 `11*N` 步，
`blockSim_run_aux … (N+1) N` 的不变式 `iF + N ≥ N+1` 免费给出 `iF, jF ≥ 1`。

本文件：
1. `N+1` 补白版四条平行件（`_run_agree_succ` / `_ph_ne_succ` / `_exit_succ` / `_station_succ`）
   —— 与 `MulVarBlockFin` 逐字同构，只把 `padCfg c Nf Nf` 换成 `padCfg c (Nf+1) (Nf+1)`；
2. 前段 / 后段两个 `station_blockSimFin_p` 实例化（后段用 `station_of_padded_in`
   把「陪补 1 格」抬到「陪补 `iF/jF ≥ 1` 格」）；
3. `mulPolyPolyEraseFin_station` + `mulVarPoly_final`（步数四次界）。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarPolyFinal2

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.MulVarBlockFin
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10
open PvsNP.MulVarHornerPoly
open PvsNP.MulVarHornerTM
open PvsNP.MulVarRound
open PvsNP.MulVarErase
open PvsNP.MulVarErasePad
open PvsNP.HeadTM3
open PvsNP.MulVarPolySeam
open PvsNP.MulVarPolyStationFix
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. `N+1` 补白版：`blockSim_run_aux` 的 `n = Nf+1` 实例 -/

/-- **`N+1` 补白版的落地分支不触发**：`blockSimFin` 在 `bz (padCfg c (Nf+1) (Nf+1))` 上
前 `11*Nf` 步内相位 `r0 ∧ q = accept` 不出现。证明与 `blockSimFin_guard_ne` 同构，
只是把 `blockSim_run_aux` 的 `n` 提到 `Nf+1`（`k < Nf ≤ Nf+1` 仍合法）。 -/
theorem blockSimFin_guard_ne_succ (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) (j : ℕ) (hj : j < 11 * Nf) :
    ¬ (((blockSim M e dec).run j (bz M e (padCfg M c (Nf + 1) (Nf + 1)))).state.ph = Ph.r0 ∧
       ((blockSim M e dec).run j (bz M e (padCfg M c (Nf + 1) (Nf + 1)))).state.q
         = M.accept) := by
  rintro ⟨hph, hq⟩
  have hphase : (phStep^[j]) Ph.r0 = Ph.r0 := by
    have h2 := PvsNP.MulVarBlockFin.blockSim_run_ph M e dec j
      (bz M e (padCfg M c (Nf + 1) (Nf + 1)))
    have h3 : ((blockSim M e dec).run j
        (bz M e (padCfg M c (Nf + 1) (Nf + 1)))).state.ph = (phStep^[j]) Ph.r0 := by
      simpa [bz, st0] using h2
    exact h3 ▸ hph
  have hmod : j % 11 = 0 := PvsNP.MulVarBlockFin.phStep_r0_dvd j hphase
  obtain ⟨k, hk⟩ : ∃ k, j = 11 * k := ⟨j / 11, by omega⟩
  subst hk
  have hklt : k < Nf := by omega
  obtain ⟨i, jj, -, -, -, -, hrun⟩ :=
    PvsNP.BlankNorm.blockSim_run_aux M e dec hdec (Nf + 1) k c (by omega)
      (fun m hm => hh m (by omega))
  have hqk : ((blockSim M e dec).run (11 * k)
      (bz M e (padCfg M c (Nf + 1) (Nf + 1)))).state.q = (M.run k c).state := by
    rw [hrun]
    rfl
  exact hh k hklt (Or.inl (hqk ▸ hq))

/-! ## 2. 前 `11*N` 步逐步相同 + 相位义务 ①（`N+1` 版） -/

/-- **`N+1` 补白版：前 `11*N` 步 `blockSimFin` 与 `blockSim` 逐字相同。** -/
theorem blockSimFin_run_agree_succ (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) :
    ∀ j, j ≤ 11 * Nf →
      (blockSimFin M e dec).run j (bz M e (padCfg M c (Nf + 1) (Nf + 1)))
        = (blockSim M e dec).run j (bz M e (padCfg M c (Nf + 1) (Nf + 1))) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro hj
      have hjlt : j < 11 * Nf := by omega
      rw [PvsNP.BlankNorm.run_succ (M := blockSimFin M e dec) (n := j),
          PvsNP.BlankNorm.run_succ (M := blockSim M e dec) (n := j),
          ih (by omega)]
      exact PvsNP.MulVarBlockFin.blockSimFin_step_agree M e dec _
        (blockSimFin_guard_ne_succ M e dec hdec c Nf hN hh j hjlt)

/-- **`N+1` 补白版义务 ①**：前 `11*N` 步相位仍 `≠ halt`（⇒ `Station.safe` 零前提）。 -/
theorem blockSimFin_ph_ne_succ (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) (j : ℕ) (hj : j ≤ 11 * Nf) :
    ((blockSimFin M e dec).run j (bz M e (padCfg M c (Nf + 1) (Nf + 1)))).state.ph
      ≠ Ph.halt := by
  rw [blockSimFin_run_agree_succ M e dec hdec c Nf hN hh j hj]
  exact PvsNP.MulVarInBridge.blockSim_run_ph_ne M e dec j _
    (by show Ph.r0 ≠ Ph.halt; decide)

/-! ## 3. `N+1` 补白版义务 ②：第 `11*N + 1` 步落地 `accept`，带子不动 -/

/-- **`N+1` 补白版义务 ②（落地）**：`blockSim` 第 `11*N` 步落在 `bz (padCfg (M.run N c) i j)` 时，
`blockSimFin` 第 `11*N + 1` 步落到 `accept`，带子逐字相同。 -/
theorem blockSimFin_exit_succ (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c))
    (hacc : (M.run Nf c).state = M.accept) (i j : ℕ)
    (hrun : (blockSim M e dec).run (11 * Nf) (bz M e (padCfg M c (Nf + 1) (Nf + 1)))
        = bz M e (padCfg M (M.run Nf c) i j)) :
    (blockSimFin M e dec).run (11 * Nf + 1) (bz M e (padCfg M c (Nf + 1) (Nf + 1)))
      = ⟨(blockSimFin M e dec).accept,
          (bz M e (padCfg M (M.run Nf c) i j)).left,
          (bz M e (padCfg M (M.run Nf c) i j)).head,
          (bz M e (padCfg M (M.run Nf c) i j)).right⟩ := by
  have h1 := blockSimFin_run_agree_succ M e dec hdec c Nf hN hh (11 * Nf) le_rfl
  rw [PvsNP.BlankNorm.run_succ (M := blockSimFin M e dec) (n := 11 * Nf), h1, hrun]
  set cfg := bz M e (padCfg M (M.run Nf c) i j)
  have hph : cfg.state.ph = Ph.r0 := rfl
  have hq : cfg.state.q = M.accept := hacc
  have hnh : ¬ (blockSimFin M e dec).halted cfg := by
    rintro (h | h)
    · have hh1 := congrArg (fun s : BState Q Γ => s.ph) h
      rw [hph] at hh1
      exact absurd hh1 (by simp [blockSimFin, blockSim])
    · have hh1 := congrArg (fun s : BState Q Γ => s.ph) h
      rw [hph] at hh1
      exact absurd hh1 (by simp [blockSimFin, blockSim])
  have hδ : (blockSimFin M e dec).δ cfg.state cfg.head
      = ((blockSimFin M e dec).accept, cfg.head, Dir.stay) := by
    simp only [blockSimFin]
    rw [if_pos ⟨hph, hq⟩]
  rw [PvsNP.BlankNorm.step_eq_move (M := blockSimFin M e dec) (q := cfg.state)
        (l := cfg.left) (a := cfg.head) (r := cfg.right) (q' := (blockSimFin M e dec).accept)
        (a' := cfg.head) (d := Dir.stay) hδ hnh]
  rfl

/-! ## 4. `N+1` 补白版 `Station` 模板 -/

/-- **`N+1` 补白版 `Station` 模板**：入口带 `tap (bz (padCfg (cIn n) (N n + 1) (N n + 1)))`，
跑 `11*N n + 1` 步落到 `accept`，带子 = `blockSim` 第 `11*N n` 步的落地带子。 -/
theorem blockSimFin_station_succ (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g)
    (cIn : ℕ → Cfg Q Γ) (N : ℕ → ℕ) (Out : ℕ → Triple) (iF jF : ℕ → ℕ)
    (hN : ∀ n, 0 < N n)
    (hstart : ∀ n, (cIn n).state = M.start)
    (hhalt : ∀ n k, k < N n → ¬ M.halted (M.run k (cIn n)))
    (hacc : ∀ n, (M.run (N n) (cIn n)).state = M.accept)
    (hland : ∀ n, (blockSim M e dec).run (11 * N n)
        (bz M e (padCfg M (cIn n) (N n + 1) (N n + 1)))
        = bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n)))
    (hout : ∀ n, PaddedTape (Out n)
        ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right⟩) :
    Station (blockSimFin M e dec)
      (fun n => tap (bz M e (padCfg M (cIn n) (N n + 1) (N n + 1)))) Out
      (fun n => 11 * N n + 1) where
  blank_none := rfl
  exit := by
    intro n
    have hof : ofTap (blockSimFin M e dec).start
        (tap (bz M e (padCfg M (cIn n) (N n + 1) (N n + 1))))
        = bz M e (padCfg M (cIn n) (N n + 1) (N n + 1)) := by
      have h := PvsNP.MulVarInBridge.ofTap_bz M e dec
        (padCfg M (cIn n) (N n + 1) (N n + 1))
        (by rw [padCfg_state]; exact hstart n)
      simpa [blockSimFin] using h
    refine ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
            (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
            (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right, ?_, hout n⟩
    rw [hof]
    exact blockSimFin_exit_succ M e dec hdec (cIn n) (N n) (hN n) (hhalt n) (hacc n)
      (iF n) (jF n) (hland n)
  safe := by
    intro n j hj
    have hof : ofTap (blockSimFin M e dec).start
        (tap (bz M e (padCfg M (cIn n) (N n + 1) (N n + 1))))
        = bz M e (padCfg M (cIn n) (N n + 1) (N n + 1)) := by
      have h := PvsNP.MulVarInBridge.ofTap_bz M e dec
        (padCfg M (cIn n) (N n + 1) (N n + 1))
        (by rw [padCfg_state]; exact hstart n)
      simpa [blockSimFin] using h
    rw [hof]
    have hle : j ≤ 11 * N n := by omega
    have hne := blockSimFin_ph_ne_succ M e dec hdec (cIn n) (N n) (hN n) (hhalt n) j hle
    refine ⟨?_, ?_⟩
    · intro hcon
      exact hne (congrArg (fun s : BState Q Γ => s.ph) hcon)
    · intro hcon
      exact hne (congrArg (fun s : BState Q Γ => s.ph) hcon)

/-! ## 5. 一般补白 `P ≥ N` 版（终机两段用：入口补白可以比步数大） -/

theorem blockSimFin_guard_ne_pad (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf Pf : ℕ) (hNP : Nf ≤ Pf)
    (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) (j : ℕ) (hj : j < 11 * Nf) :
    ¬ (((blockSim M e dec).run j (bz M e (padCfg M c Pf Pf))).state.ph = Ph.r0 ∧
       ((blockSim M e dec).run j (bz M e (padCfg M c Pf Pf))).state.q = M.accept) := by
  rintro ⟨hph, hq⟩
  have hphase : (phStep^[j]) Ph.r0 = Ph.r0 := by
    have h2 := PvsNP.MulVarBlockFin.blockSim_run_ph M e dec j (bz M e (padCfg M c Pf Pf))
    have h3 : ((blockSim M e dec).run j (bz M e (padCfg M c Pf Pf))).state.ph
        = (phStep^[j]) Ph.r0 := by
      simpa [bz, st0] using h2
    exact h3 ▸ hph
  have hmod : j % 11 = 0 := PvsNP.MulVarBlockFin.phStep_r0_dvd j hphase
  obtain ⟨k, hk⟩ : ∃ k, j = 11 * k := ⟨j / 11, by omega⟩
  subst hk
  have hklt : k < Nf := by omega
  obtain ⟨i, jj, -, -, -, -, hrun⟩ :=
    PvsNP.BlankNorm.blockSim_run_aux M e dec hdec Pf k c (by omega)
      (fun m hm => hh m (by omega))
  have hqk : ((blockSim M e dec).run (11 * k) (bz M e (padCfg M c Pf Pf))).state.q
      = (M.run k c).state := by
    rw [hrun]; rfl
  exact hh k hklt (Or.inl (hqk ▸ hq))

theorem blockSimFin_run_agree_pad (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf Pf : ℕ) (hNP : Nf ≤ Pf)
    (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) :
    ∀ j, j ≤ 11 * Nf →
      (blockSimFin M e dec).run j (bz M e (padCfg M c Pf Pf))
        = (blockSim M e dec).run j (bz M e (padCfg M c Pf Pf)) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro hj
      have hjlt : j < 11 * Nf := by omega
      rw [PvsNP.BlankNorm.run_succ (M := blockSimFin M e dec) (n := j),
          PvsNP.BlankNorm.run_succ (M := blockSim M e dec) (n := j),
          ih (by omega)]
      exact PvsNP.MulVarBlockFin.blockSimFin_step_agree M e dec _
        (blockSimFin_guard_ne_pad M e dec hdec c Nf Pf hNP hN hh j hjlt)

theorem blockSimFin_ph_ne_pad (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf Pf : ℕ) (hNP : Nf ≤ Pf)
    (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) (j : ℕ) (hj : j ≤ 11 * Nf) :
    ((blockSimFin M e dec).run j (bz M e (padCfg M c Pf Pf))).state.ph ≠ Ph.halt := by
  rw [blockSimFin_run_agree_pad M e dec hdec c Nf Pf hNP hN hh j hj]
  exact PvsNP.MulVarInBridge.blockSim_run_ph_ne M e dec j _
    (by show Ph.r0 ≠ Ph.halt; decide)

theorem blockSimFin_exit_pad (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf Pf : ℕ) (hNP : Nf ≤ Pf)
    (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c))
    (hacc : (M.run Nf c).state = M.accept) (i j : ℕ)
    (hrun : (blockSim M e dec).run (11 * Nf) (bz M e (padCfg M c Pf Pf))
        = bz M e (padCfg M (M.run Nf c) i j)) :
    (blockSimFin M e dec).run (11 * Nf + 1) (bz M e (padCfg M c Pf Pf))
      = ⟨(blockSimFin M e dec).accept,
          (bz M e (padCfg M (M.run Nf c) i j)).left,
          (bz M e (padCfg M (M.run Nf c) i j)).head,
          (bz M e (padCfg M (M.run Nf c) i j)).right⟩ := by
  have h1 := blockSimFin_run_agree_pad M e dec hdec c Nf Pf hNP hN hh (11 * Nf) le_rfl
  rw [PvsNP.BlankNorm.run_succ (M := blockSimFin M e dec) (n := 11 * Nf), h1, hrun]
  set cfg := bz M e (padCfg M (M.run Nf c) i j)
  have hph : cfg.state.ph = Ph.r0 := rfl
  have hq : cfg.state.q = M.accept := hacc
  have hnh : ¬ (blockSimFin M e dec).halted cfg := by
    rintro (h | h)
    · have hh1 := congrArg (fun s : BState Q Γ => s.ph) h
      rw [hph] at hh1
      exact absurd hh1 (by simp [blockSimFin, blockSim])
    · have hh1 := congrArg (fun s : BState Q Γ => s.ph) h
      rw [hph] at hh1
      exact absurd hh1 (by simp [blockSimFin, blockSim])
  have hδ : (blockSimFin M e dec).δ cfg.state cfg.head
      = ((blockSimFin M e dec).accept, cfg.head, Dir.stay) := by
    simp only [blockSimFin]
    rw [if_pos ⟨hph, hq⟩]
  rw [PvsNP.BlankNorm.step_eq_move (M := blockSimFin M e dec) (q := cfg.state)
        (l := cfg.left) (a := cfg.head) (r := cfg.right) (q' := (blockSimFin M e dec).accept)
        (a' := cfg.head) (d := Dir.stay) hδ hnh]
  rfl

/-- **一般补白版 `Station` 模板**：入口补白 `P n`（要求 `P n ≥ N n`），跑 `11*N n + 1` 步落地。 -/
theorem blockSimFin_station_pad (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g)
    (cIn : ℕ → Cfg Q Γ) (N P : ℕ → ℕ) (Out : ℕ → Triple) (iF jF : ℕ → ℕ)
    (hNP : ∀ n, N n ≤ P n)
    (hN : ∀ n, 0 < N n)
    (hstart : ∀ n, (cIn n).state = M.start)
    (hhalt : ∀ n k, k < N n → ¬ M.halted (M.run k (cIn n)))
    (hacc : ∀ n, (M.run (N n) (cIn n)).state = M.accept)
    (hland : ∀ n, (blockSim M e dec).run (11 * N n)
        (bz M e (padCfg M (cIn n) (P n) (P n)))
        = bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n)))
    (hout : ∀ n, PaddedTape (Out n)
        ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right⟩) :
    Station (blockSimFin M e dec)
      (fun n => tap (bz M e (padCfg M (cIn n) (P n) (P n)))) Out
      (fun n => 11 * N n + 1) where
  blank_none := rfl
  exit := by
    intro n
    have hof : ofTap (blockSimFin M e dec).start
        (tap (bz M e (padCfg M (cIn n) (P n) (P n))))
        = bz M e (padCfg M (cIn n) (P n) (P n)) := by
      have h := PvsNP.MulVarInBridge.ofTap_bz M e dec
        (padCfg M (cIn n) (P n) (P n)) (by rw [padCfg_state]; exact hstart n)
      simpa [blockSimFin] using h
    refine ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
            (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
            (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right, ?_, hout n⟩
    rw [hof]
    exact blockSimFin_exit_pad M e dec hdec (cIn n) (N n) (P n) (hNP n) (hN n) (hhalt n)
      (hacc n) (iF n) (jF n) (hland n)
  safe := by
    intro n j hj
    have hof : ofTap (blockSimFin M e dec).start
        (tap (bz M e (padCfg M (cIn n) (P n) (P n))))
        = bz M e (padCfg M (cIn n) (P n) (P n)) := by
      have h := PvsNP.MulVarInBridge.ofTap_bz M e dec
        (padCfg M (cIn n) (P n) (P n)) (by rw [padCfg_state]; exact hstart n)
      simpa [blockSimFin] using h
    rw [hof]
    have hle : j ≤ 11 * N n := by omega
    have hne := blockSimFin_ph_ne_pad M e dec hdec (cIn n) (N n) (P n) (hNP n) (hN n)
      (hhalt n) j hle
    refine ⟨?_, ?_⟩
    · intro hcon
      exact hne (congrArg (fun s : BState Q Γ => s.ph) hcon)
    · intro hcon
      exact hne (congrArg (fun s : BState Q Γ => s.ph) hcon)

/-! ## 6. 前段实例：`hornerPolyTM (c::cs') b` -/

/-- 前段规范入口格局（左侧任意 `L n`，右侧 `hw^a hx hw^b hz`）。 -/
def cInF (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH) (n : ℕ) : Cfg HSt ΓH :=
  cfS (HSt.running (c :: cs').length mulEntry) (L n)
    (List.replicate (an n) hw ++ (hx :: (List.replicate b hw ++ [hz])))

/-- 前段步数 `N n`。 -/
def nF (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (n : ℕ) : ℕ :=
  runLenR (c :: cs') b (c :: cs').length (an n)

theorem nF_pos (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) :
    ∀ n, 0 < nF c cs' b an n := by
  intro n
  unfold nF
  rw [List.length_cons]
  simp only [runLenR]
  omega

/-- **前段 `Station` 实例**：只留 `hland`（对齐落点）与 `hout`（出口带）两条，
其余（`hstart/hhalt/hacc`）全部由 `hornerPoly_run` / `hornerPoly_noHalt` /
`hornerPoly_lands_accept` 直接填。 -/
theorem hornerPoly_front_station (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) (P : ℕ → ℕ) (Out : ℕ → Triple) (iF jF : ℕ → ℕ)
    (hP : ∀ n, nF c cs' b an n ≤ P n)
    (hland : ∀ n, (blockSim (hornerPolyTM (c :: cs') b) encBlk decBlk).run
        (11 * nF c cs' b an n)
        (bz (hornerPolyTM (c :: cs') b) encBlk
          (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)))
        = bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b)
              ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
              (iF n) (jF n)))
    (hout : ∀ n, PaddedTape (Out n)
        ⟨(bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b)
              ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
              (iF n) (jF n))).left,
         (bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b)
              ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
              (iF n) (jF n))).head,
         (bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b)
              ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
              (iF n) (jF n))).right⟩) :
    Station (blockSimFin (hornerPolyTM (c :: cs') b) encBlk decBlk)
      (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n))))
      Out (fun n => 11 * nF c cs' b an n + 1) :=
  blockSimFin_station_pad (hornerPolyTM (c :: cs') b) encBlk decBlk decBlk_encBlk
    (cInF c cs' b an L) (fun n => nF c cs' b an n) P Out iF jF hP
    (nF_pos c cs' b an) (fun n => by rw [cInF, cfS_state']; rfl)
    (fun n k hk => hornerPoly_noHalt c cs' b (an n) (L n) k (by simpa [nF] using hk))
    (fun n => hornerPoly_lands_accept c cs' b (an n) (L n)) hland hout

/-! ## 7. 后段实例：`mvEraseFin b` -/

/-- 后段规范入口格局（左 `hz :: P'`，右 `hw^m hx hw^b hz^cc`，`cc ≥ 1`）。 -/
def cInB (b : ℕ) (m cc : ℕ → ℕ) (P' : ℕ → List ΓH) (n : ℕ) : Cfg ℕ ΓH :=
  cfH 0 (hz :: P' n)
    (List.replicate (m n) hw ++ (hx :: (List.replicate b hw ++ List.replicate (cc n) hz)))

/-- 后段步数 = `mvEraseSteps (m n) b`（入口补白也取这个数）。 -/
def nB (b : ℕ) (m : ℕ → ℕ) (n : ℕ) : ℕ := mvEraseSteps (m n) b

/-- **后段 `Station` 实例**：`hstart/hhalt/hacc` 全由 `mvEraseFin_run_gen` /
`mvEraseFin_noHalt_gen` 填，只留 `hland` / `hout`。 -/
theorem mvEraseFin_back_station (b : ℕ) (m cc : ℕ → ℕ) (P' : ℕ → List ΓH)
    (Out : ℕ → Triple) (iFB jFB : ℕ → ℕ) (hcc : ∀ n, 1 ≤ cc n)
    (hland : ∀ n, (blockSim (mvEraseFin b) encBlk decBlk).run (11 * nB b m n)
        (bz (mvEraseFin b) encBlk
          (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n)))
        = bz (mvEraseFin b) encBlk
            (padCfg (mvEraseFin b)
              ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n)))
    (hout : ∀ n, PaddedTape (Out n)
        ⟨(bz (mvEraseFin b) encBlk
            (padCfg (mvEraseFin b)
              ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n))).left,
         (bz (mvEraseFin b) encBlk
            (padCfg (mvEraseFin b)
              ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n))).head,
         (bz (mvEraseFin b) encBlk
            (padCfg (mvEraseFin b)
              ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n))).right⟩) :
    Station (blockSimFin (mvEraseFin b) encBlk decBlk)
      (fun n => tap (bz (mvEraseFin b) encBlk
        (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n))))
      Out (fun n => 11 * nB b m n + 1) :=
  blockSimFin_station_pad (mvEraseFin b) encBlk decBlk decBlk_encBlk
    (cInB b m cc P') (fun n => nB b m n) (fun n => nB b m n) Out iFB jFB
    (fun n => le_rfl)
    (fun n => by unfold nB mvEraseSteps; omega)
    (fun n => by rw [cInB, cfH_state]; rfl)
    (fun n k hk => mvEraseFin_noHalt_gen (m n) b (cc n) (hcc n) (P' n) k
      (by simpa [nB] using hk))
    (fun n => by
      have h := congrArg Cfg.state (mvEraseFin_run_gen (m n) b (cc n) (hcc n) (P' n))
      rw [cfH_state] at h
      simpa [cInB, nB, mvEraseFin_accept] using h)
    hland hout


/-! ## 8. 阶段 3 施工：前段出口与 `cfS` 的显式形状（右尾/左带对齐留给下一卡） -/

/-- `cfS` 在 `hw^m ++ (hx :: rest)` 上的左带（与 `m` 无关）。 -/
theorem cfS_left_rep {Q' : Type} (q : Q') (L : List ΓH) (m : ℕ) (rest : List ΓH) :
    (cfS q L (List.replicate m hw ++ (hx :: rest))).left = L := by
  cases m <;> rfl

/-- `cfS` 在上述带上的头格：`m = 0 ⇒ hx`，否则 `hw`。 -/
theorem cfS_head_rep {Q' : Type} (q : Q') (L : List ΓH) (m : ℕ) (rest : List ΓH) :
    (cfS q L (List.replicate m hw ++ (hx :: rest))).head = if m = 0 then hx else hw := by
  cases m <;> rfl

/-- **前段跑完的精确格局**（`hornerPoly_run` 的 `cInF`/`nF` 版）。 -/
theorem runF_shape (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH) (n : ℕ) :
    (hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n)
      = cfS (HSt.running 0 (Sum.inr 0))
          (List.replicate (blankR (c :: cs') b (c :: cs').length (an n)) hz ++ L n)
          (List.replicate (valR (c :: cs') b (c :: cs').length (an n)) hw
            ++ (hx :: (List.replicate b hw ++ [hz]))) :=
  hornerPoly_run c cs' b (an n) (L n)

end MulVarPolyFinal2
end PvsNP

#print axioms PvsNP.MulVarPolyFinal2.blockSimFin_station_pad
#print axioms PvsNP.MulVarPolyFinal2.hornerPoly_front_station
#print axioms PvsNP.MulVarPolyFinal2.mvEraseFin_back_station
#print axioms PvsNP.MulVarPolyFinal2.runF_shape
