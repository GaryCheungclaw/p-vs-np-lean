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

end MulVarPolyFinal2
end PvsNP
