import PvsNP.MulVarInBridge

/-!
# L167 · 可停机的 `blockSim` 变体（缺件 B：落地 gadget）

`MulVarInBridge.blockSim_exit_impossible` 说：纯 `blockSim` 的 `δ` **永不**产出 `Ph.halt`，
所以 `Station.exit`（要求落到 `accept`）对它不可满足。

本文件造 **`blockSimFin`**：状态类型**不换**（还是 `BState Q Γ`），只在 `δ` 上加一个
**落地分支**——相位 `r0`（= 块边界）且被模拟机状态 `q` 已经是 `M.accept` 时，
写回原格、不动头、直接进 `blockSimFin.accept`。其余 11 个分支**逐字复用** `blockSim.δ`。

于是（`M` 在 `c` 上恰在第 `N` 步接受、此前不停机）：

* `blockSimFin_run_agree`：前 `11*N` 步与 `blockSim` **逐步相同**（落地分支前不触发）；
* ① `blockSimFin_ph_ne`：`j ≤ 11*N` 时相位仍 `≠ halt`（⇒ `Station.safe` 零前提）；
* ② `blockSimFin_exit`：第 `11*N + 1` 步落到 `accept`，**带子与 `blockSim` 第 `11*N` 步
  的落地带子逐字相同**（落地分支 `Dir.stay` + 写回原格 ⇒ 带子不动）；
* `blockSimFin_station`：`Station (blockSimFin …) In Out (fun n => 11 * N n + 1)`。

与 `station_of_blockSim` 的唯一差别：`Station` 的机器参数写死，所以这里重写一遍同款模板
（`blank_none` / `exit` / `safe` 三格结构一模一样），新内容只有上面两条相位义务。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarBlockFin

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. 相位推进表（`blockSim.δ` 的相位输出只依赖相位，不看带子） -/

/-- 相位推进：`r0→r1→…→m3→r0`，`halt` 不动。 -/
def phStep : Ph → Ph
  | Ph.r0 => Ph.r1
  | Ph.r1 => Ph.r2
  | Ph.r2 => Ph.rw
  | Ph.rw => Ph.w2
  | Ph.w2 => Ph.w1
  | Ph.w1 => Ph.w0
  | Ph.w0 => Ph.m0
  | Ph.m0 => Ph.m1
  | Ph.m1 => Ph.m2
  | Ph.m2 => Ph.m3
  | Ph.m3 => Ph.r0
  | Ph.halt => Ph.halt

/-- `blockSim` 一步后的相位 = `phStep` 推进一格（**无条件**，停机态也成立）。 -/
theorem blockSim_step_ph (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg (BState Q Γ) (Option Bool)) :
    ((blockSim M e dec).step c).state.ph = phStep c.state.ph := by
  obtain ⟨⟨q, ph, a0, d0, c0, c1, c2⟩, l, a, r⟩ := c
  rcases hδ : (blockSim M e dec).δ ⟨q, ph, a0, d0, c0, c1, c2⟩ a with ⟨q', a', d⟩
  have hkey0 : (((blockSim M e dec).δ ⟨q, ph, a0, d0, c0, c1, c2⟩ a).1).ph = phStep ph := by
    cases ph <;> rfl
  have hkey : q'.ph = phStep ph := by
    rw [hδ] at hkey0
    exact hkey0
  by_cases hc : (blockSim M e dec).halted ⟨⟨q, ph, a0, d0, c0, c1, c2⟩, l, a, r⟩
  · have hph : ph = Ph.halt := by
      rcases hc with h | h
      · simpa [blockSim] using congrArg (fun s : BState Q Γ => s.ph) h
      · simpa [blockSim] using congrArg (fun s : BState Q Γ => s.ph) h
    rw [PvsNP.BlankNorm.step_halted (M := blockSim M e dec) hc, hph]
    rfl
  · rw [PvsNP.BlankNorm.step_eq_move (M := blockSim M e dec) hδ hc,
        PvsNP.MulVarInBridge.move_state]
    exact hkey

/-- 任意步数后的相位 = 起点相位推进 `j` 格。 -/
theorem blockSim_run_ph (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (j : ℕ) (c : Cfg (BState Q Γ) (Option Bool)) :
    ((blockSim M e dec).run j c).state.ph = (phStep^[j]) c.state.ph := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
      rw [PvsNP.BlankNorm.run_succ, blockSim_step_ph M e dec, ih]
      exact (Function.iterate_succ_apply' phStep j c.state.ph).symm

/-- 相位 11 步一循环。 -/
theorem phStep_11 (p : Ph) : (phStep^[11]) p = p := by
  cases p <;> rfl

/-- 从 `r0` 出发，相位 11 步一循环。 -/
theorem phStep_mul11 (m : ℕ) : (phStep^[11 * m]) Ph.r0 = Ph.r0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, phStep_11, ih]

/-- `r0` 在 11 步内的循环里只回到自己一次（其余 10 个相位都不是 `r0`）。 -/
theorem phStep_lt11 (i : ℕ) (hi : i < 11) (h : (phStep^[i]) Ph.r0 = Ph.r0) : i = 0 := by
  interval_cases i <;> first | rfl | exact absurd h (by decide)

/-- **相位是 `r0` ⇒ 步数是 11 的倍数**。 -/
theorem phStep_r0_dvd (j : ℕ) (h : (phStep^[j]) Ph.r0 = Ph.r0) : j % 11 = 0 := by
  have hlt : j % 11 < 11 := Nat.mod_lt j (by norm_num)
  have hsplit : j % 11 + 11 * (j / 11) = j := Nat.mod_add_div j 11
  rw [← hsplit, Function.iterate_add_apply, phStep_mul11] at h
  exact phStep_lt11 (j % 11) hlt h

/-! ## 2. 落地的 `blockSim` 变体 -/

/-- **可停机的块模拟机**：状态类型与 `blockSim` 相同；`δ` 只多一个落地分支——
相位 `r0`（块边界）且被模拟机已在 `M.accept` 时，写回原格、不动头、进 `accept`。
其余分支**逐字复用** `blockSim.δ`。 -/
def blockSimFin (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) :
    TM (BState Q Γ) (Option Bool) where
  start := (blockSim M e dec).start
  accept := (blockSim M e dec).accept
  reject := (blockSim M e dec).reject
  blank := none
  inp := fun b => some b
  δ := fun st cell =>
    if st.ph = Ph.r0 ∧ st.q = M.accept then
      ((blockSim M e dec).accept, cell, Dir.stay)
    else (blockSim M e dec).δ st cell

/-- 落地分支没触发时，`blockSimFin` 与 `blockSim` 的**一步完全相同**。 -/
theorem blockSimFin_step_agree (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c : Cfg (BState Q Γ) (Option Bool))
    (h : ¬ (c.state.ph = Ph.r0 ∧ c.state.q = M.accept)) :
    (blockSimFin M e dec).step c = (blockSim M e dec).step c := by
  obtain ⟨⟨q, ph, a0, d0, c0, c1, c2⟩, l, a, r⟩ := c
  have hδ : (blockSimFin M e dec).δ ⟨q, ph, a0, d0, c0, c1, c2⟩ a
      = (blockSim M e dec).δ ⟨q, ph, a0, d0, c0, c1, c2⟩ a := by
    simp only [blockSimFin]
    rw [if_neg h]
  by_cases hc : (blockSim M e dec).halted ⟨⟨q, ph, a0, d0, c0, c1, c2⟩, l, a, r⟩
  · have hc' : (blockSimFin M e dec).halted ⟨⟨q, ph, a0, d0, c0, c1, c2⟩, l, a, r⟩ := by
      simpa [TM.halted, blockSimFin] using hc
    rw [PvsNP.BlankNorm.step_halted (M := blockSimFin M e dec) hc',
        PvsNP.BlankNorm.step_halted (M := blockSim M e dec) hc]
  · have hc' : ¬ (blockSimFin M e dec).halted ⟨⟨q, ph, a0, d0, c0, c1, c2⟩, l, a, r⟩ := by
      simpa [TM.halted, blockSimFin] using hc
    rcases hδ0 : (blockSim M e dec).δ ⟨q, ph, a0, d0, c0, c1, c2⟩ a with ⟨q', a', d⟩
    have hδ1 : (blockSimFin M e dec).δ ⟨q, ph, a0, d0, c0, c1, c2⟩ a = (q', a', d) := by
      rw [hδ, hδ0]
    rw [PvsNP.BlankNorm.step_eq_move (M := blockSim M e dec) hδ0 hc,
        PvsNP.BlankNorm.step_eq_move (M := blockSimFin M e dec) hδ1 hc']
    cases d with
    | stay => rfl
    | left => cases l <;> rfl
    | right => cases r <;> rfl

/-! ## 3. 落地分支在 `11*N` 步之前不触发 -/

/-- 若 `M` 在 `c` 上恰好第 `N` 步接受、此前不停机，则前 `11*N` 步内
落地分支**从不**触发（相位 `r0` ⇒ 步数是 11 的倍数 ⇒ `q = (M.run k c).state ≠ accept`）。 -/
theorem blockSimFin_guard_ne (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) (j : ℕ) (hj : j < 11 * Nf) :
    ¬ (((blockSim M e dec).run j (bz M e (padCfg M c Nf Nf))).state.ph = Ph.r0 ∧
       ((blockSim M e dec).run j (bz M e (padCfg M c Nf Nf))).state.q = M.accept) := by
  rintro ⟨hph, hq⟩
  have hphase : (phStep^[j]) Ph.r0 = Ph.r0 := by
    have h2 := blockSim_run_ph M e dec j (bz M e (padCfg M c Nf Nf))
    have h3 : ((blockSim M e dec).run j (bz M e (padCfg M c Nf Nf))).state.ph
        = (phStep^[j]) Ph.r0 := by
      simpa [bz, st0] using h2
    exact h3 ▸ hph
  have hmod : j % 11 = 0 := phStep_r0_dvd j hphase
  obtain ⟨k, hk⟩ : ∃ k, j = 11 * k := ⟨j / 11, by omega⟩
  subst hk
  have hklt : k < Nf := by omega
  obtain ⟨i, jj, -, -, -, -, hrun⟩ :=
    PvsNP.BlankNorm.blockSim_run_aux M e dec hdec Nf k c (by omega)
      (fun m hm => hh m (by omega))
  have hqk : ((blockSim M e dec).run (11 * k) (bz M e (padCfg M c Nf Nf))).state.q
      = (M.run k c).state := by
    rw [hrun]
    rfl
  exact hh k hklt (Or.inl (hqk ▸ hq))

/-! ## 4. 前 `11*N` 步逐步相同 + 相位义务 ① -/

/-- 前 `11*N` 步 `blockSimFin` 与 `blockSim` **逐字相同**。 -/
theorem blockSimFin_run_agree (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) :
    ∀ j, j ≤ 11 * Nf →
      (blockSimFin M e dec).run j (bz M e (padCfg M c Nf Nf))
        = (blockSim M e dec).run j (bz M e (padCfg M c Nf Nf)) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro hj
      have hjlt : j < 11 * Nf := by omega
      rw [PvsNP.BlankNorm.run_succ (M := blockSimFin M e dec) (n := j),
          PvsNP.BlankNorm.run_succ (M := blockSim M e dec) (n := j),
          ih (by omega)]
      exact blockSimFin_step_agree M e dec _
        (blockSimFin_guard_ne M e dec hdec c Nf hN hh j hjlt)

/-- **义务 ①**：前 `11*N` 步相位仍 `≠ halt`（⇒ `Station.safe` 零前提）。 -/
theorem blockSimFin_ph_ne (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c)) (j : ℕ) (hj : j ≤ 11 * Nf) :
    ((blockSimFin M e dec).run j (bz M e (padCfg M c Nf Nf))).state.ph ≠ Ph.halt := by
  rw [blockSimFin_run_agree M e dec hdec c Nf hN hh j hj]
  exact PvsNP.MulVarInBridge.blockSim_run_ph_ne M e dec j _
    (by show Ph.r0 ≠ Ph.halt; decide)

/-! ## 5. 义务 ②：第 `11*N + 1` 步落地 `accept`，带子不动 -/

/-- **义务 ②（落地）**：已知 `blockSim` 第 `11*N` 步落在 `bz (padCfg (M.run N c) i j)`，
则 `blockSimFin` 第 `11*N + 1` 步落到 `accept`，且带子**逐字相同**。 -/
theorem blockSimFin_exit (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (Nf : ℕ) (hN : 0 < Nf)
    (hh : ∀ k, k < Nf → ¬ M.halted (M.run k c))
    (hacc : (M.run Nf c).state = M.accept) (i j : ℕ)
    (hrun : (blockSim M e dec).run (11 * Nf) (bz M e (padCfg M c Nf Nf))
        = bz M e (padCfg M (M.run Nf c) i j)) :
    (blockSimFin M e dec).run (11 * Nf + 1) (bz M e (padCfg M c Nf Nf))
      = ⟨(blockSimFin M e dec).accept,
          (bz M e (padCfg M (M.run Nf c) i j)).left,
          (bz M e (padCfg M (M.run Nf c) i j)).head,
          (bz M e (padCfg M (M.run Nf c) i j)).right⟩ := by
  have h1 := blockSimFin_run_agree M e dec hdec c Nf hN hh (11 * Nf) le_rfl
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
  rw [PvsNP.BlankNorm.step_eq_move (M := blockSimFin M e dec) (q := cfg.state) (l := cfg.left)
        (a := cfg.head) (r := cfg.right) (q' := (blockSimFin M e dec).accept) (a' := cfg.head)
        (d := Dir.stay) hδ hnh]
  rfl

/-! ## 6. `Station` 模板（`station_of_blockSim` 的同款，机器换成 `blockSimFin`） -/

/-- **`blockSimFin` 的 `Station` 模板**：`p n = 11 * N n + 1`。

* `hland`（`blockSim` 第 `11*N` 步的落点，`blockSim_run_full` 直接产出，含补白 `iF / jF`）；
* `hout`（落地带子 = `Out n` 的空白加宽版，逐个 `iF / jF` 给准）；
* `safe` **零额外前提**（义务 ①）。 -/
theorem blockSimFin_station (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g)
    (cIn : ℕ → Cfg Q Γ) (N : ℕ → ℕ) (Out : ℕ → Triple) (iF jF : ℕ → ℕ)
    (hN : ∀ n, 0 < N n)
    (hstart : ∀ n, (cIn n).state = M.start)
    (hhalt : ∀ n k, k < N n → ¬ M.halted (M.run k (cIn n)))
    (hacc : ∀ n, (M.run (N n) (cIn n)).state = M.accept)
    (hland : ∀ n, (blockSim M e dec).run (11 * N n)
        (bz M e (padCfg M (cIn n) (N n) (N n)))
        = bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n)))
    (hout : ∀ n, PaddedTape (Out n)
        ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right⟩) :
    Station (blockSimFin M e dec)
      (fun n => tap (bz M e (padCfg M (cIn n) (N n) (N n)))) Out
      (fun n => 11 * N n + 1) where
  blank_none := rfl
  exit := by
    intro n
    have hof : ofTap (blockSimFin M e dec).start (tap (bz M e (padCfg M (cIn n) (N n) (N n))))
        = bz M e (padCfg M (cIn n) (N n) (N n)) := by
      have h := PvsNP.MulVarInBridge.ofTap_bz M e dec (padCfg M (cIn n) (N n) (N n))
        (by rw [padCfg_state]; exact hstart n)
      simpa [blockSimFin] using h
    refine ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
            (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
            (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right, ?_, hout n⟩
    rw [hof]
    exact blockSimFin_exit M e dec hdec (cIn n) (N n) (hN n) (hhalt n) (hacc n)
      (iF n) (jF n) (hland n)
  safe := by
    intro n j hj
    have hof : ofTap (blockSimFin M e dec).start (tap (bz M e (padCfg M (cIn n) (N n) (N n))))
        = bz M e (padCfg M (cIn n) (N n) (N n)) := by
      have h := PvsNP.MulVarInBridge.ofTap_bz M e dec (padCfg M (cIn n) (N n) (N n))
        (by rw [padCfg_state]; exact hstart n)
      simpa [blockSimFin] using h
    rw [hof]
    have hle : j ≤ 11 * N n := by omega
    have hne := blockSimFin_ph_ne M e dec hdec (cIn n) (N n) (hN n) (hhalt n) j hle
    refine ⟨?_, ?_⟩
    · intro hcon
      exact hne (congrArg (fun s : BState Q Γ => s.ph) hcon)
    · intro hcon
      exact hne (congrArg (fun s : BState Q Γ => s.ph) hcon)

end MulVarBlockFin
end PvsNP
