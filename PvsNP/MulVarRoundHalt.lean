import PvsNP.MulVarRound

/-!
# L171 · 消掉 `mulRound` 唯一的假设 `hS`（`sepU` 全程不停机）

`sepU` 的相位结构：`scan`（右行 `m` 步）→ `write c`（写 `c` 个 `hw`）→
`sweep`（左行 `m + c + 1` 步）→ `halt0`（最后一步才进）。

**路线**：不用终点法（那要先算第 `sepSteps-1` 步，等于把 `sepU_run` 重跑一遍），
而是**逐相给状态**（两个小归纳 + `walkR_scan`），每相的状态都不是 `halt0`/`bad`
⇒ 整段不停机。三相覆盖 `i < sepSteps` 全部指标，零 `sorry`。

## 交付

| 定理 | 内容 |
|---|---|
| `write_phase` / `sweep_nohalt` | 写相、扫回相的中途状态（`write (c-k)` / `sweep`） |
| `sepU_hhalt` | `sepU c` 在 `sepSteps c m` 步内**全程不停机**（零前提） |
| `sepU_last_not_halted` | 原 `hS` 本身（第 `sepSteps-1` 步不停机），无条件 |
| `sepAdd_run_uncond` / `sepAdd_no_halt_uncond` / `mulRound_run_uncond` | 上面各定理的**无条件**版 |
-/

namespace PvsNP
namespace MulVarRoundHalt

open PvsNP.HeadTM3
open PvsNP.MulVarRound

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 状态分离：`scan` / `write k` / `sweep` 都不是停机态 -/

theorem scan_ne_halt0 : SepSt.scan ≠ SepSt.halt0 := by intro h; cases h
theorem scan_ne_bad : SepSt.scan ≠ SepSt.bad := by intro h; cases h
theorem sweep_ne_halt0 : SepSt.sweep ≠ SepSt.halt0 := by intro h; cases h
theorem sweep_ne_bad : SepSt.sweep ≠ SepSt.bad := by intro h; cases h
theorem write_ne_halt0 (k : ℕ) : SepSt.write k ≠ SepSt.halt0 := by intro h; cases h
theorem write_ne_bad (k : ℕ) : SepSt.write k ≠ SepSt.bad := by intro h; cases h

theorem not_halted_sepU_of_state {c : ℕ} {cfg : Cfg SepSt ΓH}
    (h1 : cfg.state ≠ SepSt.halt0) (h2 : cfg.state ≠ SepSt.bad) :
    ¬ (sepU c).halted cfg := by
  intro h
  rcases h with h | h
  · exact h1 h
  · exact h2 h

/-- `replicate` 可拆：`hw^{n+m} = hw^n ++ hw^m`（本仓库无 `List.replicate_add`）。 -/
theorem rep_add (n m : ℕ) :
    List.replicate (n + m) hw = List.replicate n hw ++ List.replicate m hw := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

/-! ## 2. 两相中途状态 -/

/-- 起点：`scan` 态、左带 `hz :: L₁`、右带 `hw^m ++ [hz]`。 -/
abbrev sepStart (m : ℕ) (L₁ : List ΓH) : Cfg SepSt ΓH :=
  cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz])

/-- **写相**：第 `m+1+k` 步（`k ≤ c`）时还差 `c-k` 个 `hw`。 -/
theorem write_phase (c m : ℕ) (L₁ : List ΓH) :
    ∀ k, k ≤ c →
      (sepU c).run (m + 1 + k) (sepStart m L₁)
        = cfS (SepSt.write (c - k))
            (List.replicate k hw ++ hx :: (List.replicate m hw ++ hz :: L₁)) [hz]
  | 0, _ => by
    show (sepU c).run (m + 1) (sepStart m L₁)
      = cfS (SepSt.write (c - 0)) (List.replicate 0 hw ++ hx :: (List.replicate m hw ++ hz :: L₁)) [hz]
    rw [TM.run_add (m := m) (n := 1), walkR_scan c m (hz :: L₁) [hz], run_one']
    rw [step_right c SepSt.scan (SepSt.write c) hz hx (by decide) (by decide) (dScan_hz c)
      (List.replicate m hw ++ hz :: L₁) ([] : List ΓH)]
    rfl
  | (k + 1), hk => by
    have hk1 : k ≤ c := by omega
    rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 from by omega,
      TM.run_add (m := m + 1 + k) (n := 1), write_phase c m L₁ k hk1, run_one']
    rw [show c - k = (c - k - 1) + 1 from by omega]
    rw [step_right c (SepSt.write ((c - k - 1) + 1)) (SepSt.write (c - k - 1)) hz hw
      (writeS_ne_halt0 (c - k - 1)) (writeS_ne_bad (c - k - 1)) (dWriteS_hz c (c - k - 1))
      (List.replicate k hw ++ hx :: (List.replicate m hw ++ hz :: L₁)) ([] : List ΓH)]
    rw [← List.cons_append, ← List.replicate_succ,
      show c - k - 1 = c - (k + 1) from by omega]
    rfl

/-- **扫回相中途不停机**：吃 `hw`/`hx` 的 `u`（加当前格 `a`）期间状态恒为 `sweep`。 -/
theorem sweep_nohalt (c : ℕ) :
    ∀ (k : ℕ) (U : List ΓH) (A b : ΓH) (L R : List ΓH),
      (∀ g ∈ U, g = hw ∨ g = hx) → (A = hw ∨ A = hx) → k ≤ U.length + 1 →
      ((sepU c).run k (cfS SepSt.sweep (U ++ b :: L) (A :: R))).state = SepSt.sweep
  | 0, U, A, b, L, R, _, _, _ => rfl
  | (k + 1), U, A, b, L, R, hU, hA, hk => by
    cases U with
    | nil =>
      have hk0 : k = 0 := by simp only [List.length_nil] at hk; omega
      subst hk0
      show ((sepU c).run 0 ((sepU c).step
        (cfS SepSt.sweep (b :: L) (A :: R)))).state = SepSt.sweep
      rcases hA with h | h
      · rw [h, step_left c SepSt.sweep SepSt.sweep hw hw (by decide) (by decide)
          (dSweep_hw c) b L R]
        rfl
      · rw [h, step_left c SepSt.sweep SepSt.sweep hx hx (by decide) (by decide)
          (dSweep_hx c) b L R]
        rfl
    | cons u0 us =>
      have hk' : k ≤ us.length + 1 := by simp only [List.length_cons] at hk; omega
      have hd : (sepU c).δ SepSt.sweep A = (SepSt.sweep, A, Dir.left) := by
        rcases hA with h | h
        · rw [h]; exact dSweep_hw c
        · rw [h]; exact dSweep_hx c
      show ((sepU c).run k ((sepU c).step
        (cfS SepSt.sweep ((u0 :: us) ++ b :: L) (A :: R)))).state = SepSt.sweep
      rw [List.cons_append, step_left c SepSt.sweep SepSt.sweep A A (by decide) (by decide) hd
        u0 (us ++ b :: L) R]
      exact sweep_nohalt c k us u0 b L (A :: R)
        (fun g hg => hU g (List.mem_cons_of_mem _ hg)) (hU u0 (List.mem_cons_self ..)) hk'

/-- `write 0` 撞 `hz`：变成 `sweep`，左行一格（`x0` 变成新读头）。 -/
theorem write0_step (c : ℕ) (x0 : ΓH) (Xs L₁ : List ΓH) :
    (sepU c).step (cfS (SepSt.write 0) (x0 :: (Xs ++ hz :: L₁)) [hz])
      = cfS SepSt.sweep (Xs ++ hz :: L₁) (x0 :: [hz]) := by
  rw [step_left c (SepSt.write 0) SepSt.sweep hz hz (by decide) (by decide) (dWrite0_hz c)
    x0 (Xs ++ hz :: L₁) ([] : List ΓH)]

/-! ## 3. `sepU_hhalt`：整段不停机 -/

theorem sepU_hhalt (c m : ℕ) (L₁ : List ΓH) :
    ∀ i, i < sepSteps c m → ¬ (sepU c).halted ((sepU c).run i (sepStart m L₁)) := by
  intro i hi
  have hlen : sepSteps c m = 2 * m + 2 * c + 4 := rfl
  rcases Nat.lt_or_ge i (m + 1) with hi1 | hi1
  · -- 扫相（`i ≤ m`）：`walkR_scan`
    have hk : i ≤ m := by omega
    have hR : List.replicate m hw ++ [hz]
        = List.replicate i hw ++ (List.replicate (m - i) hw ++ [hz]) := by
      rw [← List.append_assoc, ← rep_add, show i + (m - i) = m from by omega]
    have hst : ((sepU c).run i (sepStart m L₁)).state = SepSt.scan := by
      rw [show sepStart m L₁ = cfS SepSt.scan (hz :: L₁)
        (List.replicate i hw ++ (List.replicate (m - i) hw ++ [hz])) from by
        show cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]) = _
        rw [hR],
        walkR_scan c i (hz :: L₁) (List.replicate (m - i) hw ++ [hz]), cfS_state']
    exact not_halted_sepU_of_state (by rw [hst]; exact scan_ne_halt0)
      (by rw [hst]; exact scan_ne_bad)
  rcases Nat.lt_or_ge i (m + 1 + c + 1) with hi2 | hi2
  · -- 写相
    have hk : i - (m + 1) ≤ c := by omega
    have hidx : i = m + 1 + (i - (m + 1)) := by omega
    rw [hidx, write_phase c m L₁ (i - (m + 1)) hk]
    exact not_halted_sepU_of_state
      (by rw [cfS_state']; exact write_ne_halt0 _)
      (by rw [cfS_state']; exact write_ne_bad _)
  · -- 扫回相
    set k := i - (m + c + 2) with hkdef
    have hk : k ≤ c + m + 1 := by rw [hlen] at hi; omega
    have hidx : i = (m + c + 2) + k := by omega
    rw [hidx, TM.run_add (m := m + c + 2) (n := k)]
    have hstep : (sepU c).run (m + c + 2) (sepStart m L₁)
        = (sepU c).step ((sepU c).run (m + 1 + c) (sepStart m L₁)) := by
      rw [show m + c + 2 = (m + 1 + c) + 1 from by omega,
        TM.run_add (m := m + 1 + c) (n := 1), run_one']
    rw [hstep, write_phase c m L₁ c le_rfl]
    rw [show c - c = 0 from by omega]
    rcases Nat.eq_zero_or_pos c with hc | hc
    · -- `c = 0`：转身那格是 `hx`
      subst hc
      rw [show List.replicate 0 hw = [] from rfl, List.nil_append]
      rw [write0_step 0 hx (List.replicate m hw) L₁]
      have hsw := sweep_nohalt 0 k (List.replicate m hw) hx hz L₁ [hz]
        (fun g hg => Or.inl (mem_rep_hw hg)) (Or.inr rfl)
        (by rw [List.length_replicate]; omega)
      exact not_halted_sepU_of_state (by rw [hsw]; exact sweep_ne_halt0)
        (by rw [hsw]; exact sweep_ne_bad)
    · -- `c = c'+1`：转身那格是 `hw`
      obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
      have hcfg : List.replicate (c' + 1) hw ++ hx :: (List.replicate m hw ++ hz :: L₁)
          = hw :: ((List.replicate c' hw ++ hx :: List.replicate m hw) ++ (hz :: L₁)) := by
        rw [List.replicate_succ, List.cons_append]
        congr 1
        rw [← List.cons_append, ← List.append_assoc]
      rw [hcfg]
      rw [write0_step (c' + 1) hw (List.replicate c' hw ++ hx :: List.replicate m hw) L₁]
      have hsw := sweep_nohalt (c' + 1) k
        (List.replicate c' hw ++ hx :: List.replicate m hw) hw hz L₁ [hz]
        (fun g hg => by
          rcases List.mem_append.mp hg with h | h
          · exact Or.inl (mem_rep_hw h)
          · rcases List.mem_cons.mp h with rfl | h2
            · exact Or.inr rfl
            · exact Or.inl (mem_rep_hw h2))
        (Or.inl rfl)
        (by rw [List.length_append, List.length_cons, List.length_replicate,
          List.length_replicate]; omega)
      exact not_halted_sepU_of_state (by rw [hsw]; exact sweep_ne_halt0)
        (by rw [hsw]; exact sweep_ne_bad)

/-- `sepU_hhalt` 的显式 `cfS` 形状（`sepStart` 是 `abbrev`，直接给下游用）。 -/
theorem sepU_hhalt_cfS (c m : ℕ) (L₁ : List ΓH) :
    ∀ i, i < sepSteps c m →
      ¬ (sepU c).halted
        ((sepU c).run i (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))) :=
  sepU_hhalt c m L₁

/-- 原来的 `hS`（第 `sepSteps-1` 步不停机），现在**无条件**。 -/
theorem sepU_last_not_halted (c m : ℕ) (L₁ : List ΓH) :
    ¬ (sepU c).halted
      ((sepU c).run (sepSteps c m - 1)
        (cfS SepSt.scan (hz :: L₁) (List.replicate m hw ++ [hz]))) :=
  sepU_hhalt_cfS c m L₁ (sepSteps c m - 1) (by unfold sepSteps; omega)

/-! ## 4. 无条件版（`hS` 已内消） -/

theorem sepAdd_run_uncond (c m : ℕ) (L₁ : List ΓH) :
    (sepAdd c).run (sepAddSteps c m)
      (cfS (Sum.inl SepSt.scan) (hz :: L₁) (List.replicate m hw ++ [hz]))
      = cfS (Sum.inr 9) (hz :: (hz :: L₁)) (List.replicate (m + c) hw ++ [hz]) :=
  sepAdd_run c m L₁
    (sepU_hhalt c m L₁ (sepSteps c m - 1) (by unfold sepSteps; omega))

theorem sepAdd_no_halt_uncond (c m : ℕ) (L₁ : List ΓH) :
    ∀ i, i < sepAddSteps c m →
      ¬ (sepAdd c).halted
        ((sepAdd c).run i ⟨Sum.inl SepSt.scan, hz :: L₁,
          hdOf (List.replicate m hw ++ [hz]), tlOf (List.replicate m hw ++ [hz])⟩) :=
  sepAdd_no_halt c m L₁
    (sepU_hhalt c m L₁ (sepSteps c m - 1) (by unfold sepSteps; omega))

theorem mulRound_run_uncond (a b c : ℕ) (L : List ΓH) :
    (mulRound c).run (mulRoundSteps a b c)
      (cfS (Sum.inl 0) L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfS (Sum.inr (Sum.inr 9)) (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + c) hw ++ [hz]) :=
  mulRound_run a b c L
    (sepU_hhalt c (a * b) (List.replicate (a + b) hz ++ L)
      (sepSteps c (a * b) - 1) (by unfold sepSteps; omega))

end MulVarRoundHalt
end PvsNP
