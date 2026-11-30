import PvsNP.MulVarHornerTM

/-!
# L182 · 闭合 `hornerTM` 唯一的未闭合前提 `COk`

L177 交的 `hornerTM_runK` 带前提 `COk`：复制相 `dupT = roundMove b` 在前
`dupTSteps` 步内内态恒 `≥ 9`（绝不早触工作终态 `0`）。本文件把它**证出来**：

1. `0` 是吸收态：`step_state_zero` / `run_state_zero`（`rmδ c 0 g = (0,g,stay)`）。
2. 单步「`≥ 9` 要么出 `0`、要么仍 `≥ 9`」：`rmδ_zero_or_ge9` / `step_zero_or_ge9`。
3. **倒数第二态**：`roundMove` 跑 `roundMoveSteps m c - 1` 步时态恒为 `11 + c`
   （`back_state` + 四相端点拼接 `penult_ge9`）。`0` 只在最后一步出现。
4. 于是「若某步出 `0`，则吸收到倒数第二态也 `0`」，与 3 矛盾 ⇒ 全程 `≥ 9`
   （`roundMove_ge9`）。`COk` 随之对 `K` 归纳成立（`COk_all`）。
5. `hornerTM_runK_uncond`：`hornerTM_runK` 的**无条件**版本。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarHornerTMOk

open PvsNP.HeadTM3
open PvsNP.MulVarRound
open PvsNP.MulVarHornerTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem cfH_state_eq (q : ℕ) (L R : List ΓH) : (cfH q L R).state = q := by
  cases R <;> rfl

theorem rmδ_zero (c : ℕ) (g : ΓH) : PvsNP.RoundMove.rmδ c 0 g = (0, g, Dir.stay) := by
  simp [PvsNP.RoundMove.rmδ]

/-! ## 1. `0` 是吸收态 -/

/-- 态的 `0` 一步之后仍是 `0`（`rmδ c 0 g = (0,g,stay)`）。 -/
theorem step_state_zero (c : ℕ) (cfg : Cfg ℕ ΓH) (h : cfg.state = 0) :
    ((PvsNP.RoundMove.roundMove c).step cfg).state = 0 := by
  rcases cfg with ⟨q, l, g, r⟩
  simp only at h
  subst h
  have hh : ¬ (PvsNP.RoundMove.roundMove c).halted ⟨0, l, g, r⟩ := by
    simp [TM.halted, PvsNP.RoundMove.roundMove]
  rw [TM.step, if_neg hh]
  have hd : (PvsNP.RoundMove.roundMove c).δ 0 g = (0, g, Dir.stay) := rmδ_zero c g
  rw [hd]
  rfl

/-- 吸收：态 `0` 跑任意步仍是 `0`。 -/
theorem run_state_zero (c : ℕ) (k : ℕ) (cfg : Cfg ℕ ΓH) (h : cfg.state = 0) :
    ((PvsNP.RoundMove.roundMove c).run k cfg).state = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [TM.run_succ]; exact step_state_zero c _ ih

/-! ## 2. 单步：`≥ 9` ⇒ 出 `0` 或仍 `≥ 9` -/

theorem rmδ_zero_or_ge9 (c q : ℕ) (hq : 9 ≤ q) (g : ΓH) :
    (PvsNP.RoundMove.rmδ c q g).1 = 0 ∨ 9 ≤ (PvsNP.RoundMove.rmδ c q g).1 := by
  simp only [PvsNP.RoundMove.rmδ]
  repeat (first | split | omega)

theorem step_zero_or_ge9 (c q : ℕ) (hq : 9 ≤ q) (l : List ΓH) (g : ΓH) (r : List ΓH) :
    ((PvsNP.RoundMove.roundMove c).step ⟨q, l, g, r⟩).state = 0 ∨
      9 ≤ ((PvsNP.RoundMove.roundMove c).step ⟨q, l, g, r⟩).state := by
  have hh : ¬ (PvsNP.RoundMove.roundMove c).halted ⟨q, l, g, r⟩ := by
    simp [TM.halted, PvsNP.RoundMove.roundMove]
    omega
  rw [TM.step, if_neg hh]
  rcases h : (PvsNP.RoundMove.roundMove c).δ q g with ⟨q', a', d'⟩
  have hq' : q' = 0 ∨ 9 ≤ q' := by
    have h1 := rmδ_zero_or_ge9 c q hq g
    rw [show PvsNP.RoundMove.rmδ c q g = (q', a', d') from h] at h1
    simpa using h1
  rcases hq' with h0 | hge
  · left
    cases d' <;> cases l <;> cases r <;> simp [TM.move, h0]
  · right
    cases d' <;> cases l <;> cases r <;> simp [TM.move, hge]

/-! ## 3. 倒数第二态：回程相内态恒为 `11 + c` -/

/-- 回程相（`11+c`）左行：`j ≤ m+1` 步内态恒为 `11+c`（读头类型为 `hx` 或 `hw`）。
`hx` 是入口（在 `hx` 处起步）；`hw` 是走起来以后读头一直在 `hw` 上。 -/
theorem back_state (c : ℕ) (P' : List ΓH) :
    ∀ (m j : ℕ) (h : ΓH) (R : List ΓH), (h = hx ∨ h = hw) → j ≤ m + 1 →
      ((PvsNP.RoundMove.roundMove c).run j
        (cfH (11 + c) (List.replicate m hw ++ hz :: P') (h :: R))).state = 11 + c := by
  intro m
  induction m with
  | zero =>
    intro j h R hh hj
    rcases j with _ | j
    · rw [show (PvsNP.RoundMove.roundMove c).run 0
          (cfH (11 + c) (List.replicate 0 hw ++ hz :: P') (h :: R))
        = cfH (11 + c) (List.replicate 0 hw ++ hz :: P') (h :: R) from rfl]
      rw [cfH_state_eq]
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [TM.run_succ]
      show ((PvsNP.RoundMove.roundMove c).step
        (cfH (11 + c) (hz :: P') (h :: R))).state = 11 + c
      rcases hh with h1 | h1
      · subst h1
        rw [PvsNP.RoundMove.step_left c (11 + c) (11 + c) hx hx (by omega) (by omega)
          (PvsNP.RoundMove.d_walk_hx c) hz P' R]
        rw [cfH_state_eq]
      · subst h1
        rw [PvsNP.RoundMove.step_left c (11 + c) (11 + c) hw hw (by omega) (by omega)
          (PvsNP.RoundMove.d_walk_hw c) hz P' R]
        rw [cfH_state_eq]
  | succ m ih =>
    intro j h R hh hj
    rcases j with _ | j
    · rw [show (PvsNP.RoundMove.roundMove c).run 0
          (cfH (11 + c) (List.replicate (m + 1) hw ++ hz :: P') (h :: R))
        = cfH (11 + c) (List.replicate (m + 1) hw ++ hz :: P') (h :: R) from rfl]
      rw [cfH_state_eq]
    · rw [show (PvsNP.RoundMove.roundMove c).run (j + 1)
          (cfH (11 + c) (List.replicate (m + 1) hw ++ hz :: P') (h :: R)) =
          (PvsNP.RoundMove.roundMove c).run j
            ((PvsNP.RoundMove.roundMove c).step
              (cfH (11 + c) (List.replicate (m + 1) hw ++ hz :: P') (h :: R)))
        from rfl]
      have hstep : (PvsNP.RoundMove.roundMove c).step
            (cfH (11 + c) (List.replicate (m + 1) hw ++ hz :: P') (h :: R)) =
          cfH (11 + c) (List.replicate m hw ++ hz :: P') (hw :: h :: R) := by
        rw [show List.replicate (m + 1) hw ++ hz :: P'
              = hw :: (List.replicate m hw ++ hz :: P') from by
          rw [List.replicate_succ, List.cons_append]]
        rcases hh with h1 | h1
        · subst h1
          exact PvsNP.RoundMove.step_left c (11 + c) (11 + c) hx hx (by omega) (by omega)
            (PvsNP.RoundMove.d_walk_hx c) hw (List.replicate m hw ++ hz :: P') R
        · subst h1
          exact PvsNP.RoundMove.step_left c (11 + c) (11 + c) hw hw (by omega) (by omega)
            (PvsNP.RoundMove.d_walk_hw c) hw (List.replicate m hw ++ hz :: P') R
      rw [hstep]
      exact ih j hw (h :: R) (Or.inr rfl) (by omega)

/-- **`penult_ge9`**：`roundMove` 跑 `roundMoveSteps m c - 1` 步时内态 `= 11 + c`（`≥ 9`）。
这是「`0` 只在最后一步出现」的定量版。 -/
theorem penult_ge9 (m c : ℕ) (P' : List ΓH) :
    9 ≤ ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps m c - 1)
          (cfH 9 (hz :: P') (List.replicate m hw ++ [hz]))).state := by
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · subst hc0
    rw [show PvsNP.RoundMove.roundMoveSteps m 0 - 1 = (m + 1) + (1 + (m + 1)) from by
      unfold PvsNP.RoundMove.roundMoveSteps; omega]
    rw [TM.run_add (m := m + 1), TM.run_add (m := 1)]
    rw [PvsNP.RoundMove.scan_phase 0 m P']
    rw [PvsNP.RoundMove.approach_zero m P']
    rw [show ((PvsNP.RoundMove.roundMove 0).run (m + 1)
        (cfH 11 (List.replicate m hw ++ hz :: P') (hx :: [hz]))).state = 11 + 0 from
      back_state 0 P' m (m + 1) hx [hz] (Or.inl rfl) (le_refl _)]
    omega
  · rw [show PvsNP.RoundMove.roundMoveSteps m c - 1
        = (m + 1) + (c + (c + 1 + (m + 1))) from by
      unfold PvsNP.RoundMove.roundMoveSteps; omega]
    rw [TM.run_add (m := m + 1), PvsNP.RoundMove.scan_phase c m P']
    rw [TM.run_add (m := c),
      PvsNP.RoundMove.emit_run c (hx :: (List.replicate m hw ++ hz :: P'))]
    rw [TM.run_add (m := c + 1), PvsNP.RoundMove.approach_pos c hc m P']
    rw [show ((PvsNP.RoundMove.roundMove c).run (m + 1)
        (cfH (11 + c) (List.replicate m hw ++ hz :: P')
          (hx :: (List.replicate c hw ++ [hz])))).state = 11 + c from
      back_state c P' m (m + 1) hx (List.replicate c hw ++ [hz]) (Or.inl rfl) (le_refl _)]
    omega

/-! ## 4. 全程 `≥ 9` -/

/-- **`roundMove_ge9`**：`roundMove` 从入口跑满 `roundMoveSteps m c` 步内，内态恒 `≥ 9`
（`0` 只在最后一步出现，故 `i < N` 时 `≥ 9`）。 -/
theorem roundMove_ge9 (c m : ℕ) (P' : List ΓH) :
    ∀ i, i < PvsNP.RoundMove.roundMoveSteps m c →
      9 ≤ ((PvsNP.RoundMove.roundMove c).run i
            (cfH 9 (hz :: P') (List.replicate m hw ++ [hz]))).state := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [show (PvsNP.RoundMove.roundMove c).run 0
        (cfH 9 (hz :: P') (List.replicate m hw ++ [hz]))
      = cfH 9 (hz :: P') (List.replicate m hw ++ [hz]) from rfl, cfH_state_eq]
  | succ i ih =>
    intro hi
    have hi' : i < PvsNP.RoundMove.roundMoveSteps m c := by omega
    set E := cfH 9 (hz :: P') (List.replicate m hw ++ [hz]) with hE
    have hge : 9 ≤ ((PvsNP.RoundMove.roundMove c).run i E).state := ih hi'
    set cfg := (PvsNP.RoundMove.roundMove c).run i E with hcfg
    have hrun : (PvsNP.RoundMove.roundMove c).run (i + 1) E
        = (PvsNP.RoundMove.roundMove c).step cfg := by
      rw [TM.run_succ, hcfg]
    rw [hrun]
    rcases cfg with ⟨q, l, g, r⟩
    simp only at hge
    rcases step_zero_or_ge9 c q hge l g r with h0 | h9
    · exfalso
      have h1 : ((PvsNP.RoundMove.roundMove c).run (i + 1) E).state = 0 := by
        rw [hrun]; exact h0
      have hN : ((PvsNP.RoundMove.roundMove c).run
          (PvsNP.RoundMove.roundMoveSteps m c - 1 - (i + 1))
          ((PvsNP.RoundMove.roundMove c).run (i + 1) E)).state = 0 :=
        run_state_zero c _ _ h1
      rw [← TM.run_add] at hN
      have heq : i + 1 + (PvsNP.RoundMove.roundMoveSteps m c - 1 - (i + 1))
          = PvsNP.RoundMove.roundMoveSteps m c - 1 := by omega
      rw [heq] at hN
      rw [hE] at hN
      have hp := penult_ge9 m c P'
      omega
    · exact h9

/-! ## 5. `COk` 无条件成立 -/

/-- **`COk_all`**：`COk b c K a L` 对一切参数成立（复制相全程不早触 `0`）。 -/
theorem COk_all (b c : ℕ) (K : ℕ) : ∀ (a : ℕ) (L : List ΓH), COk b c K a L := by
  induction K with
  | zero => intro a L; exact True.intro
  | succ K ih =>
    intro a L
    refine ⟨?_, ih (a * b + c) (hz :: (List.replicate (a + b + 1) hz ++ L))⟩
    have h := roundMove_ge9 b (a * b + c) (List.replicate (a + b + 1) hz ++ L)
    simpa only [PvsNP.MulVarHorner.dupT, PvsNP.TmplReemit.tmplReemit,
      PvsNP.MulVarHorner.dupTSteps, PvsNP.TmplReemit.tmplReemitSteps] using h

/-! ## 6. 无条件版 `hornerTM_runK` -/

/-- **`hornerTM_runK_uncond`**：`COk` 消掉后的 `K` 轮 Horner 迭代。 -/
theorem hornerTM_runK_uncond (b c : ℕ) (K : ℕ) (a : ℕ) (L : List ΓH) :
    (hornerTM b c (K + 1)).run (runLenC b c (K + 1) a)
        (cfS (HSt.running (K + 1) mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfS (HSt.running 0 (Sum.inr 0))
          (List.replicate (blankC b c (K + 1) a) hz ++ L)
          (List.replicate (accC b c (K + 1) a) hw
            ++ (hx :: (List.replicate b hw ++ [hz]))) :=
  hornerTM_runK b c K a L (COk_all b c (K + 1) a L)

end MulVarHornerTMOk
end PvsNP
