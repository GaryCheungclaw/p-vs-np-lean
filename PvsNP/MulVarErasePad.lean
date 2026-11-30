import PvsNP.MulVarPolyStationFix

/-!
# L203 · 抹模板引理抬到「尾空白」版

`MulVarErase.mvErase_run` 只处理入口右尾恰好是 `hz^1` 的情形。后段对齐
（`MulVarPolySeam` 的卡点）需要入口右尾是 `hz^c`（`c ≥ 1`）的版本：
前段 `Station.exit` 的出口带带 `jF` 个补白块，`encBlk hz = some false×4 ≠ none`
使 `PaddedTape` 的 `none` 加宽吃不掉它们，于是后段入口右尾是 `hz^{jF+1}`。

本文件把四相（相 1..4）逐个参数化尾长，然后交出

* `mvErase_run_gen`：入口 `hw^m ++ hx :: hw^b ++ hz^c`（`c ≥ 1`），
  出口 `hw^m ++ hz^{b+c+1}`，步数仍是 `mvEraseSteps m b`。

内部相位用小参数 `d` 表示「尾长减一」（入口尾 `hz^{d+1}`，出口尾 `hz^{b+d+2}`），
主定理再用 `c = d + 1` 换回来，这样 `c = 1` 精确复刻 `mvErase_run`。
-/

namespace PvsNP
namespace MulVarErasePad

open PvsNP.HeadTM3
open PvsNP.MulVarErase

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 0. 定向量词版 `replicate` 引理（避免 `rw` 全局误触） -/

/-- `xz^{n+1} = x :: xz^n`（定向量词：`rw [rep_succ n x]` 只命中该指数）。 -/
theorem rep_succ (n : ℕ) (x : ΓH) : List.replicate (n+1) x = x :: List.replicate n x :=
  List.replicate_succ

/-- `xz^a ++ xz^c = xz^{a+c}`。 -/
theorem rep_add (a c : ℕ) (x : ΓH) :
    List.replicate a x ++ List.replicate c x = List.replicate (a+c) x :=
  (List.replicate_add a c x).symm

/-! ## 1. 四相（尾长参数化） -/

/-- 相 1（尾 `hz^{d+1}`）：右行过 `hw^m`，把模板首格 `hx` 改写成 `hz`。 -/
theorem phase1_gen (m b d : ℕ) (P' : List ΓH) :
    (mvErase b).run (m + 1)
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate (d+1) hz))))
      = cfH 1 (hz :: (List.replicate m hw ++ hz :: P'))
          (List.replicate b hw ++ List.replicate (d+1) hz) := by
  rw [TM.run_add (m := m)]
  rw [walkR_hw b 0 (by omega) (by omega) (d0_hw b) m (hz :: P')
        (hx :: (List.replicate b hw ++ List.replicate (d+1) hz))]
  rw [run_one]
  rw [step_right_me b 0 1 hx hz (by omega) (by omega) (d0_hx b)
        (List.replicate m hw ++ hz :: P') (List.replicate b hw ++ List.replicate (d+1) hz)]

/-- 相 2（尾 `hz^{d+1}`）：把模板 `hw^b` 逐个抹成 `hz`，再左移一格。 -/
theorem phase2_gen (m b d : ℕ) (P' : List ΓH) :
    (mvErase b).run (b + 1)
        (cfH 1 (hz :: (List.replicate m hw ++ hz :: P'))
          (List.replicate b hw ++ List.replicate (d+1) hz))
      = cfH 2 (List.replicate b hz ++ (List.replicate m hw ++ hz :: P'))
          (List.replicate (d+2) hz) := by
  rw [TM.run_add (m := b)]
  rw [PvsNP.MulVarPolyStationFix.blankR_gen b b (hz :: (List.replicate m hw ++ hz :: P'))
        (List.replicate (d+1) hz)]
  rw [run_one, MulU.rep_cons_eq]
  rw [rep_succ b hz, List.cons_append]
  rw [rep_succ d hz]
  rw [step_left_me b 1 2 hz hz (by omega) (by omega) (d1_hz b) hz
        (List.replicate b hz ++ (List.replicate m hw ++ hz :: P')) (List.replicate d hz)]
  rw [← rep_succ d hz, ← rep_succ (d+1) hz]

/-- 相 3（`m ≥ 1`，尾 `hz^{d+1}`）：左走 `b+1` 格，落到块末 `hw`。 -/
theorem phase3_pos_gen (m' b d : ℕ) (P' : List ΓH) :
    (mvErase b).run (b + 1)
        (cfH 2 (List.replicate b hz ++ (List.replicate (m'+1) hw ++ hz :: P'))
          (List.replicate (d+2) hz))
      = cfH (3 + b) (List.replicate m' hw ++ hz :: P')
          (hw :: List.replicate (b + d + 2) hz) := by
  rw [TM.run_add (m := b)]
  rw [show List.replicate (d+2) hz = hz :: List.replicate (d+1) hz from by
        rw [show d + 2 = (d+1) + 1 from by omega, rep_succ]]
  rw [walkL_hz b b 2 (List.replicate (m'+1) hw ++ hz :: P') (List.replicate (d+1) hz)
        (by omega) (by omega)]
  rw [run_one]
  rw [show List.replicate (m'+1) hw ++ hz :: P'
        = hw :: (List.replicate m' hw ++ hz :: P') from by
        rw [rep_succ m' hw, List.cons_append]]
  rw [rep_succ b hz, List.cons_append]
  have hd : (mvErase b).δ (2+b) hz = (3+b, hz, Dir.left) :=
    (d_ph3_hz b (2+b) (by omega) (by omega)).trans (by
      rw [show 2 + b + 1 = 3 + b from by omega])
  rw [step_left_me b (2+b) (3+b) hz hz (by omega) (by omega) hd hw
        (List.replicate m' hw ++ hz :: P')
        (List.replicate b hz ++ List.replicate (d+1) hz)]
  rw [rep_add b (d+1) hz, show b + (d+1) = b + d + 1 from by omega,
      ← rep_succ (b + d + 1) hz, show (b + d + 1) + 1 = b + d + 2 from by omega]

/-- 相 3（`m = 0`，尾 `hz^{d+1}`）：左走 `b+1` 格，落到左垫空白。 -/
theorem phase3_zero_gen (b d : ℕ) (P' : List ΓH) :
    (mvErase b).run (b + 1)
        (cfH 2 (List.replicate b hz ++ (hz :: P')) (List.replicate (d+2) hz))
      = cfH (3+b) P' (List.replicate (b + d + 3) hz) := by
  rw [MulU.rep_cons_eq b hz P']
  rw [show List.replicate (d+2) hz = hz :: List.replicate (d+1) hz from by
        rw [show d + 2 = (d+1) + 1 from by omega, rep_succ]]
  rw [walkL_hz b (b+1) 2 P' (List.replicate (d+1) hz) (by omega) (by omega)]
  rw [show 2 + (b+1) = 3 + b from by omega]
  rw [rep_add (b+1+1) (d+1) hz, show (b+1+1) + (d+1) = b + d + 3 from by omega]

/-- 相 4（`m ≥ 1`，尾 `hz^{d+1}`）：左走回块首、再右移一格。 -/
theorem phase4_pos_gen (m' b d : ℕ) (P' : List ΓH) :
    (mvErase b).run ((m'+1) + 1)
        (cfH (3+b) (List.replicate m' hw ++ hz :: P') (hw :: List.replicate (b + d + 2) hz))
      = cfH (4+b) (hz :: P')
          (List.replicate (m'+1) hw ++ List.replicate (b + d + 2) hz) := by
  rw [TM.run_add (m := m'+1)]
  rw [walkL_hw_pad b m' P' (List.replicate (b + d + 2) hz)]
  rw [run_one, step_fin_me b P' (List.replicate (m'+1) hw ++ List.replicate (b + d + 2) hz)]

/-- 相 4（`m = 0`）：右移一格，落到块首 `hz`。 -/
theorem phase4_zero_gen (b d : ℕ) (P' : List ΓH) :
    (mvErase b).run 1 (cfH (3+b) P' (hz :: List.replicate (b + d + 2) hz))
      = cfH (4+b) (hz :: P') (List.replicate (b + d + 2) hz) := by
  rw [run_one, step_fin_me b P' (List.replicate (b + d + 2) hz)]

/-! ## 2. 主定理：尾空白 `c ≥ 1` 版 -/

/-- **`mvErase_run_gen`**：入口右尾 `hz^c`（`c ≥ 1`），`2m+2b+4` 步后出口 =
干净块 `hw^m ++ hz^{b+c+1}`。`c = 1` 时精确退化为 `mvErase_run`。 -/
theorem mvErase_run_gen (m b c : ℕ) (hc : 1 ≤ c) (P' : List ΓH) :
    (mvErase b).run (mvEraseSteps m b)
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate c hz))))
      = cfH (4+b) (hz :: P') (List.replicate m hw ++ List.replicate (b + c + 1) hz) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  rcases Nat.eq_zero_or_pos m with hm0 | hmp
  · subst hm0
    have h1 := phase1_gen 0 b d P'
    have h2 := phase2_gen 0 b d P'
    have h3 := phase3_zero_gen b d P'
    unfold mvEraseSteps
    rw [show 2 * 0 + 2 * b + 4 = 1 + (b + 1 + (b + 1 + 1)) from by omega]
    rw [TM.run_add (m := 1), h1]
    rw [TM.run_add (m := b + 1), h2]
    rw [show List.replicate 0 hw = ([] : List ΓH) from rfl, List.nil_append]
    rw [TM.run_add (m := b + 1), h3]
    rw [show List.replicate (b + d + 3) hz = hz :: List.replicate (b + d + 2) hz from by
          rw [show b + d + 3 = (b + d + 2) + 1 from by omega, rep_succ]]
    rw [phase4_zero_gen b d P']
    rw [List.nil_append, show b + d.succ + 1 = b + d + 2 from by omega]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hmp)
    have h1 := phase1_gen (m'+1) b d P'
    have h2 := phase2_gen (m'+1) b d P'
    have h3 := phase3_pos_gen m' b d P'
    have h4 := phase4_pos_gen m' b d P'
    unfold mvEraseSteps
    rw [show 2 * (m'+1) + 2 * b + 4
          = (m'+1+1) + (b + 1 + (b + 1 + (m'+1+1))) from by omega]
    rw [TM.run_add (m := m'+1+1), h1]
    rw [TM.run_add (m := b + 1), h2]
    rw [TM.run_add (m := b + 1), h3]
    rw [h4]
    rw [show b + d.succ + 1 = b + d + 2 from by omega]

/-! ## 3. 沿途状态 ≠ `4+b`（尾空白版），供 `mvEraseFin` 的 `hhalt` 用 -/

/-- **尾空白版 `erase_state_ne_four`**：`mvErase b` 从尾为 `hz^c`（`c ≥ 1`）的模板入口出发，
`mvEraseSteps m b` 步内状态 ≠ `4+b`。按四相切分，与原 `[hz]` 版同构，尾长参数化。 -/
theorem erase_state_ne_four_gen (m b c : ℕ) (hc : 1 ≤ c) (P' : List ΓH) :
    ∀ k, k < mvEraseSteps m b →
      ((mvErase b).run k
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate c hz))))).state ≠ 4 + b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  intro k hk
  have hk' : k < 2 * m + 2 * b + 4 := hk
  by_cases h1 : k ≤ m + 1
  · by_cases h1a : k ≤ m
    · have hrep : List.replicate m hw
          = List.replicate k hw ++ List.replicate (m - k) hw := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hrep, List.append_assoc, MulVarErase.walkR_hw b 0 (by omega) (by omega) (MulVarErase.d0_hw b) k (hz :: P')
            (List.replicate (m - k) hw ++ (hx :: (List.replicate b hw ++ List.replicate (d+1) hz))), MulVarErase.cfH_state]
      omega
    · have hk1 : k = m + 1 := by omega
      rw [hk1, phase1_gen m b d P', MulVarErase.cfH_state]
      omega
  · have hk1 : k = (m + 1) + (k - (m + 1)) := by omega
    by_cases h2 : k ≤ m + 1 + (b + 1)
    · rw [hk1, TM.run_add (m := m + 1), phase1_gen m b d P']
      by_cases h2a : k - (m + 1) ≤ b
      · have hrep : List.replicate b hw
            = List.replicate (k - (m + 1)) hw
              ++ List.replicate (b - (k - (m + 1))) hw := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hrep, List.append_assoc, PvsNP.MulVarPolyStationFix.blankR_gen b (k - (m + 1))
              (hz :: (List.replicate m hw ++ hz :: P'))
              (List.replicate (b - (k - (m + 1))) hw ++ List.replicate (d+1) hz), MulVarErase.cfH_state]
        omega
      · have hje : k - (m + 1) = b + 1 := by omega
        rw [hje, phase2_gen m b d P', MulVarErase.cfH_state]
        omega
    · by_cases h3 : k ≤ m + 1 + (b + 1) + (b + 1)
      · rw [show k = ((m + 1) + (b + 1)) + (k - ((m + 1) + (b + 1))) from by omega,
          TM.run_add (m := (m + 1) + (b + 1)), TM.run_add (m := m + 1),
          phase1_gen m b d P', phase2_gen m b d P']
        by_cases h3a : k - ((m + 1) + (b + 1)) ≤ b
        · rw [show List.replicate (d + 2) hz = hz :: List.replicate (d + 1) hz from by
              rw [show d + 2 = (d+1) + 1 from by omega, rep_succ]]
          have hrep : List.replicate b hz
              = List.replicate (k - ((m + 1) + (b + 1))) hz
                ++ List.replicate (b - (k - ((m + 1) + (b + 1)))) hz := by
            rw [← List.replicate_add]; congr 1; omega
          rw [hrep, List.append_assoc, MulVarErase.walkL_hz b (k - ((m + 1) + (b + 1))) 2
                (List.replicate (b - (k - ((m + 1) + (b + 1)))) hz
                  ++ (List.replicate m hw ++ hz :: P')) (List.replicate (d+1) hz) (by omega) (by omega),
              MulVarErase.cfH_state]
          omega
        · have hje : k - ((m + 1) + (b + 1)) = b + 1 := by omega
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · subst hm0
            rw [hje, List.replicate_zero, List.nil_append,
              phase3_zero_gen b d P', MulVarErase.cfH_state]
            omega
          · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hmp)
            rw [hje, phase3_pos_gen m' b d P', MulVarErase.cfH_state]
            omega
      · rcases Nat.eq_zero_or_pos m with hm0 | hmp
        · subst hm0
          exact absurd hk' (by omega)
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hmp)
          simp only [Nat.succ_eq_add_one]
          rw [show k = ((m' + 1 + 1) + (b + 1) + (b + 1))
                + (k - ((m' + 1 + 1) + (b + 1) + (b + 1))) from by omega,
            TM.run_add (m := (m' + 1 + 1) + (b + 1) + (b + 1)),
            TM.run_add (m := (m' + 1 + 1) + (b + 1)), TM.run_add (m := m' + 1 + 1),
            phase1_gen (m' + 1) b d P', phase2_gen (m' + 1) b d P',
            phase3_pos_gen m' b d P']
          rw [PvsNP.MulVarPolyStationFix.erase_phase4_state b m'
              (k - ((m' + 1 + 1) + (b + 1) + (b + 1))) P'
              (List.replicate (b + d + 2) hz) (by omega)]
          omega

/-! ## 4. `mvEraseFin` 的尾空白版整条 `run` -/

/-- **`mvEraseFin_run_gen`**：尾 `hz^c`（`c ≥ 1`）入口，`mvEraseSteps m b` 步后真正落到
受理态 `4+b`（= `mvEraseFin.accept`）。即后段 `Station` 的 `hacc` / 停机终点。 -/
theorem mvEraseFin_run_gen (m b c : ℕ) (hc : 1 ≤ c) (P' : List ΓH) :
    (PvsNP.MulVarPolyStationFix.mvEraseFin b).run (mvEraseSteps m b)
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate c hz))))
      = cfH (4 + b) (hz :: P') (List.replicate m hw ++ List.replicate (b + c + 1) hz) := by
  rw [PvsNP.MulVarPolyStationFix.mvEraseFin_run_eq_gen b (mvEraseSteps m b) _
        (MulVarErase.cfH_state 0 _ _) (erase_state_ne_four_gen m b c hc P'),
    mvErase_run_gen m b c hc P']

/-- **`mvEraseFin` 尾空白版真的停机**（落 `accept = 4+b`）。 -/
theorem mvEraseFin_halted_end_gen (m b c : ℕ) (hc : 1 ≤ c) (P' : List ΓH) :
    (PvsNP.MulVarPolyStationFix.mvEraseFin b).halted
      ((PvsNP.MulVarPolyStationFix.mvEraseFin b).run (mvEraseSteps m b)
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate c hz))))) := by
  rw [mvEraseFin_run_gen m b c hc P']
  refine Or.inl ?_
  rw [MulVarErase.cfH_state]
  rfl

/-- 后段 `hhalt`（尾空白版）：`mvEraseFin` 在整段 `mvEraseSteps` 内不停机。 -/
theorem mvEraseFin_noHalt_gen (m b c : ℕ) (hc : 1 ≤ c) (P' : List ΓH) :
    ∀ k, k < mvEraseSteps m b →
      ¬ (PvsNP.MulVarPolyStationFix.mvEraseFin b).halted
        ((PvsNP.MulVarPolyStationFix.mvEraseFin b).run k
          (cfH 0 (hz :: P')
            (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate c hz))))) := by
  intro k hk
  have h4 := erase_state_ne_four_gen m b c hc P' k hk
  have hrun := PvsNP.MulVarPolyStationFix.mvEraseFin_run_eq_gen b k _
        (MulVarErase.cfH_state 0 _ _)
        (fun i hi => erase_state_ne_four_gen m b c hc P' i (by omega))
  intro hh
  rw [hrun] at hh
  simp only [TM.halted, PvsNP.MulVarPolyStationFix.mvEraseFin_accept,
    PvsNP.MulVarPolyStationFix.mvEraseFin_reject] at hh
  rcases hh with h | h
  · exact h4 h
  · exact (PvsNP.MulVarPolySeam.mvErase_state_ne_reject b k
      (cfH 0 (hz :: P')
        (List.replicate m hw ++ (hx :: (List.replicate b hw ++ List.replicate c hz))))
      (MulVarErase.cfH_state 0 _ _)) h

end MulVarErasePad
end PvsNP

#print axioms PvsNP.MulVarErasePad.phase1_gen
#print axioms PvsNP.MulVarErasePad.phase2_gen
#print axioms PvsNP.MulVarErasePad.phase3_pos_gen
#print axioms PvsNP.MulVarErasePad.phase3_zero_gen
#print axioms PvsNP.MulVarErasePad.phase4_pos_gen
#print axioms PvsNP.MulVarErasePad.phase4_zero_gen
#print axioms PvsNP.MulVarErasePad.mvErase_run_gen
#print axioms PvsNP.MulVarErasePad.erase_state_ne_four_gen
#print axioms PvsNP.MulVarErasePad.mvEraseFin_run_gen
#print axioms PvsNP.MulVarErasePad.mvEraseFin_halted_end_gen
#print axioms PvsNP.MulVarErasePad.mvEraseFin_noHalt_gen
