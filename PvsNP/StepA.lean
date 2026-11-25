import PvsNP.StepChain12
import PvsNP.StepErase
import PvsNP.StepWrite
import PvsNP.StepCopy2

/-!
# T3 阶段 1→6 串机：`stepA`

把阶段表的六段串成一台机器：

```
1 readState   (W+1)                     ：读状态格（涂成 x^(q+1)），停在 `s` 上
2 phaseFindHead (|A|*W + a + 3)         ：从 `s` 右扫到头格的 `x`
3 moveRight   ((W-(a+2)) + v + 3)       ：把 `x` 挪到下一格（新头格）
4 eraseCell   (2v+5)                    ：擦掉新头格的一元段
5 pushx       (4*(v+1)+2)               ：把 `x` 推到新格左端
6 copyRun     ((k+1)*(2*pad+8)+(pad+2k+8))：把源段 `o^(k+1)` 抄进格内
```

接口错配与解法记在 `stepA_run` 上方。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepA

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. `eraseCell` 的前缀安全（状态 `0/1/2`，不进 `3` 接受 / `4` 拒绝） -/

/-- 抹段期间状态恒为 `1`。 -/
theorem eraseCell_erase_state : ∀ (k i : ℕ) (L R : List ΓL), i ≤ k + 1 →
    (StepErase.eraseCell.run i ⟨1, List.replicate k o ++ z :: L, o, R⟩).state = (1 : Fin 5)
  | 0, i, L, R, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · rw [show List.replicate 0 o ++ z :: L = z :: L from by
            rw [List.replicate_zero, List.nil_append]]
      rw [StepErase.er_step_o z L R]
  | k + 1, i, L, R, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ k + 1 := by omega
      rw [show List.replicate (k + 1) o ++ z :: L = o :: (List.replicate k o ++ z :: L) from by
        rw [List.replicate_succ, List.cons_append]]
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepErase.er_step_o o (List.replicate k o ++ z :: L) R]
      exact eraseCell_erase_state k j L (w :: R) hj

/-- 回来那段（状态 `2` 跳 `w`）期间状态恒为 `2`。 -/
theorem eraseCell_back_state : ∀ (k i : ℕ) (L R : List ΓL) (g : ΓL), i ≤ k + 1 →
    (StepErase.eraseCell.run i ⟨2, L, w, List.replicate k w ++ g :: R⟩).state = (2 : Fin 5)
  | 0, i, L, R, g, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · rw [show List.replicate 0 w ++ g :: R = g :: R from by
        rw [List.replicate_zero, List.nil_append]]
      simp [TM.run, TM.step, TM.halted, StepErase.eraseCell, TM.move]
  | k + 1, i, L, R, g, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ k + 1 := by omega
      rw [show List.replicate (k + 1) w ++ g :: R = w :: (List.replicate k w ++ g :: R) from by
        rw [List.replicate_succ, List.cons_append]]
      rw [show j + 1 = 1 + j by omega, TM.run_add]
      rw [show StepErase.eraseCell.run 1 ⟨2, L, w, w :: (List.replicate k w ++ g :: R)⟩
          = ⟨2, w :: L, w, List.replicate k w ++ g :: R⟩ from by
          simp [TM.run, TM.step, TM.halted, StepErase.eraseCell, TM.move]]
      exact eraseCell_back_state k j (w :: L) R g hj

/-- **擦格机前缀安全**：`2v+5` 步之内（`i ≤ 2v+4`）状态只会是 `0/1/2`。 -/
theorem eraseCell_run_state (v pad : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ 2 * v + 4) :
    (StepErase.eraseCell.run i ⟨0, List.replicate (v + 1) o ++ z :: L, x,
        List.replicate pad w ++ R⟩).state ≠ (3 : Fin 5) ∧
    (StepErase.eraseCell.run i ⟨0, List.replicate (v + 1) o ++ z :: L, x,
        List.replicate pad w ++ R⟩).state ≠ (4 : Fin 5) := by
  rcases i with _ | i1
  · refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have e1 : StepErase.eraseCell.run 1
      ⟨0, List.replicate (v + 1) o ++ z :: L, x, List.replicate pad w ++ R⟩
      = ⟨1, List.replicate v o ++ z :: L, o, x :: (List.replicate pad w ++ R)⟩ := by
    rw [show List.replicate (v + 1) o ++ z :: L = o :: (List.replicate v o ++ z :: L) from by
      rw [List.replicate_succ, List.cons_append]]
    exact StepErase.er_step0 (List.replicate v o ++ z :: L) (List.replicate pad w ++ R)
  rw [show i1 + 1 = 1 + i1 by omega, TM.run_add, e1]
  by_cases h1 : i1 ≤ v + 1
  · rw [eraseCell_erase_state v i1 L (x :: (List.replicate pad w ++ R)) h1]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · obtain ⟨k, hk⟩ : ∃ k, i1 = (v + 1) + 1 + k := ⟨i1 - (v + 1) - 1, by omega⟩
    subst hk
    have hk2 : k ≤ v + 1 := by omega
    rw [show (v + 1) + 1 + k = (v + 1) + (1 + k) by omega, TM.run_add,
      StepErase.er_erase v L (x :: (List.replicate pad w ++ R))]
    rw [TM.run_add, StepErase.er_step_z_rep v L (x :: (List.replicate pad w ++ R))]
    rw [eraseCell_back_state v k (z :: L) (List.replicate pad w ++ R) x hk2]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]

/-! ## 2. `pushx` 的前缀安全（状态 `0/2/3/4`，不进 `1` 接受 / `5` 拒绝） -/

/-- 一次对换的第 1 步。 -/
theorem pushx_s1 (m : ℕ) (L R : List ΓL) :
    StepWrite.pushx.run 1 ⟨0, List.replicate (m + 1) w ++ z :: L, x, R⟩
      = ⟨2, List.replicate m w ++ z :: L, w, x :: R⟩ := by
  rw [show List.replicate (m + 1) w ++ z :: L = w :: (List.replicate m w ++ z :: L) from by
    rw [List.replicate_succ, List.cons_append]]
  simp [TM.run, TM.step, TM.halted, StepWrite.pushx, TM.move,
    show (0 : Fin 6) ≠ 1 from by decide, show (0 : Fin 6) ≠ 5 from by decide]

/-- 一次对换的第 2 步。 -/
theorem pushx_s2 (m : ℕ) (L R : List ΓL) :
    StepWrite.pushx.run 1 ⟨2, List.replicate m w ++ z :: L, w, x :: R⟩
      = ⟨3, x :: (List.replicate m w ++ z :: L), x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, StepWrite.pushx, TM.move,
    show (2 : Fin 6) ≠ 1 from by decide, show (2 : Fin 6) ≠ 5 from by decide]

/-- 一次对换的第 3 步。 -/
theorem pushx_s3 (m : ℕ) (L R : List ΓL) :
    StepWrite.pushx.run 1 ⟨3, x :: (List.replicate m w ++ z :: L), x, R⟩
      = ⟨4, x :: (List.replicate m w ++ z :: L), w, R⟩ := by
  simp [TM.run, TM.step, TM.halted, StepWrite.pushx, TM.move,
    show (3 : Fin 6) ≠ 1 from by decide, show (3 : Fin 6) ≠ 5 from by decide]

/-- 一次对换的第 4 步。 -/
theorem pushx_s4 (m : ℕ) (L R : List ΓL) :
    StepWrite.pushx.run 1 ⟨4, x :: (List.replicate m w ++ z :: L), w, R⟩
      = ⟨0, List.replicate m w ++ z :: L, x, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, StepWrite.pushx, TM.move,
    show (4 : Fin 6) ≠ 1 from by decide, show (4 : Fin 6) ≠ 5 from by decide]

/-- 一次对换的 4 步之内状态只会是 `0/2/3/4`。 -/
theorem pushx_swap_state (m i : ℕ) (L R : List ΓL) (hi : i ≤ 4) :
    (StepWrite.pushx.run i ⟨0, List.replicate (m + 1) w ++ z :: L, x, R⟩).state
        ≠ (1 : Fin 6) ∧
    (StepWrite.pushx.run i ⟨0, List.replicate (m + 1) w ++ z :: L, x, R⟩).state
        ≠ (5 : Fin 6) := by
  interval_cases i
  · refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · rw [pushx_s1 m L R]; refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, pushx_s1 m L R, pushx_s2 m L R]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · rw [show (3 : ℕ) = (1 + 1) + 1 from rfl, TM.run_add, TM.run_add,
      pushx_s1 m L R, pushx_s2 m L R, pushx_s3 m L R]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · rw [show (4 : ℕ) = ((1 + 1) + 1) + 1 from rfl, TM.run_add, TM.run_add, TM.run_add,
      pushx_s1 m L R, pushx_s2 m L R, pushx_s3 m L R, pushx_s4 m L R]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]

/-- 走 `j` 次对换期间（`i ≤ 4j`）状态只会是 `0/2/3/4`。 -/
theorem pushx_iter_state : ∀ (j i m : ℕ) (L R : List ΓL), i ≤ 4 * j →
    (StepWrite.pushx.run i ⟨0, List.replicate (j + m) w ++ z :: L, x, R⟩).state
        ≠ (1 : Fin 6) ∧
    (StepWrite.pushx.run i ⟨0, List.replicate (j + m) w ++ z :: L, x, R⟩).state
        ≠ (5 : Fin 6)
  | 0, i, m, L, R, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  | j + 1, i, m, L, R, hi => by
    rcases Nat.lt_or_ge i 5 with h | h
    · have hi4 : i ≤ 4 := by omega
      rw [show j + 1 + m = (j + m) + 1 by omega]
      exact pushx_swap_state (j + m) i L R hi4
    · obtain ⟨i2, rfl⟩ : ∃ i2, i = 4 + i2 := ⟨i - 4, by omega⟩
      have hi2 : i2 ≤ 4 * j := by omega
      rw [TM.run_add, StepWrite.pushx_move (j + 1 + m) L R (by omega),
        show j + 1 + m - 1 = j + m from by omega]
      exact pushx_iter_state j i2 m L (w :: R) hi2

/-- 收尾两步的第 1 步（状态 `2`）。 -/
theorem pushx_finish1 (L R : List ΓL) :
    StepWrite.pushx.run 1 ⟨0, z :: L, x, R⟩ = ⟨2, L, z, x :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, StepWrite.pushx, TM.move,
    show (0 : Fin 6) ≠ 1 from by decide, show (0 : Fin 6) ≠ 5 from by decide]

/-- **`pushx` 前缀安全**：`4*(v+1)+2` 步之内（`i ≤ 4*(v+1)+1`）状态只会是 `0/2/3/4`。 -/
theorem pushx_run_state (v pad : ℕ) (L R : List ΓL) (i : ℕ)
    (hi : i ≤ 4 * (v + 1) + 1) :
    (StepWrite.pushx.run i ⟨0, List.replicate (v + 1) w ++ z :: L, x,
        List.replicate pad w ++ R⟩).state ≠ (1 : Fin 6) ∧
    (StepWrite.pushx.run i ⟨0, List.replicate (v + 1) w ++ z :: L, x,
        List.replicate pad w ++ R⟩).state ≠ (5 : Fin 6) := by
  by_cases h : i ≤ 4 * (v + 1)
  · have h' := pushx_iter_state (v + 1) i 0 L (List.replicate pad w ++ R) (by omega)
    simpa using h'
  · obtain ⟨i2, rfl⟩ : ∃ i2, i = 4 * (v + 1) + i2 := ⟨i - 4 * (v + 1), by omega⟩
    have hi2 : i2 = 1 := by omega
    subst hi2
    rw [TM.run_add, StepWrite.pushx_iter (v + 1) 0 L (List.replicate pad w ++ R),
      show v + 1 + 0 = v + 1 from by omega, List.replicate_zero, List.nil_append,
      pushx_finish1]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]

/-! ## 3. `copyRun` 的前缀安全（状态 `0/1/2/3/5/6/7`，不进 `8` 接受 / `9` 拒绝） -/

/-- 两段的「不停机」接起来。 -/
theorem cr_safe_add {c c1 : Cfg (Fin 10) ΓL} {t1 t2 : ℕ}
    (hrun : StepWrite.copyRun.run t1 c = c1)
    (h1 : ∀ i < t1, (StepWrite.copyRun.run i c).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i c).state ≠ (9 : Fin 10))
    (h2 : ∀ i < t2, (StepWrite.copyRun.run i c1).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i c1).state ≠ (9 : Fin 10)) :
    ∀ i < t1 + t2, (StepWrite.copyRun.run i c).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i c).state ≠ (9 : Fin 10) := by
  intro i hi
  rcases Nat.lt_or_ge i t1 with h | h
  · exact h1 i h
  · obtain ⟨i2, rfl⟩ : ∃ i2, i = t1 + i2 := ⟨i - t1, by omega⟩
    rw [TM.run_add, hrun]
    exact h2 i2 (by omega)

/-- `toSep` 那段（状态恒 `0`）。 -/
theorem cr_toSep : ∀ (n i : ℕ) (A S : List ΓL) (g : ΓL), g ≠ s → i ≤ n + 1 →
    (StepWrite.copyRun.run i ⟨0, A, g, List.replicate n w ++ s :: S⟩).state = (0 : Fin 10)
  | 0, i, A, S, g, hg, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · rw [show List.replicate 0 w ++ s :: S = s :: S from by simp]
      exact congrArg Cfg.state (StepWrite.toSep 0 A S g hg)
  | n + 1, i, A, S, g, hg, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ n + 1 := by omega
      rw [show List.replicate (n + 1) w ++ s :: S = w :: (List.replicate n w ++ s :: S) from by
        simp [List.replicate_succ]]
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepWrite.step_right A w (List.replicate n w ++ s :: S) g hg]
      exact cr_toSep n j (g :: A) S w (by decide) hj

/-- 一步跨进状态 `1`（在 `s` 上）。 -/
theorem cr_atS (A S : List ΓL) (b : ΓL) :
    (StepWrite.copyRun.run 1 ⟨0, A, s, b :: S⟩).state = (1 : Fin 10) := by
  rw [StepWrite.step_enter A b S]

/-- 一步跨进状态 `2`（在 `o` 上）。 -/
theorem cr_atO (A S : List ΓL) :
    (StepWrite.copyRun.run 1 ⟨1, A, o, S⟩).state = (2 : Fin 10) := by
  rw [StepWrite.step_consume A S]

/-- 跳过源段 `y`（状态 `1` 然后 `2`）。 -/
theorem cr_skipY : ∀ (jj i : ℕ) (A S : List ΓL), i ≤ jj + 2 →
    (StepWrite.copyRun.run i ⟨1, A, y, List.replicate jj y ++ o :: S⟩).state
        ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i ⟨1, A, y, List.replicate jj y ++ o :: S⟩).state
        ≠ (9 : Fin 10)
  | 0, i, A, S, hi => by
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rw [show List.replicate 0 y ++ o :: S = o :: S from by simp]
    rcases h with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · rw [StepWrite.step_skipY A o S]; refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · rw [show 2 = 1 + 1 from rfl, TM.run_add, StepWrite.step_skipY A o S,
        StepWrite.step_consume (y :: A) S]
      refine ⟨?_, ?_⟩ <;> simp [TM.run]
  | jj + 1, i, A, S, hi => by
    rcases i with _ | j
    · refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · have hj : j ≤ jj + 2 := by omega
      rw [show List.replicate (jj + 1) y ++ o :: S = y :: (List.replicate jj y ++ o :: S) from by
        simp [List.replicate_succ]]
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepWrite.step_skipY A y (List.replicate jj y ++ o :: S)]
      exact cr_skipY jj j (y :: A) S hj

/-- 跳到源段终止符（状态 `1` 然后 `5`）。 -/
theorem cr_skipZ : ∀ (jj i : ℕ) (A S : List ΓL), i ≤ jj + 2 →
    (StepWrite.copyRun.run i ⟨1, A, y, List.replicate jj y ++ z :: S⟩).state
        ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i ⟨1, A, y, List.replicate jj y ++ z :: S⟩).state
        ≠ (9 : Fin 10)
  | 0, i, A, S, hi => by
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rw [show List.replicate 0 y ++ z :: S = z :: S from by simp]
    rcases h with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · rw [StepWrite.step_skipY A z S]; refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · rw [show 2 = 1 + 1 from rfl, TM.run_add, StepWrite.step_skipY A z S,
        StepWrite.step_z5 (y :: A) S]
      refine ⟨?_, ?_⟩ <;> simp [TM.run]
  | jj + 1, i, A, S, hi => by
    rcases i with _ | j
    · refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · have hj : j ≤ jj + 2 := by omega
      rw [show List.replicate (jj + 1) y ++ z :: S = y :: (List.replicate jj y ++ z :: S) from by
        simp [List.replicate_succ]]
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepWrite.step_skipY A y (List.replicate jj y ++ z :: S)]
      exact cr_skipZ jj j (y :: A) S hj

/-- 往左回到 `x`（状态 `2` 然后 `3`）。 -/
theorem cr_backToX : ∀ (A : List ΓL) (B : List ΓL) (g : ΓL) (S : List ΓL) (i : ℕ),
    (∀ c ∈ A, c ≠ x) → g ≠ x → i ≤ A.length + 2 →
    (StepWrite.copyRun.run i ⟨2, A ++ x :: B, g, S⟩).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i ⟨2, A ++ x :: B, g, S⟩).state ≠ (9 : Fin 10)
  | [], B, g, S, i, _, hg, hi => by
    have hi2 : i ≤ 2 := by simpa using hi
    rw [List.nil_append]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · rw [StepWrite.step_leftNE x B g S hg]; refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · rw [show 2 = 1 + 1 from rfl, TM.run_add, StepWrite.step_leftNE x B g S hg,
        StepWrite.step_atX B (g :: S)]
      refine ⟨?_, ?_⟩ <;> simp [TM.run]
  | c :: A, B, g, S, i, hA, hg, hi => by
    have hc : c ≠ x := hA c (by simp)
    have hA' : ∀ d ∈ A, d ≠ x := fun d hd => hA d (by simp [hd])
    rcases i with _ | j
    · refine ⟨?_, ?_⟩ <;> simp [TM.run]
    · have hj : j ≤ A.length + 2 := by
        simp only [List.length_cons] at hi; omega
      rw [show c :: A ++ x :: B = c :: (A ++ x :: B) from by simp]
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepWrite.step_leftNE c (A ++ x :: B) g S hg]
      exact cr_backToX A B c (g :: S) j hA' hc hj

/-- 写 `o` + 推 `x`（状态 `3` → `6` → `0`）。 -/
theorem cr_write1 (A : List ΓL) (S : List ΓL) :
    StepWrite.copyRun.run 1 ⟨3, A, x, w :: S⟩ = ⟨6, o :: A, w, S⟩ := by
  simp [TM.run, TM.step, TM.halted, StepWrite.copyRun, TM.move,
    show (3 : Fin 10) ≠ 8 from by decide, show (3 : Fin 10) ≠ 9 from by decide]

theorem cr_write2 (A : List ΓL) (S : List ΓL) :
    StepWrite.copyRun.run 1 ⟨6, o :: A, w, S⟩ = ⟨0, o :: A, x, S⟩ := by
  simp [TM.run, TM.step, TM.halted, StepWrite.copyRun, TM.move,
    show (6 : Fin 10) ≠ 8 from by decide, show (6 : Fin 10) ≠ 9 from by decide]

theorem cr_write (A : List ΓL) (S : List ΓL) (i : ℕ) (hi : i ≤ 2) :
    (StepWrite.copyRun.run i ⟨3, A, x, w :: S⟩).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i ⟨3, A, x, w :: S⟩).state ≠ (9 : Fin 10) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · rw [cr_write1 A S]; refine ⟨?_, ?_⟩ <;> simp [TM.run]
  · rw [show 2 = 1 + 1 from rfl, TM.run_add, cr_write1 A S, cr_write2 A S]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]

/-- 左带子上跳过 `y`/`z`（状态恒 `5`）。 -/
theorem cr_leftY : ∀ (jj i : ℕ) (A : List ΓL) (g : ΓL) (S : List ΓL),
    (g = y ∨ g = z) → i ≤ jj + 1 →
    (StepWrite.copyRun.run i ⟨5, List.replicate jj y ++ s :: A, g, S⟩).state = (5 : Fin 10)
  | 0, i, A, g, S, hg, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · rw [show List.replicate 0 y ++ s :: A = s :: A from by simp]
      rcases hg with hg' | hg'
      · subst hg'; exact congrArg Cfg.state (StepWrite.step_left5Y s A S)
      · subst hg'; exact congrArg Cfg.state (StepWrite.step_left5Z s A S)
  | jj + 1, i, A, g, S, hg, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ jj + 1 := by omega
      rw [show List.replicate (jj + 1) y ++ s :: A = y :: (List.replicate jj y ++ s :: A) from by
        simp [List.replicate_succ]]
      have hstep : StepWrite.copyRun.run 1
          ⟨5, y :: (List.replicate jj y ++ s :: A), g, S⟩
          = ⟨5, List.replicate jj y ++ s :: A, y, g :: S⟩ := by
        rcases hg with hg' | hg'
        · subst hg'; exact StepWrite.step_left5Y y (List.replicate jj y ++ s :: A) S
        · subst hg'; exact StepWrite.step_left5Z y (List.replicate jj y ++ s :: A) S
      rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      exact cr_leftY jj j A y (g :: S) (Or.inl rfl) hj

/-- 在 `s` 上一步跨进状态 `7`。 -/
theorem cr_atS5 (A : List ΓL) (g : ΓL) (S : List ΓL) :
    (StepWrite.copyRun.run 1 ⟨5, A, s, g :: S⟩).state = (7 : Fin 10) := by
  rw [StepWrite.step_atS5 A g S]

/-- 还源（状态恒 `7`，最后一步才进 `8`）。 -/
theorem cr_restore : ∀ (kk i : ℕ) (L R : List ΓL), i ≤ kk + 1 →
    (StepWrite.copyRun.run i ⟨7, L, y, List.replicate kk y ++ z :: R⟩).state = (7 : Fin 10)
  | 0, i, L, R, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · rw [show List.replicate 0 y ++ z :: R = z :: R from by simp]
      exact congrArg Cfg.state (StepWrite.step_undo L z R)
  | kk + 1, i, L, R, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ kk + 1 := by omega
      rw [show List.replicate (kk + 1) y ++ z :: R = y :: (List.replicate kk y ++ z :: R) from by
        simp [List.replicate_succ]]
      rw [show j + 1 = 1 + j by omega, TM.run_add, StepWrite.step_undo L y (List.replicate kk y ++ z :: R)]
      exact cr_restore kk j (o :: L) R hj

/-- `a :: (a^n ++ X) = a^(n+1) ++ X` -/
theorem cons_rep (n : ℕ) (a : ΓL) (X : List ΓL) :
    a :: (List.replicate n a ++ X) = List.replicate (n + 1) a ++ X := by
  rw [List.replicate_succ, List.cons_append]

/-- `a^n ++ a :: X = a^(n+1) ++ X` -/
theorem rep_cons : ∀ (n : ℕ) (a : ΓL) (X : List ΓL),
    List.replicate n a ++ a :: X = List.replicate (n + 1) a ++ X
  | 0, a, X => rfl
  | n + 1, a, X => by
    rw [show List.replicate (n + 1) a = a :: List.replicate n a from rfl, List.cons_append,
      rep_cons n a X, cons_rep]

/-! ### 3.1 一整轮（`j = 0` 与 `j > 0`） -/

theorem cr_round_zero (pad k : ℕ) (L R : List ΓL) (hpad : 1 ≤ pad) (i : ℕ)
    (hi : i ≤ 2 * pad + 7) :
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k 0 L R)).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k 0 L R)).state ≠ (9 : Fin 10) := by
  simp only [StepWrite.phaseA, List.replicate_zero, List.nil_append]
  have r1 : StepWrite.copyRun.run (pad + 1)
      ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨0, List.replicate pad w ++ x :: L, s, List.replicate (k + 1) o ++ z :: R⟩ :=
    StepWrite.toSep pad L (List.replicate (k + 1) o ++ z :: R) x (by decide)
  have b1 : ∀ i < pad + 1,
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (9 : Fin 10) :=
    fun i hi => by
      have h := cr_toSep pad i L (List.replicate (k + 1) o ++ z :: R) x (by decide) (by omega)
      rw [h]
      exact ⟨by decide, by decide⟩
  have r2 : StepWrite.copyRun.run 1
      ⟨0, List.replicate pad w ++ x :: L, s, List.replicate (k + 1) o ++ z :: R⟩
      = ⟨1, s :: (List.replicate pad w ++ x :: L), o,
          List.replicate k o ++ z :: R⟩ :=
    StepWrite.step_enter (List.replicate pad w ++ x :: L) o (List.replicate k o ++ z :: R)
  have b2 : ∀ i < 1,
      (StepWrite.copyRun.run i
        ⟨0, List.replicate pad w ++ x :: L, s, List.replicate (k + 1) o ++ z :: R⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate pad w ++ x :: L, s, List.replicate (k + 1) o ++ z :: R⟩).state
          ≠ (9 : Fin 10) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have r3 : StepWrite.copyRun.run 1
      ⟨1, s :: (List.replicate pad w ++ x :: L), o, List.replicate k o ++ z :: R⟩
      = ⟨2, s :: (List.replicate pad w ++ x :: L), y, List.replicate k o ++ z :: R⟩ :=
    StepWrite.step_consume (s :: (List.replicate pad w ++ x :: L)) (List.replicate k o ++ z :: R)
  have b3 : ∀ i < 1,
      (StepWrite.copyRun.run i
        ⟨1, s :: (List.replicate pad w ++ x :: L), o, List.replicate k o ++ z :: R⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨1, s :: (List.replicate pad w ++ x :: L), o, List.replicate k o ++ z :: R⟩).state
          ≠ (9 : Fin 10) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have hidx : (s :: List.replicate pad w).length + 2 = pad + 3 := by simp
  have r4 : StepWrite.copyRun.run (pad + 3)
      ⟨2, s :: (List.replicate pad w ++ x :: L), y, List.replicate k o ++ z :: R⟩
      = ⟨3, L, x, (s :: List.replicate pad w).reverse ++ y :: (List.replicate k o ++ z :: R)⟩ := by
    rw [show pad + 3 = (s :: List.replicate pad w).length + 2 from by simp]
    exact StepWrite.backToX (s :: List.replicate pad w) L y (List.replicate k o ++ z :: R)
      (by intro c hc; simp only [List.mem_cons, List.mem_replicate] at hc
          rcases hc with rfl | ⟨_, rfl⟩
          · exact (by decide : s ≠ x)
          · exact (by decide : w ≠ x))
      (by decide)
  have b4 : ∀ i < pad + 3,
      (StepWrite.copyRun.run i
        ⟨2, s :: (List.replicate pad w ++ x :: L), y, List.replicate k o ++ z :: R⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨2, s :: (List.replicate pad w ++ x :: L), y, List.replicate k o ++ z :: R⟩).state
          ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_backToX (s :: List.replicate pad w) L y (List.replicate k o ++ z :: R) i
      (by intro c hc; simp only [List.mem_cons, List.mem_replicate] at hc
          rcases hc with rfl | ⟨_, rfl⟩
          · exact (by decide : s ≠ x)
          · exact (by decide : w ≠ x))
      (by decide) (by omega)
    simpa using h
  have b5 : ∀ i < 2,
      (StepWrite.copyRun.run i ⟨3, L, x,
        (s :: List.replicate pad w).reverse ++ y :: (List.replicate k o ++ z :: R)⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨3, L, x,
        (s :: List.replicate pad w).reverse ++ y :: (List.replicate k o ++ z :: R)⟩).state
          ≠ (9 : Fin 10) := by
    have hw : List.replicate pad w = w :: List.replicate (pad - 1) w := by
      cases pad with
      | zero => omega
      | succ n => simp [List.replicate_succ]
    have hshape : (s :: List.replicate pad w).reverse ++ y :: (List.replicate k o ++ z :: R)
        = w :: (List.replicate (pad - 1) w ++ s :: y :: (List.replicate k o ++ z :: R)) := by
      have e1 : (s :: List.replicate pad w).reverse = List.replicate pad w ++ [s] := by simp
      rw [e1, hw]
      simp
    intro i hi
    rw [hshape]
    exact cr_write L (List.replicate (pad - 1) w ++ s :: y :: (List.replicate k o ++ z :: R)) i (by omega)
  have q12 : ∀ i < (pad + 1) + 1,
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := pad + 1) (t2 := 1) r1 b1 b2
  have r12 : StepWrite.copyRun.run ((pad + 1) + 1)
      ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨1, s :: (List.replicate pad w ++ x :: L), o, List.replicate k o ++ z :: R⟩ := by
    rw [TM.run_add, r1, r2]
  have q123 : ∀ i < ((pad + 1) + 1) + 1,
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := (pad + 1) + 1) (t2 := 1) r12 q12 b3
  have r123 : StepWrite.copyRun.run (((pad + 1) + 1) + 1)
      ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨2, s :: (List.replicate pad w ++ x :: L), y, List.replicate k o ++ z :: R⟩ := by
    rw [TM.run_add, r12, r3]
  have q1234 : ∀ i < (((pad + 1) + 1) + 1) + (pad + 3),
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := ((pad + 1) + 1) + 1) (t2 := pad + 3) r123 q123 b4
  have r1234 : StepWrite.copyRun.run ((((pad + 1) + 1) + 1) + (pad + 3))
      ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨3, L, x, (s :: List.replicate pad w).reverse ++ y :: (List.replicate k o ++ z :: R)⟩ := by
    rw [TM.run_add, r123, r4]
  have qall : ∀ i < ((((pad + 1) + 1) + 1) + (pad + 3)) + 2,
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
          ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := (((pad + 1) + 1) + 1) + (pad + 3)) (t2 := 2) r1234 q1234 b5
  exact qall i (by omega)


/-! ### 3.2 一整轮（`j = j'+1 > 0`） -/

theorem cr_round_pos (pad k j' : ℕ) (L R : List ΓL) (hjk : j' + 1 ≤ k) (hpad : j' + 2 ≤ pad)
    (i : ℕ) (hi : i ≤ 2 * pad + 7) :
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k (j' + 1) L R)).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k (j' + 1) L R)).state ≠ (9 : Fin 10) := by
  have hO : List.replicate (k + 1 - (j' + 1)) o = o :: List.replicate (k - j' - 1) o := by
    rw [show k + 1 - (j' + 1) = (k - j' - 1) + 1 by omega, List.replicate_succ]
  have hY : List.replicate (j' + 1) y = y :: List.replicate j' y := rfl
  have hW : List.replicate (pad - (j' + 1)) w = List.replicate (pad - j' - 1) w := by
    rw [show pad - (j' + 1) = pad - j' - 1 by omega]
  simp only [StepWrite.phaseA, hO, hY, hW]
  set S : List ΓL := List.replicate (k - j' - 1) o ++ z :: R with hS
  have hmem : ∀ c ∈ (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w), c ≠ x := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hc
    rcases hc with ⟨-, rfl⟩ | rfl | rfl | ⟨-, rfl⟩
    · exact show y ≠ x from by decide
    · exact show y ≠ x from by decide
    · exact show s ≠ x from by decide
    · exact show w ≠ x from by decide
  have r1 : StepWrite.copyRun.run (pad - j')
      ⟨0, List.replicate (j' + 1) o ++ L, x,
        List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩
      = ⟨0, List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L), s,
          y :: (List.replicate j' y ++ o :: S)⟩ := by
    rw [show pad - j' = (pad - j' - 1) + 1 by omega]
    exact StepWrite.toSep (pad - j' - 1) (List.replicate (j' + 1) o ++ L)
      (y :: (List.replicate j' y ++ o :: S)) x (by decide)
  have b1 : ∀ i < pad - j',
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (9 : Fin 10) :=
    fun i hi => by
      have h := cr_toSep (pad - j' - 1) i (List.replicate (j' + 1) o ++ L)
        (y :: (List.replicate j' y ++ o :: S)) x (by decide) (by omega)
      rw [h]
      exact ⟨by decide, by decide⟩
  have r2 : StepWrite.copyRun.run 1
      ⟨0, List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L), s,
        y :: (List.replicate j' y ++ o :: S)⟩
      = ⟨1, s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L)), y,
          List.replicate j' y ++ o :: S⟩ :=
    StepWrite.step_enter (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))
      y (List.replicate j' y ++ o :: S)
  have b2 : ∀ i < 1,
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L), s,
          y :: (List.replicate j' y ++ o :: S)⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L), s,
          y :: (List.replicate j' y ++ o :: S)⟩).state ≠ (9 : Fin 10) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have r3 : StepWrite.copyRun.run (j' + 2)
      ⟨1, s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L)), y,
        List.replicate j' y ++ o :: S⟩
      = ⟨2, List.replicate j' y ++ y ::
          (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))), y,
          S⟩ := by
    have h := StepWrite.skipY j'
      (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))) S
    simpa [hS] using h
  have b3 : ∀ i < j' + 2,
      (StepWrite.copyRun.run i
        ⟨1, s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L)), y,
          List.replicate j' y ++ o :: S⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨1, s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L)), y,
          List.replicate j' y ++ o :: S⟩).state ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_skipY j' i
      (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))) S (by omega)
    simpa using h
  have r4 : StepWrite.copyRun.run (pad + 3)
      ⟨2, List.replicate j' y ++ y ::
          (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))), y, S⟩
      = ⟨3, List.replicate (j' + 1) o ++ L, x,
          (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w).reverse
            ++ y :: S⟩ := by
    have hlen : (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w).length + 2
        = pad + 3 := by
      simp; omega
    rw [← hlen]
    have h := StepWrite.backToX (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w)
      (List.replicate (j' + 1) o ++ L) y S hmem (by decide)
    simpa [List.append_assoc] using h
  have b4 : ∀ i < pad + 3,
      (StepWrite.copyRun.run i
        ⟨2, List.replicate j' y ++ y ::
            (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))), y,
          S⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨2, List.replicate j' y ++ y ::
            (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))), y,
          S⟩).state ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_backToX (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w)
      (List.replicate (j' + 1) o ++ L) y S i hmem (by decide)
      (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
    simpa [List.append_assoc] using h
  have b5 : ∀ i < 2,
      (StepWrite.copyRun.run i ⟨3, List.replicate (j' + 1) o ++ L, x,
        (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w).reverse
          ++ y :: S⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨3, List.replicate (j' + 1) o ++ L, x,
        (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w).reverse
          ++ y :: S⟩).state ≠ (9 : Fin 10) := by
    intro i hi
    obtain ⟨pl, hpl⟩ : ∃ pl, pad - j' - 1 = pl + 1 := ⟨pad - j' - 2, by omega⟩
    rw [hpl]
    have hcons : ∀ (pl : ℕ) (X : List ΓL), List.replicate (pl + 1) w ++ X
        = w :: (List.replicate pl w ++ X) := by
      intro pl X
      rw [List.replicate_succ, List.cons_append]
    have hshape : (List.replicate j' y ++ y :: s :: List.replicate (pl + 1) w).reverse ++ y :: S
        = w :: (List.replicate pl w ++ ([s, y] ++ (List.replicate j' y ++ y :: S))) := by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
        List.singleton_append, List.append_assoc, List.nil_append]
      exact hcons pl ([s, y] ++ (List.replicate j' y ++ y :: S))
    rw [hshape]
    exact cr_write (List.replicate (j' + 1) o ++ L)
      (List.replicate pl w ++ ([s, y] ++ (List.replicate j' y ++ y :: S))) i (by omega)
  have q12 : ∀ i < (pad - j') + 1,
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := pad - j') (t2 := 1) r1 b1 b2
  have r12 : StepWrite.copyRun.run ((pad - j') + 1)
      ⟨0, List.replicate (j' + 1) o ++ L, x,
        List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩
      = ⟨1, s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L)), y,
          List.replicate j' y ++ o :: S⟩ := by
    rw [TM.run_add, r1, r2]
  have q123 : ∀ i < ((pad - j') + 1) + (j' + 2),
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := (pad - j') + 1) (t2 := j' + 2) r12 q12 b3
  have r123 : StepWrite.copyRun.run (((pad - j') + 1) + (j' + 2))
      ⟨0, List.replicate (j' + 1) o ++ L, x,
        List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩
      = ⟨2, List.replicate j' y ++ y ::
          (s :: (List.replicate (pad - j' - 1) w ++ x :: (List.replicate (j' + 1) o ++ L))), y,
          S⟩ := by
    rw [TM.run_add, r12, r3]
  have q1234 : ∀ i < (((pad - j') + 1) + (j' + 2)) + (pad + 3),
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := ((pad - j') + 1) + (j' + 2)) (t2 := pad + 3) r123 q123 b4
  have r1234 : StepWrite.copyRun.run ((((pad - j') + 1) + (j' + 2)) + (pad + 3))
      ⟨0, List.replicate (j' + 1) o ++ L, x,
        List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩
      = ⟨3, List.replicate (j' + 1) o ++ L, x,
          (List.replicate j' y ++ y :: s :: List.replicate (pad - j' - 1) w).reverse ++ y :: S⟩ := by
    rw [TM.run_add, r123, r4]
  have qall : ∀ i < ((((pad - j') + 1) + (j' + 2)) + (pad + 3)) + 2,
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - j' - 1) w ++ s :: (y :: (List.replicate j' y ++ o :: S))⟩).state
            ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := (((pad - j') + 1) + (j' + 2)) + (pad + 3)) (t2 := 2) r1234 q1234 b5
  exact qall i (by omega)


/-! ### 3.3 任意一轮 / 折叠 / 收尾 -/

theorem cr_round_state (pad k j : ℕ) (L R : List ΓL) (hjk : j ≤ k) (hpad : j + 1 ≤ pad)
    (i : ℕ) (hi : i ≤ 2 * pad + 7) :
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k j L R)).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k j L R)).state ≠ (9 : Fin 10) := by
  rcases j with _ | j'
  · exact cr_round_zero pad k L R (by omega) i hi
  · exact cr_round_pos pad k j' L R hjk (by omega) i hi

/-- `k+1` 轮之内不停机。 -/
theorem cr_fold_safe (pad k : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) :
    ∀ (m j i : ℕ), j + m ≤ k + 1 → i < m * (2 * pad + 8) →
      (StepWrite.copyRun.run i (StepWrite.phaseA pad k j L R)).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i (StepWrite.phaseA pad k j L R)).state ≠ (9 : Fin 10)
  | 0, j, i, _, hi => by omega
  | m + 1, j, i, hj, hi => by
    by_cases h : i < m * (2 * pad + 8)
    · exact cr_fold_safe pad k L R hpad m j i (by omega) h
    · obtain ⟨i2, hi2⟩ : ∃ i2, i = m * (2 * pad + 8) + i2 :=
        ⟨i - m * (2 * pad + 8), by omega⟩
      subst hi2
      have hsucc : (m + 1) * (2 * pad + 8)
          = m * (2 * pad + 8) + (2 * pad + 8) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : m * (2 * pad + 8) + i2 < m * (2 * pad + 8) + (2 * pad + 8) := by
        rw [← hsucc]; exact hi
      have hi2b : i2 < 2 * pad + 8 := Nat.lt_of_add_lt_add_left h2
      have hj2 : j + m ≤ k + 1 := by omega
      rw [TM.run_add, StepWrite.fold pad k L R hpad m j hj2]
      have hjk' : j + m ≤ k := by omega
      have hpad' : (j + m) + 1 ≤ pad := by omega
      have hi2' : i2 ≤ 2 * pad + 7 := by omega
      exact cr_round_state pad k (j + m) L R hjk' hpad' i2 hi2'

/-- 收尾 `pad + 2k + 8` 步之内不停机（最后一步才进 `8`）。 -/
theorem cr_finish_safe (pad k : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) (i : ℕ)
    (hi : i ≤ pad + 2 * k + 7) :
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k (k + 1) L R)).state ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i (StepWrite.phaseA pad k (k + 1) L R)).state ≠ (9 : Fin 10) := by
  have hO : List.replicate (k + 1 - (k + 1)) o = [] := by simp
  have hW : pad - (k + 1) = pad - k - 1 := by omega
  have hR : List.replicate 0 o ++ z :: R = z :: R := by simp
  simp only [StepWrite.phaseA, hO, hW, hR, List.nil_append]
  set A : List ΓL := List.replicate (pad - k - 1) w ++ x :: (List.replicate (k + 1) o ++ L) with hA
  have hYk : List.replicate (k + 1) y = y :: List.replicate k y := rfl
  have r1 : StepWrite.copyRun.run (pad - k)
      ⟨0, List.replicate (k + 1) o ++ L, x,
        List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩
      = ⟨0, A, s, List.replicate (k + 1) y ++ z :: R⟩ := by
    rw [show pad - k = (pad - k - 1) + 1 by omega]
    exact StepWrite.toSep (pad - k - 1) (List.replicate (k + 1) o ++ L)
      (List.replicate (k + 1) y ++ z :: R) x (by decide)
  have b1 : ∀ i < pad - k,
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (k + 1) o ++ L, x,
          List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state
            ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i
        ⟨0, List.replicate (k + 1) o ++ L, x,
          List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state
            ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_toSep (pad - k - 1) i (List.replicate (k + 1) o ++ L)
      (List.replicate (k + 1) y ++ z :: R) x (by decide) (by omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have r2 : StepWrite.copyRun.run 1
      ⟨0, A, s, List.replicate (k + 1) y ++ z :: R⟩
      = ⟨1, s :: A, y, List.replicate k y ++ z :: R⟩ := by
    rw [hYk]
    exact StepWrite.step_enter A y (List.replicate k y ++ z :: R)
  have b2 : ∀ i < 1,
      (StepWrite.copyRun.run i ⟨0, A, s, List.replicate (k + 1) y ++ z :: R⟩).state
        ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨0, A, s, List.replicate (k + 1) y ++ z :: R⟩).state
        ≠ (9 : Fin 10) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have r3 : StepWrite.copyRun.run (k + 2)
      ⟨1, s :: A, y, List.replicate k y ++ z :: R⟩
      = ⟨5, List.replicate (k + 1) y ++ s :: A, z, R⟩ := by
    have h := StepWrite.skipToZ k (s :: A) R
    rw [show List.replicate (k + 1) y ++ s :: A = List.replicate k y ++ y :: s :: A from
      (rep_cons k y (s :: A)).symm]
    exact h
  have b3 : ∀ i < k + 2,
      (StepWrite.copyRun.run i ⟨1, s :: A, y, List.replicate k y ++ z :: R⟩).state
        ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨1, s :: A, y, List.replicate k y ++ z :: R⟩).state
        ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_skipZ k i (s :: A) R (by omega)
    simpa using h
  have r4 : StepWrite.copyRun.run (k + 2)
      ⟨5, List.replicate (k + 1) y ++ s :: A, z, R⟩
      = ⟨5, A, s, List.replicate (k + 1) y ++ z :: R⟩ :=
    StepWrite.leftOverY (k + 1) A z R (Or.inr rfl)
  have b4 : ∀ i < k + 2,
      (StepWrite.copyRun.run i ⟨5, List.replicate (k + 1) y ++ s :: A, z, R⟩).state
        ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨5, List.replicate (k + 1) y ++ s :: A, z, R⟩).state
        ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_leftY (k + 1) i A z R (Or.inr rfl) (by omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have r5 : StepWrite.copyRun.run 1
      ⟨5, A, s, List.replicate (k + 1) y ++ z :: R⟩
      = ⟨7, s :: A, y, List.replicate k y ++ z :: R⟩ := by
    rw [hYk]
    exact StepWrite.step_atS5 A y (List.replicate k y ++ z :: R)
  have b5 : ∀ i < 1,
      (StepWrite.copyRun.run i ⟨5, A, s, List.replicate (k + 1) y ++ z :: R⟩).state
        ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨5, A, s, List.replicate (k + 1) y ++ z :: R⟩).state
        ≠ (9 : Fin 10) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have r6 : StepWrite.copyRun.run (k + 2)
      ⟨7, s :: A, y, List.replicate k y ++ z :: R⟩
      = ⟨8, List.replicate k o ++ o :: (s :: A), z, R⟩ :=
    StepWrite.copy_restore k (s :: A) R
  have b6 : ∀ i < k + 2,
      (StepWrite.copyRun.run i ⟨7, s :: A, y, List.replicate k y ++ z :: R⟩).state
        ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨7, s :: A, y, List.replicate k y ++ z :: R⟩).state
        ≠ (9 : Fin 10) := by
    intro i hi
    have h := cr_restore k i (s :: A) R (by omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> simp [TM.run]
  have q12 : ∀ i < (pad - k) + 1, (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := pad - k) (t2 := 1) r1 b1 b2
  have r12 : StepWrite.copyRun.run ((pad - k) + 1) ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩
      = ⟨1, s :: A, y, List.replicate k y ++ z :: R⟩ := by
    rw [TM.run_add, r1, r2]
  have q123 : ∀ i < ((pad - k) + 1) + (k + 2), (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := (pad - k) + 1) (t2 := k + 2) r12 q12 b3
  have r123 : StepWrite.copyRun.run (((pad - k) + 1) + (k + 2)) ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩
      = ⟨5, List.replicate (k + 1) y ++ s :: A, z, R⟩ := by
    rw [TM.run_add, r12, r3]
  have q1234 : ∀ i < (((pad - k) + 1) + (k + 2)) + (k + 2),
      (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := ((pad - k) + 1) + (k + 2)) (t2 := k + 2) r123 q123 b4
  have r1234 : StepWrite.copyRun.run ((((pad - k) + 1) + (k + 2)) + (k + 2)) ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩
      = ⟨5, A, s, List.replicate (k + 1) y ++ z :: R⟩ := by
    rw [TM.run_add, r123, r4]
  have q12345 : ∀ i < ((((pad - k) + 1) + (k + 2)) + (k + 2)) + 1,
      (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (8 : Fin 10) ∧
      (StepWrite.copyRun.run i ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩).state ≠ (9 : Fin 10) :=
    cr_safe_add (t1 := (((pad - k) + 1) + (k + 2)) + (k + 2)) (t2 := 1) r1234 q1234 b5
  have r12345 : StepWrite.copyRun.run (((((pad - k) + 1) + (k + 2)) + (k + 2)) + 1) ⟨0, List.replicate (k + 1) o ++ L, x, List.replicate (pad - k - 1) w ++ s :: (List.replicate (k + 1) y ++ z :: R)⟩
      = ⟨7, s :: A, y, List.replicate k y ++ z :: R⟩ := by
    rw [TM.run_add, r1234, r5]
  have hb : i < (((((pad - k) + 1) + (k + 2)) + (k + 2)) + 1) + (k + 2) := by omega
  exact cr_safe_add (t1 := ((((pad - k) + 1) + (k + 2)) + (k + 2)) + 1) (t2 := k + 2)
    r12345 q12345 b6 i hb

/-- **`copyRun` 主定理的前缀安全**：进接受态之前状态都在 `{0,1,2,3,5,6,7}`。 -/
theorem copyRun_run_state (k pad : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) (i : ℕ)
    (hi : i ≤ (k + 1) * (2 * pad + 8) + (pad + 2 * k + 8) - 1) :
    (StepWrite.copyRun.run i ⟨0, L, x,
        List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
      ≠ (8 : Fin 10) ∧
    (StepWrite.copyRun.run i ⟨0, L, x,
        List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩).state
      ≠ (9 : Fin 10) := by
  by_cases h : i < (k + 1) * (2 * pad + 8)
  · have h' := cr_fold_safe pad k L R hpad (k + 1) 0 i (by omega) h
    simpa [StepWrite.phaseA, List.replicate_zero, List.nil_append] using h'
  · obtain ⟨i2, hi2⟩ : ∃ i2, i = (k + 1) * (2 * pad + 8) + i2 :=
      ⟨i - (k + 1) * (2 * pad + 8), by omega⟩
    subst hi2
    have hi2b : i2 ≤ pad + 2 * k + 7 := by omega
    rw [show (⟨0, L, x, List.replicate pad w ++ s :: (List.replicate (k + 1) o ++ z :: R)⟩
        : Cfg (Fin 10) ΓL) = StepWrite.phaseA pad k 0 L R from by
      simp [StepWrite.phaseA]]
    rw [TM.run_add, StepWrite.fold pad k L R hpad (k + 1) 0 (by omega)]
    simpa using cr_finish_safe pad k L R hpad i2 hi2b

end StepA
end PvsNP
