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

end StepA
end PvsNP

#print axioms PvsNP.StepA.eraseCell_run_state
#print axioms PvsNP.StepA.pushx_run_state
