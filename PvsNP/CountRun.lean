import PvsNP.CountFix
import PvsNP.Counter

/-!
# T5 第二轮：计数机的一轮自增（已证）

`CountFix.lean` 给了「在家」形状 `st1 bs`（状态 1、左边一格空白、头在最低位）和
进位主链 `carry_chain`。本文件把「一轮自增」正式交出去，给 T7 直接用。

## 交付

| 定理 | 意思 | 步数 |
|---|---|---|
| `step_false` | 最低位是 0，写 1 回家 | 4 |
| `step_carry` | 最低位是 1，前面 `j` 个 1 再一个 0 | `2j+6` |
| `step_overflow` | 全 1，跑出右端即接受 | `m+1` |
| `run_inc` | 上面两种非溢出情形合成一条：跑不超过 `2m+6` 步 | ≤ `2m+6` |
| `inc_true_split` | `inc` 在最高位是 1 时的唯一分解 | — |

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace Count


theorem overflow_chain (L : List (Option Bool)) :
    ∀ j : ℕ,
      countTM.run (j + 2) ⟨1, L, some true, List.replicate j (some true)⟩ =
        ⟨4, List.replicate (j + 1) (some false) ++ L, none, []⟩
  | 0 => by simp [TM.run, TM.step, TM.halted, countTM, TM.move]
  | j + 1 => by
    have hstep : countTM.run 1 ⟨1, L, some true, List.replicate (j + 1) (some true)⟩ =
        ⟨1, some false :: L, some true, List.replicate j (some true)⟩ := by
      simp [List.replicate_succ, TM.run, TM.step, TM.halted, countTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep, overflow_chain (some false :: L) j]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- 位串打包成带符号（`some`）。 -/
def pack (bs : List Bool) : List (Option Bool) := bs.map some

@[simp] theorem pack_nil : pack [] = [] := rfl
@[simp] theorem pack_cons (b : Bool) (bs : List Bool) : pack (b :: bs) = some b :: pack bs := rfl
theorem pack_append (bs cs : List Bool) : pack (bs ++ cs) = pack bs ++ pack cs := by
  simp [pack]
theorem pack_replicate (n : ℕ) (b : Bool) : pack (List.replicate n b) = List.replicate n (some b) := by
  simp [pack]

/-- 一轮：最低位是 0，写 1 回家（4 步）。 -/
theorem step_false (R : List Bool) :
    countTM.run 4 (st1 (pack (false :: R))) = st1 (pack (true :: R)) := by
  have h := cycle_zero (pack R)
  simpa [st1, pack] using h

/-- 一轮：最低位是 1，前面 `j` 个 1 再一个 0，进位后回家（`2j+6` 步）。 -/
theorem step_carry (j : ℕ) (R : List Bool) :
    countTM.run (2 * j + 6) (st1 (pack (true :: List.replicate j true ++ false :: R))) =
      st1 (pack (false :: List.replicate j false ++ true :: R)) := by
  have h := cycle_carry j (pack R)
  simp only [pack_append, pack_cons, pack_replicate] at h ⊢
  simpa [st1, List.replicate_succ] using h

/-- 一轮：全 1，跑出右端即接受（`m+1` 步，m 位）。 -/
theorem step_overflow (m : ℕ) :
    countTM.run (m + 1) (st1 (pack (List.replicate m true))) =
      ⟨4, List.replicate m (some false) ++ [none], none, []⟩ := by
  cases m with
  | zero => simp [st1, TM.run, TM.step, TM.halted, countTM, TM.move]
  | succ k =>
    have h := overflow_chain [none] k
    simp only [List.replicate_succ, pack_cons, pack_replicate] at h ⊢
    simpa [st1] using h

/-- 前导 1 的个数。 -/
def leadTrue : List Bool → ℕ
  | true :: r => leadTrue r + 1
  | _ => 0

theorem leadTrue_replicate (j : ℕ) (R : List Bool) :
    leadTrue (List.replicate j true ++ false :: R) = j := by
  induction j with
  | zero => simp [leadTrue]
  | succ k ih => simp [List.replicate_succ, leadTrue, ih]

/-- `inc` 在最高位是 1 时的唯一分解：`j` 个 1 后必然遇到 0，否则溢出。 -/
theorem inc_true_split : ∀ (R : List Bool) (s : List Bool), inc (true :: R) = some s →
    ∃ j R', R = List.replicate j true ++ false :: R' ∧
      s = false :: List.replicate j false ++ true :: R'
  | [], s, h => by simp [inc] at h
  | false :: r, s, h => by
    have hc : inc (true :: false :: r) = some (false :: true :: r) := by simp [inc]
    rw [hc] at h
    simp only [Option.some.injEq] at h
    exact ⟨0, r, by simp, by simp [h]⟩
  | true :: r, s, h => by
    have hmap : inc (true :: true :: r) = (inc (true :: r)).map (fun t => false :: t) := rfl
    rw [hmap] at h
    cases h' : inc (true :: r) with
    | none => rw [h'] at h; simp at h
    | some s0 =>
      rw [h'] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨j, R', hR, hs⟩ := inc_true_split r s0 h'
      refine ⟨j + 1, R', ?_, ?_⟩
      · rw [hR, List.replicate_succ, List.cons_append]
      · rw [← h, hs, List.replicate_succ]
        rfl

/-- **一轮自增**（非溢出）：跑不超过 `2m+6` 步（m = 位数），从「在家」到「在家」。 -/
theorem run_inc (bs s : List Bool) (hinc : inc bs = some s) :
    ∃ k, k ≤ 2 * bs.length + 6 ∧ countTM.run k (st1 (pack bs)) = st1 (pack s) := by
  cases bs with
  | nil => simp [inc] at hinc
  | cons b r =>
    cases b with
    | false =>
      simp only [inc, Option.some.injEq] at hinc
      subst hinc
      exact ⟨4, by simp, step_false r⟩
    | true =>
      obtain ⟨j, R', hR, hs⟩ := inc_true_split r s hinc
      have hj : j ≤ r.length := by
        rw [hR]
        simp [List.length_append, List.length_replicate]
      refine ⟨2 * j + 6, by rw [hR]; simp [List.length_append, List.length_replicate]; omega, ?_⟩
      rw [hR, hs]
      exact step_carry j R'

/-- **一轮溢出**：全 1 时跑 `m+1` 步即接受。 -/
theorem run_overflow (m : ℕ) :
    countTM.run (m + 1) (st1 (pack (List.replicate m true))) =
      ⟨4, List.replicate m (some false) ++ [none], none, []⟩ := step_overflow m

end Count
end PvsNP
