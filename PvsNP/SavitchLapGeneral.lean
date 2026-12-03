/-
# L14j · 一般 `n` 的多圈：`W n` 符号化 + 圈长上界（L14h 的 `W = 4` 推广）

本文件只新建，不改任何已有文件。

## 本卡做到什么（先说结论，免得把覆盖范围说大）

1. **符号化圈长上界（真证，对所有 `n`）**：把 `trailOnes`/`lapCost` 的位数从常数 `4`
   提到符号 `w`，得 `trailOnesW w k`、`lapCostW w k`，并证明
   `lapCostW w k ≤ 2*w + 12`（对所有 `w,k` 成立，靠「奇偶两项必有一项为 0」）。
   取 `w = W n` 即 `lapCost_sym_le : lapCost n k ≤ 2*W n + 12`，**不对 `n` 设限**。
2. **单圈（接机器，`W n = 4` 时）**：现机器 `realTM18b` 是**固定 4 位**字段
   （`startK` 用 `scratchW 4`），故只能接 `W n = 4` 的 `n`。在 `n ∈ {4,5,6}`
   （`W_eq_four`，三者 `W n = 4`）上，把 L14h 的 `one_lap_eq` 搬成
   `one_lap_sym`（`∃ N ≤ lapCostW (W n) k`，状态 `127`、读回 `some (k+1)`）。
3. **多圈（接机器，`n ∈ {4,5,6}`）**：`multi_lap_sym`：`m ≤ 14` 圈，
   `∃ N ≤ m*(2*W n + 12)` 回到 `127` 并读回 `some m`（总步数上界是真归纳求和，不是抽样）。

## 🔴 如实报的边界（不许把 `n ∈ {4,5,6}` 说成任意 `n`，也不许把 `n ≤ 6` 全说成接了机器）

- **机器层的 `n` 只到 `{4,5,6}`**：`W n = 4` 的 `n` 恰是 `4,5,6,7`；`n ≤ 6` 里能接
  `realTM18b`（4 位固定）的只有 `4,5,6`。`n = 1,2,3` 的 `W n` 是 `2,3,3`，
  现机器是 4 位，**接不上**——不是没证，是宽度对不上，得另造窄机器。
- **符号层的 `lapCost_sym_le` 对任意 `n` 成立**（纯算术，与机器无关）。
- **卡面 `hk : k + 1 < 2^(W n)` 差一格**：`W n = 4` 时它是 `k+1 < 16`，允许 `k = 14`；
  而 `k = 14`（`1110`）那一圈加满走 `135 → 116` 判满出口、不回 `127`（L14h 的
  `full_stop_14`）。故本卡机器层把前提如实收紧为 `k + 1 < 2^(W n) - 1`（即 `k+1 < 15`）。
- **`W 5 ≠ W 4` 为假**：`W 5 = W 4 = 4`（`W_five_eq_four`）；另给 `W 3 ≠ W 4` 作为 `≠`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapStepAll
import PvsNP.SavitchScratchW
import PvsNP.SavitchPadCount

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchLapGeneral

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchMultiLap SavitchCombined SavitchRewind

/-! ## §1 符号位宽：`trailOnesW`（比 `trailOnes` 多位宽） -/

/-- 宽 `w` 窗口内从 LSB 起连续 `1` 的个数（`w` 任意；L14h 的 `trailOnes` 是 `w = 4`）。 -/
def trailOnesW (w k : ℕ) : ℕ :=
  ((List.range w).takeWhile (fun i => (k / 2 ^ i) % 2 == 1)).length

/-- 取前缀不会变长（通用 `takeWhile` 长度界）。 -/
theorem takeWhile_len_le_list :
    ∀ (l : List ℕ) (p : ℕ → Bool), (l.takeWhile p).length ≤ l.length
  | [], _ => Nat.zero_le _
  | a :: t, p => by
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (takeWhile_len_le_list t p)
      · simp

/-- **宽度界（真证，所有 `w`）**：连续 `1` 的个数不超过窗口宽 `w`。 -/
theorem trailOnesW_le (w k : ℕ) : trailOnesW w k ≤ w := by
  unfold trailOnesW
  have := takeWhile_len_le_list (List.range w) (fun i => (k / 2 ^ i) % 2 == 1)
  simpa using this

/-- **偶数 `k` 的连续 `1` 个数为 `0`**（LSB 就是 `0`，扫描立刻停）。 -/
theorem trailOnesW_even (w k : ℕ) (hk : k % 2 = 0) : trailOnesW w k = 0 := by
  unfold trailOnesW
  cases w with
  | zero => rfl
  | succ w' =>
      rw [List.range_succ_eq_map, List.takeWhile_cons]
      have hp : ((k / 2 ^ 0) % 2 == 1) = false := by simp [hk]
      rw [hp]
      rfl

/-- **两项必有一项为 `0`**：`k` 偶则 `t(k)=0`；`k` 奇则 `k+1` 偶故 `t(k+1)=0`。 -/
theorem trailOnesW_pair_zero (w k : ℕ) :
    trailOnesW w k = 0 ∨ trailOnesW w (k + 1) = 0 := by
  by_cases hk : k % 2 = 0
  · exact Or.inl (trailOnesW_even w k hk)
  · refine Or.inr (trailOnesW_even w (k + 1) ?_)
    omega

/-! ## §2 符号圈长 + 上界 `2*w + 12` -/

/-- **符号圈长闭式**：`10 + 2*(进位链 + 扫描链)`，位宽 `w` 任意。 -/
def lapCostW (w k : ℕ) : ℕ := 10 + 2 * (trailOnesW w k + trailOnesW w (k + 1))

/-- **验收 2（圈长上界，真证，所有 `w`）**：`lapCostW w k ≤ 2*w + 12`。
    关键：两项有一项为 `0`，另一项 `≤ w`，故和 `≤ w`，`10 + 2w ≤ 2w + 12`。 -/
theorem lapCostW_le (w k : ℕ) : lapCostW w k ≤ 2 * w + 12 := by
  rcases trailOnesW_pair_zero w k with h | h
  · have h2 := trailOnesW_le w (k + 1)
    unfold lapCostW
    rw [h]
    omega
  · have h1 := trailOnesW_le w k
    unfold lapCostW
    rw [h]
    omega

/-- `w = 4` 时与 L14h 的 `trailOnes` 逐字一致。 -/
theorem trailOnesW_four (k : ℕ) : trailOnesW 4 k = SavitchLapStepAll.trailOnes k := rfl

/-- **接回 L14h**：`w = 4` 时 `lapCostW 4 k = lapCost k`（同一个精确圈长）。 -/
theorem lapCostW_four (k : ℕ) : lapCostW 4 k = SavitchLapStepAll.lapCost k := rfl

/-- `n` 层的符号圈长：`lapCost n k = lapCostW (W n) k`。 -/
def lapCost (n k : ℕ) : ℕ := lapCostW (W n) k

/-- **验收 1（圈长上界，对任意 `n`，真证）**：`lapCost n k ≤ 2*W n + 12`。 -/
theorem lapCost_sym_le (n k : ℕ) : lapCost n k ≤ 2 * W n + 12 :=
  lapCostW_le (W n) k

/-! ## §3 `W n = 4` 的 `n`（机器宽度对上），以及数字 -/

/-- `4 ≤ n ≤ 6` 时 `W n = 4`（`Nat.log2` 值：`log2 4 = log2 5 = log2 6 = 2`）。 -/
theorem W_eq_four (n : ℕ) (h4 : 4 ≤ n) (h6 : n ≤ 6) : W n = 4 := by
  unfold SavitchStackTM.W
  interval_cases n <;> decide

/-- `W 3 = 3`。 -/
theorem W_three : W 3 = 3 := by decide
/-- `W 4 = 4`。 -/
theorem W_four : W 4 = 4 := by decide
/-- **`W 5 = W 4`**（卡面问 `W 5 ≠ W 4`，实测**相等**，如实报）。 -/
theorem W_five_eq_four : W 5 = W 4 := by decide
/-- **`W 3 ≠ W 4`**（`3 ≠ 4`，作为本卡至少一个 `≠`）。 -/
theorem W_three_ne_four : W 3 ≠ W 4 := by decide

/-! ## §4 单圈（接机器，`n ∈ {4,5,6}`） -/

/-- **验收 1（单圈，`W n = 4` 的 `n`）**：`∃ N ≤ lapCostW (W n) k`，
    跑完状态回 `127`、读回 `some (k+1)`。前提如实为 `k + 1 < 2^(W n) - 1`。 -/
theorem one_lap_sym (n : ℕ) (h4 : 4 ≤ n) (h6 : n ≤ 6) (k : ℕ)
    (hk : k + 1 < 2 ^ W n - 1) :
    ∃ N, N ≤ lapCostW (W n) k
      ∧ (realTM18b.run N (startK k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK k))).drop 1) 4 = some (k + 1) := by
  have hW : W n = 4 := W_eq_four n h4 h6
  have hpow : (2 : ℕ) ^ 4 - 1 = 15 := by norm_num
  have hk15 : k + 1 < 15 := by rw [hW, hpow] at hk; exact hk
  have heq : lapCostW (W n) k = SavitchLapStepAll.lapCost k := by
    rw [hW]; exact lapCostW_four k
  refine ⟨SavitchLapStepAll.lapCost k, ?_, ?_, ?_⟩
  · rw [heq]
  · rw [SavitchLapStepAll.one_lap_eq k hk15]
    exact SavitchMultiLap.startK_state (k + 1)
  · rw [SavitchLapStepAll.one_lap_eq k hk15]
    exact SavitchMultiLap.startK_read (k + 1) (by omega)

/-! ## §5 多圈（真归纳求和，`n ∈ {4,5,6}`） -/

/-- **步进求和（通用）**：每圈步数 `≤ B`，`m` 圈总步数 `≤ m*B`（真归纳）。 -/
theorem reach_bound (B : ℕ) : ∀ m : ℕ,
    (∀ k, k < m → ∃ N, N ≤ B ∧ realTM18b.run N (startK k) = startK (k + 1)) →
    ∃ N, N ≤ m * B ∧ realTM18b.run N (startK 0) = startK m
  | 0, _ => ⟨0, by simp, rfl⟩
  | m + 1, hstep => by
      obtain ⟨N1, h1, r1⟩ := reach_bound B m (fun k hk => hstep k (by omega))
      obtain ⟨N2, h2, r2⟩ := hstep m (by omega)
      refine ⟨N1 + N2, ?_, ?_⟩
      · calc N1 + N2 ≤ m * B + B := Nat.add_le_add h1 h2
          _ = (m + 1) * B := by rw [Nat.succ_mul]
      · rw [TM.run_add, r1, r2]

/-- **验收 3（多圈，`W n = 4` 的 `n`）**：`m ≤ 14` 圈，`∃ N ≤ m*(2*W n + 12)`，
    状态回 `127`、读回 `some m`。总步数上界由 `lapCost_sym_le`/`lapCostW_le` 与
    `reach_bound` 拼出，不是抽样。 -/
theorem multi_lap_sym (n m : ℕ) (h4 : 4 ≤ n) (h6 : n ≤ 6) (hm : m ≤ 14) :
    ∃ N, N ≤ m * (2 * W n + 12)
      ∧ (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK 0))).drop 1) 4 = some m := by
  have hW : W n = 4 := W_eq_four n h4 h6
  have heq : ∀ k, lapCostW (W n) k = SavitchLapStepAll.lapCost k := by
    intro k; rw [hW]; exact lapCostW_four k
  have hstep : ∀ k, k < m →
      ∃ N, N ≤ 2 * W n + 12 ∧ realTM18b.run N (startK k) = startK (k + 1) := by
    intro k hk
    have hk15 : k + 1 < 15 := by omega
    refine ⟨SavitchLapStepAll.lapCost k, ?_, SavitchLapStepAll.one_lap_eq k hk15⟩
    rw [← heq k]
    exact lapCostW_le (W n) k
  obtain ⟨N, hN, hr⟩ := reach_bound (2 * W n + 12) m hstep
  refine ⟨N, hN, ?_, ?_⟩
  · rw [hr]; exact SavitchMultiLap.startK_state m
  · rw [hr]; exact SavitchMultiLap.startK_read m (by omega)

/-! ## §6 数字（`#eval` + 定理） -/

-- `W 0..6`（`Nat.log2 n + 2`）
#eval (List.range 7).map W
-- `lapCostW (W 1)` / `(W 2)` / `(W 3)` 在 `k = 0..5` 的取值（`n = 1,2,3`）
#eval (List.range 6).map (fun k => lapCostW (W 1) k)
#eval (List.range 6).map (fun k => lapCostW (W 2) k)
#eval (List.range 6).map (fun k => lapCostW (W 3) k)
-- `n = 4`（对得上机器）在 `k = 0..6`
#eval (List.range 7).map (fun k => lapCostW (W 4) k)
-- 上界常数
#eval 2 * W 5 + 12

/-- `lapCostW 4 0 = 12`（与 L14h `lapCost 0` 一致）。 -/
theorem lapCostW_four_zero : lapCostW 4 0 = 12 := by decide
/-- `lapCostW 4 2 = 14`（进位链变长那一圈）。 -/
theorem lapCostW_four_two : lapCostW 4 2 = 14 := by decide
/-- `lapCostW 4 6 = 16`（紧上界）。 -/
theorem lapCostW_four_six : lapCostW 4 6 = 16 := by decide
/-- `lapCost 4 0 = 12`（`n = 4` 层）。 -/
theorem lapCost_n4_zero : lapCost 4 0 = 12 := by decide
/-- `lapCost 4 2 = 14`。 -/
theorem lapCost_n4_two : lapCost 4 2 = 14 := by decide

/-- **`14 ≠ 12`**（圈长随进位链变化，上界不是等号）。 -/
theorem fourteen_ne_twelve : (14 : ℕ) ≠ 12 := by decide

/-- **`3 ≠ 4`**（`W 3` 与 `W 4` 不同，宽度确实变）。 -/
theorem three_ne_four : (3 : ℕ) ≠ 4 := by decide

/-! ## §7 公理表 -/

#print axioms trailOnesW_le
#print axioms trailOnesW_even
#print axioms trailOnesW_pair_zero
#print axioms lapCostW_le
#print axioms lapCostW_four
#print axioms lapCost_sym_le
#print axioms W_eq_four
#print axioms W_five_eq_four
#print axioms W_three_ne_four
#print axioms one_lap_sym
#print axioms reach_bound
#print axioms multi_lap_sym
#print axioms lapCostW_four_zero
#print axioms lapCostW_four_two
#print axioms lapCostW_four_six
#print axioms fourteen_ne_twelve
#print axioms three_ne_four

end SavitchLapGeneral
end PvsNP
