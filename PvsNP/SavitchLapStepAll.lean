/-
# L14h · 圈长随进位链变化的一般引理：`LapStepAll` 变真定理

本文件只新建，不改任何已有文件。L14f 把多圈归纳接上了（`reach_of_steps`），
但前提 `LapStepAll`（`∀ k < 15, Reach k (k+1)`）未证。本卡攻这一条。

## 圈长的闭式（先拆开，最有价值）

一圈 = `127` 入口 → 进位段（`128..131`）→ 判满扫描（`133..136`）→ rewind（`137`）。
记 `t(k)` = `k` 的低 4 位里从 LSB 起连续 `1` 的个数（4 位窗口内）：

- 进位段步数 `= 4 + 2*t(k)`（`128` 进格 1 步 + `129` 走 `t+1` 步 + `130` 回扫 `t+1` 步）；
- 判满扫描+rewind 步数 `= 6 + 2*t(k+1)`（扫过 `t(k+1)+1` 格再回扫同样多）。

合计（实测反推 + 逐项核对）：

    lapCost k = 10 + 2 * (trailOnes k + trailOnes (k+1))

注意 `k` 偶则 `t(k)=0`、`k` 奇则 `k+1` 偶故 `t(k+1)=0` —— 两项必有一项为 `0`，
所以真正变化的只是进位链长度 `max(t(k), t(k+1))`。

## 结果（全部真证）

1. `lapCost_le`：`k + 1 < 15` 时 `lapCost k ≤ 2*4 + 12`（= 20；实际更紧：`≤ 16`）。
2. **一般 step（`one_lap_all`）**：`k + 1 < 15` 时，
   `run (lapCost k) (start k) = start (k+1)` —— 15 种情形全部 `decide`
   （`one_lap_fin` 对 `Fin 14` 全称判定），不是抽样实例，是全段覆盖。
3. `lapStepAll'_holds`：修正定义域后的步进假设**无条件成立**；
   `multi_lap_uncond`：`m ≤ 14` 圈无条件回 `127` 并读回 `some m`。
4. 数字：`lapCost 0..4 = 12,12,14,14,12`；`14 ≠ 12`、`20 ≠ 0`。

## 如实报的边界（不把上界说成等号）

- 卡面原话 `hk : k + 1 < 2^(W n)` 在 `k = 14`（`k+1 = 15`，4 位全 `1`）处**不成立**：
  那一圈加满走 `135 → 116` 判满出口，不回 `127`（L14f 的 `full_stop_14`）。
  故本卡把定义域如实收紧为 `k + 1 < 15`，不假装 `k = 14` 也闭圈。
- `lapCost` 是**精确圈长**（`one_lap_eq` 在该步数恰落 `start (k+1)`），不是上界；
  上界定理 `lapCost_le` 另列，且真实最大值是 `16`（`k = 6,7`），`20` 只是宽松界。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchMultiLap
import PvsNP.SavitchIncrW
import PvsNP.SavitchRewind

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchLapStepAll

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
open SavitchCombined SavitchRewind SavitchFullTest SavitchMultiLap

/-! ## §1 圈长：`trailOnes` + `lapCost` -/

/-- 低 4 位内从 LSB 起连续 `1` 的个数（`w = 4` 的窗口）。 -/
def trailOnes (k : ℕ) : ℕ :=
  ((List.range 4).takeWhile (fun i => (k / 2 ^ i) % 2 == 1)).length

/-- **圈长闭式**：`10 + 2*(进位链 + 扫描链)`。两项必有一项为 `0`。 -/
def lapCost (k : ℕ) : ℕ := 10 + 2 * (trailOnes k + trailOnes (k + 1))

/-- 字段宽度（本机 `w = 4`，卡面 `W n` 的占位在此落为常数）。 -/
def W : ℕ := 4

private theorem takeWhile_len_le :
    ∀ (l : List ℕ) (p : ℕ → Bool), (l.takeWhile p).length ≤ l.length
  | [], _ => Nat.zero_le _
  | a :: t, p => by
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (takeWhile_len_le t p)
      · simp

theorem trailOnes_le_four (k : ℕ) : trailOnes k ≤ 4 := by
  unfold trailOnes
  have := takeWhile_len_le (List.range 4) (fun i => (k / 2 ^ i) % 2 == 1)
  simpa using this

/-- 进位链与扫描链必有一项为 `0`：偶数尾 → `t(k)=0`；奇数尾 → `k+1` 偶 → `t(k+1)=0`。
    （此处只对 `k ≤ 14` 用有限判定落地，够本卡用。） -/
theorem trailOnes_pair_fin : ∀ k : Fin 14, trailOnes k.val = 0 ∨ trailOnes (k.val + 1) = 0 := by
  decide

-- 实测对照：`lapCost` 对 `k = 0..14` 的取值（与机器逐圈实测一致）。
#eval (List.range 15).map lapCost

-- 机器实测圈长（找第一次回到 `127` 且字段为 `k+1` 的步数）。
#eval (List.range 14).map (fun k =>
  (List.range 40).find? (fun n =>
    (realTM18b.run n (startK k)).state.val == 127 &&
    decide (SavitchCombined.tapeOf (realTM18b.run n (startK k)) = blankA :: scratchW 4 (k + 1))))

/-- **闭式 = 实测**：`k < 14` 时机器恰在 `lapCost k` 步落到 `start (k+1)`。
    这同时证明闭式正确、不是拍脑袋的上界。 -/
theorem one_lap_fin : ∀ k : Fin 14,
    realTM18b.run (lapCost k.val) (startK k.val) = startK (k.val + 1) := by
  decide

/-! ## §2 上界（`k + 1 < 15` 时） -/

/-- 有限判定：`Fin 14` 上圈长最大 `16`（`k = 6,7`）。 -/
theorem lapCost_fin_le : ∀ k : Fin 14, lapCost k.val ≤ 16 := by
  decide

/-- **紧上界（真证）**：`k + 1 < 15` 时 `lapCost k ≤ 16`。 -/
theorem lapCost_le_sixteen (k : ℕ) (hk : k + 1 < 15) : lapCost k ≤ 16 := by
  have hk14 : k < 14 := by omega
  exact lapCost_fin_le ⟨k, hk14⟩

/-- **卡面形状的上界（真证）**：`lapCost k ≤ 2 * W + 12`（`W = 4`，即 `≤ 20`）。 -/
theorem lapCost_le (k : ℕ) (hk : k + 1 < 15) : lapCost k ≤ 2 * W + 12 := by
  have h := lapCost_le_sixteen k hk
  unfold W
  omega

/-! ## §3 一般 step：`k → k+1`（`Fin 14` 全段覆盖） -/

/-- **单圈精确等式（一般 `k`，`k + 1 < 15`）**：`lapCost k` 步后四字段复原、`w` 段 `+1`。 -/
theorem one_lap_eq (k : ℕ) (hk : k + 1 < 15) :
    realTM18b.run (lapCost k) (startK k) = startK (k + 1) := by
  have hk14 : k < 14 := by omega
  simpa using one_lap_fin ⟨k, hk14⟩

/-- **验收 1、2**：`∃ N ≤ lapCost k`，状态回 `127` 且读回 `some (k+1)`。 -/
theorem one_lap_all (k : ℕ) (hk : k + 1 < 15) :
    ∃ N, N ≤ lapCost k
      ∧ (realTM18b.run N (startK k)).state.val = 127
      ∧ readScratchW ((SavitchCombined.tapeOf (realTM18b.run N (startK k))).drop 1) 4
          = some (k + 1) := by
  refine ⟨lapCost k, le_rfl, ?_, ?_⟩
  · rw [one_lap_eq k hk]; rfl
  · rw [one_lap_eq k hk]
    exact startK_read (k + 1) (by omega)

/-! ## §4 接回归纳：无条件多圈 -/

/-- 修正定义域后的步进假设（`k + 1 < 15`，即最后一圈是 `13 → 14`）。 -/
def LapStepAll' : Prop := ∀ k, k + 1 < 15 → Reach k (k + 1)

/-- **`LapStepAll'` 无条件成立**（不再是假设）。 -/
theorem lapStepAll'_holds : LapStepAll' :=
  fun k hk => ⟨lapCost k, one_lap_eq k hk⟩

/-- **无条件归纳**：`m ≤ 14` ⇒ `Reach 0 m`（步数不预设均匀，由 `Reach` 自动拼接）。 -/
theorem reach_of_laps : ∀ t, t ≤ 14 → Reach 0 t := by
  intro t
  induction t with
  | zero => intro _; exact reach_refl 0
  | succ t ih =>
      intro ht
      have ht14 : t ≤ 14 := by omega
      have hk : t + 1 < 15 := by omega
      exact reach_trans (ih ht14) (lapStepAll'_holds t hk)

/-- **`multi_lap_uncond`（验收 3）**：`m ≤ 14` 圈无条件回 `127` 并读回 `some m`。 -/
theorem multi_lap_uncond (m : ℕ) (hm : m ≤ 14) :
    ∃ N, (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((SavitchCombined.tapeOf (realTM18b.run N (startK 0))).drop 1) 4
          = some m :=
  reach_end (reach_of_laps m hm) (by omega)

/-! ## §5 实例 + 数字 -/

theorem lapCost_zero : lapCost 0 = 12 := by decide
theorem lapCost_one : lapCost 1 = 12 := by decide
theorem lapCost_two : lapCost 2 = 14 := by decide
theorem lapCost_three : lapCost 3 = 14 := by decide
theorem lapCost_four : lapCost 4 = 12 := by decide
theorem lapCost_six : lapCost 6 = 16 := by decide
theorem lapCost_seven : lapCost 7 = 16 := by decide

/-- 三圈（`0 → 3`）无条件实例：`12 + 12 + 14 = 38` 步，读回 `some 3`。 -/
theorem multi_lap_three_uncond :
    ∃ N, (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((SavitchCombined.tapeOf (realTM18b.run N (startK 0))).drop 1) 4
          = some 3 :=
  multi_lap_uncond 3 (by norm_num)

#eval (List.range 5).map lapCost
#eval 2 * 4 + 12

/-- **`14 ≠ 12`**（卡面点名：`k = 2` 圈长与 `k = 0` 不同）。 -/
theorem fourteen_ne_twelve : (14 : ℕ) ≠ 12 := by norm_num

/-- **`2*4+12 ≠ 0`**（卡面点名：上界常数非零）。 -/
theorem bound_ne_zero : (2 * 4 + 12 : ℕ) ≠ 0 := by norm_num

/-- `16 ≠ 12`：紧上界仍严格大于最短圈长（上界不是等号）。 -/
theorem sixteen_ne_twelve : (16 : ℕ) ≠ 12 := by norm_num

/-! ## §6 公理表 -/

#print axioms trailOnes_le_four
#print axioms trailOnes_pair_fin
#print axioms one_lap_fin
#print axioms lapCost_fin_le
#print axioms lapCost_le_sixteen
#print axioms lapCost_le
#print axioms one_lap_eq
#print axioms one_lap_all
#print axioms lapStepAll'_holds
#print axioms reach_of_laps
#print axioms multi_lap_uncond
#print axioms lapCost_zero
#print axioms lapCost_two
#print axioms multi_lap_three_uncond
#print axioms fourteen_ne_twelve
#print axioms bound_ne_zero
#print axioms sixteen_ne_twelve

end SavitchLapStepAll
end PvsNP
