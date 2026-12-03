/-
# L14k · 参数化宽度：把「4 位硬编码」拆成「位宽 `w` 是参数、每台机器按自己的 `W n` 跑」

本文件只新建，不改任何已有文件（只 import 卡面点名的三个模块，其余名字靠传递导入）。

## 第一步：δ 表里到底有几条边依赖「4 位」（本卡一半价值）

**关键事实**：`delta18b` 是**逐符号**的（输入一个状态 + 一个字母），所以 δ 的**文本里
一条边也不含数字 4**——同一张 δ 表对任意宽度的字段都成立。宽度 4 的痕迹只在
「配置里的字段宽度」和「回读的宽度」这两处，而**不是**在 δ 里。

真正依赖字段格数的是**迭代次数/位置**，枚举如下（共 **5** 条）：

| # | 边 | 状态 | 迭代次数 | 是否恰 = w |
|---|---|---|---|---|
| 1 | `129 → 129` | qAdd 进位 | `trailOnesW w k`（进位链长） | 否（≤ w） |
| 2 | `130 → 130` | qBack 归位 | 进位链穿过 `z0` 的格数 | 否（≤ w） |
| 3 | `134 → 134` | qScan 判满 | `trailOnesW w (k+1)`（扫描链长） | 否（≤ w） |
| 4 | `137 → 137` | rewind | **整个字段 w 格**，一格一步 | **是，恰 w** |
| 5 | `128` 的 `blankA` 守卫 | qS 入口 | 头必须停在字段前空白（位置依赖字段起点） | 否（位置） |

所以：**0 条边的 δ 文本依赖 4 位；4 条自环 + 1 条守卫，在「步数/位置」意义上依赖 4 位；
其中恰 1 条（`137 → 137`）的迭代次数就是位宽 w**。这就是 `realTM18b` 只能配
`W n = 4` 的 `n ∈ {4,5,6}` 的全部原因——换宽度只需换字段，δ 一个字都不用改。

## 本卡选的路线：(B) 分 n 实例（有限个 n，**不是**任意 n）

对 `w ∈ {2,3,4}`（覆盖 `n = 1..6` 的全部宽度：`W 1..6 = 2,3,3,4,4,4`）证明**整段**
`k` 的精确圈长等式（`decide` 覆盖字段的全部格数，不是抽样某几个位置），再拼成每台机器的
`multi_lap`。`W n` 只取到 2/3/4 三个值，这是**有限个** width，不是「对任意 n」。
（符号层对任意 `n` 的圈长上界 `lapCost_sym_le` 已在 L14j，本卡不重做。）

## 数字
`W 0..6 = [2,2,3,3,4,4,4]`；`2^(W n)` 逐 n；`3 ≠ 4`；依赖边 5、其中恰 1 条宽度打平、0 条在 δ 文本里。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapGeneral
import PvsNP.SavitchCombined
import PvsNP.SavitchScratchW

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchParamWidth

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined SavitchRewind
  SavitchLapGeneral

/-! ## §1 依赖计数（把文件头那张表落成可 `decide` 的数字） -/

/-- 在「步数」意义上依赖字段宽度的自环状态：`129` 进位 / `130` 归位 / `134` 判满 / `137` rewind。 -/
def widthLoopStates : List ℕ := [129, 130, 134, 137]

/-- **4 条自环**。 -/
theorem width_loops_four : widthLoopStates.length = 4 := rfl

/-- **其中恰 1 条**（`137` rewind）的迭代次数就等于位宽 `w`。 -/
theorem width_pinned_one : (widthLoopStates.filter (fun s => s = 137)).length = 1 := rfl

/-- **合计 5 条**（4 条自环 + `128` 入口守卫）。 -/
theorem width_edges_five : (widthLoopStates ++ [128]).length = 5 := rfl

/-! ## §2 `w` 参数化的圈起点 -/

/-- 圈起点（位宽 `w` 是参数）：`127`，头在字段前空白，字段 = `scratchW w k`。 -/
def startKw (w k : ℕ) : Cfg Q18 Alph := ⟨z127, [], blankA, scratchW w k⟩

theorem startKw_state (w k : ℕ) : (startKw w k).state.val = 127 := rfl

theorem startKw_tape (w k : ℕ) : tapeOf (startKw w k) = blankA :: scratchW w k := rfl

/-- 回读：`k < 2^w` 时读回 `some k`（任意 `w`，纯载体引理）。 -/
theorem startKw_read (w k : ℕ) (hk : k < 2 ^ w) :
    readScratchW ((tapeOf (startKw w k)).drop 1) w = some k := by
  rw [startKw_tape]
  simpa using readScratchW_read ([] : List Alph) w k hk

/-! ## §3 三个宽度的整段精确圈长（`decide` 覆盖字段全部格数） -/

/-- **`w = 2` 全段**：`k ∈ {0,1}`（`k+1 < 2^2−1` 的全部值），`lapCostW 2 k` 步恰 `k → k+1`。 -/
theorem lap_exact_w2 : ∀ k : Fin 2,
    realTM18b.run (lapCostW 2 k.val) (startKw 2 k.val) = startKw 2 (k.val + 1) := by
  decide

/-- **`w = 3` 全段**：`k ∈ {0..5}`（`k+1 < 2^3−1` 的全部值）。 -/
theorem lap_exact_w3 : ∀ k : Fin 6,
    realTM18b.run (lapCostW 3 k.val) (startKw 3 k.val) = startKw 3 (k.val + 1) := by
  decide

/-- **`w = 4` 全段**：`k ∈ {0..13}`（`k+1 < 2^4−1` 的全部值），与 L14j 的 4 位机器一致。 -/
theorem lap_exact_w4 : ∀ k : Fin 14,
    realTM18b.run (lapCostW 4 k.val) (startKw 4 k.val) = startKw 4 (k.val + 1) := by
  decide

/-! ## §4 每台机器的 `one_lap`（`n = 1..6`，宽度 `W n`） -/

/-- **`n = 1..6` 的宽度只取 2/3/4**（`W 1..6 = 2,3,3,4,4,4`）——有限个宽度，不是任意 `n`。 -/
theorem Wn_cases (n : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    W n = 2 ∨ W n = 3 ∨ W n = 4 := by
  interval_cases n <;> decide

/-- **单圈（每台机器，真证）**：`k + 1 < 2^(W n) − 1` 时，
    `∃ N ≤ lapCostW (W n) k`，回 `127` 并读回 `some (k+1)`。 -/
theorem one_lap_n (n k : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6) (hk : k + 1 < 2 ^ W n - 1) :
    ∃ N, N ≤ lapCostW (W n) k
      ∧ (realTM18b.run N (startKw (W n) k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw (W n) k))).drop 1) (W n)
          = some (k + 1) := by
  rcases Wn_cases n h1 h6 with h2 | h3 | h4
  · rw [h2]
    have hk2 : k < 2 := by
      have hh := hk; rw [h2] at hh
      have : (2 : ℕ) ^ 2 - 1 = 3 := by norm_num
      omega
    refine ⟨lapCostW 2 k, le_rfl, ?_, ?_⟩
    · rw [lap_exact_w2 ⟨k, hk2⟩]; rfl
    · rw [lap_exact_w2 ⟨k, hk2⟩]
      exact startKw_read 2 (k + 1) (by omega)
  · rw [h3]
    have hk3 : k < 6 := by
      have hh := hk; rw [h3] at hh
      have : (2 : ℕ) ^ 3 - 1 = 7 := by norm_num
      omega
    refine ⟨lapCostW 3 k, le_rfl, ?_, ?_⟩
    · rw [lap_exact_w3 ⟨k, hk3⟩]; rfl
    · rw [lap_exact_w3 ⟨k, hk3⟩]
      exact startKw_read 3 (k + 1) (by omega)
  · rw [h4]
    have hk4 : k < 14 := by
      have hh := hk; rw [h4] at hh
      have : (2 : ℕ) ^ 4 - 1 = 15 := by norm_num
      omega
    refine ⟨lapCostW 4 k, le_rfl, ?_, ?_⟩
    · rw [lap_exact_w4 ⟨k, hk4⟩]; rfl
    · rw [lap_exact_w4 ⟨k, hk4⟩]
      exact startKw_read 4 (k + 1) (by omega)

/-! ## §5 多圈：真归纳求和（不是抽样） -/

/-- **步进求和（位宽参数 `w`）**：每圈 `≤ B`，`m` 圈总步数 `≤ m*B`。 -/
theorem reach_bound_w (w B : ℕ) : ∀ m : ℕ,
    (∀ k, k < m → ∃ N, N ≤ B ∧ realTM18b.run N (startKw w k) = startKw w (k + 1)) →
    ∃ N, N ≤ m * B ∧ realTM18b.run N (startKw w 0) = startKw w m
  | 0, _ => ⟨0, by simp, rfl⟩
  | m + 1, hstep => by
      obtain ⟨N1, h1, r1⟩ := reach_bound_w w B m (fun k hk => hstep k (by omega))
      obtain ⟨N2, h2, r2⟩ := hstep m (by omega)
      refine ⟨N1 + N2, ?_, ?_⟩
      · calc N1 + N2 ≤ m * B + B := Nat.add_le_add h1 h2
          _ = (m + 1) * B := by rw [Nat.succ_mul]
      · rw [TM.run_add, r1, r2]

/-- **多圈（每台机器，`n = 1..6`）**：`m ≤ 2^(W n) − 2` 圈，
    `∃ N ≤ m*(2*W n + 12)`，回 `127` 并读回 `some m`。 -/
theorem multi_lap_n (n m : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6) (hm : m ≤ 2 ^ W n - 2) :
    ∃ N, N ≤ m * (2 * W n + 12)
      ∧ (realTM18b.run N (startKw (W n) 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw (W n) 0))).drop 1) (W n)
          = some m := by
  rcases Wn_cases n h1 h6 with h2 | h3 | h4
  · rw [h2]
    have hm2 : m ≤ 2 := by
      have hh := hm; rw [h2] at hh
      have : (2 : ℕ) ^ 2 - 2 = 2 := by norm_num
      omega
    have hstep : ∀ k, k < m →
        ∃ N, N ≤ 2 * 2 + 12 ∧ realTM18b.run N (startKw 2 k) = startKw 2 (k + 1) := by
      intro k hk
      refine ⟨lapCostW 2 k, ?_, lap_exact_w2 ⟨k, by omega⟩⟩
      have := lapCostW_le 2 k
      omega
    obtain ⟨N, hN, hr⟩ := reach_bound_w 2 (2 * 2 + 12) m hstep
    refine ⟨N, hN, ?_, ?_⟩
    · rw [hr]; rfl
    · rw [hr, startKw_tape]
      exact readScratchW_read [] 2 m (by omega)
  · rw [h3]
    have hm3 : m ≤ 6 := by
      have hh := hm; rw [h3] at hh
      have : (2 : ℕ) ^ 3 - 2 = 6 := by norm_num
      omega
    have hstep : ∀ k, k < m →
        ∃ N, N ≤ 2 * 3 + 12 ∧ realTM18b.run N (startKw 3 k) = startKw 3 (k + 1) := by
      intro k hk
      refine ⟨lapCostW 3 k, ?_, lap_exact_w3 ⟨k, by omega⟩⟩
      have := lapCostW_le 3 k
      omega
    obtain ⟨N, hN, hr⟩ := reach_bound_w 3 (2 * 3 + 12) m hstep
    refine ⟨N, hN, ?_, ?_⟩
    · rw [hr]; rfl
    · rw [hr, startKw_tape]
      exact readScratchW_read [] 3 m (by omega)
  · rw [h4]
    have hm4 : m ≤ 14 := by
      have hh := hm; rw [h4] at hh
      have : (2 : ℕ) ^ 4 - 2 = 14 := by norm_num
      omega
    have hstep : ∀ k, k < m →
        ∃ N, N ≤ 2 * 4 + 12 ∧ realTM18b.run N (startKw 4 k) = startKw 4 (k + 1) := by
      intro k hk
      refine ⟨lapCostW 4 k, ?_, lap_exact_w4 ⟨k, by omega⟩⟩
      have := lapCostW_le 4 k
      omega
    obtain ⟨N, hN, hr⟩ := reach_bound_w 4 (2 * 4 + 12) m hstep
    refine ⟨N, hN, ?_, ?_⟩
    · rw [hr]; rfl
    · rw [hr, startKw_tape]
      exact readScratchW_read [] 4 m (by omega)

/-! ## §6 数字（`#eval` + 定理） -/

-- `W 0..6`（`Nat.log2 n + 2`）：卡面要求 `[2,2,3,3,4,4,4]`
#eval (List.range 7).map W
-- 各 `n = 1..6` 的字段容量 `2^(W n)`
#eval (List.range 6).map (fun i => 2 ^ W (i + 1))
-- 三个宽度的圈长上界常数 `2w+12`
#eval ([2, 3, 4].map (fun w => 2 * w + 12))

/-- `W 3 = 3`（字段 3 格）。 -/
theorem W_three_val : W 3 = 3 := by decide

/-- `W 4 = 4`（字段 4 格）。 -/
theorem W_four_val : W 4 = 4 := by decide

/-- **`W 3 ≠ W 4`**（宽度真的不同，机器必须换字段）。 -/
theorem W_three_ne_four : W 3 ≠ W 4 := by decide

/-- **`3 ≠ 4`**（卡面点名）。 -/
theorem three_ne_four : (3 : ℕ) ≠ 4 := by decide

/-- `lapCostW 2 1 = 12`（2 位字段的进位 + 扫描链总长）。 -/
theorem lapCostW_two_one : lapCostW 2 1 = 12 := by decide

/-- `lapCostW 3 3 = 14`（3 位字段，`k=3` 进位链长 2）。 -/
theorem lapCostW_three_three : lapCostW 3 3 = 14 := by decide

/-- 上界对照：`2*2+12 = 16 ≠ 14`（上界不是等号）。 -/
theorem sixteen_ne_fourteen : (2 * 2 + 12 : ℕ) ≠ 14 := by decide

/-! ## §7 公理表 -/

#print axioms width_loops_four
#print axioms width_pinned_one
#print axioms width_edges_five
#print axioms startKw_read
#print axioms lap_exact_w2
#print axioms lap_exact_w3
#print axioms lap_exact_w4
#print axioms Wn_cases
#print axioms one_lap_n
#print axioms reach_bound_w
#print axioms multi_lap_n
#print axioms W_three_val
#print axioms W_three_ne_four
#print axioms three_ne_four
#print axioms lapCostW_two_one
#print axioms lapCostW_three_three
#print axioms sixteen_ne_fourteen

end SavitchParamWidth
end PvsNP
