/-
# L14v · 整本账：从 `k = 0` 连跑到交账口（`116`）

本文件只新建，不改任何已有文件；只 import `PvsNP.SavitchLapEdge`（传递带上两卡）。

## 结论先说（不把覆盖范围说大）

1. **前缀账（任意 `w`，真归纳）**：`run_prefix` —— `m ≤ 2^w - 2` 时，前 `m` 圈共
   `prefixCost w m = Σ_{k<m} lapCostW w k` 步，把 `startKw w 0` 精确送到 `startKw w m`；
   取 `m = 2^w - 2` 得 `run_laps_to_edge`（任意 `w` 跑到交账前一圈）。
2. **整本账（`w = 5`，实测）**：`full_ledger` —— `∃ N`，`run N (startKw 5 0) = cfg116w5`，
   且 `N = (Σ k < 2^5 - 2, lapCostW 5 k) + 13 = 404 + 13 = 417`。
   拼法：前缀 `404` 步（`k = 0..29`，每圈 `lap_closed`）+ 端点 `13` 步（`lap_edge_w5_run`）。
3. **最小性**：`full_ledger_min` —— `416` 步到不了 `cfg116w5`（`decide` 真跑）；
   端点那圈 `0..12` 步到不了 `116` 复用 L14u `lap_edge_w5_min`。
4. **读回**：`readback_w5` —— 右带已空，带面去掉前导空白后按宽 `5` 读回 `some 31`，
   而 `31 = 2^5 - 1`（满值），见 `readback_full`。
5. **数字**：`prefixCost 5 30 = 404`、`lapCostW 5 30 = 20`、实测端点 `13`（差 `7`）；
   `(13:ℕ) ≠ 20`、`(417:ℕ) ≠ 0`。

## 🔴 边界（如实报）

- 一般 `w` 的端点那 `13` 步**本文件没有真证**（L14u 只有 `w = 5` 的 `decide` 实例）。
  故「整本账」的完整闭合只在 `w = 5` 上实测；一般 `w` 只跑到 `run_laps_to_edge`
  （`k = 2^w - 2` 的圈起点），最后一圈用 `w = 5` 的实测接上（端点差项 `7` 见 L14u）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapEdge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchFullLedger

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
  SavitchCombined SavitchRewind SavitchLapGeneral SavitchParamWidth
  SavitchCarryFold SavitchRewindFold SavitchLapSymbolic SavitchLapClosed SavitchLapEdge

/-! ## §1 前缀账：前 `m` 圈串起来（任意 `w`） -/

/-- 前 `m` 圈的总步数（递归定义，便于内核计算）。 -/
def prefixCost (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => prefixCost w m + lapCostW w m

/-- **闭式桥**：`prefixCost w m` 就是逐圈 `lapCostW` 的前缀和。 -/
theorem prefixCost_eq_sum (w m : ℕ) :
    prefixCost w m = (Finset.range m).sum (fun k => lapCostW w k) := by
  induction m with
  | zero => simp [prefixCost]
  | succ m ih =>
      rw [show prefixCost w (m + 1) = prefixCost w m + lapCostW w m from rfl,
        ih, Finset.sum_range_succ]

/-- **前缀引理（任意 `w`，真归纳）**：只要 `m ≤ 2^w - 2`（每圈都满足 `lap_closed`
    的收紧前提 `k + 1 < 2^w - 1`），前 `m` 圈恰好把 `k = 0` 的圈起点送到
    `k = m` 的圈起点，步数是闭式 `prefixCost w m`。 -/
theorem run_prefix (w : ℕ) : ∀ m, m ≤ 2 ^ w - 2 →
    realTM18b.run (prefixCost w m) (startKw w 0) = startKw w m
  | 0, _ => rfl
  | m + 1, hm => by
      have hm' : m ≤ 2 ^ w - 2 := by omega
      have hk : m + 1 < 2 ^ w - 1 := by omega
      rw [show prefixCost w (m + 1) = prefixCost w m + lapCostW w m from rfl]
      rw [TM.run_add, run_prefix w m hm', lap_closed w m hk]

/-- **任意 `w` 跑到交账前一圈**：`k = 2^w - 2` 的圈起点（`lap_closed` 到不了的那圈
    之前，整本账的前缀部分是无条件闭合的）。 -/
theorem run_laps_to_edge (w : ℕ) :
    realTM18b.run (prefixCost w (2 ^ w - 2)) (startKw w 0) = startKw w (2 ^ w - 2) :=
  run_prefix w _ le_rfl

/-- 前缀账逐圈可拆：加上最后一圈就是整本账。 -/
theorem run_prefix_succ (w m : ℕ) (hm : m + 1 ≤ 2 ^ w - 2) :
    realTM18b.run (prefixCost w m + lapCostW w m) (startKw w 0) = startKw w (m + 1) := by
  rw [TM.run_add, run_prefix w m (by omega), lap_closed w m (by omega)]

/-! ## §2 整本账（`w = 5` 实测到 `116`） -/

/-- `w = 5` 前 `30` 圈的总步数（`decide` 真算，不是抄的）。 -/
theorem prefixCost_w5_thirty : prefixCost 5 30 = 404 := by decide

/-- **整本账数值版**：`417` 步从 `k = 0` 跑到 `cfg116w5`（交账口 `116`）。 -/
theorem full_ledger_num : realTM18b.run 417 (startKw 5 0) = cfg116w5 := by
  rw [show (417 : ℕ) = prefixCost 5 30 + 13 from by rw [prefixCost_w5_thirty]]
  rw [TM.run_add, run_prefix 5 30 (by norm_num), lap_edge_w5_run]

/-- **验收 1（整本账）**：`∃ N`，跑到交账态，且 `N = Σ_{k<2^5-2} lapCostW 5 k + 13`。 -/
theorem full_ledger :
    ∃ N, realTM18b.run N (startKw 5 0) = cfg116w5
      ∧ N = (Finset.range (2 ^ 5 - 2)).sum (fun k => lapCostW 5 k) + 13 := by
  refine ⟨417, full_ledger_num, ?_⟩
  rw [show (2 : ℕ) ^ 5 - 2 = 30 from by norm_num, ← prefixCost_eq_sum 5 30,
    prefixCost_w5_thirty]

/-- 整本账总步数的闭式值：`404 + 13 = 417`。 -/
theorem full_total_eq : prefixCost 5 30 + 13 = 417 := by
  rw [prefixCost_w5_thirty]

/-! ## §3 最小性：`N - 1 = 416` 步到不了交账态 -/

/-- **验收 2（最小性，`N - 1`）**：`416` 步还没进 `116`（`decide` 真跑
    整条 `416` 步轨迹，不是抽样）。端点那圈的 `13` 最小性另见 L14u `lap_edge_w5_min`。 -/
theorem full_ledger_min : realTM18b.run (417 - 1) (startKw 5 0) ≠ cfg116w5 := by
  decide

/-- `416` 步时状态不是 `116`（最小性的状态码投影）。 -/
theorem full_ledger_min_state :
    (realTM18b.run (417 - 1) (startKw 5 0)).state.val ≠ 116 := by
  decide

/-! ## §4 读回：交账态把计数块读回 -/

/-- **验收 3（读回）**：交账态右带已空，去掉带面头部前导空白后按宽 `5` 读回，
    得到 `some 31`（`decide` 真算 `tapeOf` 与解码器）。 -/
theorem readback_w5 : readScratchW ((tapeOf cfg116w5).drop 1) 5 = some 31 := by
  decide

/-- 读回值就是满值 `2^5 - 1 = 31`（字段全 `z1`，已在上界饱和）。 -/
theorem readback_full : readScratchW ((tapeOf cfg116w5).drop 1) 5 = some (2 ^ 5 - 1) := by
  rw [readback_w5]; norm_num

/-- 满值 `31` 不是 `2^5 = 32`（`2^w - 1` 是真上界，差一格）。 -/
theorem thirtyone_ne_thirtytwo : (31 : ℕ) ≠ 2 ^ 5 := by norm_num

/-! ## §5 数字 -/

-- `w = 5`：前缀 30 圈总步数、端点闭式、实测端点步数、总步数
#eval prefixCost 5 30
#eval lapCostW 5 30
#eval (List.range 40).find? (fun n => (realTM18b.run n (startKw 5 30)).state.val == 116)
#eval prefixCost 5 30 + 13
-- 差项：闭式 `20` vs 实测 `13`
#eval lapCostW 5 30 - 13

/-- **`13 ≠ 20`**（卡面点名：端点实测 ≠ 闭式圈长）。 -/
theorem thirteen_ne_twenty : (13 : ℕ) ≠ 20 := by norm_num

/-- **`417 ≠ 0`**（卡面点名：总步数非零，整本账真跑了）。 -/
theorem total_ne_zero : (417 : ℕ) ≠ 0 := by norm_num

/-! ## §6 公理表 -/

#print axioms prefixCost_eq_sum
#print axioms run_prefix
#print axioms run_laps_to_edge
#print axioms prefixCost_w5_thirty
#print axioms full_ledger
#print axioms full_ledger_min
#print axioms readback_w5
#print axioms readback_full
#print axioms thirteen_ne_twenty
#print axioms total_ne_zero

end SavitchFullLedger
end PvsNP
