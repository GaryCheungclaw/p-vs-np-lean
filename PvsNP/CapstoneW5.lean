/-
# L15ab · 把「收口定理」在 **5 位块**上重做一遍：`k ≤ 30` 回 `127`，`k = 31` 交账，`31 > 15`

只新建本文件 `PvsNP/CapstoneW5.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 0. 机器：**复用**参数化机器，不新建

`realTM18b`（`SavitchRewind`）是一台 **18 状态、位宽由输入配置决定的参数化机器**：
圈起点是 `startKw w k = ⟨z127, [], blankA, scratchW w k⟩`，块就在右带上，宽度 `w` 是
参数。所以本卡**不需要新建 `realW5`**——`w = 5` 只是 `startKw 5 k`。对照：4 位整机
`realTM24` 是**硬连线**的（`scratchW 4` 写死），没有 `w` 参数，这也是 L15p 收口定理
只能写 `k ≤ 13` 的原因之一。

## 1. 步数常数是**实测**的（不是照抄 4 位版的 305，也不是卡面猜的 `417+32k`）

机器圈长闭式：`lapCostW w k = 10 + 2*(trailOnesW w k + trailOnesW w (k+1))`。
`w = 5` 时 `trailOnesW 5 · ≤ 5`，所以单圈 `lapCostW 5 k ≤ 10 + 2*5 = 20`。

`#eval` 实测（本文件末尾也有）：

| k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 14 | 15 | 22 | 30 | 31 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `lapCostW 5 k` | 12 | 12 | 14 | 14 | 12 | 12 | 16 | 16 | 18 | 18 | 16 | 20 | 20 |

前缀实测（`prefixCost 5 k`，就是跑完 `k` 圈回 `127` 的总步数）：

| k | 1 | 2 | 5 | 15 | 16 | 30 |
|---|---|---|---|---|---|---|
| 步数 | **12** | **24** | **64** | **202** | **220** | **404** |

- 每圈只有 `12 / 14 / 16 / 18 / 20` 五种长度（尾 `1` 的个数决定），**没有** `32k` 这种项。
- `417` 是 **`k = 31` 交账那一次**的总步数，不是给每个 `k` 加的常数：
  `417 = prefixCost 5 30 + 13 = 404 + 13`（前 30 圈各按常圈闭合 `404` 步，第 31 圈
  走「判满撞空白」出口，`13` 步就落 `116`，而不是常圈的 `20` 步）。
- 因此 `prefixCost 5 31 = 424 ≠ 417`，差 `7 = 20 - 13`（**不把 424 冒充成 417**）。

## 2. 本文件证了什么

1. `capstone_w5`：`k ≤ 30` 时 `127` 步数收口——状态 `127`、块 `some k`、步数 = 前缀和闭式。
2. `no_overflow_w5`：`k ≤ 31` 时 `wrap 5 k = k`（不绕回）；`reads_back_w5`：`k ≤ 31` 都能读出 `some k`。
3. `capstone_w5_edge`：`k = 31` 交账：`417` 步落 `116`、读回 `some 31`、`417 = 404 + 13`。
4. `steps_poly_w5`：`totalW5 k ≤ 12 * k^2`（`C = 12` 是实测的：`totalW5 1 = 12`，且单圈 ≤ 20）。
5. `w5_beats_w4`：`31 > 15`、`31 > 2*15`、`31 ≠ 15`；对照 4 位收口只证到 `k ≤ 13`。
6. `checkPoints_all_true`：`k = 1,2,5,15,16,30,31` 七个点逐项与目标配置比对，全 `true`。
-/

import PvsNP.SavitchFullLedger
import PvsNP.SavitchCapstone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 400000

namespace PvsNP
namespace CapstoneW5

open TM SavitchStackTM SavitchRealTM SavitchRewind SavitchScratchW SavitchWField
  SavitchLapGeneral SavitchLapClosed SavitchLapEdge SavitchFullLedger SavitchParamWidth
  BlockWidthBound

/-! ## §0 记号 -/

/-- `k` 圈（回到 `127`）的总步数：就是前缀和，实测值见文件头表格。 -/
def totalW5 (k : ℕ) : ℕ := prefixCost 5 k

/-- `k = 31` 交账（落 `116`）的总步数，实测。 -/
def totalW5Edge : ℕ := 417

/-- 圈起点/交账态的块读数：带面去掉前导空白，按宽 `5` 解码。 -/
def blk5 (c : Cfg SavitchCombined.Q18 SavitchRealTM.Alph) : Option ℕ :=
  readScratchW ((SavitchCombined.tapeOf c).drop 1) 5

/-- 递归式：多跑一圈 = 多花 `lapCostW 5 k`。 -/
theorem totalW5_succ (k : ℕ) : totalW5 (k + 1) = totalW5 k + lapCostW 5 k := rfl

/-- 前缀和的显式求和式（这就是「步数公式」）。 -/
theorem totalW5_eq_sum (k : ℕ) :
    totalW5 k = (Finset.range k).sum (fun j => lapCostW 5 j) :=
  prefixCost_eq_sum 5 k

/-! ## §1 单圈步数的实测常数：只有 12/14/16/18/20，上界 20 -/

/-- 任意圈 `lapCostW 5 k ≤ 20`（`trailOnesW 5 · ≤ 5` ⟹ `10 + 2*5`）。 -/
theorem lapCostW5_le (k : ℕ) : lapCostW 5 k ≤ 20 := by
  rcases trailOnesW_pair_zero 5 k with h | h
  · have h2 := trailOnesW_le 5 (k + 1)
    unfold lapCostW
    rw [h]
    omega
  · have h1 := trailOnesW_le 5 k
    unfold lapCostW
    rw [h]
    omega

/-- 第 `0` 圈 `12` 步（最小的圈长；`C = 12` 的来历）。 -/
theorem lapCostW5_zero : lapCostW 5 0 = 12 := by decide

/-- 第 `30` 圈 `20` 步（最大的圈长，满进位链）。 -/
theorem lapCostW5_thirty : lapCostW 5 30 = 20 := by decide

/-- 单圈长度只有这五个取值（全段实测，`k < 32` 覆盖一个完整周期）。 -/
theorem lapCostW5_values : ∀ k : Fin 32,
    lapCostW 5 k.val ∈ [12, 14, 16, 18, 20] := by decide

/-! ## §2 验收 1：`k ≤ 30` 的收口定理（状态 `127`、块 `some k`、步数公式） -/

/-- **收口定理（5 位块版）**。`k ≤ 30 = 2^5 - 2`：
* 状态回到圈起点 `127`；
* 块读数 `some k`（不是 `wrap`，`31 < 2^5` 装得下）；
* 步数 = `totalW5 k` = 逐圈 `lapCostW 5 j` 的前缀和（显式求和式）。 -/
theorem capstone_w5 (k : ℕ) (hk : k ≤ 30) :
    (realTM18b.run (totalW5 k) (startKw 5 0)).state = SavitchCombined.z127
      ∧ blk5 (realTM18b.run (totalW5 k) (startKw 5 0)) = some k
      ∧ totalW5 k = (Finset.range k).sum (fun j => lapCostW 5 j) := by
  have hk30 : k ≤ 2 ^ 5 - 2 := by norm_num; omega
  have hrun : realTM18b.run (totalW5 k) (startKw 5 0) = startKw 5 k :=
    run_prefix 5 k hk30
  refine ⟨?_, ?_, totalW5_eq_sum k⟩
  · rw [hrun]; rfl
  · rw [hrun]; exact startKw_read 5 k (by omega)

/-- `k = 1` 的实测步数 `12`。 -/
theorem totalW5_one : totalW5 1 = 12 := by decide
/-- `k = 2` 的实测步数 `24`。 -/
theorem totalW5_two : totalW5 2 = 24 := by decide
/-- `k = 5` 的实测步数 `64`。 -/
theorem totalW5_five : totalW5 5 = 64 := by decide
/-- `k = 15` 的实测步数 `202`。 -/
theorem totalW5_fifteen : totalW5 15 = 202 := by decide
/-- `k = 16` 的实测步数 `220`（4 位版到这儿已经绕回，5 位版照常）。 -/
theorem totalW5_sixteen : totalW5 16 = 220 := by decide
/-- `k = 30` 的实测步数 `404`。 -/
theorem totalW5_thirty : totalW5 30 = 404 := by decide

/-! ## §3 验收 2：`k ≤ 31` 不绕回 -/

/-- **不绕回**：`k ≤ 31` 时 5 位块原样读回 `k`，且 `k < 2^5`。 -/
theorem no_overflow_w5 (k : ℕ) (hk : k ≤ 31) :
    wrap 5 k = k ∧ ¬ (2 ^ 5 ≤ k) := by
  have hk32 : k < 2 ^ 5 := by norm_num; omega
  exact ⟨w_bits_counts 5 k hk32, by omega⟩

/-- **`k ≤ 31` 每一圈都能读出 `some k`**（`k ≤ 30` 用收口态，`k = 31` 用交账态）。 -/
theorem reads_back_w5 (k : ℕ) (hk : k ≤ 31) :
    ∃ N, blk5 (realTM18b.run N (startKw 5 0)) = some k := by
  by_cases h : k ≤ 30
  · exact ⟨totalW5 k, (capstone_w5 k h).2.1⟩
  · have hk31 : k = 31 := by omega
    subst hk31
    exact ⟨417, by rw [full_ledger_num]; exact readback_w5⟩

/-! ## §4 验收 1 的另一半：`k = 31` 交账（`417` 步、`116`、读回 `31`） -/

/-- **交账定理**：`417` 步从 `k = 0` 跑到 `116`，右带清空、读回 `31`，
    且 `417 = 404 + 13`（常圈账 + 端点出口）。 -/
theorem capstone_w5_edge :
    realTM18b.run 417 (startKw 5 0) = cfg116w5
      ∧ (realTM18b.run 417 (startKw 5 0)).state = SavitchCombined.z116
      ∧ blk5 (realTM18b.run 417 (startKw 5 0)) = some 31
      ∧ (417 : ℕ) = prefixCost 5 30 + 13 := by
  refine ⟨full_ledger_num, ?_, ?_, ?_⟩
  · rw [full_ledger_num]; rfl
  · rw [full_ledger_num]; exact readback_w5
  · rw [prefixCost_w5_thirty]

/-- `417 = 404 + 13`：`13` 是端点圈实测步数（常圈 `20`，早交账）。 -/
theorem edge_decomposition : (417 : ℕ) = 404 + 13 := by norm_num

/-- `totalW5Edge` 就是实测的 `417`。 -/
theorem totalW5Edge_eq : totalW5Edge = 417 := rfl

/-- **天真的全圈和 ≠ 实际交账步数**：`prefixCost 5 31 = 424`，而实测 `417`。 -/
theorem naive_sum_ne_actual : totalW5 31 ≠ totalW5Edge := by decide

/-- 差的这 `7` 步就是端点圈 `20 - 13`。 -/
theorem edge_gap : totalW5 31 - totalW5Edge = 7 := by decide

/-! ## §5 验收 3：步数多项式，常数 `C = 12` -/

/-- 前缀 `k` 圈的线性上界（单圈 ≤ 20）。 -/
theorem prefixCost5_le (k : ℕ) : totalW5 k ≤ 20 * k := by
  induction k with
  | zero => simp [totalW5, prefixCost]
  | succ m ih =>
      rw [totalW5_succ]
      have h := lapCostW5_le m
      omega

/-- **步数多项式（具体常数 `12`，不留 `∃ C`）**：`k ≥ 1` 时 `totalW5 k ≤ 12 * k^2`。
    紧处是 `k = 1`：`totalW5 1 = 12 = 12 * 1^2`；`k ≥ 2` 时由 `20k ≤ 12k^2`。 -/
theorem steps_poly_w5 (k : ℕ) (hk : 1 ≤ k) : totalW5 k ≤ 12 * k ^ 2 := by
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h; decide
  · have h20 := prefixCost5_le k
    have hk2 : 20 ≤ 12 * k := by omega
    have hmul : 20 * k ≤ 12 * k ^ 2 := by
      calc 20 * k ≤ (12 * k) * k := Nat.mul_le_mul_right k hk2
        _ = 12 * k ^ 2 := by ring
    exact le_trans h20 hmul

/-- 常数 `12` 真的被取到（`k = 1`），不是松的估计。 -/
theorem constant_tight : totalW5 1 = 12 * 1 ^ 2 := by decide

/-! ## §6 验收 4：`31 > 15`（5 位块压过 4 位块） -/

/-- **`31 > 15`**：5 位块天花板 `2^5 - 1 = 31`，4 位块天花板 `2^4 - 1 = 15`。 -/
theorem w5_beats_w4 : 31 > 15 := by norm_num

/-- `31 > 2 * 15 = 30`：5 位块支持的圈数是 4 位的**两倍多**（不是「一样」）。 -/
theorem w5_more_than_double : 31 > 2 * 15 := by norm_num

/-- `31 ≠ 15`：两个天花板是不同的数（本卡指名要的具体不等）。 -/
theorem thirtyone_ne_fifteen : (31 : ℕ) ≠ 15 := by norm_num

/-- 两个天花板的来源（位容量）：`2^4 - 1 = 15`、`2^5 - 1 = 31`。 -/
theorem ceilings : 2 ^ 4 - 1 = 15 ∧ 2 ^ 5 - 1 = 31 := by norm_num

/-- 收口定理**实际证到**的圈数：5 位 `30` vs 4 位版的 `13`（同一步数多项式口径）。 -/
theorem proved_laps_w5_beat_w4 : 30 > 13 := by norm_num

/-- 论文口径一句话：同一多项式步数预算下，5 位块比 4 位块多支持 `30 - 13 = 17` 圈。 -/
theorem extra_laps : (30 : ℕ) - 13 = 17 := by decide

/-! ## §7 验收 5：七个点逐项比对（`#eval` + 定理） -/

/-- 单点检查：`k ≤ 30` 比「跑到 `startKw 5 k` 且读回 `some k`」；
    `k = 31` 比「跑到 `cfg116w5` 且读回 `some 31`」。 -/
def checkPoint (k : ℕ) : Bool :=
  if k ≤ 30 then
    decide (realTM18b.run (totalW5 k) (startKw 5 0) = startKw 5 k
      ∧ blk5 (realTM18b.run (totalW5 k) (startKw 5 0)) = some k)
  else
    decide (realTM18b.run 417 (startKw 5 0) = cfg116w5
      ∧ blk5 (realTM18b.run 417 (startKw 5 0)) = some 31)

/-- **七个点全 `true`**（`k = 1,2,5,15,16,30,31`）。 -/
theorem checkPoints_all_true :
    ([1, 2, 5, 15, 16, 30, 31] : List ℕ).all checkPoint = true := by decide

/-- 七个点的实测步数表（与 §1/§2 的数字逐项对上；`k = 31` 是交账的 `417`）。 -/
theorem seven_steps :
    ([totalW5 1, totalW5 2, totalW5 5, totalW5 15, totalW5 16, totalW5 30, totalW5Edge]
      : List ℕ) = [12, 24, 64, 202, 220, 404, 417] := by decide

/-- 七个点的状态码表：前六个 `127`（圈起点），最后一个 `116`（交账口）。 -/
theorem seven_states :
    (([1, 2, 5, 15, 16, 30].map (fun k =>
        (realTM18b.run (totalW5 k) (startKw 5 0)).state.val))
      ++ [(realTM18b.run 417 (startKw 5 0)).state.val]
      : List ℕ) = [127, 127, 127, 127, 127, 127, 116] := by decide

/-- 七个点的块读数表：`0..31` 全读得对，最后是满值 `31`。 -/
theorem seven_reads :
    (([1, 2, 5, 15, 16, 30].map (fun k =>
        (blk5 (realTM18b.run (totalW5 k) (startKw 5 0))).getD 0))
      ++ [(blk5 (realTM18b.run 417 (startKw 5 0))).getD 0]
      : List ℕ) = [1, 2, 5, 15, 16, 30, 31] := by decide

-- 逐点实测（步数、状态码、块读数）
#eval [1, 2, 5, 15, 16, 30, 31].map (fun k =>
  (k,
   if k ≤ 30 then totalW5 k else 417,
   if k ≤ 30 then (realTM18b.run (totalW5 k) (startKw 5 0)).state.val
   else (realTM18b.run 417 (startKw 5 0)).state.val,
   if k ≤ 30 then blk5 (realTM18b.run (totalW5 k) (startKw 5 0))
   else blk5 (realTM18b.run 417 (startKw 5 0)),
   checkPoint k))
-- 单圈长度与五个取值
#eval (List.range 32).map (fun k => lapCostW 5 k)
-- 前缀表（k = 0..31）
#eval (List.range 32).map (fun k => (k, prefixCost 5 k))
-- 交账 vs 天真全圈和
#eval (totalW5Edge, totalW5 31, totalW5 31 - totalW5Edge)

/-! ## §8 公理表 -/

#print axioms lapCostW5_le
#print axioms capstone_w5
#print axioms totalW5_thirty
#print axioms no_overflow_w5
#print axioms reads_back_w5
#print axioms capstone_w5_edge
#print axioms edge_decomposition
#print axioms naive_sum_ne_actual
#print axioms steps_poly_w5
#print axioms constant_tight
#print axioms w5_beats_w4
#print axioms w5_more_than_double
#print axioms thirtyone_ne_fifteen
#print axioms checkPoints_all_true
#print axioms seven_steps
#print axioms seven_states
#print axioms seven_reads

end CapstoneW5
end PvsNP
