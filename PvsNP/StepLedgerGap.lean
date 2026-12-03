/-
# L15ae · 424 与 417 差 7：把第 31 圈的步数账逐步对齐

只新建本文件 `PvsNP/StepLedgerGap.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 结论先说（7 步到底去哪了）

L15ab 报的账是 `prefixCost 5 31 = 424 ≠ 417`。逐步 trace 第 31 圈（`k = 30 → 交账`）后，
这 7 步的归属是**唯一且可核对的**：

| 第 31 圈分段 | 公式（常圈闭式） | 实测（端点出口） |
|---|---|---|
| 入口 `127→129` | `2` | `2` |
| 进位 + 归位（`t = trailOnesW 5 30 = 0`）| `0+(1+0)+1 = 2` | `2` |
| `131→133→134` | `2` | `2` |
| 判满扫描（5 个 `z1`）| `trailOnesW 5 31 = 5` | `5` |
| 出口 1 步 | `134→136`（不满出口）| `134→135`（满出口）|
| **尾段** | **回卷 `t'+3 = 8` 步** | **交账 `135→116` 1 步** |
| 合计 | `12 + 8 = 20` | `12 + 1 = 13` |

两条路径**前 12 步逐字相同**（trace 第 11 步还在判满自环口 `134`、右带已扫空；
第 12 步出口才分岔：公式的 `136` vs 实测的 `135`，`135 ≠ 136`）。分岔后：
公式记 8 步回卷，实测只走 1 步交账，**差 `8 − 1 = 7`**。

`8` 的来历（`rewind_to_start`，`t' = 5`）：`1`（`136→137`）+ `(t'+1)`（`rewind_field_gen`
把 **5 个 `z1` + 1 个 `z0`** 逐格搬回右带）+ `1`（`137→127`）。
**端点圈没有第 6 个 `z0` 格**——回卷段在端点圈没有对象，`t'+3` 这条公式在此处无依。
尾段最后那个固定 `1`（`137→127`）被交账口 `135→116` 的 `1` 步顶掉（相抵），剩下

  **`7 = (t'+1) + 1 = 6 + 1`**（6 = 5 个 `z1` + 1 个 `z0` 的搬运段；1 = `136→137` 固定转折）

等价地 `7 = 5 + 2`（5 = `trailOnesW 5 31` 个 `z1`；2 = `z0` 那 1 步与交账口 1 步相抵后的两个固定步），
与库里已有的 `SavitchLapEdge.gap_eq_w_add_two : 7 = 5 + 2` 一致，但本文件把每一步都挂到引理上。

## 修正后的公式（本卡核心）

- 机**器级**（一般 `w`，真证）：`handoff_general`（`BlockCeiling`）——
  `run (w+8) (startKw w (2^w−2)) = 116` 态。`w = 5` 就是 `13` 步。
- **账级**（本文件 `corrected_general`，真证，任意 `w ≥ 1`）：
  `prefixCost w (2^w−1) = (prefixCost w (2^w−2) + (w+8)) + (w+2)`。
  即：天真全圈和 = **真账**（前 `2^w−2` 圈 + 交账 `w+8` 步）**+ `w+2`**。
- 原来那 `424` 是**严格上界，不是等号**：`424 = 417 + 7`，`424 ≠ 417`；
  `correctedPrefixW5 31 = 417 < 424 = prefixCost 5 31`。
- 与原定理的关系：`capstone_w5`（`k ≤ 30`）一字不动；本文件只改 `k = 2^w−1` 这一格，
  且证明 `correctedPrefixW5` 在 `k ≤ 30` 上与 `prefixCost 5 k` 逐字相等。

## 拆不出来的那一段（如实报）

没有硬凑的部分：7 步里每一段都有引理（`rewind_field_gen` / `step_cfg136` /
`step_cfg137_blank` / `step_cfg135_to116`）。**唯一「没有公式可依」的是回卷段本身**：
`t'+3` 的公式在端点圈没有第 6 个 `z0` 格可搬，故该段在端点圈不存在，整段被 `135→116` 取代。
这不是估算，是 `model_rewind_tape_ne`：硬给它一个 `z0` 去回卷，落下的带是 `7` 格 `≠ 6` 格
（圈起点），说明那不是 5 位机器的合法状态。
-/
import PvsNP.BlockCeiling
import PvsNP.CapstoneW5

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 400000

namespace PvsNP
namespace StepLedgerGap

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCombined
  SavitchRewind SavitchLapGeneral SavitchLapClosed SavitchLapEdge SavitchFullLedger
  SavitchParamWidth SavitchLapSymbolic SavitchCounterAudit SavitchCarryFold
  SavitchRewindFold BlockCeiling CapstoneW5

/-! ## §0 trace_31：第 31 圈逐步状态码（`startKw 5 30` 起跑） -/

/-- 单步 trace 行：`(步数, 状态码, 右带长度)`。 -/
def traceRow (n : ℕ) : ℕ × ℕ × ℕ :=
  let c := realTM18b.run n (startKw 5 30)
  (n, c.state.val, c.right.length)

-- 第 31 圈逐步 trace（0..23 步）：`116` 首次出现在第 13 步；前 12 步与常圈同路
#eval (List.range 24).map traceRow
-- 端点圈的三个基量：`t(30)=0`、`t(31)=5`、闭式圈长 20
#eval (trailOnesW 5 30, trailOnesW 5 31, lapCostW 5 30)
-- 前缀账 vs 交账账
#eval (prefixCost 5 30, prefixCost 5 31)
-- 公式假定的回卷起点（`136`、头 `z0`）走 8 步的落点、带长 vs 5 位圈起点带长
#eval (realTM18b.run 8 ⟨z136, List.replicate 5 (symOf SG.z1) ++ [blankA], symOf SG.z0, []⟩)
#eval ((SavitchCombined.tapeOf (realTM18b.run 8
        ⟨z136, List.replicate 5 (symOf SG.z1) ++ [blankA], symOf SG.z0, []⟩)).length,
      (SavitchCombined.tapeOf (startKw 5 31)).length)
-- 公式说 20 步回 `127`；实测 20 步在哪个状态
#eval (realTM18b.run 20 (startKw 5 30)).state.val

/-- **第 11 步**：仍在判满自环口 `134`，5 个 `z1` 已全部搬到左带、头是空白。 -/
theorem trace_11 :
    realTM18b.run 11 (startKw 5 30)
      = ⟨z134, List.replicate 5 (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
  decide

/-- **第 12 步**：撞空白走**满出口** `135`（不是常圈的不满出口 `136`）。 -/
theorem trace_12 :
    realTM18b.run 12 (startKw 5 30)
      = ⟨z135, List.replicate 5 (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
  decide

/-- **第 13 步**：交账口 `116`，13 步到底（`w + 8` 在 `w = 5`）。 -/
theorem trace_13 : realTM18b.run 13 (startKw 5 30) = cfg116w5 :=
  lap_edge_w5_run

/-- **`116` 最早第 13 步出现**（`0..12` 都没有）：整理 L15y 的 `lap_edge_w5_min`。 -/
theorem trace_first_13 :
    (∀ n : Fin 13, (realTM18b.run n.val (startKw 5 30)).state.val ≠ 116)
      ∧ (realTM18b.run 13 (startKw 5 30)).state.val = 116 :=
  ⟨lap_edge_w5_min, by rw [trace_13]; rfl⟩

/-- **公式的 20 步在测不在 `127`**：实测第 20 步状态码 `84`，`84 ≠ 127`
    （公式说 20 步闭合回圈起点，实测这条轨迹早已离场）。 -/
theorem trace_20_ne_127 :
    (realTM18b.run 20 (startKw 5 30)).state.val = 84
      ∧ (realTM18b.run 20 (startKw 5 30)).state.val ≠ 127 := by
  decide

/-- 两个出口的状态码不同：`135 ≠ 136`（满出口 vs 不满出口）。 -/
theorem exit_states_differ : (z135 : Q18) ≠ z136 := by decide

/-- **端点圈分岔出口没有回卷前提（机械核对，不是叙述）**：
    第 12 步头格就是 `blankA`，而 `rewind_field_gen` 的前提是 `a ≠ blankA`；
    所以公式尾段的回卷在这条轨迹上**前提不成立**——`t'+3` 这段没有对象可依。 -/
theorem endpoint_rewind_premise_fails :
    (realTM18b.run 12 (startKw 5 30)).head = blankA
      ∧ ¬ ∃ a : Alph, a ≠ blankA ∧ (realTM18b.run 12 (startKw 5 30)).head = a := by
  refine ⟨by rw [trace_12], ?_⟩
  rintro ⟨a, ha, hh⟩
  rw [show (realTM18b.run 12 (startKw 5 30)).head = blankA from by rw [trace_12]] at hh
  exact ha hh.symm

/-! ## §1 公式尾段 8 步：回卷段的实际内容（`t' = 5`） -/

/-- **公式那 8 步回卷全貌**（`rewind_to_start`，`t = 5` → `t+3 = 8`）：
    从 `136`、头 `z0` 出发，回卷 5 个 `z1` + 1 个 `z0`，回 `127`。 -/
theorem model_rewind8 :
    realTM18b.run 8
        ⟨z136, List.replicate 5 (symOf SG.z1) ++ [blankA], symOf SG.z0, []⟩
      = ⟨z127, [], blankA, List.replicate 5 (symOf SG.z1) ++ [symOf SG.z0]⟩ := by
  have h := rewind_to_start 5 ([] : List Alph)
  simpa using h

/-- **硬给端点圈一个 `z0` 去回卷，落下的带是 `7` 格，`≠ 6` 格（5 位圈起点）**：
    端点圈没有第 6 格，回卷段在端点圈不是合法状态——这就是 `t'+3` 无依的带面证据。 -/
theorem model_rewind_tape_ne :
    (SavitchCombined.tapeOf (realTM18b.run 8
        ⟨z136, List.replicate 5 (symOf SG.z1) ++ [blankA], symOf SG.z0, []⟩)).length
      ≠ (SavitchCombined.tapeOf (startKw 5 31)).length := by
  rw [model_rewind8]
  simp [SavitchCombined.tapeOf, startKw, SavitchScratchW.scratchW_len]

/-- 回卷段的搬运段恰是 `t'+1 = 6` 步（5 个 `z1` + 1 个 `z0`）。 -/
theorem move_len_six : trailOnesW 5 31 + 1 = 6 := by
  have h5 : trailOnesW 5 31 = 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from by norm_num, trailOnesW_top]
  rw [h5]

/-- 回卷段整段 `t'+3 = 8` 步。 -/
theorem rewind_len_eight : trailOnesW 5 31 + 3 = 8 := by
  have h5 : trailOnesW 5 31 = 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from by norm_num, trailOnesW_top]
  rw [h5]

/-- **实测尾段 1 步**：`135 → 116`（原地，任何字母都走）。 -/
theorem actual_handoff_one (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z135, l, a, r⟩ = ⟨z116, l, a, r⟩ :=
  step_cfg135_to116 l a r

/-- 尾段差：`8 − 1 = 7`（`8 = t'+3` 有 `rewind_len_eight`，`1` 有 `actual_handoff_one`）。 -/
theorem tail_gap : (trailOnesW 5 31 + 3) - 1 = 7 := by
  rw [rewind_len_eight]

/-! ## §2 gap_decompose：7 步的归属（可检验的等式） -/

/-- **逐段表（`w = 5`, `k = 30`）**：共享 `12` 步（入口 2 + 进位 2 + 转扫 2 + 扫描 5 + 出口 1），
    公式走 `12 + (t'+3) = 20`，实测走 `12 + 1 = 13`。 -/
theorem segment_table :
    (2 + (trailOnesW 5 30 + (1 + trailOnesW 5 30) + 1) + 2 + (trailOnesW 5 31 + 1)
        = 12)
      ∧ (12 + (trailOnesW 5 31 + 3) = lapCostW 5 30)
      ∧ (12 + 1 = 13) := by
  decide

/-- **7 步拆法（主形式）**：`7 = (t'+1) + 1 = 6 + 1`。
    `6` = `rewind_field_gen 5` 的搬运段（5 个 `z1` + 1 个 `z0`），`1` = `step_cfg136` 固定转折；
    `137→127` 的 1 步与 `135→116` 的 1 步相抵。 -/
theorem gap_decompose :
    (7 : ℕ) = (trailOnesW 5 31 + 1) + 1
      ∧ (trailOnesW 5 31 + 1) = 6 := by
  have h5 : trailOnesW 5 31 = 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from by norm_num, trailOnesW_top]
  rw [h5]
  exact ⟨by norm_num, by norm_num⟩

/-- **7 步拆法（等价形式，与库内 `gap_eq_w_add_two` 对齐）**：`7 = 5 + 2`，
    `5 = trailOnesW 5 31` 个 `z1` 位 + 2 个固定步（`z0` 那 1 步与交账口 1 步相抵后）。 -/
theorem gap_decompose_alt : (7 : ℕ) = trailOnesW 5 31 + 2 := by
  have h5 : trailOnesW 5 31 = 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from by norm_num, trailOnesW_top]
  rw [h5]

/-- **账的对齐（本卡的等式）**：`424 = 417 + 6 + 1`，每个加数都有来源：
    `424 = prefixCost 5 31`、`417 = 404 + 13`、`6` = 搬运段、`1` = 固定转折。 -/
theorem ledger_424 : prefixCost 5 31 = 417 + (trailOnesW 5 31 + 1) + 1 := by
  have h5 : trailOnesW 5 31 = 5 := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from by norm_num, trailOnesW_top]
  have h424 : prefixCost 5 31 = 424 := by decide
  rw [h5, h424]

/-- **数字红线**：`424 ≠ 417`。 -/
theorem naive_ne_actual : (424 : ℕ) ≠ 417 := by decide

/-- **具体差值**：`424 − 417 = 7`。 -/
theorem gap_is_seven : (424 : ℕ) - 417 = 7 := by decide

/-! ## §3 prefix_cost_corrected：修正公式（一般 `w` 真证 + `w = 5` 落地） -/

/-- `w ≥ 1 ⟹ 2 ≤ 2^w`（下面两处 `omega` 需要这条原子界）。 -/
theorem two_le_two_pow (w : ℕ) (hw : 0 < w) : 2 ≤ 2 ^ w := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  rw [Nat.pow_succ]
  have h1 : 1 ≤ 2 ^ w' := Nat.two_pow_pos w'
  calc 2 = 1 * 2 := by norm_num
    _ ≤ 2 ^ w' * 2 := Nat.mul_le_mul_right 2 h1

/-- **端点圈闭式值（任意 `w ≥ 1`）**：`lapCostW w (2^w−2) = 2w + 10`
    （`k` 偶 ⟹ `t(k) = 0`；`k+1 = 2^w−1` ⟹ `t(k+1) = w`）。 -/
theorem lapCostW_penultimate (w : ℕ) (hw : 0 < w) :
    lapCostW w (2 ^ w - 2) = 2 * w + 10 := by
  have heven : (2 ^ w - 2) % 2 = 0 := by
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    have h : 2 ^ (w' + 1) - 2 = 2 * (2 ^ w' - 1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos w'
      omega
    rw [h, Nat.mul_mod_right]
  unfold lapCostW
  rw [trailOnesW_even w (2 ^ w - 2) heven,
    show 2 ^ w - 2 + 1 = 2 ^ w - 1 from by
      have := two_le_two_pow w hw; omega,
    trailOnesW_top]
  ring

/-- 前缀账在端点圈多算的那一格（纯递推，`rfl` 级）。 -/
theorem prefixCost_penultimate_step (w : ℕ) (hw : 0 < w) :
    prefixCost w (2 ^ w - 1) = prefixCost w (2 ^ w - 2) + lapCostW w (2 ^ w - 2) := by
  have h : 2 ^ w - 1 = (2 ^ w - 2) + 1 := by
    have := two_le_two_pow w hw; omega
  rw [h]
  rfl

/-- **修正公式（一般 `w`，真证）**：天真全圈和 = 真账 + `(w + 2)`，
    真账 = 前 `2^w−2` 圈 + 交账 `w+8` 步（`handoff_general` 的机器级步数）。 -/
theorem corrected_general (w : ℕ) (hw : 0 < w) :
    prefixCost w (2 ^ w - 1) = (prefixCost w (2 ^ w - 2) + (w + 8)) + (w + 2) := by
  rw [prefixCost_penultimate_step w hw, lapCostW_penultimate w hw]
  omega

/-- **`w = 5` 落地**：`424 = (404 + 13) + 7`——真账 `417` 加多算的 `7`。 -/
theorem corrected_at_w5 : prefixCost 5 31 = (prefixCost 5 30 + 13) + 7 := by
  have h := corrected_general 5 (by norm_num)
  norm_num at h
  exact h

/-- 修正后的账：`k ≤ 30` 用常圈前缀；`k = 31` 用「前 30 圈 + 交账 13 步」。 -/
def correctedPrefixW5 (k : ℕ) : ℕ :=
  if k ≤ 30 then prefixCost 5 k else prefixCost 5 30 + 13

/-- 修正账在常圈段与 `prefixCost 5` 逐字相等（原 `capstone_w5` 覆盖的区间不动）。 -/
theorem correctedPrefixW5_of_le (k : ℕ) (hk : k ≤ 30) :
    correctedPrefixW5 k = prefixCost 5 k := by
  unfold correctedPrefixW5
  rw [ite_eq_left hk]

/-- 修正账在端点圈 = `404 + 13 = 417`。 -/
theorem correctedPrefixW5_edge : correctedPrefixW5 31 = 417 := by
  unfold correctedPrefixW5
  rw [ite_eq_right (by norm_num : ¬ (31 ≤ 30)), prefixCost_w5_thirty]

/-- **原 `424` 是严格上界而非等号**：`correctedPrefixW5 31 < prefixCost 5 31`。 -/
theorem corrected_strictly_below : correctedPrefixW5 31 < prefixCost 5 31 := by
  have h1 : prefixCost 5 31 = 424 := by decide
  rw [correctedPrefixW5_edge, h1]
  norm_num

/-- 上界形态（与上一条同一句话）：`≤` 且 `≠`。 -/
theorem naive_is_strict_upper :
    correctedPrefixW5 31 ≤ prefixCost 5 31 ∧ prefixCost 5 31 ≠ correctedPrefixW5 31 := by
  have h := corrected_strictly_below
  exact ⟨le_of_lt h, ne_of_gt h⟩

/-- 天真账比修正账多出的 7 与拆解一致：`prefixCost 5 31 = correctedPrefixW5 31 + 7`。 -/
theorem naive_eq_corrected_add_gap : prefixCost 5 31 = correctedPrefixW5 31 + 7 := by
  rw [correctedPrefixW5_edge]
  decide

/-! ## §4 two_ledgers_agree：两边逐字相等 -/

/-- **两步账并列对齐**：
    * 左（实测/目标）：`417` 步到 `116`、读回 `31`、`417 = 404 + 13`；
    * 右（修正公式）：`correctedPrefixW5 31 = 404 + 13 = 417`；
    * 天真账：`prefixCost 5 31 = 417 + (t'+1) + 1 = 424`，且 `424 ≠ 417`。 -/
theorem two_ledgers_agree :
    (realTM18b.run 417 (startKw 5 0) = cfg116w5
        ∧ blk5 (realTM18b.run 417 (startKw 5 0)) = some 31
        ∧ (417 : ℕ) = prefixCost 5 30 + 13)
      ∧ (correctedPrefixW5 31 = prefixCost 5 30 + 13
        ∧ correctedPrefixW5 31 = 417)
      ∧ (prefixCost 5 31 = 417 + (trailOnesW 5 31 + 1) + 1
        ∧ (424 : ℕ) ≠ 417) := by
  refine ⟨⟨full_ledger_num, ?_, ?_⟩, ⟨?_, correctedPrefixW5_edge⟩, ledger_424, naive_ne_actual⟩
  · rw [full_ledger_num]; exact readback_w5
  · rw [prefixCost_w5_thirty]
  · rw [correctedPrefixW5_edge, prefixCost_w5_thirty]

/-! ## §5 数字汇总（全部可 `decide`） -/

/-- 端点圈实测 13、闭式 20：`13 ≠ 20`。 -/
theorem thirteen_ne_twenty : (13 : ℕ) ≠ 20 := by norm_num

/-- `135 ≠ 136`（出口状态码）。 -/
theorem z135_ne_z136 : (135 : ℕ) ≠ 136 := by norm_num

/-- `8 ≠ 1`（尾段：公式回卷 vs 实测交账）。 -/
theorem eight_ne_one : (8 : ℕ) ≠ 1 := by norm_num

/-- `424 = 404 + 20`（天真全圈和），`417 = 404 + 13`（实测交账）。 -/
theorem both_ledgers_num :
    (404 + 20 = 424) ∧ (404 + 13 = 417) ∧ (424 - 417 = 7) := by
  norm_num

/-! ## §6 公理表 -/

#print axioms trace_11
#print axioms trace_12
#print axioms trace_13
#print axioms trace_first_13
#print axioms trace_20_ne_127
#print axioms endpoint_rewind_premise_fails
#print axioms model_rewind8
#print axioms model_rewind_tape_ne
#print axioms segment_table
#print axioms gap_decompose
#print axioms gap_decompose_alt
#print axioms ledger_424
#print axioms lapCostW_penultimate
#print axioms corrected_general
#print axioms corrected_at_w5
#print axioms correctedPrefixW5_edge
#print axioms corrected_strictly_below
#print axioms naive_eq_corrected_add_gap
#print axioms two_ledgers_agree

end StepLedgerGap
end PvsNP
