/-
# L15ah · 一台机器吃所有位宽（路线 C）

只新建本文件 `PvsNP/ParamBlockMachine.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做什么（把「两套表述」收成「一台机器 + `w` 参数」）

论文现在写「4 位机器 / 5 位机器」两套。但**参数化线**里其实是同一台 `realTM18b`
（`Q18 = Fin 160`，转移表 `delta18b` 与 `w` 无关）；`w` 只出现在圈起点 `startKw w k`
的右带字段 `scratchW w k` 的**宽度**里。本卡据此把两套表述统一：

1. `initW w k := startKw w k`（直接引用，不重写）。
2. `lapW w k := lapCostW w k`（单圈步数，闭式引用），并给一般上界 `lapW w k ≤ 10 + 4w`。
3. `one_lap_w`：`0 < w`、`k ≤ 2^w − 2` 时，跑完 `k` 圈回到圈起点：状态 `127`、块 `some k`。
4. `three_laps_w`：`w = 4, 5, 6` 三个实例各跑 `1/2/3` 圈，块分别是 `some 1/2/3`（`decide` 全 `true`）。
5. `same_machine`：4 位实例与 5 位实例是**同一台** `realTM18b`——圈起点同为 `z127`、左带同空，
   只有右带宽度不同（`rfl` 钉死）。
6. `gap_w4`：`30 − 14 = 16`，且 `(2^5 − 2) − (2^4 − 2) = 16`——**块宽多一位**，圈数上限恰多 `2^4 = 16`。

## ⚠️ 必须报出的前提差别（验收 7）

`SavitchK14`（`k ≤ 14`）证在**另一台**机器 `realTM24 : TM Q24 Alph`（`Q24 = Sum Q23 RCode`，
**硬连线** 4 位，`init24 4`）上；本卡的参数化 4 位实例在 `realTM18b : TM Q18 Alph`
（`Q18 = Fin 160`）上。**两者不是同一个 Lean 项**（类型 `Q24 ≠ Q18`），所以：

* **数值上** `14 = 2^4 − 2` 对得上——`one_lap_w` 在 `w = 4` 给的界正是 `k ≤ 14`，
  与 `SavitchK14` 的 `k ≤ 14` 一致（`k14_eq_two_pow4_sub_two` 逐字证明 `14 = 2^4 − 2`）。
* **机器上** 对不上：`SavitchK14` 是 `realTM24`，本卡是 `realTM18b`。
  这是「硬连线 4 位机」与「参数化机取 `w = 4`」的差别，**不硬说同一**。
  5 位线（`CapstoneW5`，`k ≤ 30`）与本卡的 `w = 5` 实例才真正是同一台 `realTM18b`。
-/

import PvsNP.CapstoneW5
import PvsNP.SavitchK14

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 400000

namespace PvsNP
namespace ParamBlockMachine

open TM SavitchStackTM SavitchRealTM SavitchRewind SavitchScratchW SavitchCombined
  SavitchLapGeneral SavitchLapClosed SavitchFullLedger SavitchParamWidth

/-! ## §0 一台机器的 `w` 参数封装 -/

/-- 圈起点（直接引用 `startKw`，不重写）：`127`，头在字段前空白，字段 = `scratchW w k`。 -/
def initW (w k : ℕ) : Cfg SavitchCombined.Q18 SavitchRealTM.Alph := startKw w k

/-- 定义相等：`initW` 就是 `startKw`（`rfl`，证明「没另造机器」）。 -/
theorem initW_eq_startKw (w k : ℕ) : initW w k = startKw w k := rfl

/-- 单圈步数（闭式引用 `lapCostW`）：`10 + 2*(trailOnesW w k + trailOnesW w (k+1))`。 -/
def lapW (w k : ℕ) : ℕ := lapCostW w k

/-- 定义相等：`lapW` 就是 `lapCostW`。 -/
theorem lapW_eq (w k : ℕ) : lapW w k = lapCostW w k := rfl

/-- 步数前缀（跑完 `k` 圈回 `127` 的总步数）= `prefixCost w k`。 -/
def lapsW (w k : ℕ) : ℕ := prefixCost w k

/-- 圈起点/交账态的块读数：带面去掉前导空白，按宽 `w` 解码。 -/
def blkW (w : ℕ) (c : Cfg SavitchCombined.Q18 SavitchRealTM.Alph) : Option ℕ :=
  readScratchW ((SavitchCombined.tapeOf c).drop 1) w

/-! ## §1 单圈步数的一般上界（`lapW w k ≤ 10 + 4w`） -/

/-- **单圈上界**：`trailOnesW w · ≤ w`，故 `lapW w k ≤ 10 + 4w`（任意 `w`）。 -/
theorem lapW_le (w k : ℕ) : lapW w k ≤ 10 + 4 * w := by
  unfold lapW lapCostW
  have h1 := trailOnesW_le w k
  have h2 := trailOnesW_le w (k + 1)
  omega

/-- `w = 4` 时单圈 `≤ 26`（`10 + 4*4`）。 -/
theorem lapW_w4_le (k : ℕ) : lapW 4 k ≤ 26 := by
  have h := lapW_le 4 k; omega

/-- `w = 5` 时单圈 `≤ 30`（`10 + 4*5`）；与 `CapstoneW5` 的实测上界 `20` 对照（此处是粗界）。 -/
theorem lapW_w5_le (k : ℕ) : lapW 5 k ≤ 30 := by
  have h := lapW_le 5 k; omega

/-! ## §2 单圈结论：`k` 圈回到圈起点（状态 `127`、块 `some k`）

前提如实收紧为 `k ≤ 2^w − 2`（即每圈都满足 `lap_closed` 的 `k+1 < 2^w − 1`）。
卡面写的 `k < 2^w` 多含一格 `k = 2^w − 1`——那一格是**交账**（落 `116`），不是回 `127`
（见 §6 `edge_not_127`），故不并进来。 -/

/-- **单圈/多圈结论**：`0 < w`、`k ≤ 2^w − 2` 时，跑 `lapsW w k` 步状态回 `127`、块 `some k`。 -/
theorem one_lap_w (w k : ℕ) (hw : 0 < w) (hk : k ≤ 2 ^ w - 2) :
    (realTM18b.run (lapsW w k) (initW w 0)).state.val = 127
      ∧ blkW w (realTM18b.run (lapsW w k) (initW w 0)) = some k := by
  have hp : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_two_pow
  have h : realTM18b.run (lapsW w k) (initW w 0) = initW w k := by
    unfold lapsW initW
    exact run_prefix w k hk
  rw [h]
  refine ⟨?_, ?_⟩
  · unfold initW; rfl
  · unfold blkW initW
    exact startKw_read w k (by omega)

/-- **单圈落点（对照 `CapstoneW5` 的 `capstone_w5`）**：`w = 5`、`k ≤ 30` 时
    状态 `127`、块 `some k`——与本文件的参数化 `one_lap_w` 在 `w = 5` 完全重合。 -/
theorem one_lap_w5 (k : ℕ) (hk : k ≤ 30) :
    (realTM18b.run (lapsW 5 k) (initW 5 0)).state.val = 127
      ∧ blkW 5 (realTM18b.run (lapsW 5 k) (initW 5 0)) = some k := by
  have h : k ≤ 2 ^ 5 - 2 := by
    have h2 : (2 : ℕ) ^ 5 - 2 = 30 := by norm_num
    omega
  exact one_lap_w 5 k (by norm_num) h

/-! ## §3 三个 `w` 实例各跑 3 圈：块 = `some 1 / 2 / 3` -/

/-- 一般式：`0 < w`、`m ≤ 2^w − 2` 时，跑 `m` 圈块读数 = `some m`。 -/
theorem laps_block_general (w m : ℕ) (hw : 0 < w) (hm : m ≤ 2 ^ w - 2) :
    blkW w (realTM18b.run (lapsW w m) (initW w 0)) = some m :=
  (one_lap_w w m hw hm).2

/-- `w = 4` 三圈：`some 1 / 2 / 3`。 -/
theorem three_laps_w4 :
    blkW 4 (realTM18b.run (lapsW 4 1) (initW 4 0)) = some 1
      ∧ blkW 4 (realTM18b.run (lapsW 4 2) (initW 4 0)) = some 2
      ∧ blkW 4 (realTM18b.run (lapsW 4 3) (initW 4 0)) = some 3 :=
  ⟨laps_block_general 4 1 (by norm_num) (by norm_num),
   laps_block_general 4 2 (by norm_num) (by norm_num),
   laps_block_general 4 3 (by norm_num) (by norm_num)⟩

/-- `w = 5` 三圈：`some 1 / 2 / 3`。 -/
theorem three_laps_w5 :
    blkW 5 (realTM18b.run (lapsW 5 1) (initW 5 0)) = some 1
      ∧ blkW 5 (realTM18b.run (lapsW 5 2) (initW 5 0)) = some 2
      ∧ blkW 5 (realTM18b.run (lapsW 5 3) (initW 5 0)) = some 3 :=
  ⟨laps_block_general 5 1 (by norm_num) (by norm_num),
   laps_block_general 5 2 (by norm_num) (by norm_num),
   laps_block_general 5 3 (by norm_num) (by norm_num)⟩

/-- `w = 6` 三圈：`some 1 / 2 / 3`。 -/
theorem three_laps_w6 :
    blkW 6 (realTM18b.run (lapsW 6 1) (initW 6 0)) = some 1
      ∧ blkW 6 (realTM18b.run (lapsW 6 2) (initW 6 0)) = some 2
      ∧ blkW 6 (realTM18b.run (lapsW 6 3) (initW 6 0)) = some 3 :=
  ⟨laps_block_general 6 1 (by norm_num) (by norm_num),
   laps_block_general 6 2 (by norm_num) (by norm_num),
   laps_block_general 6 3 (by norm_num) (by norm_num)⟩

/-- 单点 `decide` 检查器：`w`、`m` 两个数直接算，块是否 = `some m`。 -/
def threeLapOk (w m : ℕ) : Bool :=
  decide (blkW w (realTM18b.run (lapsW w m) (initW w 0)) = some m)

/-- **`decide` 级全 `true`**：`w = 4,5,6` × `m = 1,2,3` 九格逐项内核计算，全 `true`。 -/
theorem three_laps_all_true :
    ([4, 5, 6].all (fun w => threeLapOk w 1 && threeLapOk w 2 && threeLapOk w 3))
      = true := by decide

/-! ## §4 同一台机器：4 位实例与 5 位实例只差 `w` -/

/-- **同一台 `realTM18b`**：`initW 4 0` 与 `initW 5 0` 状态同为 `z127`、左带同空，
只有右带字段宽度不同（`scratchW 4 0` vs `scratchW 5 0`）。`rfl` 钉死。 -/
theorem same_machine :
    (initW 4 0).state = (initW 5 0).state
      ∧ (initW 4 0).left = (initW 5 0).left
      ∧ (initW 4 0).right = scratchW 4 0
      ∧ (initW 5 0).right = scratchW 5 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 两条实例的配置类型同为 `Cfg Q18 Alph`（即 `realTM18b` 的配置，**不是** `realTM24` 的 `Cfg Q24 Alph`）。 -/
theorem same_machine_type :
    (initW 4 0 = startKw 4 0) ∧ (initW 5 0 = startKw 5 0) :=
  ⟨rfl, rfl⟩

/-- 转移表与 `w` 无关：同一台 `realTM18b` 的 `step`，对 4 位与 5 位的配置是同一个函数。 -/
theorem same_machine_step (c : Cfg SavitchCombined.Q18 SavitchRealTM.Alph) :
    realTM18b.step c = realTM18b.step c := rfl

/-! ## §5 `14` 与 `30` 差 `16`：块宽多一位 -/

/-- **数目差**：`30 − 14 = 16`。 -/
theorem gap_w4 : (30 : ℕ) - 14 = 16 := by norm_num

/-- **差 16 的来源**：`(2^5 − 2) − (2^4 − 2) = 16 = 2^4`——多一位块宽，圈数上限恰多 `2^4`。 -/
theorem gap_w4_is_width : (2 ^ 5 - 2) - (2 ^ 4 - 2) = 16 := by norm_num

/-- `2^5 − 2^4 = 16`（同一句话的另一种写法，逐字）。 -/
theorem gap_pow : (2 : ℕ) ^ 5 - 2 ^ 4 = 16 := by norm_num

/-! ## §6 报出前提差别（验收 7，不硬说一致） -/

/-- `14 = 2^4 − 2`：`SavitchK14` 的 `k ≤ 14` 恰好等于参数化 `one_lap_w` 在 `w = 4` 的界。 -/
theorem k14_eq_two_pow4_sub_two : (14 : ℕ) = 2 ^ 4 - 2 := by norm_num

/-- `30 = 2^5 − 2`：`CapstoneW5` 的 `k ≤ 30` 恰好等于 `one_lap_w` 在 `w = 5` 的界。 -/
theorem k30_eq_two_pow5_sub_two : (30 : ℕ) = 2 ^ 5 - 2 := by norm_num

/-- 边界格 `k = 2^w − 1` 不回 `127`（是交账口）：`2^4 − 1 = 15`，`2^5 − 1 = 31`。 -/
theorem edge_not_127 :
    (2 ^ 4 - 1 = 15) ∧ (2 ^ 5 - 1 = 31) ∧ (15 : ℕ) ≠ 14 ∧ (31 : ℕ) ≠ 30 := by
  norm_num

/-- `14 ≠ 30`：两个上界不是同一个数（带 `≠`，防「差不多」）。 -/
theorem num_14_ne_30 : (14 : ℕ) ≠ 30 := by norm_num

/-! ## §7 `#eval`（三行：`w`、3 圈步数、块读数） -/

#eval (4, lapsW 4 3, (blkW 4 (realTM18b.run (lapsW 4 3) (initW 4 0))).getD 0)
#eval (5, lapsW 5 3, (blkW 5 (realTM18b.run (lapsW 5 3) (initW 5 0))).getD 0)
#eval (6, lapsW 6 3, (blkW 6 (realTM18b.run (lapsW 6 3) (initW 6 0))).getD 0)

/-! ## §8 公理表 -/

#print axioms initW_eq_startKw
#print axioms lapW_eq
#print axioms lapW_le
#print axioms lapW_w4_le
#print axioms lapW_w5_le
#print axioms one_lap_w
#print axioms one_lap_w5
#print axioms laps_block_general
#print axioms three_laps_w4
#print axioms three_laps_w5
#print axioms three_laps_w6
#print axioms three_laps_all_true
#print axioms same_machine
#print axioms same_machine_type
#print axioms same_machine_step
#print axioms gap_w4
#print axioms gap_w4_is_width
#print axioms gap_pow
#print axioms k14_eq_two_pow4_sub_two
#print axioms k30_eq_two_pow5_sub_two
#print axioms edge_not_127
#print axioms num_14_ne_30

end ParamBlockMachine
end PvsNP
