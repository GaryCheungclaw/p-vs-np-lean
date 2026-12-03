/-
# L15e · 闭式预测 vs 机器实跑：`1..8` 圈对账

只新建本文件 `PvsNP/SavitchLapPredict.lean`，不改任何已有文件。

## 做法（先预测、后实测）

- **公式不拟合**：`predict k = 200 + prefixCost 4 k`，唯一来源是 L15d 的
  `ledger_closed`（`prefixCost w k = 12k + 2·Σ_{i<k} v₂(i/2+1)`）。
  卡片草拟的 `prefixCost 4 (k-1)` 形态与 `prefixCost` 的实际语义（`prefixCost w k`
  就是前 `k` 圈之和，`prefixCost w 0 = 0`）不符，按实际定义用 `k`。
- **实测**：`realTM22.run (predict k) (init 4)` 的 `state` 与 `readScratchW` 由内核
  `decide` 真跑（不是套 `lap_closed`），并额外证 `predict k - 1` 步**没**回到 `127`
  ——两条合起来才说明预测步数就是第 `k` 圈的落点。
- 已知点 `212/224/238` 作反向检查（公式必须同时对上三条早期实测）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapEndLoop
import PvsNP.SavitchLapLedgerClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchLapPredict

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchPadMerge SavitchUnifiedBase
open SavitchBaseUnify SavitchCombined SavitchRewind SavitchBaseFill
open SavitchLapEndToEnd SavitchLapEndLoop
open SavitchLapCostFormula SavitchFullLedger

/-! ## §1 预测式（唯一来源 `ledger_closed`） -/

/-- `w = 4`、`k ≤ 8` 的累计闭式（`ledger_closed` 实例化；窗口 `k/2+1 ≤ 2^(4-1) = 8`）。 -/
theorem closed_w4 (k : ℕ) (hk : k / 2 + 1 ≤ 8) :
    prefixCost 4 k = 12 * k + 2 * (Finset.range k).sum (fun i => v2 (i / 2 + 1)) :=
  SavitchLapLedgerClosed.ledger_closed 4 k (by norm_num) (by simpa using hk)

/-- **预测**：入口 `200` 步 + 前 `k` 圈累计（`prefixCost 4 k` 即第 `1..k` 圈之和）。 -/
def predict (k : ℕ) : ℕ := 200 + prefixCost 4 k

/-- 预测值（`decide` 从 `prefixCost` 递归真算，不含任何实测数）。 -/
theorem predict_1 : predict 1 = 212 := by decide
theorem predict_2 : predict 2 = 224 := by decide
theorem predict_3 : predict 3 = 238 := by decide
theorem predict_4 : predict 4 = 252 := by decide
theorem predict_5 : predict 5 = 264 := by decide
theorem predict_6 : predict 6 = 276 := by decide
theorem predict_7 : predict 7 = 292 := by decide
theorem predict_8 : predict 8 = 308 := by decide

/-! ## §2 实跑对账 `k = 1..5`（`state` + `readScratchW`，`decide` 真跑整链） -/

theorem lap1_run :
    (realTM22.run (predict 1) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 1) (init 4))).drop 1) 4 = some 1 := by
  rw [predict_1]; decide

theorem lap2_run :
    (realTM22.run (predict 2) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 2) (init 4))).drop 1) 4 = some 2 := by
  rw [predict_2]; decide

theorem lap3_run :
    (realTM22.run (predict 3) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 3) (init 4))).drop 1) 4 = some 3 := by
  rw [predict_3]; decide

theorem lap4_run :
    (realTM22.run (predict 4) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 4) (init 4))).drop 1) 4 = some 4 := by
  rw [predict_4]; decide

theorem lap5_run :
    (realTM22.run (predict 5) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 5) (init 4))).drop 1) 4 = some 5 := by
  rw [predict_5]; decide

/-- 预测步数**恰是**落点：前一步还没回 `127`（否则圈长就被高估了）。 -/
theorem lap5_prev_not_end :
    (realTM22.run (predict 5 - 1) (init 4)).state ≠ (Sum.inr z127 : Q22) := by
  rw [predict_5]; decide

/-! ## §3 超出已入库范围 `k = 6..8`（跑得动就报，跑不动如实报超时） -/

theorem lap6_run :
    (realTM22.run (predict 6) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 6) (init 4))).drop 1) 4 = some 6 := by
  rw [predict_6]; decide

theorem lap7_run :
    (realTM22.run (predict 7) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 7) (init 4))).drop 1) 4 = some 7 := by
  rw [predict_7]; decide

theorem lap8_run :
    (realTM22.run (predict 8) (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run (predict 8) (init 4))).drop 1) 4 = some 8 := by
  rw [predict_8]; decide

theorem lap8_prev_not_end :
    (realTM22.run (predict 8 - 1) (init 4)).state ≠ (Sum.inr z127 : Q22) := by
  rw [predict_8]; decide

/-! ## §4 反向检查：公式必须同时对上 `212/224/238` 三条早期实测 -/

theorem reverse_check :
    predict 1 = 212 ∧ predict 2 = 224 ∧ predict 3 = 238 := by decide

/-! ## §5 数字 -/

theorem num_212_ne_224 : (212 : ℕ) ≠ 224 := by decide
theorem num_238_ne_200 : (238 : ℕ) ≠ 200 := by decide

/-! ## §6 两列 `#eval`：预测 vs 实跑（扫 `200..399` 步里所有回 `127` 的点） -/

/-- 实跑扫描：`200+i` 步时状态码与读回，只留回 `127` 的那些点。 -/
def lapEnds : List (ℕ × Option ℕ) :=
  ((List.range 200).map (fun i =>
    let c := realTM22.run (200 + i) (init 4)
    (200 + i, q22Code c.state, readScratchW ((tapeOf22 c).drop 1) 4))).filterMap
    (fun t => if t.2.1 = 127 then some (t.1, t.2.2) else none)

-- 预测一列（`k = 1..8`）
#eval (List.range 8).map (fun i => (i + 1, predict (i + 1)))
-- 实跑一列（回 `127` 的步数 + 读回值）
#eval lapEnds.take 9
-- 圈长：实跑相邻落点差
#eval ((lapEnds.take 9).zip ((lapEnds.take 9).drop 1)).map (fun p => (p.1.2, p.2.1 - p.1.1))

/-! ## §7 公理表 -/

#print axioms closed_w4
#print axioms predict_1
#print axioms predict_5
#print axioms predict_8
#print axioms lap1_run
#print axioms lap5_run
#print axioms lap5_prev_not_end
#print axioms lap6_run
#print axioms lap8_run
#print axioms lap8_prev_not_end
#print axioms reverse_check
#print axioms num_212_ne_224
#print axioms num_238_ne_200

end SavitchLapPredict
end PvsNP
