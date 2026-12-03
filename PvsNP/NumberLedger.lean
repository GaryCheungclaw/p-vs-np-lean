/-
# A28 · 数字总账：今天所有数字集中到一处（论文附录用）

只新建本文件 `PvsNP/NumberLedger.lean`，不改任何已有文件。

## 每个数字的定理出处（注释里的名字就是 commit 过的卡）

| 字段 | 值 | 公式（本文件里 `decide` 真算的右边） | 出处 |
|---|---|---|---|
| `lapLengths` | `12 14 14 12 12 16 16 12 12 14 14 12 12 18` | `lapCostW 4 (i+1)`，`i < 14` | `SavitchLapCostFormula.measuredLaps_eq_formula`（L14y，点 `v = 1..14`） |
| `e2e` | `212 224 238 252 264 276 292 308` | `predict (i+1) = 200 + prefixCost 4 (i+1)` | `SavitchLapPredict.predict_1 … predict_8`（L15e） |
| `wbSteps` | `22` | `1 + 6 + 4 + 11` | `SavitchWriteBack.wb_steps`（L15f） |
| `wbOneLap` / `wbTwoLap` | `5` / `6` | `4+1` / `wbOneLap+1` | `SavitchWriteBack.laps_agree_one_wb` / `laps_agree_two`（写回后块值） |
| `prefix404` | `404` | `prefixCost 5 30` | `SavitchFullLedger.prefixCost_w5_thirty`（L15d） |
| `total417` | `417` | `prefixCost 5 30 + 13` | `SavitchFullLedger.ledger_417`（L15d） |
| `gatesPerCell` | `9` | `perCellGates.length` | `GateAlphabet.perCellGates_length`（A22） |
| `gateTypes` | `4` | `Fintype.card GateTy` | `GateAlphabet.card_GateTy`（A22） |
| `bitsPerGate` | `12` | `perGateBits (spaceTimeSize 1)` | `GateAlphabet.perGateBits_eq` + `descBits_one`（A22） |
| `sizes` | `27 90 189 324 495` | `spaceTimeSize (i+1) = 9t(2t+1)` | `SpaceTimeCompact.spaceTimeSize_closed`（A20） |
| `trunc3` | `7` | `windowCount 3 = 2·3+1` | `SpaceTimeTruncate.windowCount`（A19） |
| `evalUpper` / `evalActual` | `54` / `28` | `2·size` / `size+1`（`t=1`） | `DagEval.spaceTime_eval` / `DagEval.run_done_state`（A21） |
| `loopTriples` | `(55,28,27) (181,91,90) (379,190,189)` | `(2s+1, s+1, s)`，`s = spaceTimeSize t` | `SpaceTimeLoop.tm_dag_tm` / `loop_bundle`（A25 前的闭环卡） |
| `a24Gates` / `a24WithInputs` / `a24Eval` | `9` / `12` / `10` | `cellDag.gates.length` / `+Fintype.card (Fin 3)` / `+1` | `CellDag.cellDag_size` / `dagEval_nine_ten`（A24） |

## 口径说明

- 圈长 14 点是 `v = 1..14`（不是 `0..13`）：`SavitchLapCostFormula` 里
  `measuredLaps` 的定义就是 `v = 1..14`，本文件沿用同一起点。
- `totalGatesClosed t m = 9·t·m`（常数项为 0，见 `SpaceTimeBridge`）；本文件用
  `3×5` 实例核对。
- `9 + 3 = 12` 的 `3` 是输入位个数（`prevBits : Fin 3 → Bool`），不是第 10/11/12 个门。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SavitchLapPredict
import PvsNP.CellDag

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

namespace PvsNP
namespace NumberLedger

open SavitchLapGeneral SavitchLapPredict SavitchFullLedger
open GateAlphabet SpaceTimeCompact SpaceTimeTruncate SpaceTimeBridge CellDag

/-! ## §1 总账结构 -/

/-- 今天全部数字集中到一处；每个字段的公式与出处见文件头表。 -/
structure Ledger where
  /-- 圈长 14 点（`v = 1..14`）。 -/
  lapLengths : List Nat
  /-- 旧机 `realTM22` 端到端 `N_1..N_8`。 -/
  e2e : List Nat
  /-- 写回相总步数。 -/
  wbSteps : Nat
  /-- 写回一圈后的块值（`4 → 5`）。 -/
  wbOneLap : Nat
  /-- 写回两圈后的块值（`5 → 6`）。 -/
  wbTwoLap : Nat
  /-- 整本账前缀和 `prefixCost 5 30`。 -/
  prefix404 : Nat
  /-- 整本账总数 `404 + 13`。 -/
  total417 : Nat
  /-- 每格门数。 -/
  gatesPerCell : Nat
  /-- 门字母表大小。 -/
  gateTypes : Nat
  /-- 每门描述位数（`t = 1`，`N = 27`）。 -/
  bitsPerGate : Nat
  /-- 截断时空图规模 `t = 1..5`。 -/
  sizes : List Nat
  /-- `t = 3` 的窗口格数（`2t+1`）。 -/
  trunc3 : Nat
  /-- `t = 1`、`n = 27` 的 `2n` 求值上界。 -/
  evalUpper : Nat
  /-- `t = 1` 的实际求值步数（`n+1`）。 -/
  evalActual : Nat
  /-- 闭环三列 `(上限, 实际, 规模)`。 -/
  loopTriples : List (Nat × Nat × Nat)
  /-- A24 单格门数。 -/
  a24Gates : Nat
  /-- A24 含输入位的门数（`9 + 3`）。 -/
  a24WithInputs : Nat
  /-- A24 求值步数（`9 + 1`）。 -/
  a24Eval : Nat
  deriving Repr

/-- 总账实例（数值只出现一次；核对时右边一律从公式算）。 -/
def ledger : Ledger where
  lapLengths := [12, 14, 14, 12, 12, 16, 16, 12, 12, 14, 14, 12, 12, 18]
  e2e := [212, 224, 238, 252, 264, 276, 292, 308]
  wbSteps := 22
  wbOneLap := 5
  wbTwoLap := 6
  prefix404 := 404
  total417 := 417
  gatesPerCell := 9
  gateTypes := 4
  bitsPerGate := 12
  sizes := [27, 90, 189, 324, 495]
  trunc3 := 7
  evalUpper := 54
  evalActual := 28
  loopTriples := [(55, 28, 27), (181, 91, 90), (379, 190, 189)]
  a24Gates := 9
  a24WithInputs := 12
  a24Eval := 10

/-! ## §2 逐项核对（10 条；右边全部从公式算，不是把字面量再抄一遍） -/

/-- **1. 圈长**：14 点 = `lapCostW 4 (i+1)`。 -/
theorem lapLengths_ok :
    ledger.lapLengths = (List.range 14).map (fun i => lapCostW 4 (i + 1)) := by
  decide

/-- **2. 端到端**：`N_k = 200 + prefixCost 4 k`（`k = 1..8`，`realTM22`）。 -/
theorem e2e_ok :
    ledger.e2e = (List.range 8).map (fun i => predict (i + 1)) := by
  decide

/-- **3. 写回步数**：`22 = 1 + 6 + 4 + 11`（接口 / 扫描 / 块内 / 回扫）。 -/
theorem wbSteps_ok : ledger.wbSteps = 1 + 6 + 4 + 11 := by
  decide

/-- **4. 写回圈值**：一圈 `4+1 = 5`，两圈再 `+1 = 6`。 -/
theorem wbLaps_ok :
    ledger.wbOneLap = 4 + 1 ∧ ledger.wbTwoLap = ledger.wbOneLap + 1 := by
  decide

/-- **5. 整本账前缀**：`404 = prefixCost 5 30`。 -/
theorem prefix_ok : ledger.prefix404 = prefixCost 5 30 := by
  decide

/-- **6. 整本账总数**：`417 = prefixCost 5 30 + 13`（不是只 `404+13` 两次字面量）。 -/
theorem total_ok : ledger.total417 = prefixCost 5 30 + 13 := by
  decide

/-- **7. 门账**：每格 9 门、字母表 4 种、每门 12 位、`9t(2t+1)` 在 `3×5` 是 135；
    A24 的 `9` / `9+3` / `9+1`。 -/
theorem gates_ok :
    ledger.gatesPerCell = perCellGates.length
      ∧ ledger.gateTypes = Fintype.card GateTy
      ∧ ledger.bitsPerGate = perGateBits (spaceTimeSize 1)
      ∧ totalGatesClosed 3 5 = 9 * 3 * 5
      ∧ ledger.a24Gates = cellDag.gates.length
      ∧ ledger.a24WithInputs = ledger.a24Gates + Fintype.card (Fin 3)
      ∧ ledger.a24Eval = ledger.a24Gates + 1 := by
  decide

/-- **8. 规模**：`sizes = spaceTimeSize 1..5`（`= 9t(2t+1)`）。 -/
theorem sizes_ok :
    ledger.sizes = (List.range 5).map (fun i => spaceTimeSize (i + 1)) := by
  decide

/-- **9. 截断与求值**：`t=3` 窗口 `2·3+1 = 7`；`t=1` 上界 `2·size`、实际 `size+1`。 -/
theorem truncEval_ok :
    ledger.trunc3 = windowCount 3
      ∧ ledger.evalUpper = 2 * spaceTimeSize 1
      ∧ ledger.evalActual = spaceTimeSize 1 + 1 := by
  decide

/-- **10. 闭环三列**：`(2s+1, s+1, s)`，`s = spaceTimeSize t`（`t = 1..3`）。 -/
theorem loopTriples_ok :
    ledger.loopTriples = (List.range 3).map (fun i =>
      (2 * spaceTimeSize (i + 1) + 1, spaceTimeSize (i + 1) + 1, spaceTimeSize (i + 1))) := by
  decide

/-! ## §3 一致性 -/

/-- **总账一致性**：`417 = 404 + 13` 且写回步数就是 `22`。 -/
theorem ledger_consistent :
    ledger.total417 = ledger.prefix404 + 13 ∧ ledger.wbSteps = 22 := by
  decide

/-- 规模表与闭环第三列同源：`sizes` 的前三项就是闭环的第三个分量。 -/
theorem sizes_eq_loop_third :
    ledger.sizes.take 3 = ledger.loopTriples.map (fun p => p.2.2) := by
  decide

/-! ## §4 打印表（一次打完整张，字段名对齐，附录直接抄） -/

/-- 附录表：`(字段名, 值)`。 -/
def table : List (String × String) :=
  [ ("lapLengths", reprStr ledger.lapLengths)
  , ("e2e", reprStr ledger.e2e)
  , ("wbSteps", reprStr ledger.wbSteps)
  , ("wbOneLap", reprStr ledger.wbOneLap)
  , ("wbTwoLap", reprStr ledger.wbTwoLap)
  , ("prefix404", reprStr ledger.prefix404)
  , ("total417", reprStr ledger.total417)
  , ("gatesPerCell", reprStr ledger.gatesPerCell)
  , ("gateTypes", reprStr ledger.gateTypes)
  , ("bitsPerGate", reprStr ledger.bitsPerGate)
  , ("sizes", reprStr ledger.sizes)
  , ("trunc3", reprStr ledger.trunc3)
  , ("evalUpper", reprStr ledger.evalUpper)
  , ("evalActual", reprStr ledger.evalActual)
  , ("loopTriples", reprStr ledger.loopTriples)
  , ("a24Gates", reprStr ledger.a24Gates)
  , ("a24WithInputs", reprStr ledger.a24WithInputs)
  , ("a24Eval", reprStr ledger.a24Eval)
  ]

-- 一次打完：18 行，字段名左对齐
#eval table.forM (fun p => IO.println (p.1 ++ " = " ++ p.2))

/-! ## §5 公理表 -/

#print axioms lapLengths_ok
#print axioms e2e_ok
#print axioms wbSteps_ok
#print axioms wbLaps_ok
#print axioms prefix_ok
#print axioms total_ok
#print axioms gates_ok
#print axioms sizes_ok
#print axioms truncEval_ok
#print axioms loopTriples_ok
#print axioms ledger_consistent
#print axioms sizes_eq_loop_third

end NumberLedger
end PvsNP
