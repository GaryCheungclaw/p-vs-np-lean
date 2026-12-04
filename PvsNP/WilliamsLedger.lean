/-
  PvsNP/WilliamsLedger.lean — M2o：Williams 线的**单一入口账本**

  把 Williams 线（Shannon 计数 → ACC⁰ 计数 → 深度无关 → 合法门数）里已经机检过的
  具体数字收进一个 `List Entry`，`#eval ledgerEntries` 一条条真打出来。读者：想核对
  「到底证了哪些具体数字」、又不想翻 8 个文件的人。

  每条 `value` 都是 Lean 表达式（`GK` / `Kacc0` / `layeredCount` / 计数公式），**不是手抄常量**；
  `ledger_sound` 用已证定理把这些表达式钉到常量上。唯一例外是分层码数四行：仓库里没有
  「分层码数 = 该公式」的定理，只有 `DepthCounting.lean` §8 的 `#eval`，故照同一公式重算
  （`decide`），并在 `source` 标注 commit。数字出处：#M2j `6a434c0`、#M2k `8b0f1cb`、
  #M2l `988288d`、#M2m `4d8a9e3`。零 sorry / 零 admit / 零新增 axiom。
-/

import PvsNP.CountingBound
import PvsNP.DepthCounting
import PvsNP.ACC0Counting
import PvsNP.WellFormed

set_option linter.unusedVariables false

namespace PvsNP
namespace WilliamsLedger

open PvsNP.CountingBound (GK GK_eq CircuitCode card_codes card_bool_funs)
open PvsNP.ACC0Concrete (Gate)
open PvsNP.ACC0Counting (Kacc0 Kacc0_eq Kacc0_5_3_4)
open PvsNP.ACC0WellFormed (card_wfGate card_WFGate wf_circuit_count FlatCircuit)

/-- 账本一行：名称、数值（Lean 表达式，`#eval` 会真算）、是否无前提、出处。 -/
structure Entry where
  name : String
  value : Nat
  unconditional : Bool
  source : String
  deriving Repr, Inhabited

/-- 分层电路码数（与 `DepthCounting.lean` §8 的 `#eval` 同一公式）：
    `Σ_{m≤s} (Σ_{k<d} C(m+k,k)) · K(n,s)^m`，即把 `m` 个门切成至多 `d` 段的方案数。 -/
def layeredCount (n s d : Nat) : Nat :=
  (List.range (s + 1)).foldl (fun acc m =>
    acc + ((List.range d).foldl (fun a k => a + Nat.choose (m + k) k) 0) * GK n s ^ m) 0

/-! ## §1 各条数值的定理锚点（全部由已证引理推出，零新增假设） -/

theorem GK_5_3 : GK 5 3 = 729 := PvsNP.CountingBound.GK_5_3

/-- 电路码数：`CircuitCode 5 3` 恰好 `K^3·(5+3+1)` 个（`card_codes` 的 n=5,s=3 实例）。 -/
theorem codes_5_3 : GK 5 3 ^ 3 * (5 + 3 + 1) = 3486784401 := by norm_num [GK]

/-- 5 变量布尔函数共 `2^(2^5) = 2^32` 个（`card_bool_funs 5` 的右端）。 -/
theorem funs_5 : 2 ^ (2 ^ 5) = 4294967296 := by norm_num

/-- M2l 的 d-free 鸽笼界：`(s+1)·K^s = 4·729³ = 1549681956`。 -/
theorem flat_5_3 : (3 + 1) * GK 5 3 ^ 3 = 1549681956 := by norm_num [GK]

/-- 分层码数 d=1（= 扁平码数，层数不产生新码）。出处：`988288d` 的 `#eval`。 -/
theorem layered_1 : layeredCount 5 3 1 = 387952660 := by decide

theorem layered_2 : layeredCount 5 3 2 = 1939230398 := by decide

theorem layered_3 : layeredCount 5 3 3 = 5816626122 := by decide

theorem layered_4 : layeredCount 5 3 4 = 13570353229 := by decide

/-- `card_wfGate` 在 (n,d,M,s)=(5,0,4,3) 的右端。 -/
theorem wf_5_4_3 : 5 + 3 + 2 * (3 * 3) + 4 * (1 + 3 + 3 * 3) = 78 := by norm_num

/-- `card_wfGate` 在 (n,d,M,s)=(6,0,11,5) 的右端。 -/
theorem wf_6_11_5 : 6 + 5 + 2 * (5 * 5) + 11 * (1 + 5 + 5 * 5) = 402 := by norm_num

/-! ## §2 账本本体（13 条） -/

def ledgerEntries : List Entry :=
  [ ⟨"K(5,3) 门选项数", GK 5 3, true, "theorem GK_5_3 / M2j 6a434c0"⟩
  , ⟨"电路码数 #CircuitCode 5 3", GK 5 3 ^ 3 * (5 + 3 + 1), true,
      "theorem card_codes 5 3 / M2j 6a434c0"⟩
  , ⟨"布尔函数数 2^(2^5)", 2 ^ (2 ^ 5), true, "theorem card_bool_funs 5 / M2j 6a434c0"⟩
  , ⟨"(s+1)K^s 深度无关界 (s=3)", (3 + 1) * GK 5 3 ^ 3, true,
      "theorem card_FlatCodeLe_le + GK_5_3 / M2l 988288d"⟩
  , ⟨"分层码数 d=1", layeredCount 5 3 1, true,
      "NOT a circuit theorem: formula re-evaluated; source #eval commit 988288d"⟩
  , ⟨"分层码数 d=2", layeredCount 5 3 2, true,
      "NOT a circuit theorem: formula re-evaluated; source #eval commit 988288d"⟩
  , ⟨"分层码数 d=3", layeredCount 5 3 3, true,
      "NOT a circuit theorem: formula re-evaluated; source #eval commit 988288d"⟩
  , ⟨"分层码数 d=4", layeredCount 5 3 4, true,
      "NOT a circuit theorem: formula re-evaluated; source #eval commit 988288d"⟩
  , ⟨"Kacc0(5,3,4) 门选项数", Kacc0 5 3 4, true, "theorem Kacc0_5_3_4 / M2k 8b0f1cb"⟩
  , ⟨"card_wfGate (5,d,4,3) 合法门数", 5 + 3 + 2 * (3 * 3) + 4 * (1 + 3 + 3 * 3), true,
      "theorem card_wfGate / M2m 4d8a9e3"⟩
  , ⟨"card_wfGate (6,d,11,5) 合法门数", 6 + 5 + 2 * (5 * 5) + 11 * (1 + 5 + 5 * 5), true,
      "theorem card_wfGate / M2m 4d8a9e3"⟩
  , ⟨"wf_circuit_count 上界 (5,d,4,3)", Kacc0 5 3 4 ^ 3 * (5 + 3 + 1), true,
      "theorem wf_circuit_count / M2m 4d8a9e3"⟩
  , ⟨"ACC0 电路码数上界 s=3", Kacc0 5 3 4 ^ 3 * (5 + 3 + 1), true,
      "theorem card_codes_acc 5 3 4 + Kacc0_5_3_4 / M2k 8b0f1cb"⟩
  ]

/-- **账本会计**：每条数值都对，且语义量与账本里的表达式一致。零新增假设。 -/
theorem ledger_sound :
    GK 5 3 = 729 ∧
    Fintype.card (CircuitCode 5 3) = GK 5 3 ^ 3 * (5 + 3 + 1) ∧
    GK 5 3 ^ 3 * (5 + 3 + 1) = 3486784401 ∧
    Fintype.card (Fin (2 ^ 5) → Bool) = 2 ^ (2 ^ 5) ∧
    2 ^ (2 ^ 5) = 4294967296 ∧
    (3 + 1) * GK 5 3 ^ 3 = 1549681956 ∧
    layeredCount 5 3 1 = 387952660 ∧
    layeredCount 5 3 2 = 1939230398 ∧
    layeredCount 5 3 3 = 5816626122 ∧
    layeredCount 5 3 4 = 13570353229 ∧
    Kacc0 5 3 4 = 729 ∧
    (Fintype.card {g : Gate 5 0 // g.WellFormed 4 3}
        = 5 + 3 + 2 * (3 * 3) + 4 * (1 + 3 + 3 * 3)) ∧
    (5 + 3 + 2 * (3 * 3) + 4 * (1 + 3 + 3 * 3) = 78) ∧
    (Fintype.card {g : Gate 6 0 // g.WellFormed 11 5}
        = 6 + 5 + 2 * (5 * 5) + 11 * (1 + 5 + 5 * 5)) ∧
    (6 + 5 + 2 * (5 * 5) + 11 * (1 + 5 + 5 * 5) = 402) ∧
    Fintype.card {c : FlatCircuit 5 0 // c.AllWF 4 3}
        ≤ Kacc0 5 3 4 ^ 3 * (5 + 3 + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PvsNP.CountingBound.GK_5_3
  · exact card_codes 5 3
  · exact codes_5_3
  · exact card_bool_funs 5
  · exact funs_5
  · exact flat_5_3
  · exact layered_1
  · exact layered_2
  · exact layered_3
  · exact layered_4
  · exact Kacc0_5_3_4
  · exact card_wfGate 5 0 4 3
  · exact wf_5_4_3
  · exact card_wfGate 6 0 11 5
  · exact wf_6_11_5
  · exact wf_circuit_count 5 0 4 3

-- `#eval` 走一遍真计算；13 条里 4 条分层码数只来自公式重算。
#eval ledgerEntries.length
#eval ledgerEntries

end WilliamsLedger
end PvsNP
