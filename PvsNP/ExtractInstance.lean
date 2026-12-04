/-
  PvsNP/ExtractInstance.lean

  ## 把提取定理落到一条具体反驳上（`php 2` 的 11 步反驳）

  地基（均已证，不重证、不重建）：
    `PvsNP/ProofAnalysis.lean`      语法 / `IsRefutation` / `isRefutationB` / `proofSize`
    `PvsNP/WitnessExtraction.lean`  `extractPartial` / `extract` /
                                    `extract_none_of_refutation` / `extract_correct`
    `PvsNP/ExtractCost.lean`        `propagateCost` / `analysisCost` / `proofMeasure` /
                                    `refuteCheckCost_eq` / `analysis_cost_square`，
                                    以及**已经构造好的** 11 步反驳 `php2Proof : ResProof`
                                    与 `php2_refutation : IsRefutation php2Proof (php 2)`
    `PvsNP/PHP.lean`                `php`

  本文件只做「具体实例」，不引入任何新概念、不加公理：
    §1 引用既有反驳 `php2Refutation := php2Proof`
    §2 具体计数：9 子句 / 18 字面量 / 11 步 / proofSize 58
    §3 `extract_php2_none`：对该反驳跑提取器 ⇒ `none`
       （即 `extract_none_of_refutation` 的具体见证：有反驳 ⇒ 提取失败）
    §4 `propagateCost (php 2) = 191`（`2·9² + 3·9 + 2`）
    §5 `analysisCost` 实测 520，任务书形状上界 3528（= 8·(11+9+1)²），
       仓库定理形状上界 8·(proofMeasure + 9 + 1)² = 49928（proofMeasure = 69）
    §6 `instance_summary` 一条合取把 §3–§5 串起来
    §7 `#eval` 实测数字

  零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.ExtractCost

set_option autoImplicit false

namespace PvsNP.ExtractInstance

open PvsNP.ProofAnalysis
open PvsNP.WitnessExtraction
open PvsNP.ExtractCost
open PvsNP.PHP (php)

/-! ## §1 引用既有的 11 步反驳 -/

/-- `php 2` 的 11 步、宽度 2 的显式反驳。
**构造在 `PvsNP/ExtractCost.lean §6`（`php2Proof`）**，此处只做别名，不重建。 -/
abbrev php2Refutation : ResProof := php2Proof

/-- 该反驳确实是 `php 2` 的合法反驳（引用 `ExtractCost.php2_refutation`）。 -/
theorem php2Refutation_isRefutation : IsRefutation php2Refutation (php 2) :=
  php2_refutation

/-! ## §2 具体计数（全部可判定，`decide` 小步求值） -/

/-- `php 2` 有 9 个子句。 -/
theorem php2_clause_count : (php 2).length = 9 := by decide

/-- `php 2` 共 18 个字面量（9 句 × 2 字面量）。 -/
theorem php2_literal_count : ((php 2).map List.length).sum = 18 := by decide

/-- 反驳共 11 步。 -/
theorem php2Refutation_length : php2Refutation.length = 11 := by decide

/-- 反驳符号总数 `proofSize = 58`（逐句 6,6,6,6,6,6,6,5,5,4,2）。 -/
theorem php2Refutation_proofSize : proofSize php2Refutation = 58 := by decide

/-- `|π|` 的取法：`proofSize + 步数 = 58 + 11 = 69`。 -/
theorem php2Refutation_measure : proofMeasure php2Refutation = 69 := by
  unfold proofMeasure
  rw [php2Refutation_proofSize, php2Refutation_length]

/-! ## §3 有反驳 ⇒ 提取失败（具体见证） -/

/-- **`extract_php2_none`**：对这条 11 步反驳跑提取器，结果是 `none`。
这是 `extract_none_of_refutation` 在 `php 2` / `php2Refutation` 上的具体见证：
**有反驳的情况下提取不出赋值**。 -/
theorem extract_php2_none : extractPartial (php 2) php2Refutation = none :=
  extract_none_of_refutation php2Refutation_isRefutation

/-- 同一件事对外的 `extract` 版本（`map totalize none = none`）。 -/
theorem extract_php2_none' : extract (php 2) php2Refutation = none := by
  unfold extract
  rw [extract_php2_none]
  rfl

/-- 附带：`php 2` 不可满足（`extract_correct` 的第二分量）。 -/
theorem php2_unsat : Unsatisfiable (php 2) :=
  (extract_correct php2Refutation_isRefutation).2

/-! ## §4 传播上界：`2·9² + 3·9 + 2 = 191` -/

/-- **`propagateCost_php2`**：`propagateCost (php 2) = 191`。
手算 `2·9² + 3·9 + 2 = 162 + 27 + 2 = 191`，与定理一致。 -/
theorem propagateCost_php2 : propagateCost (php 2) = 191 := by
  unfold propagateCost
  rw [php2_clause_count]

/-- 反驳路径上传播一步都不跑（判定已返回 `none`），故工作量恰为 0。 -/
theorem extractWork_php2 : extractWork (php 2) php2Refutation = 0 := by
  unfold extractWork
  have hb : isRefutationB php2Refutation (php 2) = true :=
    isRefutationB_iff _ _ |>.mpr php2Refutation_isRefutation
  rw [hb]
  rfl

/-- 与 `extract_cost_bounded` 对齐：`0 ≤ 191`。 -/
theorem extractWork_php2_bounded : extractWork (php 2) php2Refutation ≤ propagateCost (php 2) := by
  rw [extractWork_php2, propagateCost_php2]
  norm_num

/-! ## §5 `analysisCost` 的实测值与两种上界 -/

/-- 判定代价：`proofSize + |π|·2(|φ|+|π|+1) = 58 + 11·2·21 = 520`。 -/
theorem refuteCheckCost_php2 : refuteCheckCost php2Refutation (php 2) = 520 := by
  rw [refuteCheckCost_eq, php2Refutation_proofSize, php2Refutation_length,
    php2_clause_count]

/-- **`analysisCost` 实测值 = 520**（判定 520 + 传播 0）。 -/
theorem analysisCost_php2_value : analysisCost php2Refutation (php 2) = 520 := by
  unfold analysisCost
  rw [refuteCheckCost_php2, extractWork_php2]

/-- 任务书形状的上界：`8·(11 + 9 + 1)² = 8·441 = 3528`（这里 `|π|` 取**步数 11**）。 -/
theorem analysisCost_php2_bound : analysisCost php2Refutation (php 2) ≤ 3528 := by
  rw [analysisCost_php2_value]
  norm_num

/-- 仓库定理 `analysis_cost_square` 的形状：`8·(proofMeasure + |φ| + 1)²`。
`proofMeasure = 69`、`|φ| = 9`，故上界 `8·79² = 49928`（见 §7 `#eval`）。 -/
theorem analysisCost_php2_square :
    analysisCost php2Refutation (php 2) ≤
      8 * (proofMeasure php2Refutation + (php 2).length + 1) *
        (proofMeasure php2Refutation + (php 2).length + 1) :=
  analysis_cost_square php2Refutation (php 2)

/-- 同一条上界写成具体数字：`≤ 49928`。 -/
theorem analysisCost_php2_square_value : analysisCost php2Refutation (php 2) ≤ 49928 := by
  have h := analysisCost_php2_square
  rw [php2Refutation_measure, php2_clause_count] at h
  exact h

/-! ## §6 合取总账 -/

/-- **`instance_summary`**：把 §3–§5 的具体结论串成一条合取。 -/
theorem instance_summary :
    extractPartial (php 2) php2Refutation = none ∧
    extractWork (php 2) php2Refutation = 0 ∧
    propagateCost (php 2) = 191 ∧
    analysisCost php2Refutation (php 2) = 520 ∧
    analysisCost php2Refutation (php 2) ≤ 3528 :=
  ⟨extract_php2_none, extractWork_php2, propagateCost_php2,
   analysisCost_php2_value, analysisCost_php2_bound⟩

/-! ## §7 `#eval`：实测数字 -/

-- 子句数 / 字面量数 = (9, 18)
#eval ((php 2).length, ((php 2).map List.length).sum)
-- 反驳步数 / proofSize / proofMeasure = (11, 58, 69)
#eval (php2Refutation.length, proofSize php2Refutation, proofMeasure php2Refutation)
-- 提取器对该反驳的结果：true（即 none）
#eval (extractPartial (php 2) php2Refutation).isNone
-- 传播上界 191
#eval propagateCost (php 2)
-- 判定代价 520 / 传播 0 / 合计 520
#eval (refuteCheckCost php2Refutation (php 2),
  extractWork (php 2) php2Refutation, analysisCost php2Refutation (php 2))
-- 任务书形状上界 8·(11+9+1)² = 3528
#eval 8 * (11 + (php 2).length + 1) * (11 + (php 2).length + 1)
-- 仓库定理形状上界 8·(69+9+1)² = 49928
#eval 8 * (proofMeasure php2Refutation + (php 2).length + 1) *
  (proofMeasure php2Refutation + (php 2).length + 1)

end PvsNP.ExtractInstance
