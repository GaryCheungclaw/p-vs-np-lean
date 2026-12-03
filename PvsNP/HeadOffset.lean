/-
# L15aks · 头偏移实测（小步版）

只做三件事：
1. `headOffset w k n`：跑 `n` 步（含 `t = 0..n`）期间，头相对圈起点的偏移最大值。
   起点 `startKw w k` 的 `left = []`；`TM.move .left` 在 `left = []` 时仍保持 `left = []`
   （把原头符号推到右带），所以「偏移绝对值」恰为 `left.length`。
2. `#eval` 实测表：`w = 4, 5` 各跑一圈（`k = 5`），外加 `w = 5` 的 `k = 0, 1, 15, 29, 30`。
3. 对每个实测值用 `decide` 证 `headOffset ... ≤ 实测上界`。

不做一般定理；零 sorry、零 axiom。
-/
import PvsNP.CapstoneW5

set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace HeadOffset

open TM SavitchCombined SavitchRealTM SavitchRewind SavitchScratchW
  SavitchLapGeneral SavitchParamWidth

/-- 跑 `n` 步期间，头相对圈起点的最大偏移（`left` 长度；起点 `left = []`）。 -/
def headOffset (w k n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun t => (realTM18b.run t (startKw w k)).left.length)

/-- 一圈实测：`(w, k, lapCostW w k, 最大偏移)`。 -/
def lapRow (w k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (w, k, lapCostW w k, headOffset w k (lapCostW w k))

#eval [lapRow 4 5, lapRow 5 5, lapRow 5 0, lapRow 5 1, lapRow 5 15, lapRow 5 29, lapRow 5 30]
  |>.map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2))

/-! ## §2 逐点 `decide`：每个实测值 ≤ 它自己的实测上界 -/

/-- `w = 4, k = 5` 一圈最大偏移 = `2`。 -/
theorem off_w4_k5 : headOffset 4 5 (lapCostW 4 5) ≤ 2 := by decide

/-- `w = 5, k = 5` 一圈最大偏移 = `2`。 -/
theorem off_w5_k5 : headOffset 5 5 (lapCostW 5 5) ≤ 2 := by decide

theorem off_w5_k0 : headOffset 5 0 (lapCostW 5 0) ≤ 2 := by decide

theorem off_w5_k1 : headOffset 5 1 (lapCostW 5 1) ≤ 2 := by decide

theorem off_w5_k15 : headOffset 5 15 (lapCostW 5 15) ≤ 5 := by decide

theorem off_w5_k29 : headOffset 5 29 (lapCostW 5 29) ≤ 2 := by decide

/-- 全表最大：`k = 30` 的 `9`。 -/
theorem off_w5_k30 : headOffset 5 30 (lapCostW 5 30) ≤ 9 := by decide

/-- 紧：`k = 30` 确实撞到 `9`（不是松上界）。 -/
theorem off_w5_k30_eq : headOffset 5 30 (lapCostW 5 30) = 9 := by decide

/-- 实测最大 `9`，与 `10` 不等（不是 `10` 冒充的）。 -/
theorem max_nine_ne_ten : (9 : ℕ) ≠ 10 := by decide

end HeadOffset
end PvsNP
