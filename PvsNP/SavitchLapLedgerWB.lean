/-
# L15g · 加了写回之后的总账：`realTM23`

只新建本文件 `PvsNP/SavitchLapLedgerWB.lean`，不改任何已有文件。

## 接 L15f 的写回

`wbTM`（`SavitchWriteBack`）在 `127` 号态（圈末）插一个写回相：`22` 步 = `1` 接口 +
`6` 扫描 + `4` 块内 + `11` 回扫，把偏移 `6..9` 那块 `k → k+1`。于是**一圈的真实代价**
从 `lapCostW 4 k` 变成 `lapCostW 4 k + 22`，`L15e` 的旧表 `predict k = 200 + prefixCost 4 k`
在新机上**每圈少算 `22` 步**，不能再当新机的账。

## 一个必须说清的结构问题（不是凑数）

`wbTM` 的 `127 → 写回` 是**无条件**的：写回完回到 `127`，下一拍又看见 `127`，于是
**永远写回、圈一步不走**。实测（`#eval`）：`run 234 = 写回相 14 号`、`run 304` 时
圈计数器还是 `0`、写回块已涨到 `9`。所以本卡在**新文件里**加一个出口码 `15`
（`WBCode` 唯一没用的码）：写回撞空白 → `15`，`15` 的一步**等价于 `127` 的第一步**，
从而「写回完 → 直接进圈」，不会回头再触发。`22` 步的写回段本身一字未改。

## 实测结论（`decide`，不是手填）

- `total k = 200 + prefixCost 4 k + 22*k`：`k = 1,2,3` → `234 / 268 / 304`，实跑逐点相等。
- 圈计数器（偏移 `1`）读回 `some k`（`1/2/3`）。
- 写回块（偏移 `6`）读回 `some (4+k)`（`5/6/7`）——**不是**卡片预期的 `some (k+1)`：
  入口段把这块写成常数 `4`（`W = 4` 的写零产物），不是 `0`；所以 `4+k ≠ k+1`，差 `3`。
  这是如实报的偏差，公式没为此改一个字。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchWriteBack
import PvsNP.SavitchLapPredict
import PvsNP.SavitchLapLedgerClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchLapLedgerWB

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchLapEndToEnd SavitchLapGeneral SavitchFullLedger SavitchWriteBack
  SavitchLapPredict SavitchLapLedgerClosed SavitchLapCostFormula

/-! ## §1 新机 `realTM23`：写回相 + 出口码 `15` -/

/-- 写回相出口态（`WBCode` 里唯一没用的码 `15`）：它的一步等价于 `127` 的第一步。 -/
def wbExit : WBCode := 15

/-- 合机 `δ`：`127`（圈末）→ 写回；写回 `14` 撞空白 → `15`；`15` 直接按 `127` 的 `δ` 走。 -/
def delta23 (q : Q23) (g : Alph) : Q23 × Alph × Dir :=
  match q with
  | .inl q22 =>
      match q22 with
      | .inr s =>
          if s.val = 127 then (.inr wbGo, g, Dir.stay)
          else
            let r := delta22 (.inr s) g
            (.inl r.1, r.2.1, r.2.2)
      | .inl _ =>
          let r := delta22 q22 g
          (.inl r.1, r.2.1, r.2.2)
  | .inr c =>
      if c.val = 15 then
        let r := delta22 (.inr z127) g
        (.inl r.1, r.2.1, r.2.2)
      else if c.val = 14 then
        (if g = blankA then (.inr wbExit, g, Dir.stay)
          else (.inr wbRew, g, Dir.left))
      else
        let r := deltaWB c g
        (.inr r.1, r.2.1, r.2.2)

/-- **新机 `realTM23`**：`realTM22` + 写回相（带出口码，避免 `127` 反复触发）。 -/
def realTM23 : TM Q23 Alph where
  start := .inl realTM22.start
  accept := .inl realTM22.accept
  reject := .inl realTM22.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta23

/-- 抬进 `Q23` 的入口配置（与 `realTM22.init` 同带面）。 -/
def init23 (n : ℕ) : Cfg Q23 Alph :=
  ⟨.inl (SavitchLapEndToEnd.init n).state, (SavitchLapEndToEnd.init n).left,
   (SavitchLapEndToEnd.init n).head, (SavitchLapEndToEnd.init n).right⟩

/-- 带面展开（与 `tapeOf22` 同口径）。 -/
def band23 (c : Cfg Q23 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 状态编码：`inl` 段用 `q22Code`，写回相 `2000 + c`（`#eval` 用）。 -/
def q23Code : Q23 → ℕ
  | .inl q => q22Code q
  | .inr c => 2000 + c.val

/-- **总账**：入口 `200` + 前 `k` 圈（`prefixCost 4 k`）+ 每圈写回 `22*k`。 -/
def total (k : ℕ) : ℕ := 200 + prefixCost 4 k + 22 * k

/-! ## §2 闭式（唯一来源 `ledger_closed`，不是拟合） -/

theorem total_def (k : ℕ) : total k = 200 + prefixCost 4 k + 22 * k := rfl

/-- **验收 1（闭式，核心）**：`total k = 200 + 12k + 2·Σ_{i<k} v₂(i/2+1) + 22k`。
    条件 `k/2+1 ≤ 8` 沿用 `closed_w4` 的窗口（`w = 4`）。 -/
theorem newCost (k : ℕ) (hk : k / 2 + 1 ≤ 8) :
    total k = 200 + 12 * k + 2 * (Finset.range k).sum (fun i => v2 (i / 2 + 1)) + 22 * k := by
  unfold total
  rw [closed_w4 k hk]
  ring

/-- 闭式的另一形态：旧表 + `22k`（`predict k = 200 + prefixCost 4 k`）。 -/
theorem newCost_vs_predict (k : ℕ) : total k = predict k + 22 * k := by
  unfold total predict
  ring

theorem total_1 : total 1 = 234 := by decide
theorem total_2 : total 2 = 268 := by decide
theorem total_3 : total 3 = 304 := by decide

/-! ## §3 验收 2：`k = 1..3` 实跑逐点相等 -/

/-- `k = 1`：`234` 步回 `127`，圈计数器 `some 1`，写回块 `some 5`。 -/
theorem run_1 :
    (realTM23.run (total 1) (init23 4)).state = (.inl (.inr z127) : Q23)
      ∧ readScratchW ((band23 (realTM23.run (total 1) (init23 4))).drop 1) 4 = some 1
      ∧ readScratchW ((band23 (realTM23.run (total 1) (init23 4))).drop 6) 4 = some 5 := by
  rw [total_1]; decide

/-- `k = 2`：`268` 步回 `127`，圈计数器 `some 2`，写回块 `some 6`。 -/
theorem run_2 :
    (realTM23.run (total 2) (init23 4)).state = (.inl (.inr z127) : Q23)
      ∧ readScratchW ((band23 (realTM23.run (total 2) (init23 4))).drop 1) 4 = some 2
      ∧ readScratchW ((band23 (realTM23.run (total 2) (init23 4))).drop 6) 4 = some 6 := by
  rw [total_2]; decide

/-- `k = 3`：`304` 步回 `127`，圈计数器 `some 3`，写回块 `some 7`。 -/
theorem run_3 :
    (realTM23.run (total 3) (init23 4)).state = (.inl (.inr z127) : Q23)
      ∧ readScratchW ((band23 (realTM23.run (total 3) (init23 4))).drop 1) 4 = some 3
      ∧ readScratchW ((band23 (realTM23.run (total 3) (init23 4))).drop 6) 4 = some 7 := by
  rw [total_3]; decide

/-- 落点是**准的**：`total k - 1` 步还没回 `127`（不是高估）。 -/
theorem run_1_prev :
    (realTM23.run (total 1 - 1) (init23 4)).state ≠ (.inl (.inr z127) : Q23) := by
  rw [total_1]; decide

theorem run_3_prev :
    (realTM23.run (total 3 - 1) (init23 4)).state ≠ (.inl (.inr z127) : Q23) := by
  rw [total_3]; decide

/-! ## §4 验收 3：旧表作废（`predict k` 每圈少算 `22` 步） -/

/-- 偏差就是 `22k`（不是「差不多」）。 -/
theorem old_table_short (k : ℕ) : total k - predict k = 22 * k := by
  rw [newCost_vs_predict]; omega

theorem old_short_1 : total 1 - predict 1 = 22 := by decide
theorem old_short_3 : total 3 - predict 3 = 66 := by decide

/-- 旧表步数在新机上**落不到圈末**：`predict 1 = 212` 步还在写回相里。 -/
theorem old_212_not_end :
    (realTM23.run (predict 1) (init23 4)).state ≠ (.inl (.inr z127) : Q23) := by
  rw [predict_1]; decide

theorem old_224_not_end :
    (realTM23.run (predict 2) (init23 4)).state ≠ (.inl (.inr z127) : Q23) := by
  rw [predict_2]; decide

theorem old_238_not_end :
    (realTM23.run (predict 3) (init23 4)).state ≠ (.inl (.inr z127) : Q23) := by
  rw [predict_3]; decide

/-! ## §5 写回段在整机里也只动那 `4` 格 -/

/-- `200 → 222` 这 `22` 步：前缀 `6` 格、尾巴（从 `10` 起）逐字不动。 -/
theorem wb_only_block_ctx :
    (band23 (realTM23.run 222 (init23 4))).take 6
        = (band23 (realTM23.run 200 (init23 4))).take 6
      ∧ (band23 (realTM23.run 222 (init23 4))).drop 10
        = (band23 (realTM23.run 200 (init23 4))).drop 10
      ∧ (band23 (realTM23.run 222 (init23 4))).length = 18 := by
  decide

/-! ## §6 数字与对照表 -/

/-- **`212 ≠ 234`**（旧表 vs 新账，卡面点名）。 -/
theorem num_212_ne_234 : (212 : ℕ) ≠ 234 := by decide

/-- **`22 ≠ 0`**（写回不是白写）。 -/
theorem num_22_ne_0 : (22 : ℕ) ≠ 0 := by decide

/-- 写回块读回的是 `4+k`，**不是** `k+1`（`k = 1` 时 `5 ≠ 2`）。 -/
theorem block_base_off : (5 : ℕ) ≠ 2 := by decide

-- 两列表：新账 vs 旧表（`k = 1..3`）
#eval (List.range 3).map (fun i => (i + 1, total (i + 1), predict (i + 1), 22 * (i + 1)))
-- 实跑一列：`total k` 步后的（状态码, 圈计数器, 写回块）
#eval (List.range 3).map (fun i =>
  let c := realTM23.run (total (i + 1)) (init23 4)
  (i + 1, total (i + 1), q22Code (match c.state with | .inl q => q | .inr _ => .inr z127),
   readScratchW ((band23 c).drop 1) 4, readScratchW ((band23 c).drop 6) 4))
-- 旧表步数在新机上的落点（都不是 `127`）
#eval (List.range 3).map (fun i =>
  let c := realTM23.run (predict (i + 1)) (init23 4)
  (predict (i + 1), q23Code c.state))
-- 偏差列
#eval (List.range 3).map (fun i => (total (i + 1) - predict (i + 1), 22 * (i + 1)))

/-! ## §7 公理表 -/

#print axioms total_def
#print axioms newCost
#print axioms newCost_vs_predict
#print axioms total_1
#print axioms total_3
#print axioms run_1
#print axioms run_2
#print axioms run_3
#print axioms run_1_prev
#print axioms run_3_prev
#print axioms old_table_short
#print axioms old_short_1
#print axioms old_short_3
#print axioms old_212_not_end
#print axioms old_238_not_end
#print axioms wb_only_block_ctx
#print axioms num_212_ne_234
#print axioms num_22_ne_0
#print axioms block_base_off

end SavitchLapLedgerWB
end PvsNP
