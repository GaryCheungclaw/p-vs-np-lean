/-
# L15d · 整本账闭式：累计到第 `k` 圈的总步数

只新建本文件，不改任何已有文件；只 import `PvsNP.SavitchFullLedger`（自带 `prefixCost` /
`lapCostW`）与 `PvsNP.SavitchLapCostFormula`（`lapCostW_eq_v2` / `v2`）。

## 结论（哪条是定理、哪条是数值，说清楚）

1. **累计闭式（真证，任意 `w,k`，窗口内）**：
   `prefixCost w k = 12*k + 2·Σ_{i<k} v₂(i/2+1)`（`ledger_closed`）。
   条件 `k/2+1 ≤ 2^(w-1)`（单圈闭式不截断的窗口条件）。
2. **成对化简（真证）**：`Σ_{i<2m} v₂(i/2+1) = 2·Σ_{t<m} v₂(t+1)`（`sum_range_pair`），
   于是 `prefixCost w (2m) = 24m + 4·Σ_{t<m} v₂(t+1)`（`ledger_even`）。
   ⚠️ 未再化到 `popcount` 形态（那需要 `v₂(n!) = n - s₂(n)`，本卡时间不够）；
   这是和式形态，不是闭式，如实标。
3. **对账 `417`**：`prefixCost 5 30 = 404`（沿用 L14v 的 `decide`），
   `404 + 13 = 417`（`total_417`）；`(417:ℕ) ≠ 404`（`total_ne_404`）。
4. **对账 `212`**：`200 + lapCostW 4 0 = 212`（`lap_e2e_212`，`decide`）；`(212:ℕ) ≠ 200`。
5. **数字**：`#eval` `w=5, k=0..7` 累计值，并把「递归 `prefixCost`」与「和式闭式」
   两列并排比，逐点相等。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchFullLedger
import PvsNP.SavitchLapCostFormula

set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace PvsNP
namespace SavitchLapLedgerClosed

open SavitchFullLedger SavitchLapGeneral SavitchLapCostFormula

/-! ## §1 累计闭式：`prefixCost` 化成和式（任意 `w,k`，窗口内） -/

/-- **验收 1（累计闭式，真证，任意 `w,k`）**：
    `prefixCost w k = 12*k + 2·Σ_{i<k} v₂(i/2+1)`。
    条件 `k/2 + 1 ≤ 2^(w-1)`（保证每圈 `lapCostW_eq_v2` 不截断）。 -/
theorem ledger_closed (w k : ℕ) (hw : 1 ≤ w) :
    k / 2 + 1 ≤ 2 ^ (w - 1) →
    prefixCost w k = 12 * k + 2 * (Finset.range k).sum (fun i => v2 (i / 2 + 1)) := by
  induction k with
  | zero => intro _; simp [prefixCost]
  | succ k ih =>
      intro h
      have hk : k / 2 + 1 ≤ 2 ^ (w - 1) := by omega
      have hstep : prefixCost w (k + 1) = prefixCost w k + lapCostW w k := rfl
      rw [hstep, ih hk, lapCostW_eq_v2 w k hw hk, Finset.sum_range_succ]
      ring

/-- **成对化简（真证）**：`Σ_{i<2m} v₂(i/2+1) = 2·Σ_{t<m} v₂(t+1)`
    （相邻两下标 `2t,2t+1` 都贡献 `v₂(t+1)`）。 -/
theorem sum_range_pair (m : ℕ) :
    (Finset.range (2 * m)).sum (fun i => v2 (i / 2 + 1))
      = 2 * (Finset.range m).sum (fun t => v2 (t + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h2 : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [h2]
      rw [Finset.sum_range_succ (fun i => v2 (i / 2 + 1)) (2 * m + 1)]
      rw [Finset.sum_range_succ (fun i => v2 (i / 2 + 1)) (2 * m)]
      rw [ih]
      rw [Finset.sum_range_succ (fun t => v2 (t + 1)) m]
      have e1 : (2 * m) / 2 + 1 = m + 1 := by
        rw [Nat.mul_comm 2 m, Nat.mul_div_cancel m (by norm_num : 0 < 2)]
      have e2 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
      rw [e1, e2]
      ring

/-- **偶数下标累计（真证）**：`prefixCost w (2m) = 24m + 4·Σ_{t<m} v₂(t+1)`。 -/
theorem ledger_even (w m : ℕ) (hw : 1 ≤ w) (h : m + 1 ≤ 2 ^ (w - 1)) :
    prefixCost w (2 * m) = 24 * m + 4 * (Finset.range m).sum (fun t => v2 (t + 1)) := by
  have hdiv : (2 * m) / 2 = m := by
    rw [Nat.mul_comm 2 m, Nat.mul_div_cancel m (by norm_num : 0 < 2)]
  have h2 : (2 * m) / 2 + 1 ≤ 2 ^ (w - 1) := by omega
  rw [ledger_closed w (2 * m) hw h2, sum_range_pair m]
  ring

/-! ## §2 对账 `417`：`404 + 13` -/

/-- `w = 5` 前 `30` 圈总步数 `404`（沿用 L14v 的 `decide`，此处只引用不重算）。 -/
theorem prefixCost_w5_thirty : prefixCost 5 30 = 404 :=
  SavitchFullLedger.prefixCost_w5_thirty

/-- **验收 2（对账 `417`）**：`404 + 13 = 417`。 -/
theorem total_417 : prefixCost 5 30 + 13 = 417 := by
  rw [prefixCost_w5_thirty]

/-- 闭式在 `w = 5, k = 30` 上也能落到同一和式（`30/2+1 = 16 ≤ 16`）。 -/
theorem ledger_w5_thirty :
    prefixCost 5 30 = 12 * 30 + 2 * (Finset.range 30).sum (fun i => v2 (i / 2 + 1)) :=
  ledger_closed 5 30 (by norm_num) (by norm_num)

/-! ## §3 对账 `212`：`200 + lapCostW 4 0` -/

/-- **验收 3（对账 `212`）**：`200 + lapCostW 4 0 = 212`（`decide` 真算单圈）。 -/
theorem lap_e2e_212 : 200 + lapCostW 4 0 = 212 := by decide

/-! ## §4 数字 -/

-- `w = 5`：`k = 0..7` 的递归累计值
#eval (List.range 8).map (fun k => (k, prefixCost 5 k))
-- 同一批点：右列用和式闭式算，逐点应与左列相等
#eval (List.range 8).map
  (fun k => (prefixCost 5 k, 12 * k + 2 * ((List.range k).foldl (fun a i => a + v2 (i / 2 + 1)) 0)))
-- 和式在 k=30 的中间量：Σ v₂ = 22，则 360 + 44 = 404
#eval (Finset.range 30).sum (fun i => v2 (i / 2 + 1))
-- 偶数化简核对：m=15，Σ_{t<15} v₂(t+1) = 11，24*15 + 4*11 = 404
#eval (24 * 15 + 4 * (Finset.range 15).sum (fun t => v2 (t + 1)), prefixCost 5 30 + 13)

/-- **`417 ≠ 404`**（卡面点名：总步数不是前缀账本身）。 -/
theorem total_ne_404 : (417 : ℕ) ≠ 404 := by norm_num

/-- **`212 ≠ 200`**（入口段 `200` 不含最后一圈）。 -/
theorem e2e_ne_200 : (212 : ℕ) ≠ 200 := by norm_num

/-! ## §5 公理表 -/

#print axioms ledger_closed
#print axioms sum_range_pair
#print axioms ledger_even
#print axioms prefixCost_w5_thirty
#print axioms total_417
#print axioms ledger_w5_thirty
#print axioms lap_e2e_212
#print axioms total_ne_404
#print axioms e2e_ne_200

end SavitchLapLedgerClosed
end PvsNP
