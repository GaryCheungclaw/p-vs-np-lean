/-
# A55 — 圈数门槛 `LapBoundOK`（Savitch 收口的最后一道门槛）

A54（`PvsNP/SavitchPopAlignShift.lean`，commit `52fd050`）给的硬账：

* 一圈（`back → popTst → popRd → popMv → back`，4 真步）后残格 `res ↦ symOf c :: res`，
  `mouthShift = 1`，`extraCells k = k`；
* 撞满深预算 `bandBudget n = W n * (3 * W n + 1)`：`n = 4` 在 `k = 52` 撞（`51` 不撞），
  `n = 8` 在 `k = 80` 撞（`79` 不撞）；
* 撞判据是 A54 的 `bandBudget n < residueTape k s`，其中
  **`residueTape k s = 1 + (k + s)`**（`1` = 读写头所在格，A54 §9）。

本卡只做「门槛」这一层：把「不撞」正式定义成 `LapBoundOK`。

## 诚实边界（与卡片第 5 条对应）

`LapBoundOK n k s` 的准确式子 **不是** `k + s ≤ bandBudget n`，而是

  `k + s + 1 ≤ bandBudget n`（= `residueTape k s ≤ bandBudget n`）。

差的正是那 **1 个头格**：A54 的占用账是 `1 + (k + s)`，所以 51 圈过、52 圈不过。
若把 `LapBoundOK` 写成 `k + s ≤ bandBudget n`，`k = 52, s = 0` 会被误判为「过」，
与 A54 的数对不上（见 `naive_form_not_enough`、`gap_one_n4`/`gap_one_n8`）。

## 给论文 §5 的判词

> 「任意 k 圈」的措辞**只能**在 `LapBoundOK n k s`（即 `k + s + 1 ≤ bandBudget n`）下成立；
> 超出该门槛即 `bandBudget n < residueTape k s`，残格把满深预算撞穿，机器进入违约态。
-/

import PvsNP.SavitchPopAlignShift

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchLapBound

open SavitchPopAlignShift
open SavitchStackTM

/-! ## §1 门槛的定义：`LapBoundOK` -/

/-- **圈数门槛**：`k` 圈（每圈净增 `mouthShift = 1` 格残格）+ 草稿 `s` 格（连同头格共 `1` 格）
仍不超满深预算 `bandBudget n`。

这是 A54 撞判据 `bandBudget n < residueTape k s` 的**逐字补集**，故「正好」是撞界点。 -/
abbrev LapBoundOK (n k s : ℕ) : Prop := residueTape k s ≤ bandBudget n

/-- 门槛的算术展开：`k + s + 1 ≤ bandBudget n`（差 `1` = 头格，见文件头「诚实边界」）。 -/
theorem LapBoundOK_iff (n k s : ℕ) :
    LapBoundOK n k s ↔ k + s + 1 ≤ bandBudget n := by
  simp only [LapBoundOK, residueTape]
  omega

/-- 门槛 ⟺ 不撞（A54 的 `bandBudget n < residueTape k s` 取反）。 -/
theorem LapBoundOK_iff_not_break (n k s : ℕ) :
    LapBoundOK n k s ↔ ¬ bandBudget n < residueTape k s := by
  simp only [LapBoundOK]
  omega

/-- 正好对应：`s = 0` 时门槛就是「`k` 圈残格未撞穿预算」。 -/
theorem lapBoundOK_zero_iff (n k : ℕ) :
    LapBoundOK n k 0 ↔ ¬ bandBudget n < residueTape k 0 :=
  LapBoundOK_iff_not_break n k 0

/-! ## §2 主定理：数字落在结论里（`n = 4 → 52`、`n = 8 → 80`） -/

/-- **`n = 4`：门槛 ⇒ `k + s ≤ 52`**（A54 的 `bandBudget 4 = 52`）。 -/
theorem lap_bound_n4 (k s : ℕ) (h : LapBoundOK 4 k s) : k + s ≤ 52 := by
  rw [LapBoundOK_iff, bandBudget_4] at h
  omega

/-- **`n = 4` 的锐形**：门槛其实给到 `k + s ≤ 51`（`1` 个头格之差，见 `LapBoundOK_iff`）。 -/
theorem lap_bound_n4_sharp (k s : ℕ) (h : LapBoundOK 4 k s) : k + s ≤ 51 := by
  rw [LapBoundOK_iff, bandBudget_4] at h
  omega

/-- **`n = 8`：门槛 ⇒ `k + s ≤ 80`**（A54 的 `bandBudget 8 = 80`）。 -/
theorem lap_bound_n8 (k s : ℕ) (h : LapBoundOK 8 k s) : k + s ≤ 80 := by
  rw [LapBoundOK_iff, bandBudget_8] at h
  omega

/-- **`n = 8` 的锐形**：门槛其实给到 `k + s ≤ 79`。 -/
theorem lap_bound_n8_sharp (k s : ℕ) (h : LapBoundOK 8 k s) : k + s ≤ 79 := by
  rw [LapBoundOK_iff, bandBudget_8] at h
  omega

/-! ## §3 双向紧性：界不能随手放宽 -/

/-- `n = 4`：`k = 51` 仍在门槛内（与 A54「51 不撞」逐字一致）。 -/
theorem lapBoundOK_n4_51 : LapBoundOK 4 51 0 := by
  unfold LapBoundOK residueTape bandBudget W
  decide

/-- `n = 4` 的**紧性**：`k = 52` 已破门槛（A54「52 撞」）。 -/
theorem not_lapBoundOK_n4 : ¬ LapBoundOK 4 52 0 := by
  unfold LapBoundOK residueTape bandBudget W
  decide

/-- `n = 8`：`k = 79` 仍在门槛内（A54「79 不撞」）。 -/
theorem lapBoundOK_n8_79 : LapBoundOK 8 79 0 := by
  unfold LapBoundOK residueTape bandBudget W
  decide

/-- `n = 8` 的**紧性**：`k = 80` 已破门槛（A54「80 撞」）。 -/
theorem not_lapBoundOK_n8 : ¬ LapBoundOK 8 80 0 := by
  unfold LapBoundOK residueTape bandBudget W
  decide

/-- **诚实边界（数值）**：朴素式 `k + s ≤ bandBudget n` 与真门槛差 `1`，
在 `n = 4, k = 52, s = 0` 上就会误判（`52 ≤ 52` 真、但 `LapBoundOK` 假）。 -/
theorem naive_form_not_enough :
    ¬ ∀ k s : ℕ, k + s ≤ bandBudget 4 → LapBoundOK 4 k s := by
  intro h
  exact not_lapBoundOK_n4 (h 52 0 (by rw [bandBudget_4]))

/-- 同一件事换个说法：`residueTape 52 0 = 53 = bandBudget 4 + 1`，差的正是 `1`。 -/
theorem gap_one_n4 : residueTape 52 0 = bandBudget 4 + 1 := by
  rw [bandBudget_4]
  simp [residueTape]

/-- `n = 8` 同：`residueTape 80 0 = 81 = bandBudget 8 + 1`。 -/
theorem gap_one_n8 : residueTape 80 0 = bandBudget 8 + 1 := by
  rw [bandBudget_8]
  simp [residueTape]

/-! ## §4 接机器：跑 `k` 圈后残格账 ≤ 预算（引用 A54，不重算） -/

/-- 跑 `k` 圈（栈长 `k`、草稿长 `s`）后右带长度 = 残格累计 + 草稿长。
直接引用 A54 的 `extraCells k = k` 与 `right_len_after_laps`。 -/
theorem run_k_laps_right_len (n k s : ℕ) (stk scr : List SG) (c : SG)
    (hstk : stk.length = k) (hscr : scr.length = s) :
    (realTM11s.run (4 * k) (enc11s n ⟨c, stk, scr⟩ (.p7 .back) ([] : List SavitchRealTM.Alph))).right.length
      = extraCells k + s := by
  rw [realTM11s_run, ← hstk, right_len_after_laps, hscr]
  simp [extraCells]

/-- **`run_k_laps_band_ok`**：在 `LapBoundOK n k s` 下，`realTM11s` 跑 `k` 圈的
右带（含头格）不超过满深预算 `bandBudget n`。

残格账直接引用 A54：`extraCells k = k`（`extraCells_eq`），不重新算。 -/
theorem run_k_laps_band_ok (n k s : ℕ) (stk scr : List SG) (c : SG)
    (hstk : stk.length = k) (hscr : scr.length = s) (h : LapBoundOK n k s) :
    (realTM11s.run (4 * k) (enc11s n ⟨c, stk, scr⟩ (.p7 .back) ([] : List SavitchRealTM.Alph))).right.length
        + 1
      ≤ bandBudget n := by
  rw [run_k_laps_right_len n k s stk scr c hstk hscr, extraCells_eq, ← LapBoundOK_iff]
  exact h

/-- 同一结论按「残格累计」写法：`extraCells k + s + 1 ≤ bandBudget n`。 -/
theorem run_k_laps_residue_le (n k s : ℕ) (h : LapBoundOK n k s) :
    extraCells k + s + 1 ≤ bandBudget n := by
  rw [extraCells_eq, ← LapBoundOK_iff]
  exact h

/-! ## §5 数值自检（必须与 A54 的 51/52、79/80 逐字对上） -/

/-- 探针：`(是否满足门槛, 残格累计, 满深预算)`。 -/
def lapProbe (n k : ℕ) : Bool × ℕ × ℕ :=
  (decide (LapBoundOK n k 0), extraCells k, bandBudget n)

#eval lapProbe 4 51
#eval lapProbe 4 52
#eval lapProbe 8 79
#eval lapProbe 8 80

-- 断点两侧的 `decide`（都应 true）
#eval decide (LapBoundOK 4 51 0 ∧ ¬ LapBoundOK 4 52 0)
#eval decide (LapBoundOK 8 79 0 ∧ ¬ LapBoundOK 8 80 0)

-- 与 A54 的 `residueTape` 口径逐字一致（都应 true）
#eval decide (residueTape 51 0 = 52 ∧ residueTape 52 0 = 53)
#eval decide (residueTape 79 0 = 80 ∧ residueTape 80 0 = 81)

/-! ## §6 公理自检 -/

#print axioms LapBoundOK_iff
#print axioms LapBoundOK_iff_not_break
#print axioms lap_bound_n4
#print axioms lap_bound_n4_sharp
#print axioms lap_bound_n8
#print axioms lap_bound_n8_sharp
#print axioms lapBoundOK_n4_51
#print axioms not_lapBoundOK_n4
#print axioms lapBoundOK_n8_79
#print axioms not_lapBoundOK_n8
#print axioms naive_form_not_enough
#print axioms gap_one_n4
#print axioms gap_one_n8
#print axioms run_k_laps_right_len
#print axioms run_k_laps_band_ok
#print axioms run_k_laps_residue_le

end SavitchLapBound
end PvsNP
