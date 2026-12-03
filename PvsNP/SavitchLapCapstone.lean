/-
# A56 — 把「k 圈门槛」接到 Savitch 收口定理上（①-b 的条件版）

本卡**只做装配**，不发明新引理。三件事逐条对着 A54/A55 的现成结论拼：

1. **带宽**（成）：`LapBoundOK n k s` 下，`k` 圈后右带（含头格）≤ `bandBudget n`
   —— 直接引用 A55 的 `run_k_laps_band_ok`（`PvsNP/SavitchLapBound.lean`，`98f206f`）。
2. **步数**（成，精确）：一圈 = **4 真步**（`back → popTst → popRd → popMv → back`，A54 的
   `lap_run4`），故 `k` 圈**恰好** `4 * k` 步；每圈常数 `lapSteps = 4`，全无上下界。
3. **块读数**（拼不上，如实缺）：A54/A55 的机器是 `realTM11s : TM (Fin 76)`，它**没有块计数器**；
   `some (k+1)` 那条线在**另一台机器** `realTM18b : TM Q18`（`Q18 = Fin 160`，`CapstoneW5` /
   `BandW5.ref_one_lap : … = some (k.val + 1)`）与 `ParamBlockMachine.one_lap_w`（`… = some k`）。
   两边状态类型 `Q18 ≠ Fin 76`，中间**没有** Lean 项级的模拟/嵌入桥（`realTM11s` 也没有块解码器）。
   要拼上必须先有「`realTM11s` 模拟 `realTM18b`（或反之）」的桥 + 对 `Fin 76` 配置的块解码 `blk`；
   本卡不造桥（那属于发明新引理），故**块读数只报缺口**，不写成定理。

## 诚实边界

下面所有结论都带前提 `LapBoundOK n k s`（逐字：`residueTape k s ≤ bandBudget n`，
展开即 `k + s + 1 ≤ bandBudget n`）与输入长度界 `stk.length = k`、`scr.length = s`。
**没有任何一条**写成「无条件能跑」；`capstone_needs_hypothesis` 反过来钉死：`n = 4` 时
「所有 `k` 都过门槛」是假的（`k = 52` 就破）。

## 给论文 §5 的判词

> 「任意 `k` 圈」在 `LapBoundOK` 之外不成立；撞界点 `n = 4` 是 `k = 52`、`n = 8` 是 `k = 80`
> （`n = 4`：`51` 过、`52` 破；`n = 8`：`79` 过、`80` 破）。
-/

import PvsNP.SavitchLapBound

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchLapCapstone

open SavitchPopAlignShift
open SavitchLapBound
open SavitchStackTM

/-! ## §1 单圈步数常数：`lapSteps = 4`（A54 `lap_run4` 的 4 真步） -/

/-- 每圈的真步数。A54 `lap_run4`：`back` 口跑 `4` 步回到 `back` 口（`popTst/popRd/popMv/back` 各 1）。 -/
def lapSteps : ℕ := 4

/-- `lapSteps = 4`（具体常数，不是区间）。 -/
theorem lapSteps_eq : lapSteps = 4 := rfl

/-- 每圈至少 1 步（`4 ≠ 0` 的直接推论；给「非退化」留个抓手）。 -/
theorem lapSteps_ne_zero : lapSteps ≠ 0 := by decide

/-- **步数 = `k · 单圈步数`**（精确等式，非上下界）。 -/
theorem k_laps_steps (k : ℕ) : 4 * k = k * lapSteps := by
  unfold lapSteps
  ring

/-- 数值：`k = 51 / 52 / 79 / 80` 圈的总步数（`4k`）。 -/
theorem steps_table : (4 * 51, 4 * 52, 4 * 79, 4 * 80) = (204, 208, 316, 320) := by
  decide

/-! ## §2 端点：`k` 圈后停在 `back` 口、栈空、残格 `= k`（引用 A54 `run_laps`） -/

/-- **`k` 圈端点**：从 `back` 口跑 `4 * k` 步，落在 `back` 口，栈清空，残格 = `lapTrace` 的累计。 -/
theorem k_laps_endpoint (n k : ℕ) (stk scr : List SG) (c : SG)
    (hstk : stk.length = k) :
    realTM11s.run (4 * k) (enc11s n ⟨c, stk, scr⟩ (.p7 .back) ([] : List SavitchRealTM.Alph))
      = enc11s n ⟨(lapTrace stk c).1, [], scr⟩ (.p7 .back) ((lapTrace stk c).2) := by
  rw [realTM11s_run, ← hstk]
  simpa using run_laps n stk c scr ([] : List SavitchRealTM.Alph)

/-- 残格长度 = 圈数：`(lapTrace stk c).2.length = k`（A54 `lapTrace_res_len`）。 -/
theorem k_laps_residue_len (k : ℕ) (stk : List SG) (c : SG) (hstk : stk.length = k) :
    (lapTrace stk c).2.length = k := by
  rw [lapTrace_res_len, hstk]

/-! ## §3 核心：`k_laps_capstone`（成两件 + 步数精确；块读数缺口见文件头） -/

/-- **`k_laps_capstone`**：在 `LapBoundOK n k s` 与输入长度界下，一次说清

* （端点）跑 `4 * k` 步落在 `back` 口、栈空、残格累计 `= lapTrace`；
* （带宽）右带含头格 `≤ bandBudget n`（引用 A55 `run_k_laps_band_ok`）；
* （残格长）残格恰好 `k` 格（A54 `lapTrace_res_len`）；
* （步数）总步数 `= k * lapSteps`，`lapSteps = 4`。

**块读数不在内**：`realTM11s : TM (Fin 76)` 无块计数器，`some (k+1)` 在 `realTM18b : TM Q18`
上，缺跨机器桥（详见文件头第 3 条与「诚实边界」）。 -/
theorem k_laps_capstone (n k s : ℕ) (stk scr : List SG) (c : SG)
    (hstk : stk.length = k) (hscr : scr.length = s) (h : LapBoundOK n k s) :
    realTM11s.run (4 * k) (enc11s n ⟨c, stk, scr⟩ (.p7 .back) ([] : List SavitchRealTM.Alph))
        = enc11s n ⟨(lapTrace stk c).1, [], scr⟩ (.p7 .back) ((lapTrace stk c).2) ∧
      (realTM11s.run (4 * k)
          (enc11s n ⟨c, stk, scr⟩ (.p7 .back) ([] : List SavitchRealTM.Alph))).right.length + 1
        ≤ bandBudget n ∧
      (lapTrace stk c).2.length = k ∧
      4 * k = k * lapSteps := by
  have hrun := k_laps_endpoint n k stk scr c hstk
  have hband := run_k_laps_band_ok n k s stk scr c hstk hscr h
  have hlen := k_laps_residue_len k stk c hstk
  exact ⟨hrun, hband, hlen, k_laps_steps k⟩

/-! ## §4 条件版收口：条件逐字写进类型 -/

/-- **`capstone_conditional`**：条件逐字为

* `stk.length = k`（栈长 = 圈数，输入长度界一）；
* `scr.length = s`（草稿长，输入长度界二）；
* `LapBoundOK n k s`（空间门槛 `residueTape k s ≤ bandBudget n`）。

满足则 Savitch 栈机器（`realTM11s`）在 `4 * k` 步内跑完 `k` 圈：带宽不超预算、残格 `= k`、
步数 `= k * lapSteps`。**这是条件版，不是无条件版**。 -/
theorem capstone_conditional (n k s : ℕ) (stk scr : List SG) (c : SG) :
    stk.length = k → scr.length = s → LapBoundOK n k s →
      (realTM11s.run (4 * k)
          (enc11s n ⟨c, stk, scr⟩ (.p7 .back) ([] : List SavitchRealTM.Alph))).right.length + 1
          ≤ bandBudget n
        ∧ (lapTrace stk c).2.length = k
        ∧ 4 * k = k * lapSteps := by
  intro hstk hscr h
  exact ⟨(k_laps_capstone n k s stk scr c hstk hscr h).2.1,
    (k_laps_capstone n k s stk scr c hstk hscr h).2.2.1,
    (k_laps_capstone n k s stk scr c hstk hscr h).2.2.2⟩

/-- **条件不可去**：`n = 4` 时「所有圈数都过门槛」为假（`k = 52` 破）。 -/
theorem capstone_needs_hypothesis : ¬ (∀ k : ℕ, LapBoundOK 4 k 0) := by
  intro h
  exact not_lapBoundOK_n4 (h 52)

/-- **撞界处确实没余量**：`n = 4` 的 `52` 圈，`k + 1` 已超 `bandBudget 4`（`53 > 52`）。 -/
theorem break_n4_no_room : ¬ (52 + 1 ≤ bandBudget 4) := by
  rw [bandBudget_4]
  omega

/-- **撞界处确实没余量**（`n = 8`）：`80 + 1 > bandBudget 8`。 -/
theorem break_n8_no_room : ¬ (80 + 1 ≤ bandBudget 8) := by
  rw [bandBudget_8]
  omega

/-! ## §5 数表：与 A55 的 51/52、79/80 逐字对上 -/

/-- `n = 4`：`51` 过、`52` 破（A55 `lapBoundOK_n4_51` / `not_lapBoundOK_n4`）。 -/
theorem table_n4 : LapBoundOK 4 51 0 ∧ ¬ LapBoundOK 4 52 0 :=
  ⟨lapBoundOK_n4_51, not_lapBoundOK_n4⟩

/-- `n = 8`：`79` 过、`80` 破（A55 `lapBoundOK_n8_79` / `not_lapBoundOK_n8`）。 -/
theorem table_n8 : LapBoundOK 8 79 0 ∧ ¬ LapBoundOK 8 80 0 :=
  ⟨lapBoundOK_n8_79, not_lapBoundOK_n8⟩

-- 数表（Bool 探针；与 A55 的 `lapProbe` 同口径）
#eval (decide (LapBoundOK 4 51 0), decide (LapBoundOK 4 52 0),
       decide (LapBoundOK 8 79 0), decide (LapBoundOK 8 80 0))
-- 对应的总步数（`4k`）
#eval (4 * 51, 4 * 52, 4 * 79, 4 * 80)
-- A55 的探针（门槛 / 残格累计 / 满深预算）
#eval lapProbe 4 51
#eval lapProbe 4 52
#eval lapProbe 8 79
#eval lapProbe 8 80

/-! ## §6 公理自检 -/

#print axioms lapSteps_eq
#print axioms lapSteps_ne_zero
#print axioms k_laps_steps
#print axioms steps_table
#print axioms k_laps_endpoint
#print axioms k_laps_residue_len
#print axioms k_laps_capstone
#print axioms capstone_conditional
#print axioms capstone_needs_hypothesis
#print axioms break_n4_no_room
#print axioms break_n8_no_room
#print axioms table_n4
#print axioms table_n8

end SavitchLapCapstone
end PvsNP
