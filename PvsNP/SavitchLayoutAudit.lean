/-
# L14x · 字段布局对账：底座 `107` 处的 17 格 vs lap 链读的那 5 位

只新建，不改任何已有文件；只 import `PvsNP.SavitchBaseFill`（17 格）与
`PvsNP.SavitchFullLedger`（读回 `some 31`）。

## 结论先说（如实报，不对口径做手脚）

**对不上。** 两边各自自洽，但读的是不同的位：

- 底座在 `107` 处右带 17 格 = `z0`（标记格）`:: z0^4 ++ f4 ++ f4 ++ f4`，
  其中 `f4 = scratchW 4 4`（4 位，值 4 = `z0,z0,z1,z0`）；即 **`1 + 4·W 4 = 17`**，
  每块字段宽 **`W 4 = 4`**，四块：1 个零块 + 3 个计数器块。
- lap 链在交账口 `116` 读的是 `drop 1` 后 **前 5 格**，得 `z1^5` → `some 31`；
  即读宽 **5**，且那 5 格是「满值计数器」，不是底座的标记格 + 零块。

逐格（`drop 1` 后的 5 格窗口）：底座 = `z0,z0,z0,z0,z0`（读回 `some 0`），
lap = `z1,z1,z1,z1,z1`（读回 `some 31`）。**5 格全不一致**，最小反例 `i = 0`：
底座 `z0`（`2`）vs lap `z1`（`3`）。

根因是**位宽不是一回事**：底座字段宽 `W 4 = 4`（满值 `2^4-1 = 15`），
lap 读宽 `5`（满值 `2^5-1 = 31`）。`15 ≠ 31`，`17 ≠ 5`。

要拼机必须先二选一（本卡只报不改）：
(a) 把底座字段宽从 `W 4 = 4` 抬到 `5`（铺格 17 → `1 + 4·5 = 21`），并让标记格不进读窗口；
(b) 把 lap 的读宽从 `5` 降到 `4`，并把读窗口起点从 `drop 1`（跳过标记）挪到
   零块之后的计数器块起点（`drop 5`）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchBaseFill
import PvsNP.SavitchFullLedger

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchLayoutAudit

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchBaseFill SavitchLapEdge

/-! ## §1 两条带面：底座 `107` 的 17 格 与 lap 交账口 `116` -/

/-- 整带（左栈翻回 + 头 + 右栈），任意状态类型（`tapeOf` 只管 `Q18`，这里要 `Q21`）。 -/
def tapeOfA {Q : Type} (c : Cfg Q Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 底座 `107` 处右带的那 17 格（`at107 4`）。 -/
def base17 : List Alph := (at107 4).right

/-- 底座 `107` 处整带（= `blankA :: 17 格`）。 -/
def baseTape : List Alph := tapeOfA (at107 4)

/-- lap 链交账口 `116` 的整带。 -/
def lapTape : List Alph := tapeOfA cfg116w5

/-- 底座读窗口：`drop 1` 后前 5 格（与 lap 同口径，同 `drop`、同宽 `5`）。 -/
def baseRead5 : List Alph := (baseTape.drop 1).take 5

/-- lap 读窗口：`drop 1` 后前 5 格。 -/
def lapRead5 : List Alph := (lapTape.drop 1).take 5

/-- 底座按 lap 口径读回的值。 -/
def baseVal : Option ℕ := readScratchW (baseTape.drop 1) 5

/-- lap 按自己口径读回的值。 -/
def lapVal : Option ℕ := readScratchW (lapTape.drop 1) 5

/-- 符号名（`bl=0, md=1, z0=2, z1=3, blank=4`）。 -/
def nameA (a : Alph) : String :=
  match a.val with
  | 0 => "bl" | 1 => "md" | 2 => "z0" | 3 => "z1" | _ => "blank"

/-- 第 `i` 格（越界给 `none`）。 -/
def cellAt (l : List Alph) (i : ℕ) : Option Alph := (l.drop i).head?

/-- 逐格槽位标签（只按铺格结构标，代码里没有 `c`/`w`/`k` 的命名）。 -/
def cellLabel (i : ℕ) : String :=
  if i = 0 then "mark"
  else if i ≤ 4 then "pad-z0"
  else if i ≤ 8 then "blkA"
  else if i ≤ 12 then "blkB"
  else "blkC"

/-! ## §2 逐格铺出来的内容（`#eval` 实测，不是手填） -/

#eval (List.range 17).map (fun i => (i, cellLabel i, nameA (base17.getD i 0)))
#eval base17.map nameA
#eval baseTape.map nameA
#eval lapTape.map nameA
#eval baseRead5.map nameA
#eval lapRead5.map nameA
#eval baseVal
#eval lapVal
#eval (base17.length : ℕ)
#eval (W 4 : ℕ)

/-! ## §3 两条带面的形状（`decide` 逐字算） -/

/-- 底座 17 格：`1 + 4·W 4`。 -/
theorem base17_len : base17.length = 17 := by decide

/-- `W 4 = 4`（底座字段宽）。 -/
theorem W4_eq4 : (W 4 : ℕ) = 4 := by decide

/-- 底座读窗口恰是 5 个 `z0`（标记格 + 零块的前 4 格）。 -/
theorem base_read_all_z0 : baseRead5 = List.replicate 5 (symOf SG.z0) := by decide

/-- lap 读窗口恰是 5 个 `z1`（满值计数器）。 -/
theorem lap_read_all_z1 : lapRead5 = List.replicate 5 (symOf SG.z1) := by decide

/-- 共同定义域：两个窗口都至少有 `5` 格（`i < 5` 都在范围内）。 -/
theorem domain_five : 5 ≤ baseRead5.length ∧ 5 ≤ lapRead5.length := by decide

/-- 底座 `107` 处按 lap 口径（`drop 1`、宽 `5`）读回 `some 0`。 -/
theorem base_read_val : baseVal = some 0 := by decide

/-- lap 自己读回 `some 31`（与 L14v `readback_w5` 一字不差）。 -/
theorem lap_read_val : lapVal = some 31 := by decide

/-- 交叉核对：`lapVal` 就是 L14v 的 `readback_w5`（不是另起口径）。 -/
theorem lap_val_eq_ledger : lapVal = some 31 := by
  unfold lapVal lapTape tapeOfA
  exact SavitchFullLedger.readback_w5

/-! ## §4 逐位对账（核心） -/

/-- **`i = 0` 的具体分歧**：底座 `z0` vs lap `z1`。 -/
theorem disagree_at_0 :
    cellAt baseRead5 0 = some (symOf SG.z0) ∧
    cellAt lapRead5 0 = some (symOf SG.z1) := by decide

/-- **5 位全不一致**（`i` 走遍共同定义域 `Fin 5`）。 -/
theorem disagree_fin5 : ∀ i : Fin 5,
    cellAt baseRead5 i.val ≠ cellAt lapRead5 i.val := by decide

/-- **验收 2（核心）**：存在具体格号 `i = 0`，两边的取值不同。 -/
theorem layout_disagrees :
    ∃ i : ℕ, i < 5 ∧ cellAt baseRead5 i ≠ cellAt lapRead5 i :=
  ⟨0, by decide, disagree_fin5 0⟩

/-- 底座 17 格里 `z1` 只有 `3` 个（三个计数器块各 1 位），凑不出 lap 要的 5 个。 -/
theorem base_z1_count :
    (base17.filter (fun a => a = symOf SG.z1)).length = 3 := by decide

/-- lap 窗口里 `z1` 有 `5` 个。 -/
theorem lap_z1_count :
    (lapRead5.filter (fun a => a = symOf SG.z1)).length = 5 := by decide

/-! ## §5 数字（卡面点名） -/

theorem pow4_minus : (2 ^ 4 - 1 : ℕ) = 15 := by norm_num
theorem pow5_minus : (2 ^ 5 - 1 : ℕ) = 31 := by norm_num

/-- **`15 ≠ 31`**（4 位满值 ≠ 5 位满值，布局差的根）。 -/
theorem fifteen_ne_thirtyone : (15 : ℕ) ≠ 31 := by decide

/-- **`17 ≠ 5`**（底座铺 17 格，lap 只读 5 位）。 -/
theorem seventeen_ne_five : (17 : ℕ) ≠ 5 := by decide

/-- 位宽本身就不等：`W 4 = 4 ≠ 5`。 -/
theorem width_ne : (W 4 : ℕ) ≠ 5 := by decide

/-- 读回值也不等：`0 ≠ 31`。 -/
theorem read_vals_ne : baseVal ≠ lapVal := by decide

/-! ## §6 公理表 -/

#print axioms base17_len
#print axioms W4_eq4
#print axioms base_read_all_z0
#print axioms lap_read_all_z1
#print axioms domain_five
#print axioms base_read_val
#print axioms lap_read_val
#print axioms lap_val_eq_ledger
#print axioms disagree_at_0
#print axioms disagree_fin5
#print axioms layout_disagrees
#print axioms base_z1_count
#print axioms lap_z1_count
#print axioms pow4_minus
#print axioms pow5_minus
#print axioms fifteen_ne_thirtyone
#print axioms seventeen_ne_five
#print axioms width_ne
#print axioms read_vals_ne

end SavitchLayoutAudit
end PvsNP
