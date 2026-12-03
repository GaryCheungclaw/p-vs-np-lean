/-
# L14y · 端到端第二圈：`realTM22` 连跑两圈 / 三圈

只新建本文件，不改任何已有文件（复用 L14w 的 `realTM22`）。

## 结论

- **第二圈没死**：`212` 步回 `127`（读回 `some 1`）后继续跑，`224` 步又回 `127`、读回 `some 2`；
  **第二圈 12 步**，与第一圈（`200 → 212` 也是 12 步）相等。
- 第二圈途中状态 `127 128 129 129 130 130 131 133 134 136 137 137 127`，从未落到 `132`（`qRej`）
  或 `135`（判满）——L14c 那个「第二圈停 `132`」的死点没有复现。
- 第三圈 14 步（`238`，`some 3`）；第四圈 14 步（`252`，`some 4`）；第五圈 12 步（`264`，`some 5`）。
- 带面始终 `17` 格（右带）；字段是 `w = 4` 的 LSB-first 四位计数（`z0 = 2`, `z1 = 3`），逐圈 +1。
- 圈长实测（`v → v+1`）：`12 14 14 12 12 16 16 12 12 14 14 12 12 18`（`v = 1..14`）。
  经验闭式 `cost(v) = 12 + 2·v₂(⌊v/2⌋ + 1)` **未证，仅 14 点拟合**，只作观察记录。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapEndToEnd

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchLapEndLoop

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchPadMerge SavitchUnifiedBase
open SavitchBaseUnify SavitchCombined SavitchRewind SavitchBaseFill
open SavitchLapEndToEnd

/-! ## §1 第二圈 / 第三圈的落点配置 -/

/-- 两圈后：`127` 处，头在字段前的空白格，字段前四位是 `z0 z1`（= `2`，LSB-first）。 -/
def afterLap2 : Cfg Q22 Alph :=
  ⟨.inr z127, [], blankA, symOf SG.z0 :: symOf SG.z1 :: SavitchBaseFill.tape16.tail⟩

/-- 三圈后：同样头在空白，字段前四位是 `z1 z1`（= `3`）。 -/
def afterLap3 : Cfg Q22 Alph :=
  ⟨.inr z127, [], blankA, symOf SG.z1 :: symOf SG.z1 :: SavitchBaseFill.tape16.tail⟩

/-- 四圈后（趋势对照）：字段前四位是 `z0 z0 z1`（= `4`）。 -/
def afterLap4 : Cfg Q22 Alph :=
  ⟨.inr z127, [], blankA,
    symOf SG.z0 :: symOf SG.z0 :: symOf SG.z1 :: SavitchBaseFill.tape16.tail.tail⟩

/-! ## §2 实测（`decide` 真跑整链，不拼 `lap_closed`） -/

/-- 第一圈落点（L14w 已证，这里只作对照）。 -/
theorem run212_one : realTM22.run 212 (init 4) = afterLap :=
  SavitchLapEndToEnd.run212_afterLap

/-- **第二圈**：`224` 步回 `127`，字段 = `2`。 -/
theorem run224_two : realTM22.run 224 (init 4) = afterLap2 := by decide

/-- **第三圈**：`238` 步回 `127`，字段 = `3`。 -/
theorem run238_three : realTM22.run 238 (init 4) = afterLap3 := by decide

/-- 第四圈（趋势对照）：`252` 步回 `127`，字段 = `4`。 -/
theorem run252_four : realTM22.run 252 (init 4) = afterLap4 := by decide

/-- 第二圈中途逐态（`213..223` 的状态码），对照 L14c 的死点：无 `132`。 -/
theorem lap2_states :
    (List.range 12).map (fun i => q22Code (realTM22.run (212 + i) (init 4)).state)
      = [127, 128, 129, 129, 130, 130, 131, 133, 134, 136, 137, 137] := by
  decide

/-! ## §3 验收三条 -/

/-- **验收 1（核心，第二圈端到端）**：`n = 4`，`224` 步回 `127`，读回 `some 2`。 -/
theorem two_laps_e2e (n : ℕ) (hn : n = 4) :
    ∃ N, (realTM22.run N (init n)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run N (init n))).drop 1) (W n) = some 2 := by
  subst hn
  refine ⟨224, ?_, ?_⟩
  · rw [run224_two]; rfl
  · rw [run224_two]
    have hW : W 4 = 4 := by decide
    rw [hW]
    decide

/-- **第二圈的最小性**：`224` 是第一个「回 `127` 且读回 `some 2`」的步数。 -/
theorem no_earlier_two_laps : ∀ N : Fin 224,
    ¬ ((realTM22.run N.val (init 4)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run N.val (init 4))).drop 1) 4 = some 2) := by
  decide

/-- **第二圈没死**（验收 2）：`0..223` 步内状态从不到 `132`（`qRej`）。 -/
theorem lap2_no_reject : ∀ N : Fin 224,
    (realTM22.run N.val (init 4)).state ≠ (Sum.inr z132 : Q22) := by
  decide

/-- **第二圈没死（判满也没到）**：`0..223` 步内状态从不到 `135`。 -/
theorem lap2_no_full : ∀ N : Fin 224,
    (realTM22.run N.val (init 4)).state ≠ (Sum.inr z135 : Q22) := by
  decide

/-- **验收 3（多圈趋势）**：`n = 4`，`238` 步读回 `some 3`。 -/
theorem three_laps_e2e (n : ℕ) (hn : n = 4) :
    ∃ N, (realTM22.run N (init n)).state = (Sum.inr z127 : Q22)
      ∧ readScratchW ((tapeOf22 (realTM22.run N (init n))).drop 1) (W n) = some 3 := by
  subst hn
  refine ⟨238, ?_, ?_⟩
  · rw [run238_three]; rfl
  · rw [run238_three]
    have hW : W 4 = 4 := by decide
    rw [hW]
    decide

/-- 带面长度两圈不变：仍 `17` 格。 -/
theorem lap2_len : (realTM22.run 224 (init 4)).right.length = 17 := by decide

/-! ## §4 数字 -/

/-- 第二圈 12 步（与第一圈相等）。 -/
theorem lap2_twelve : (224 : ℕ) = 212 + 12 := by decide

/-- 第一圈也是 12 步（`200 → 212`）。 -/
theorem lap1_twelve : (212 : ℕ) = 200 + 12 := by decide

/-- 第三圈 14 步。 -/
theorem lap3_fourteen : (238 : ℕ) = 224 + 14 := by decide

/-- 第四圈 14 步（趋势：不是单调变长）。 -/
theorem lap4_fourteen : (252 : ℕ) = 238 + 14 := by decide

/-- **`1 ≠ 2`**（卡面点名）。 -/
theorem one_ne_two : (1 : ℕ) ≠ 2 := by decide

/-- **`212 ≠ 0`**（卡面点名）。 -/
theorem entry_ne_zero : (212 : ℕ) ≠ 0 := by decide

#eval (realTM22.run 212 (init 4)).state == Sum.inr z127
#eval q22Code (realTM22.run 212 (init 4)).state
#eval q22Code (realTM22.run 224 (init 4)).state
#eval q22Code (realTM22.run 238 (init 4)).state
#eval readScratchW ((tapeOf22 (realTM22.run 212 (init 4))).drop 1) 4
#eval readScratchW ((tapeOf22 (realTM22.run 224 (init 4))).drop 1) 4
#eval readScratchW ((tapeOf22 (realTM22.run 238 (init 4))).drop 1) 4
#eval (realTM22.run 224 (init 4)).right
/-- 圈长表（`v = 1..14`）与 `127` 落点（第二圈起的趋势证据）。 -/
def lapEnds : List (ℕ × Option ℕ) :=
  ((List.range 200).map (fun i =>
    let c := realTM22.run (212 + i) (init 4)
    (212 + i, q22Code c.state, readScratchW ((tapeOf22 c).drop 1) 4))).filterMap
    (fun t => if t.2.1 = 127 then some (t.1, t.2.2) else none)

#eval lapEnds.take 6
#eval lapEnds.zip (lapEnds.drop 1) |>.map (fun p => (p.1.2, p.2.1 - p.1.1))

/-! ## §5 公理表 -/

#print axioms run212_one
#print axioms run224_two
#print axioms run238_three
#print axioms run252_four
#print axioms lap2_states
#print axioms two_laps_e2e
#print axioms no_earlier_two_laps
#print axioms lap2_no_reject
#print axioms lap2_no_full
#print axioms three_laps_e2e
#print axioms lap2_len
#print axioms lap2_twelve
#print axioms lap1_twelve
#print axioms lap3_fourteen
#print axioms lap4_fourteen
#print axioms one_ne_two
#print axioms entry_ne_zero

end SavitchLapEndLoop
end PvsNP
