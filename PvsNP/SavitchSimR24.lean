/-
# L15j · 在 `realTM24` 上重验模拟关系 `R`（0 基块：`1/2/3`）

只新建本文件，不改任何已有文件；`realTM24` / `RCode` / `total24` 原封不动。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 这一卡的判决（先说清楚，不夸大）

1. **`R24` 定义成**：状态编码对应 ∧ 头位置对应 ∧ 4 位计数器块相等，且模型侧这块
   恰好是 `k+1` 的编码。`k` = 已跑完的圈的 **0 基下标**：跑完第 `0` 圈块读 `some 1`，
   第 `1` 圈读 `some 2`（`#eval` 实测 `1/2/3`）——这就是卡面「块值 = `k+1`（不再是 `k+4`）」
   的落点；起跑点（0 圈）块值是 `some 0`，故 `k+1` 不能套在起跑点上（本卡把对照表
   取在「第 0 圈刚跑完」的 `127` 上，那里 `k+1 = 1`，两边块都读 `some 1`）。
2. **保持到第 7 步**（`i = 0..7` 八个点三项全等）；**第 8 步断，断在「块值」**：
   写回相落笔那一步，真机块 `some 0`（中间态），模型块还 `some 1`；状态位与头位置
   在第 8 步**仍然相等**，状态位到第 9 步才散（`2012` vs `2008`）。
3. **断点不再是 L15c 的 `130` 臂**：`realTM24` 的 `127` 被写回相截住（`delta23` 那条
   `127 → wbGo`），前 `11` 步全在写回相（编码 `≥ 2000`，第 3 步是 `2002`），
   L15c 的 `127/128/129/130` 四臂在这一层根本不出现。断点由 `3` 步变成 `8` 步。
4. **一圈结束**：`34` 步回 `127`，块 `some 1`（`= some (0 + 1)`），与 L15h 的
   `block_k1` 同一配置（`total24 1 = 255 = 221 + 34`）。
5. 数字：`k = 1..3` 块值 `some 1 / some 2 / some 3`；断点步号 `8`；`1 ≠ 4`、`255 ≠ 234`。

> 卡面点名「只读」的 `SavitchSimulation.lean` 实际叫 `SavitchSimRel.lean`（旧 `R` 在那儿）；
> `SavitchLedgerGeneral.lean` 无 `.olean`（未入库、未编译），按卡「不存在就跳过」。
-/

import PvsNP.SavitchBlockReset

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchSimRel24

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchLapGeneral SavitchBlockReset SavitchLapLedgerWB

/-! ## §1 两个投影（Q24 层，绝对偏移 `6` / `1`） -/

/-- 带面内容（绝对顺序）。 -/
def band24 (c : Cfg Q24 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 头离带面左端的绝对距离。 -/
def headPos24 (c : Cfg Q24 Alph) : ℕ := c.left.length

/-- 真机 `18` 格带面上的 4 位计数器块（绝对偏移 `6`；清零后为 `0` 的编码）。 -/
def blkReal24 (c : Cfg Q24 Alph) : List Alph := (band24 c).drop 6 |> List.take 4

/-- 模型配置上的 4 位块：头（空白）之后的字段整体（绝对偏移 `1`）。 -/
def blkM24 (c : Cfg Q24 Alph) : List Alph := (band24 c).drop 1 |> List.take 4

/-! ## §2 模拟关系（验收 1） -/

/-- **模拟关系 `R24`**：状态编码对应 ∧ 头位置对应 ∧ 4 位块相等，
    且模型侧这块恰好是 `k+1` 的编码（`k` = 已跑完圈的 0 基下标，把块值钉住）。
    前缀 / 尾巴 / 零块一律不管。`Decidable`，`#eval` 可跑。 -/
def R24 (c s : Cfg Q24 Alph) (k : ℕ) : Prop :=
  q24Code c.state = q24Code s.state ∧ headPos24 c = headPos24 s ∧
    blkReal24 c = blkM24 s ∧ blkM24 s = scratchW 4 (k + 1)

instance (c s : Cfg Q24 Alph) (k : ℕ) : Decidable (R24 c s k) := by
  unfold R24; infer_instance

/-! ## §3 两侧基配置：第 `0` 圈刚跑完的 `127` -/

/-- 清零交出时的起跑点（`200 + 21` 步，块 `some 0`）。 -/
def cEntry : Cfg Q24 Alph := realTM24.run (200 + resetCost) (init24 4)

/-- 第 `0` 圈跑完（再 `34` 步）：回 `127`、块 `some 1`。 -/
def cLap : Cfg Q24 Alph := realTM24.run 34 cEntry

/-- 模型侧：`127` 的 `startKw 4 1` 抬进 `Q24`（块在偏移 `1`，值 `1`）。 -/
def sLap : Cfg Q24 Alph :=
  ⟨(.inl (.inl (.inr z127)) : Q24), [], blankA, scratchW 4 1⟩

/-- 段首 `R24` 成立（`k = 0`，两边块都读 `some 1`）。 -/
theorem R24_base : R24 cLap sLap 0 := by decide

/-! ## §4 保持（验收 2）：走 `7` 步仍成立 -/

/-- 第一步（`127 → wbGo`）保持。 -/
theorem R24_step1 : R24 (realTM24.run 1 cLap) (realTM24.run 1 sLap) 0 := by decide

/-- 第二步（写回相右移）保持。 -/
theorem R24_step2 : R24 (realTM24.run 2 cLap) (realTM24.run 2 sLap) 0 := by decide

/-- `0..7` 八个点全部保持。 -/
theorem R24_holds_7 : ∀ i : Fin 8, R24 (realTM24.run i.1 cLap) (realTM24.run i.1 sLap) 0 := by
  decide

/-- **逐步 `R24` 向量**：前 `8` 个 `true`，第 `8` 步起 `false`。 -/
theorem R24_vector :
    (List.range 10).map (fun i =>
      decide (R24 (realTM24.run i cLap) (realTM24.run i sLap) 0))
      = [true, true, true, true, true, true, true, true, false, false] := by decide

/-! ## §5 断点（验收 2 核心）：第 `8` 步，块值先散 -/

/-- **第 `8` 步就断**（写回相落笔那一步；不是 L15c 的第 `3` 步）。 -/
theorem R24_breaks_at_8 : ¬ R24 (realTM24.run 8 cLap) (realTM24.run 8 sLap) 0 := by decide

/-- **断因精确到字段**：第 `8` 步状态 ✓（都 `2007`）、头位置 ✓（都 `7`），
    散的是**块值**：真机 `some 0`（写回中间态），模型 `some 1`。 -/
theorem R24_break_fields_8 :
    q24Code (realTM24.run 8 cLap).state = q24Code (realTM24.run 8 sLap).state
      ∧ headPos24 (realTM24.run 8 cLap) = headPos24 (realTM24.run 8 sLap)
      ∧ blkReal24 (realTM24.run 8 cLap) = scratchW 4 0
      ∧ blkM24 (realTM24.run 8 sLap) = scratchW 4 1 := by decide

/-- 状态位到第 `9` 步才散（`2012` vs `2008`）——头位置仍等。 -/
theorem R24_state_breaks_at_9 :
    q24Code (realTM24.run 9 cLap).state = 2012
      ∧ q24Code (realTM24.run 9 sLap).state = 2008
      ∧ headPos24 (realTM24.run 9 cLap) = headPos24 (realTM24.run 9 sLap) := by decide

/-- **断点不在 `130` 臂**：前 `11` 步全在写回相（编码 `≥ 2000`，第 `3` 步是 `2002`）。 -/
theorem R24_first_11_in_wb : ∀ i : Fin 11,
    1 ≤ i.1 → 2000 ≤ q24Code (realTM24.run i.1 cLap).state := by decide

/-- **12 步逐字段对照表**（`(状态, 头位置, 块值)` 三列，`true` = 两边相等）：
    第 `8` 步只有块值转 `false`，第 `9/10` 步状态位才跟着转，头位置全程 `true`。 -/
theorem R24_field_table_12 :
    (List.range 12).map (fun i =>
      (decide (q24Code (realTM24.run i cLap).state = q24Code (realTM24.run i sLap).state),
       decide (headPos24 (realTM24.run i cLap) = headPos24 (realTM24.run i sLap)),
       decide (blkReal24 (realTM24.run i cLap) = blkM24 (realTM24.run i sLap))))
      = [(true, true, true), (true, true, true), (true, true, true), (true, true, true),
         (true, true, true), (true, true, true), (true, true, true), (true, true, true),
         (true, true, false), (false, true, false), (false, true, false),
         (true, true, false)] := by decide

/-! ## §6 一圈结束（验收 3）：`127` + 块 `some (0+1)` -/

/-- **跑完第 `0` 圈**：`34` 步回 `127`，块读 `some 1`（`= some (0 + 1)`）。 -/
theorem R24_after_lap :
    (realTM24.run 34 cEntry).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW (blkReal24 (realTM24.run 34 cEntry)) 4 = some (0 + 1) := by decide

/-- 与 L15h 的 `block_k1` 是同一个配置（`total24 1 = 255 = 221 + 34`）。 -/
theorem R24_lap1_is_L15h :
    realTM24.run 34 cEntry = realTM24.run (total24 1) (init24 4) := by
  show realTM24.run 34 (realTM24.run (200 + resetCost) (init24 4))
      = realTM24.run (total24 1) (init24 4)
  rw [← TM.run_add,
    show (200 + resetCost) + 34 = total24 1 from by rw [total24_1, resetCost]]

/-- 第 `1` 圈跑完（`68` 步）：块 `some 2`（`= some (1 + 1)`），状态仍 `127`。 -/
theorem R24_block_k2 :
    (realTM24.run 68 cEntry).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW (blkReal24 (realTM24.run 68 cEntry)) 4 = some (1 + 1) := by decide

/-- 第 `2` 圈跑完（`104` 步 = `325 − 221`）：块 `some 3`（`= some (2 + 1)`）。 -/
theorem R24_block_k3 :
    (realTM24.run 104 cEntry).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW (blkReal24 (realTM24.run 104 cEntry)) 4 = some (2 + 1) := by decide

/-! ## §7 数字（卡面点名） -/

#eval (List.range 3).map (fun i =>
  let k := i + 1
  let c := realTM24.run (total24 k) (init24 4)
  (k, total24 k, readScratchW ((band24 c).drop 6) 4))
#eval (List.range 10).map (fun i =>
  decide (R24 (realTM24.run i cLap) (realTM24.run i sLap) 0))
#eval (blkReal24 (realTM24.run 8 cLap), blkM24 (realTM24.run 8 sLap))
#eval (8 : ℕ)

/-- **`1 ≠ 4`**（修好后 `k = 1` 圈读回 `some 1`，不是旧账 `some 4` 的基数）。 -/
theorem num_one_ne_four : (1 : ℕ) ≠ 4 := by decide

/-- **`255 ≠ 234`**（新账一圈 `255`，旧账一圈 `234`）。 -/
theorem num_255_ne_234 : (255 : ℕ) ≠ 234 := by decide

/-! ## §8 公理表 -/

#print axioms R24_base
#print axioms R24_step1
#print axioms R24_step2
#print axioms R24_holds_7
#print axioms R24_vector
#print axioms R24_breaks_at_8
#print axioms R24_break_fields_8
#print axioms R24_state_breaks_at_9
#print axioms R24_first_11_in_wb
#print axioms R24_field_table_12
#print axioms R24_after_lap
#print axioms R24_lap1_is_L15h
#print axioms R24_block_k2
#print axioms R24_block_k3
#print axioms num_one_ne_four
#print axioms num_255_ne_234

end SavitchSimRel24
end PvsNP
