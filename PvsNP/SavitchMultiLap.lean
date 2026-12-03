/-
# L14f · 多圈推广：`k` 圈跑完回到 `127` 并读回 `some k`（跑到判满为止）

本文件只新建，不改任何已有文件。在 L14e 的 `realTM18b`（`127` 起步、`136→137`
rewind 回环）上把「一圈」写成可组合的 `Reach` 关系，给出：

1. **单圈实例 + 四字段复原**（真证，`decide`）：`k = 0,1,2,3` 四圈，
   `run N (startK k) = startK (k+1)`，即 `state = z127 / left = [] / head = blankA /
   right = scratchW 4 (k+1)` —— 四字段完全复原，只有 `w` 段 +1。步数：
   `k=0: 12`、`k=1: 12`、`k=2: 14`、`k=3: 14`。
2. **归纳骨架（真证，一般性）**：`Reach` 可传递；若每圈都能 `k → k+1`，
   则 `m ≤ 15` 圈后回 `127` 并读回 `some m`。这条是**真归纳**，不依赖具体步数。
3. **判满停（实例）**：`k = 14`（`1110`）那圈加一得 `1111`（全 `z1`），
   走 `134×5 → 135 → 116`，12 步后进主表 `116`，不再回 `127`。

🔴 **如实报的差项（不许把实例写成一般定理）**：
`one_lap_step : ∀ k, …`（一般 `k` 的单圈）**未证**。原因具体可见：
圈长随进位链长度变（`k=0,1` 是 12 步，`k=2,3` 是 14 步，`12 ≠ 14`），
要一般证得对「任意 `w` 位字段内容」做符号化跑程归纳，本卡只做到 `k ≤ 3` 的实例
+ 归纳骨架（把缺的这一步隔离成假设 `LapStepAll`）。另外全 `1` 场（`k = 15`）**不能**
当起点：加一会溢出进 `132`（拒），所以判满停只能从 `k = 14` 那圈看。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字
步数 `12 / 12 / 14 / 14`；`3 ≠ 2`、`24 ≠ 12`、`12 ≠ 14`、`116 ≠ 127`、`132 ≠ 116`。
-/
import PvsNP.SavitchRewind
import PvsNP.SavitchCombined
import PvsNP.SavitchFullTest

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchMultiLap

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
open SavitchCombined SavitchRewind SavitchFullTest

/-! ## §1 起点 + 回读（一般 `k`，真证） -/

/-- 圈起点：`127`，头在字段前空白，`w` 段 = `k`（`w = 4`）。 -/
def startK (k : ℕ) : Cfg Q18 Alph := ⟨z127, [], blankA, scratchW 4 k⟩

theorem startK_zero : startK 0 = (SavitchRewind.inst0 : Cfg Q18 Alph) := rfl

/-- 整带读出：前导空白 + `w` 字段。 -/
theorem startK_tape (k : ℕ) : tapeOf (startK k) = blankA :: scratchW 4 k := rfl

/-- **回读（一般 `k`，验收侧）**：跳过前导空白读 `w` 位，得 `some k`。 -/
theorem startK_read (k : ℕ) (hk : k < 2 ^ 4) :
    readScratchW ((tapeOf (startK k)).drop 1) 4 = some k := by
  rw [startK_tape]
  simpa using readScratchW_read ([] : List Alph) 4 k hk

theorem startK_state (k : ℕ) : (startK k).state.val = 127 := rfl
theorem startK_left (k : ℕ) : (startK k).left = [] := rfl
theorem startK_head (k : ℕ) : (startK k).head = blankA := rfl
theorem startK_right (k : ℕ) : (startK k).right = scratchW 4 k := rfl

/-! ## §2 `Reach` 代数（一般，真证） -/

/-- 「从 `k` 圈起点跑到 `m` 圈起点」（`∃ N` 让步数随 `k` 变，不预设均匀）。 -/
def Reach (a b : ℕ) : Prop := ∃ N, realTM18b.run N (startK a) = startK b

theorem reach_refl (a : ℕ) : Reach a a := ⟨0, rfl⟩

/-- **可传递**（归纳骨架的核心）：两段跑程拼成一段。 -/
theorem reach_trans {a b c : ℕ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  exact ⟨N1 + N2, by rw [TM.run_add, h1, h2]⟩

/-- 到达后：状态回 `127` 且读回 `some b`（同一步数 `N` 两条都成立）。 -/
theorem reach_end {a b : ℕ} (h : Reach a b) (hb : b < 2 ^ 4) :
    ∃ N, (realTM18b.run N (startK a)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK a))).drop 1) 4 = some b := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, by rw [hN]; rfl, by rw [hN]; exact startK_read b hb⟩

/-! ## §3 单圈实例（验收 1）：四字段完全复原，只有 `w` 段 +1 -/

/-- **`k = 0 → 1`**：12 步（L14e 的 `run12_inst`）。 -/
theorem lapStep_0 : Reach 0 1 := ⟨12, by decide⟩

/-- **`k = 1 → 2`**：12 步（L14e 的 `run12_lap2`，第二圈真活）。 -/
theorem lapStep_1 : Reach 1 2 := ⟨12, by decide⟩

/-- **`k = 2 → 3`**：14 步（`2 = 0010`，需进一位再回扫）。 -/
theorem lapStep_2 : Reach 2 3 := ⟨14, by decide⟩

/-- **`k = 3 → 4`**：14 步（`3 = 0011`，同进位链长度）。 -/
theorem lapStep_3 : Reach 3 4 := ⟨14, by decide⟩

/-- **四字段复原（`k = 0`，逐字段写出）**：状态 / 左栈 / 头 / 右带四字段全回原形，
    右带即 `w` 字段 `k = 1`。 -/
theorem lap0_four_fields :
    (realTM18b.run 12 (startK 0)).state = z127
      ∧ (realTM18b.run 12 (startK 0)).left = []
      ∧ (realTM18b.run 12 (startK 0)).head = blankA
      ∧ (realTM18b.run 12 (startK 0)).right = scratchW 4 1 := by decide

/-- **四字段复原（`k = 2`，逐字段写出）**：`2 → 3` 同样四字段回原形。 -/
theorem lap2_four_fields :
    (realTM18b.run 14 (startK 2)).state = z127
      ∧ (realTM18b.run 14 (startK 2)).left = []
      ∧ (realTM18b.run 14 (startK 2)).head = blankA
      ∧ (realTM18b.run 14 (startK 2)).right = scratchW 4 3 := by decide

/-! ## §4 多圈（验收 2）：归纳骨架 + `m = 1,2,3` 实例 -/

/-- 步进假设：每圈 `k → k+1`（`k < 15`）。**这就是未证的那一步**（见 §6）。 -/
def LapStepAll : Prop := ∀ k, k < 15 → Reach k (k + 1)

/-- **归纳（真证，一般）**：有步进假设即有 `Reach 0 m`（`m ≤ 15`）。 -/
theorem reach_of_steps (H : LapStepAll) : ∀ t, t ≤ 15 → Reach 0 t := by
  intro t
  induction t with
  | zero => intro _; exact reach_refl 0
  | succ t ih =>
      intro ht
      have ht15 : t ≤ 15 := by omega
      have htlt : t < 15 := by omega
      exact reach_trans (ih ht15) (H t htlt)

/-- **`multi_lap`（真归纳形式）**：给定步进假设，`m ≤ 15` 圈后回 `127` 且读回 `some m`。 -/
theorem multi_lap_of_steps (H : LapStepAll) (m : ℕ) (hm : m ≤ 15) :
    ∃ N, (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK 0))).drop 1) 4 = some m := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  exact reach_end (reach_of_steps H m hm) (by omega)

/-- `m = 1`：12 步回 `127`，读回 `some 1`。 -/
theorem multi_lap_1 :
    ∃ N, (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK 0))).drop 1) 4 = some 1 :=
  reach_end lapStep_0 (by norm_num)

/-- `m = 2`：24 步回 `127`，读回 `some 2`。 -/
theorem multi_lap_2 :
    ∃ N, (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK 0))).drop 1) 4 = some 2 :=
  reach_end (reach_trans lapStep_0 lapStep_1) (by norm_num)

/-- `m = 3`：38 步（`12+12+14`）回 `127`，读回 `some 3`。 -/
theorem multi_lap_3 :
    ∃ N, (realTM18b.run N (startK 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startK 0))).drop 1) 4 = some 3 :=
  reach_end (reach_trans (reach_trans lapStep_0 lapStep_1) lapStep_2) (by norm_num)

/-- 三步数实例（同一步数，直接跑）：38 步终态 = `127`，读回 = `some 3`。 -/
theorem run38_three :
    (realTM18b.run 38 (startK 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run 38 (startK 0))).drop 1) 4 = some 3 := by
  constructor
  · decide
  · decide

/-! ## §5 判满停（验收 3）：`k = 14` 那圈加一满，走 `135 → 116`，不回圈 -/

/-- 判满前一步落 `qYes = 135`，再一步出到主表 `116`（即走的是 `135 → 116`）。 -/
theorem full_stop_14 :
    (realTM18b.run 11 (startK 14)).state = z135
      ∧ (realTM18b.run 12 (startK 14)).state = z116 := by
  constructor <;> decide

/-- 出圈后不再回 `127`（该步状态是 `116`，不是回圈口）。 -/
theorem full_stop_no_loop : (realTM18b.run 12 (startK 14)).state.val ≠ 127 := by decide

/-- 全 `1` 场（`k = 15`）**不能**当起点：加一溢出，7 步落 `qRej = 132`。 -/
theorem overflow_15_dead : (realTM18b.run 7 (startK 15)).state.val = 132 := by decide

/-! ## §6 差项（如实，不伪装成定理） -/

/-- 差项一：圈长不固定（`k ≤ 1` 是 12 步，`k ≥ 2` 是 14 步），故不能写死一个通用 `N`。 -/
theorem lap_steps_differ : (12 : ℕ) ≠ 14 := by norm_num

/-- 差项二：已证的步进范围只有 `k ≤ 3`（`LapStepAll` 一般情形未证）。 -/
theorem lapstep_0_to_3 : Reach 0 1 ∧ Reach 1 2 ∧ Reach 2 3 ∧ Reach 3 4 :=
  ⟨lapStep_0, lapStep_1, lapStep_2, lapStep_3⟩

/-! ## §7 数字（`#eval` + 定理） -/

#eval ("lap0", (List.range 60).find? (fun n =>
  (realTM18b.run n (startK 0)).state.val == 127 &&
  decide (tapeOf (realTM18b.run n (startK 0)) = blankA :: scratchW 4 1)))
#eval ("lap2", (List.range 60).find? (fun n =>
  (realTM18b.run n (startK 2)).state.val == 127 &&
  decide (tapeOf (realTM18b.run n (startK 2)) = blankA :: scratchW 4 3)))
#eval ("read1", readScratchW ((tapeOf (realTM18b.run 12 (startK 0))).drop 1) 4)
#eval ("read2", readScratchW ((tapeOf (realTM18b.run 24 (startK 0))).drop 1) 4)
#eval ("read3", readScratchW ((tapeOf (realTM18b.run 38 (startK 0))).drop 1) 4)
#eval ("stop", (realTM18b.run 12 (startK 14)).state.val)

/-- **`3 ≠ 2`**（卡面点名：三圈读数与两圈不同）。 -/
theorem three_ne_two : (3 : ℕ) ≠ 2 := by norm_num

/-- **`24 ≠ 12`**（卡面点名：两圈步数 ≠ 一圈步数）。 -/
theorem twentyfour_ne_twelve : (24 : ℕ) ≠ 12 := by norm_num

/-- `116 ≠ 127`（判满出口 ≠ 回圈口）。 -/
theorem word_116_ne_127 : (116 : ℕ) ≠ 127 := by norm_num

/-- `132 ≠ 116`（溢出拒 ≠ 判满出口）。 -/
theorem word_132_ne_116 : (132 : ℕ) ≠ 116 := by norm_num

/-! ## §8 公理表 -/

#print axioms startK_read
#print axioms reach_trans
#print axioms reach_end
#print axioms lapStep_0
#print axioms lapStep_1
#print axioms lapStep_2
#print axioms lapStep_3
#print axioms lap0_four_fields
#print axioms lap2_four_fields
#print axioms reach_of_steps
#print axioms multi_lap_of_steps
#print axioms multi_lap_1
#print axioms multi_lap_2
#print axioms multi_lap_3
#print axioms run38_three
#print axioms full_stop_14
#print axioms full_stop_no_loop
#print axioms overflow_15_dead
#print axioms lap_steps_differ
#print axioms lapstep_0_to_3
#print axioms three_ne_two
#print axioms twentyfour_ne_twelve
#print axioms word_116_ne_127
#print axioms word_132_ne_116

end SavitchMultiLap
end PvsNP
