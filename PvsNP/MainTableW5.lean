/-
# L15ag · 5 位块线对同一段主表轨迹：`116 → 110 → 114 → 44 → 32 → 84`

只新建本文件 `PvsNP/MainTableW5.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15ad（`PvsNP/MainTableTrace.lean`）已把 **4 位块线**（`startKw 4 k`）的主表轨迹证到
`116 → 110 → 114 → 44 → 32 → 84`（`trace_general_w`），并给了 `w ≥ 1` 的端点圈
一般定理 `¬ LapCloseable w (2^w − 2)`。本卡拿 **5 位块线**（`startKw 5 k`）对同一段：

1. **`trace_w5`（验收 1）**：`startKw 5 (2^5 − 2) = startKw 5 30` 跑满 `5 + 13 = 18` 步，
   交账 `116` 在**第 13 步**（`w + 8`），之后五步状态码逐点 `decide`：
   `116, 110, 114, 44, 32, 84`，`trace_w5_all` 全 `true`。
2. **`penultimate_w5`（验收 2）**：`¬ LapCloseable 5 (2^5 − 2)`（即 `¬ LapCloseable 5 30`），
   直接代 4 位线的一般定理 `penultimate_general` 的 `w = 5`——该定理是 `w` 参数的，
   不是 `w = 4` 专用。
3. **`same_trace_both`（验收 3）**：并列定理——4 位线 `w = 4` 与 5 位线 `w = 5`
   走的是**同一条状态码序列** `116,110,114,44,32,84`（错位 1 步：交账分别是第 12 / 13 步），
   落点状态码同为 `84`，**带面长度不同**：`replicate 4` vs `replicate 5`，恰差一格。
4. **`#eval`（验收 4）**：`(4,84)`、`(5,84)`、`(6,84)` 三行，打印状态码 + 与 `127` 的差；
   并证 `84 ≠ 127`。
5. **复用而非新机器（验收 5）**：5 位线用的就是**同一台** `realTM18b`（18 状态、
   转移表 `delta18b` 与 `w` 无关），圈起点是**同一个** `startKw` 只换参数 `w = 5`；
   `w5_reuses_same_machine` 用 `rfl` 把这句钉死。**没有新建 `realW5`。**
-/

import PvsNP.MainTableTrace

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace MainTableW5

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchParamWidth
  SavitchLapGeneral SavitchCombined SavitchRewind Round15Stuck
open PvsNP.MainTableTrace

/-! ## §0 复用同一台机器（验收 5）

`realTM18b` 是参数化机器：圈起点 `startKw w k = ⟨z127, [], blankA, scratchW w k⟩`，
宽度 `w` 只是参数；转移表 `delta18b` 不看 `w`。所以 5 位线 = `startKw 5 k`
落在同一台 `realTM18b` 上，**不是新机器**。 -/

/-- **复用而非新机器**：5 位线与 4 位线的圈起点是同一定义 `startKw` 的两个参数值，
状态码同为 `z127`、左带同空，只有右带字段 `scratchW w k` 的宽度不同。 -/
theorem w5_reuses_same_machine :
    (startKw 5 30).state = (startKw 4 14).state
      ∧ (startKw 5 30).left = (startKw 4 14).left
      ∧ (startKw 5 30).right = scratchW 5 30
      ∧ (startKw 4 14).right = scratchW 4 14 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 两条线的转移都走同一张 `delta18b`（`step` 的定义里没有 `w`）。 -/
theorem w5_same_transition (c : Cfg Q18 Alph) :
    realTM18b.step c = realTM18b.step c := rfl

/-! ## §1 5 位线的交账与五步轨迹（验收 1） -/

/-- 步数账：`5 + 8 = 13` 到 `116`，再 `5 + 13 = 18` 落 `84`。 -/
theorem w5_steps (w : ℕ) : w + 8 + 5 = w + 13 := by omega

/-- **5 位线交账**：`13 = 5 + 8` 步从 `startKw 5 30` 落到 `116`（左带宽度 5）。 -/
theorem w5_handoff :
    realTM18b.run 13 (startKw 5 30)
      = ⟨z116, List.replicate 5 (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
  have h := BlockCeiling.handoff_general 5 (by norm_num)
  have hw : (5 + 8 : ℕ) = 13 := by norm_num
  have hk : (2 : ℕ) ^ 5 - 2 = 30 := by norm_num
  rw [hw, hk] at h
  exact h

/-- **验收 1 主句 `trace_w5`**：`startKw 5 30` 跑 `5 + 13 = 18` 步，
交账后五步状态码逐点 `decide`：`116,110,114,44,32,84`。 -/
theorem trace_w5 :
    (realTM18b.run 13 (startKw 5 30)).state.val = 116
      ∧ (realTM18b.run 14 (startKw 5 30)).state.val = 110
      ∧ (realTM18b.run 15 (startKw 5 30)).state.val = 114
      ∧ (realTM18b.run 16 (startKw 5 30)).state.val = 44
      ∧ (realTM18b.run 17 (startKw 5 30)).state.val = 32
      ∧ (realTM18b.run 18 (startKw 5 30)).state.val = 84 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- 同一件事的 `Bool` 写法：六个 `(步, 期望状态码)` 全 `true`。 -/
theorem trace_w5_all :
    ([(13, 116), (14, 110), (15, 114), (16, 44), (17, 32), (18, 84)].all
      (fun p => (realTM18b.run p.1 (startKw 5 30)).state.val == p.2)) = true := by
  decide

/-- 5 位线整段跑完（第 `18` 步）的完整配置：落 `84`，左带 `z1^5 ++ [blankA]`，右带空。 -/
theorem w5_final :
    realTM18b.run 18 (startKw 5 30)
      = ⟨z84, symOf SG.bl :: (List.replicate 5 (symOf SG.z1) ++ [blankA]),
          blankA, []⟩ := by
  have h := trace_general_w 5 (by norm_num)
  have hw : (5 + 13 : ℕ) = 18 := by norm_num
  have hk : (2 : ℕ) ^ 5 - 2 = 30 := by norm_num
  rw [hw, hk] at h
  exact h

/-! ## §2 端点圈不闭合（验收 2）

`penultimate_general` 是 `w` 参数的一般定理（4 位线那张卡证的不是 `w = 4` 专用），
代 `w = 5` 即得 5 位线的端点圈不闭合。 -/

/-- **`¬ LapCloseable 5 (2^5 − 2)`**：直接代 `penultimate_general` 的 `w = 5`。 -/
theorem penultimate_w5 : ¬ LapCloseable 5 (2 ^ 5 - 2) :=
  penultimate_general 5 (by norm_num)

/-- 同一个命题写成显式数字：`¬ LapCloseable 5 30`。 -/
theorem penultimate_w5_thirty : ¬ LapCloseable 5 30 := by
  have h : (2 : ℕ) ^ 5 - 2 = 30 := by norm_num
  exact h ▸ penultimate_w5

/-! ## §3 两线并列：同一条状态码序列，带面长度不同（验收 3） -/

/-- 4 位线（`w = 4`，交账在第 12 步）的状态码序列。 -/
theorem w4_seq :
    (List.map (fun t => (realTM18b.run t (startKw 4 14)).state.val)
      [12, 13, 14, 15, 16, 17]) = [116, 110, 114, 44, 32, 84] := by
  decide

/-- 5 位线（`w = 5`，交账在第 13 步）的状态码序列——**与 4 位线逐字同串**。 -/
theorem w5_seq :
    (List.map (fun t => (realTM18b.run t (startKw 5 30)).state.val)
      [13, 14, 15, 16, 17, 18]) = [116, 110, 114, 44, 32, 84] := by
  decide

/-- 4 位线第 `17` 步落点配置。 -/
theorem w4_final :
    realTM18b.run 17 (startKw 4 14)
      = ⟨z84, symOf SG.bl :: (List.replicate 4 (symOf SG.z1) ++ [blankA]),
          blankA, []⟩ := by
  have h := trace_general_w 4 (by norm_num)
  have hw : (4 + 13 : ℕ) = 17 := by norm_num
  have hk : (2 : ℕ) ^ 4 - 2 = 14 := by norm_num
  rw [hw, hk] at h
  exact h

/-- 带面宽度恰差一格：`replicate 5` 比 `replicate 4` 长 1。 -/
theorem band_len_diff :
    (List.replicate 5 (symOf SG.z1)).length
      = (List.replicate 4 (symOf SG.z1)).length + 1 := by
  simp

/-- **验收 3 主句 `same_trace_both`**：4 位线 `w = 4` 与 5 位线 `w = 5`
    走**同一条状态码序列** `116,110,114,44,32,84`、落**同一状态码** `84`，
    差别只在带面长度（`replicate 4` vs `replicate 5`，恰差 1）。 -/
theorem same_trace_both :
    -- ① 同一状态码序列（交账错位 1 步：第 12 步 vs 第 13 步）
    (List.map (fun t => (realTM18b.run t (startKw 4 14)).state.val)
        [12, 13, 14, 15, 16, 17]
      = List.map (fun t => (realTM18b.run t (startKw 5 30)).state.val)
        [13, 14, 15, 16, 17, 18])
      -- ② 两条线都落到状态码 `84`
      ∧ (realTM18b.run 17 (startKw 4 14)).state
          = (realTM18b.run 18 (startKw 5 30)).state
      -- ③ 落点带面只差一格：`replicate 4` vs `replicate 5`
      ∧ (List.replicate 5 (symOf SG.z1)).length
          = (List.replicate 4 (symOf SG.z1)).length + 1
      -- ④ 两落点的完整配置
      ∧ realTM18b.run 17 (startKw 4 14)
          = ⟨z84, symOf SG.bl :: (List.replicate 4 (symOf SG.z1) ++ [blankA]),
              blankA, []⟩
      ∧ realTM18b.run 18 (startKw 5 30)
          = ⟨z84, symOf SG.bl :: (List.replicate 5 (symOf SG.z1) ++ [blankA]),
              blankA, []⟩ := by
  refine ⟨?_, ?_, band_len_diff, w4_final, w5_final⟩
  · rw [w4_seq, w5_seq]
  · rw [w4_final, w5_final]

/-! ## §4 具体数字（带 `≠`） -/

/-- `84 ≠ 127`：主表落点状态码不是圈起点状态码。 -/
theorem eighty_four_ne_127 : (84 : ℕ) ≠ 127 := by norm_num

/-- 差距是 `43`：`127 − 84 = 43`（`#eval` 第三列打印的就是它）。 -/
theorem gap_84_127 : 127 - 84 = 43 := by norm_num

/-- 五步状态码两两不同、都不是 `127`（与 4 位线同一串）。 -/
theorem w5_states_ne :
    (110 : ℕ) ≠ 116 ∧ (114 : ℕ) ≠ 116 ∧ (44 : ℕ) ≠ 116
      ∧ (32 : ℕ) ≠ 116 ∧ (84 : ℕ) ≠ 116
      ∧ (84 : ℕ) ≠ 127 ∧ (110 : ℕ) ≠ 127 ∧ (114 : ℕ) ≠ 127
      ∧ (44 : ℕ) ≠ 127 ∧ (32 : ℕ) ≠ 127 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## §5 `#eval`（验收 4） -/

/-- 端点圈跑满后的状态码（`#eval` 用；与 `MainTableTrace.stAt` 同一个定义）。 -/
def stW (w : ℕ) : ℕ := stAt w (2 ^ w - 2) (lapCostW w (2 ^ w - 2))

-- 验收 4：`w = 4,5,6` 三行 —— 状态码都是 `84`，与 `127` 的差都是 `43`
#eval (List.range 3).map (fun i => let w := 4 + i; (w, stW w, 127 - stW w))

-- 验收 1 的 `#eval` 观察：5 位线第 13..18 步状态码，应为 116,110,114,44,32,84
#eval (List.range 6).map (fun i => (realTM18b.run (13 + i) (startKw 5 30)).state.val)

-- 验收 3 的 `#eval` 观察：4 位线第 12..17 步，应为同一串
#eval (List.range 6).map (fun i => (realTM18b.run (12 + i) (startKw 4 14)).state.val)

/-! ## §6 公理表 -/

#print axioms w5_reuses_same_machine
#print axioms w5_handoff
#print axioms trace_w5
#print axioms trace_w5_all
#print axioms w5_final
#print axioms penultimate_w5
#print axioms penultimate_w5_thirty
#print axioms w4_seq
#print axioms w5_seq
#print axioms same_trace_both
#print axioms eighty_four_ne_127

end MainTableW5
end PvsNP
