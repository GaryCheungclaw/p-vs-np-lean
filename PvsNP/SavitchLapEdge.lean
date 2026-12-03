/-
# L14u · 端点那一格：`k + 1 = 2^w - 1` 时的出口（`135 → 116`，不回 `127`）

本文件只新建，不改任何已有文件。

## 结论先说

`lap_closed` 的前提是 `k + 1 < 2^w - 1`。差的那一格就是 `k + 1 = 2^w - 1`
（字段 `0 1…1`，还差最后一位才全满）。此时判满扫描穿过全部 `w` 位 `z1` 撞空白，
`134 → 135 → 116`（`full_yes`），**不是** `136` rewind、不回 `127`。这是设计里的
第二条出口（交账方向），不是 bug。本文件把这条出口跑成可 `decide` 的实证。

- `w = 5`、`k = 30 = 2^5 - 2`：**`13` 步**落 `116`，右带清空（整个字段已被扫描搬到左带）。
- 两条出口：回 `127` 继续下一圈（`lap_closed` 那条）vs 去 `116` 交账（本卡这条），
  状态码 `127 ≠ 116`，是**两个不同**的目标状态。
- 步数对照：端点圈实测 `13`，`lapCostW 5 30 = 20`（闭式假设走 rewind 那条路），差 `7`。
- 带长：落 `116` 时右带 `0` 格，整带 `2 + w = 7` 格。卡面的 `1 + 4·W w`（`w=5` 时 `17`）
  是旧 `W ≡ 4` 编码的式子；本参数化字段只有 `w` 格，故 `7 ≠ 17`（如实报，不硬套）。
- 数字：`(#eval)` 端点步数 `13`、`lapCostW 5 30 = 20`；`(116:ℕ) ≠ 127`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchLapEdge

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
  SavitchCombined SavitchRewind SavitchLapGeneral SavitchParamWidth
  SavitchCarryFold SavitchRewindFold SavitchLapSymbolic SavitchLapClosed

/-! ## §1 `135 → 116` 那一步（第二条出口的门） -/

/-- `135` 不停机（只是判满的「是」门）。 -/
theorem cfg135_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z135, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- **`135` 一步出主表 `116`**（任何字母都走，原地）。 -/
theorem step_cfg135_to116 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z135, l, a, r⟩ = ⟨z116, l, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg135_not_halted l a r)]
  simp only [realTM18b]
  rw [delta18b_below z135 (by decide) a, delta18_z135]
  rfl

/-! ## §2 端点圈实测：`w = 5`、`k = 30 = 2^5 - 2`，`13` 步落 `116` -/

/-- 端点落点：`116`，左带 = 扫描搬过来的 `z1^5 ++ [blankA]`，头空白，右带空。 -/
def cfg116w5 : Cfg Q18 Alph :=
  ⟨z116, List.replicate 5 (symOf SG.z1) ++ [blankA], blankA, []⟩

/-- **端点整段（验收 1，`decide` 真跑）**：`13` 步从 `k = 30` 的圈起点落到 `116` 出口态。 -/
theorem lap_edge_w5_run :
    realTM18b.run 13 (startKw 5 30) = cfg116w5 := by
  decide

/-- 落点状态就是 `116`。 -/
theorem lap_edge_w5_state : (realTM18b.run 13 (startKw 5 30)).state = z116 := by
  rw [lap_edge_w5_run]; rfl

/-- **`13` 是最小步数**：`0..12` 步都没有到 `116`（不是「某一步恰好」）。 -/
theorem lap_edge_w5_min : ∀ n : Fin 13,
    (realTM18b.run n.val (startKw 5 30)).state.val ≠ 116 := by
  decide

/-- 落 `116` 时右带长度 = `0`（字段全被扫描搬到左带）。 -/
theorem lap_edge_w5_right_len : (realTM18b.run 13 (startKw 5 30)).right.length = 0 := by
  rw [lap_edge_w5_run]; rfl

/-- 落 `116` 时整带长度 = `2 + 5 = 7`（前导空白 + 5 位字段 + 当前空白）。 -/
theorem lap_edge_w5_tape_len :
    (tapeOf (realTM18b.run 13 (startKw 5 30))).length = 2 + 5 := by
  rw [lap_edge_w5_run]
  simp [cfg116w5, tapeOf, List.reverse_append]

/-- 卡面式 `1 + 4·W 5` 仍算作 `17`（旧 `W ≡ 4` 编码的带长）。 -/
theorem card_form_w5 : (1 + 4 * W 5 : ℕ) = 17 := by decide

/-- **带长如实报**：本参数化字段只有 `w` 格，端点带长 `7` **不等于**卡面的 `17`。 -/
theorem tape_len_ne_card :
    (tapeOf (realTM18b.run 13 (startKw 5 30))).length ≠ 1 + 4 * W 5 := by
  rw [lap_edge_w5_tape_len, card_form_w5]
  norm_num

/-- **验收 1**：`∃ N`，端点圈 `N` 步到 `116` 态，且右带/整带长度如实。 -/
theorem lap_edge :
    ∃ N, realTM18b.run N (startKw 5 30) = cfg116w5
      ∧ (realTM18b.run N (startKw 5 30)).state = z116
      ∧ (realTM18b.run N (startKw 5 30)).right.length = 0
      ∧ (tapeOf (realTM18b.run N (startKw 5 30))).length = 2 + 5 :=
  ⟨13, lap_edge_w5_run, lap_edge_w5_state, lap_edge_w5_right_len, lap_edge_w5_tape_len⟩

/-! ## §3 两条出口的对照 -/

/-- 「回 `127` 继续下一圈」的目标态（`k+1 = 31` 的圈起点）。 -/
def cfgLoopNext : Cfg Q18 Alph := startKw 5 31

/-- `116 ≠ 127`（两个出口的状态码不同）。 -/
theorem z116_ne_z127 : (z116 : Q18) ≠ z127 := by decide

/-- **验收 2（`w = 5`）**：端点实际落点 ≠ 回圈口 `127` 的下一圈起点。 -/
theorem exit_differs_w5 : realTM18b.run 13 (startKw 5 30) ≠ cfgLoopNext := by
  rw [lap_edge_w5_run]
  intro h
  have hq : (z116 : Q18) = z127 := by
    have := congrArg (fun c : Cfg Q18 Alph => c.state) h
    simpa [cfg116w5, cfgLoopNext, startKw] using this
  exact z116_ne_z127 hq

/-- **验收 2（任意 `w`，只看状态码）**：`116` 出口态 ≠ 任意 `w` 的 `127` 圈起点。 -/
theorem exit_differs (w : ℕ) (l : List Alph) (a : Alph) (r : List Alph) :
    (⟨z116, l, a, r⟩ : Cfg Q18 Alph) ≠ startKw w (2 ^ w - 1) := by
  intro h
  have hq : (z116 : Q18) = z127 := by
    have := congrArg (fun c : Cfg Q18 Alph => c.state) h
    simpa [startKw] using this
  exact z116_ne_z127 hq

/-! ## §4 步数对照 + 数字 -/

-- 端点圈实测最小步数 / 闭式圈长
#eval (List.range 40).find? (fun n => (realTM18b.run n (startKw 5 30)).state.val == 116)
#eval lapCostW 5 30
-- 端点各段（入口 2 + 进位 2 + 131→134 2 + 扫描 5 + 出 135 1 + 135→116 1）
#eval (2 + 2 + 2 + 5 + 1 + 1, lapCostW 5 30)

/-- `13 ≠ 20`（实测步数 ≠ 闭式圈长）。 -/
theorem thirteen_ne_twenty : (13 : ℕ) ≠ 20 := by norm_num

/-- 差项：`lapCostW 5 30 - 13 = 7`（闭式按 rewind 记 `t'+3`，端点改走一条 `135→116`）。 -/
theorem edge_gap_w5 : lapCostW 5 30 - 13 = 7 := by decide

/-- 端点各段之和 `= 13`（逐段核对，不是拍脑袋）。 -/
theorem edge_parts_w5 : 2 + 2 + 2 + 5 + 1 + 1 = 13 := by norm_num

/-- **`(116:ℕ) ≠ 127`**（卡面点名：交账口 ≠ 回圈口）。 -/
theorem hundred16_ne_127 : (116 : ℕ) ≠ 127 := by norm_num

/-- 差项写成 `w + 2`：`7 = 5 + 2`（端点比闭式少一段 rewind、多一个出门口）。 -/
theorem gap_eq_w_add_two : (7 : ℕ) = 5 + 2 := by norm_num

/-! ## §5 公理表 -/

#print axioms cfg135_not_halted
#print axioms step_cfg135_to116
#print axioms lap_edge_w5_run
#print axioms lap_edge_w5_state
#print axioms lap_edge_w5_min
#print axioms lap_edge_w5_right_len
#print axioms lap_edge_w5_tape_len
#print axioms card_form_w5
#print axioms tape_len_ne_card
#print axioms lap_edge
#print axioms z116_ne_z127
#print axioms exit_differs_w5
#print axioms exit_differs
#print axioms thirteen_ne_twenty
#print axioms edge_gap_w5
#print axioms edge_parts_w5
#print axioms hundred16_ne_127
#print axioms gap_eq_w_add_two

end SavitchLapEdge
end PvsNP
