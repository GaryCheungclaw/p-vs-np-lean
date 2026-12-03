/-
# L14l · δ 宽度无关：同一张 δ 跨宽度 + 跑程长度参数化

本文件只新建，不改任何已有文件（只 import 卡面点名的三个模块）。

## 本卡吃 L14k 的硬发现

L14k 逐符号核过 `delta18b`：**δ 的文本里 0 条边写死了 4**。宽度只体现在
「迭代次数/位置」：4 条自环（`129/130/134/137`）+ 1 条 `128` 入口守卫，其中恰 1 条
（`137 → 137` rewind）的迭代次数**就是**位宽 `w`（= 字段格数）。所以同一张 δ 表对
任意字段宽度都成立，`realTM18b` 只能配 `W n = 4` 纯粹是因为**跑程长度按 4 写的**。

本卡把它落成定理（`δ` 无宽度槽 + 跑程长度随 `w` 变），并如实写清覆盖边界。

## 🔴 覆盖范围（不许说大）

- **δ 层**：对**任意** `w` 成立（`deltaOf` 是常函数，`rfl`）。
- **跑程层**：符号式 `lapCostW w k` 对**任意** `w,k` 有上界；但「`lapCostW` 步后
  恰好闭合一圈」的**机器级等式只对 `w ∈ {2,3,4}` 用 `decide` 证过**（L14k），
  本卡把它拼成一条。**没有**「对任意宽度/任意 `n`」的机器级等式。
- **还差什么**（见 §3 末尾）：`n ≥ 7` 时 `W n = 5` 起，需要的是「对任意 `w` 的
  符号化圈模拟」（TM 组合引理），本卡没有；字段按 `n` 生成那半（`scratchW (W n) k`）
  已参数化，不差。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapGeneral
import PvsNP.SavitchCombined
import PvsNP.SavitchParamWidth

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchWidthAgnostic

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined SavitchRewind
  SavitchLapGeneral SavitchParamWidth

/-! ## §1 δ 没有宽度槽：同一张表跨所有宽度 -/

/-- 按宽度索引的 δ：`w` 只是个标签，δ 文本一个字都不改。 -/
def deltaOf (_w : ℕ) : Q18 → Alph → Q18 × Alph × Dir := delta18b

/-- **验收 1（首句）**：任意两个宽度给出**同一张** δ 表。 -/
theorem delta_ignores_width (w w' : ℕ) : deltaOf w = deltaOf w' := rfl

/-- 更直接：对每个 `w`，按宽度索引的 δ 就是 rewind 后的机器 δ。 -/
theorem delta_w_eq (w : ℕ) : deltaOf w = delta18b := rfl

/-- 逐点版本（不只比函数外延）：任意 `w`、任意 (状态, 字母) 的出口完全一致。 -/
theorem delta_apply_eq (w : ℕ) (s : Q18) (g : Alph) : deltaOf w s g = delta18b s g := rfl

/-- 常数形式：宽度轴上的 δ 完全塌成一点。 -/
theorem delta_constant_on_width : ∀ w : ℕ, deltaOf w = deltaOf 0 := fun _ => rfl

/-- 唯一「恰等于 `w`」的那条自环：rewind 的迭代次数 = 字段格数（`scratchW_len`）。 -/
def rewindSteps (w : ℕ) : ℕ := w

theorem rewindSteps_eq_field_len (w k : ℕ) : rewindSteps w = (scratchW w k).length := by
  rw [rewindSteps, scratchW_len]

/-- 依赖宽度的自环状态表（与 L14k 同一份，不重定义语义，只引用其计数）。 -/
theorem width_loop_four : widthLoopStates.length = 4 := width_loops_four

/-! ## §2 跑程长度参数化：`N` 随 `w` 变 -/

/-- **验收 2（参数化）**：圈长 `N` 既等于 `lapCostW w k`，又有 `≤ 2w+12` 的界。 -/
theorem lap_steps_param (w k : ℕ) :
    ∃ N, N = lapCostW w k ∧ N ≤ 2 * w + 12 :=
  ⟨lapCostW w k, rfl, lapCostW_le w k⟩

/-- 三档宽度的实测圈长（与 L14k 的 12 / 14 / 16 逐项一致）。 -/
theorem lapCostW_w2 : lapCostW 2 1 = 12 := by decide
theorem lapCostW_w3 : lapCostW 3 3 = 14 := by decide
theorem lapCostW_w4 : lapCostW 4 6 = 16 := by decide

/-- **`N` 真的随 `w` 变**：同一个 `k = 7`，2 位字段 14 步、3 位字段 16 步。 -/
theorem lapCostW_two_seven : lapCostW 2 7 = 14 := by decide
theorem lapCostW_three_seven : lapCostW 3 7 = 16 := by decide
theorem lapCostW_varies (k : ℕ) : lapCostW 2 7 ≠ lapCostW 3 7 := by
  rw [lapCostW_two_seven, lapCostW_three_seven]; decide

/-- **同一张 δ、按宽度换跑程长度，三档各自精确闭合一圈**（真拼 L14k 三条 `decide`）。 -/
theorem lap_exact_three_widths :
    (∀ k : Fin 2, realTM18b.run (lapCostW 2 k.val) (startKw 2 k.val)
        = startKw 2 (k.val + 1))
    ∧ (∀ k : Fin 6, realTM18b.run (lapCostW 3 k.val) (startKw 3 k.val)
        = startKw 3 (k.val + 1))
    ∧ (∀ k : Fin 14, realTM18b.run (lapCostW 4 k.val) (startKw 4 k.val)
        = startKw 4 (k.val + 1)) :=
  ⟨lap_exact_w2, lap_exact_w3, lap_exact_w4⟩

/-! ## §3 统一陈述 + 如实报的边界 -/

/-- **验收 3（统一）**：同一台机 `realTM18b`（同一张 δ），对 `n = 1..6`（`W n ∈ {2,3,4}`），
    按各自宽度 `W n` 的跑程长度 `≤ lapCostW (W n) k` 跑，单圈在 `127` 闭合并读回 `k+1`。 -/
theorem same_delta_covers_n1to6 (n k : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6)
    (hk : k + 1 < 2 ^ W n - 1) :
    ∃ N, N ≤ lapCostW (W n) k
      ∧ (realTM18b.run N (startKw (W n) k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw (W n) k))).drop 1) (W n)
          = some (k + 1) :=
  one_lap_n n k h1 h6 hk

/-- 边界：`n = 8` 就需要 5 位字段（`W 8 = 5`），本卡的宽度集合不再覆盖。 -/
theorem W_eight : W 8 = 5 := by decide

theorem W_eight_not_in_234 : ¬ (W 8 = 2 ∨ W 8 = 3 ∨ W 8 = 4) := by
  rw [W_eight]; decide

/-- **「所有宽度」是假的**：存在 `n`（`n = 8`）其宽度不在 `{2,3,4}`。
    所以本卡只覆盖有限个宽度（`n = 1..6` 的 `W n`），不是任意 `n`。 -/
theorem not_all_widths : ¬ (∀ n, W n = 2 ∨ W n = 3 ∨ W n = 4) :=
  fun h => W_eight_not_in_234 (h 8)

/-- 已参数化的那半：字段格数确实随 `w` 走（长度 = `w`，`readScratchW` 按 `w` 读）。 -/
theorem field_len_param (w k : ℕ) : (scratchW w k).length = w := scratchW_len w k

/-! ## §4 数字 -/

-- 三档宽度的圈长（`k = 0..7`）：2 位封顶 14，3/4 位到 16
#eval (List.range 8).map (fun k => lapCostW 2 k)
#eval (List.range 8).map (fun k => lapCostW 3 k)
#eval (List.range 8).map (fun k => lapCostW 4 k)
-- 上界常数 `2w+12` 在 `w = 2,3,4`
#eval ([2, 3, 4].map (fun w => 2 * w + 12))
-- `W 8`（本卡覆盖不到的第一个宽度）
#eval W 8

/-- **`4 ≠ 3`**（卡面点名；宽度轴真的不同）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- **`16 ≠ 14`**（卡面点名；3 位字段 16 步 vs 2 位封顶 14 步）。 -/
theorem sixteen_ne_fourteen : (16 : ℕ) ≠ 14 := by decide

/-- `12 ≠ 14`（圈长随进位链变，上界不是等号）。 -/
theorem twelve_ne_fourteen : (12 : ℕ) ≠ 14 := by decide

/-! ## §5 公理表 -/

#print axioms delta_ignores_width
#print axioms delta_w_eq
#print axioms delta_apply_eq
#print axioms delta_constant_on_width
#print axioms rewindSteps_eq_field_len
#print axioms width_loop_four
#print axioms lap_steps_param
#print axioms lapCostW_w2
#print axioms lapCostW_w3
#print axioms lapCostW_w4
#print axioms lapCostW_varies
#print axioms lap_exact_three_widths
#print axioms same_delta_covers_n1to6
#print axioms W_eight
#print axioms not_all_widths
#print axioms field_len_param
#print axioms four_ne_three
#print axioms sixteen_ne_fourteen
#print axioms twelve_ne_fourteen

end SavitchWidthAgnostic
end PvsNP
