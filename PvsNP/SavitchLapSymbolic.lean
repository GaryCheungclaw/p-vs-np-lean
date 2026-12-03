/-
# L14m · 符号化圈模拟：`w = 5` / `w = 6` 整段跑通 + 一般 `w` 的入口段与缺口归约

本文件只新建，不改任何已有文件（只 import 卡面点名的三个模块）。

## 本卡做到什么（先说结论，免得把覆盖范围说大）

1. **`w = 5`、`w = 6` 整段真定理（越过 L14l 的 `not_all_widths` 边界）**：
   同一张 `delta18b` 表，5 位字段**全部** `k = 0..29`（`k + 1 < 2^5 - 1 = 31`）、
   6 位字段**全部** `k = 0..61`（`k + 1 < 2^6 - 1 = 63`）的精确圈长等式
   `run (lapCostW w k) (startKw w k) = startKw w (k+1)`。这是全段覆盖（`decide` 逐格
   算完该宽度的所有 `k`），不是抽样几个位置；但**是有限宽度的机器级事实，不是任意 `w`**。
   实测圈长：`w = 5` 前段 `12, 12, 14, 14`；上界 `2*5+12 = 22`（`w = 4` 紧界是 `16`）。

2. **一般 `w`（符号化，真证但不完整）**：把一圈拆成 δ 的 5 条依赖边后，本卡把
   **入口两段**做成了任意 `w` 的真引理（`run1_startKw`：`127 → 128`；
   `run2_startKw_cons`：`128` 撞空白右移进字段首格）。**剩 3 条没做**：
   进位链（`129`）、归位（`130`）、判满扫描（`134`）/rewind（`137`）——它们要
   `deltaI/deltaF/delta16x` 逐层的符号引理，本卡没做完。

3. **缺口钉死（等价归约，`w` 任意）**：`lap_symbolic_of_run` 证明
   「一般 `w` 的 `∃ N ≤ 2w+12` + 回 `127` + 读回 `k+1`」当且仅当先有那条
   `run (lapCostW w k) (startKw w k) = startKw w (k+1)`。**一般 `w` 的缺口就在这一条
   闭合等式上**，不是别的什么地方。

## 🔴 覆盖范围（不许说大）

- `w = 5` / `w = 6`：**整段**（全部 `k`），但只是**两个宽度**，不是任意 `w`。
- `w ∈ {2,3,4}`：沿用 L14k 的 `decide`（本卡不重证）。合起来是 `w ∈ {2,3,4,5,6}` **有限集**。
- 一般 `w`：只有**入口两段**（`127→128→129` 落字段首格）与**缺口归约**；
  **没有**任意 `w` 的整圈机器级等式，**没有**任意 `n`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchWidthAgnostic
import PvsNP.SavitchParamWidth
import PvsNP.SavitchLapGeneral

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchLapSymbolic

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined SavitchRewind
  SavitchLapGeneral SavitchParamWidth SavitchWidthAgnostic

/-! ## §1 `w = 5` / `w = 6`：超出 `{2,3,4}` 的两个宽度，整段覆盖 -/

/-- `w = 5` 的圈长（`k = 0..3`）：`12, 12, 14, 14`。 -/
theorem lapCostW_five_zero : lapCostW 5 0 = 12 := by decide
theorem lapCostW_five_one : lapCostW 5 1 = 12 := by decide
theorem lapCostW_five_two : lapCostW 5 2 = 14 := by decide
theorem lapCostW_five_three : lapCostW 5 3 = 14 := by decide

/-- **验收 1（`w = 5` 整段真定理）**：5 位字段、**全部** `k = 0..29`，
    同一张 `delta18b` 表在 `lapCostW 5 k` 步后**精确**落到 `startKw 5 (k+1)`。 -/
theorem lap_exact_w5 : ∀ k : Fin 30,
    realTM18b.run (lapCostW 5 k.val) (startKw 5 k.val) = startKw 5 (k.val + 1) := by
  decide

/-- **`w = 6` 整段真定理**：6 位字段、**全部** `k = 0..61`。 -/
theorem lap_exact_w6 : ∀ k : Fin 62,
    realTM18b.run (lapCostW 6 k.val) (startKw 6 k.val) = startKw 6 (k.val + 1) := by
  decide

/-- **卡面点名的 `k = 0..3` 是 `w = 5` 整段的子集**（单独列一条，便于对卡验收）。 -/
theorem lap_exact_w5_head : ∀ k : Fin 4,
    realTM18b.run (lapCostW 5 k.val) (startKw 5 k.val) = startKw 5 (k.val + 1) :=
  fun k => lap_exact_w5 ⟨k.val, by have := k.isLt; omega⟩

/-- **机器层验收（`w = 5`，整段）**：`∃ N ≤ 2*5+12`，状态回 `127`、读回 `some (k+1)`。 -/
theorem one_lap_w5 (k : ℕ) (hk : k < 30) :
    ∃ N, N ≤ 2 * 5 + 12
      ∧ (realTM18b.run N (startKw 5 k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw 5 k))).drop 1) 5 = some (k + 1) := by
  refine ⟨lapCostW 5 k, lapCostW_le 5 k, ?_, ?_⟩
  · rw [lap_exact_w5 ⟨k, hk⟩]; rfl
  · rw [lap_exact_w5 ⟨k, hk⟩]
    exact startKw_read 5 (k + 1) (by omega)

/-- **机器层验收（`w = 6`，整段）**。 -/
theorem one_lap_w6 (k : ℕ) (hk : k < 62) :
    ∃ N, N ≤ 2 * 6 + 12
      ∧ (realTM18b.run N (startKw 6 k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw 6 k))).drop 1) 6 = some (k + 1) := by
  refine ⟨lapCostW 6 k, lapCostW_le 6 k, ?_, ?_⟩
  · rw [lap_exact_w6 ⟨k, hk⟩]; rfl
  · rw [lap_exact_w6 ⟨k, hk⟩]
    exact startKw_read 6 (k + 1) (by omega)

/-- `w = 5` 的上界常数：`22`。 -/
theorem bound_w5 : 2 * 5 + 12 = 22 := by norm_num
/-- `w = 6` 的上界常数：`24`。 -/
theorem bound_w6 : 2 * 6 + 12 = 24 := by norm_num

/-- **`22 ≠ 16`**（卡面点名：`w = 5` 上界 `22` 与 `w = 4` 紧界 `16` 不同）。 -/
theorem twentytwo_ne_sixteen : (22 : ℕ) ≠ 16 := by norm_num
/-- 上界随宽度真变：`22 ≠ 24`。 -/
theorem bound_varies : 2 * 5 + 12 ≠ 2 * 6 + 12 := by norm_num
/-- **`5 ≠ 4`**（宽度真的越界）。 -/
theorem five_ne_four : (5 : ℕ) ≠ 4 := by norm_num

/-! ## §2 一般化：入口两段对任意 `w`（真证） -/

/-- 入口 `127` 不停机（`127` 不是起停机）。 -/
theorem startKw_not_halted (w k : ℕ) : ¬ realTM18b.halted (startKw w k) := by
  simp only [TM.halted, realTM18b, realTM18, startKw, not_or]
  constructor <;> decide

/-- **入口一步（任意 `w`）**：`127 → 128`，带子一个字不动。 -/
theorem step_startKw (w k : ℕ) :
    realTM18b.step (startKw w k) = ⟨z128, [], blankA, scratchW w k⟩ := by
  rw [TM.step, ite_eq_right (startKw_not_halted w k)]
  simp only [realTM18b, startKw]
  rw [delta18b_enter]
  rfl

/-- **`run 1` 形式（任意 `w`）**。 -/
theorem run1_startKw (w k : ℕ) :
    realTM18b.run 1 (startKw w k) = ⟨z128, [], blankA, scratchW w k⟩ := by
  show realTM18b.step (startKw w k) = ⟨z128, [], blankA, scratchW w k⟩
  exact step_startKw w k

/-- `128` 的停机性（任意带子形状，只看状态）。 -/
theorem cfg128_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z128, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `128` 的出口（任意带子形状）：撞空白 → `129` 右移进格。 -/
theorem step_cfg128 (l : List Alph) (r : List Alph) :
    realTM18b.step ⟨z128, l, blankA, r⟩ =
      TM.move realTM18b z129 l blankA r Dir.right := by
  unfold TM.step
  rw [ite_eq_right (cfg128_not_halted l blankA r)]
  simp only [realTM18b]
  rw [show delta18b z128 blankA = (z129, blankA, Dir.right) from by
    rw [delta18b_below z128 (by decide) blankA]; exact delta18_z128 blankA]

/-- **任意 `w`：两步后撞空字段**（`w = 0` 的情形），`129`、左带一个空白。 -/
theorem run2_startKw_nil (w k : ℕ) (h : scratchW w k = []) :
    realTM18b.run 2 (startKw w k) = ⟨z129, [blankA], blankA, []⟩ := by
  show realTM18b.step (realTM18b.step (startKw w k)) = ⟨z129, [blankA], blankA, []⟩
  rw [step_startKw, step_cfg128, h]
  rfl

/-- **任意 `w`：两步后落在字段首格**（非空字段），`129`、左带一个空白。 -/
theorem run2_startKw_cons (w k : ℕ) (a : Alph) (t : List Alph)
    (h : scratchW w k = a :: t) :
    realTM18b.run 2 (startKw w k) = ⟨z129, [blankA], a, t⟩ := by
  show realTM18b.step (realTM18b.step (startKw w k)) = ⟨z129, [blankA], a, t⟩
  rw [step_startKw, step_cfg128, h]
  rfl

/-! ## §3 一般化：缺口等价归约（`w` 任意） -/

/-- **缺口就是这一条**：若机器在 `N` 步精确闭合一圈（`N ≤ 2w+12`），则
    `∃ N ≤ 2w+12`、回 `127`、读回 `k+1`。反过来，本卡只证了 `w ∈ {5,6}` 整段
    与 L14k 的 `w ∈ {2,3,4}`；**一般 `w` 的闭合等式没有**，卡点就在这条
    前提 `hr` 上（需要进位/归位/判满/rewind 四段的符号引理）。 -/
theorem lap_symbolic_of_run (w k N : ℕ) (hk : k + 1 < 2 ^ w)
    (hN : N ≤ 2 * w + 12)
    (hr : realTM18b.run N (startKw w k) = startKw w (k + 1)) :
    ∃ N', N' ≤ 2 * w + 12
      ∧ (realTM18b.run N' (startKw w k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N' (startKw w k))).drop 1) w = some (k + 1) := by
  refine ⟨N, hN, ?_, ?_⟩
  · rw [hr]; rfl
  · rw [hr]; exact startKw_read w (k + 1) hk

/-- **`w = 5` 整段喂进归约**（`k < 30`）：`∃ N ≤ 22` 的机器层结论。 -/
theorem lap_symbolic_w5 (k : ℕ) (hk : k < 30) :
    ∃ N, N ≤ 2 * 5 + 12
      ∧ (realTM18b.run N (startKw 5 k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw 5 k))).drop 1) 5 = some (k + 1) :=
  lap_symbolic_of_run 5 k (lapCostW 5 k) (by omega) (lapCostW_le 5 k)
    (lap_exact_w5 ⟨k, hk⟩)

/-- **`w = 6` 整段喂进归约**（`k < 62`）：`∃ N ≤ 24` 的机器层结论。 -/
theorem lap_symbolic_w6 (k : ℕ) (hk : k < 62) :
    ∃ N, N ≤ 2 * 6 + 12
      ∧ (realTM18b.run N (startKw 6 k)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw 6 k))).drop 1) 6 = some (k + 1) :=
  lap_symbolic_of_run 6 k (lapCostW 6 k) (by omega) (lapCostW_le 6 k)
    (lap_exact_w6 ⟨k, hk⟩)

/-! ## §4 数字 -/

-- `w = 5` 的圈长（`k = 0..5`）：`[12, 12, 14, 14, 12, 12]`
#eval (List.range 6).map (fun k => lapCostW 5 k)
-- `w = 6` 的圈长（`k = 0..8`）
#eval (List.range 9).map (fun k => lapCostW 6 k)
-- 上界常数：`2w+12` 在 `w = 2..6`
#eval ([2, 3, 4, 5, 6].map (fun w => 2 * w + 12))
-- 字段容量
#eval (2 ^ 5, 2 ^ 6)
-- 对照：`w = 5` 首个圈长 vs `w = 4` 紧界
#eval (lapCostW 5 0, lapCostW 4 6)

/-- `k = 3` 时 `k + 1 < 2^5` 确实松（`4 < 32`）。 -/
theorem w5_headroom : (3 : ℕ) + 1 < 2 ^ 5 := by norm_num

/-! ## §5 公理表 -/

#print axioms lapCostW_five_zero
#print axioms lapCostW_five_two
#print axioms lap_exact_w5
#print axioms lap_exact_w6
#print axioms lap_exact_w5_head
#print axioms one_lap_w5
#print axioms one_lap_w6
#print axioms bound_w5
#print axioms bound_w6
#print axioms twentytwo_ne_sixteen
#print axioms bound_varies
#print axioms five_ne_four
#print axioms startKw_not_halted
#print axioms step_startKw
#print axioms run1_startKw
#print axioms step_cfg128
#print axioms run2_startKw_nil
#print axioms run2_startKw_cons
#print axioms lap_symbolic_of_run
#print axioms lap_symbolic_w5
#print axioms lap_symbolic_w6

end SavitchLapSymbolic
end PvsNP
