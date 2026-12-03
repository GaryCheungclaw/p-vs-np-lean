/-
# L13n · `w` 字段的空间修补：不进帧，住 `scratch`

本文件**只新建**，不改任何已有文件；不动机器、不加相、不改 `δ`。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 为什么换载体

L13l 把枚举进度 `w` 塞进帧当第 4 段：帧宽 `3W+1 → 4W+1`，空间账
`(k+1)·3W → (k+1)·4W`，`n=4,k=3` 时 `64 > 52 = spaceBudget 4`，预算撑不住。
本卡给替代方案：**`w` 不进帧**，改为住 `scratch`（L11s 已裁定 `scratch` 是草稿/暂存段，
不是深度桶；深度优先下每层一份，天然复用）。于是帧大小不变，空间账回到 `(k+1)·3W`。

## 结果（先说结论）

1. **载体**：`scratchW w k = (wField w k).map symOf`，长度 `w`（`scratchW_len`）；
   从 `scratch` **偏移 0** 读回（`readScratchW`，`readScratchW_read`）。
2. **帧不变**：帧照 L13d 的公式 `md :: l 段 ++ r 段 ++ c 段`，长度 `3W+1`，
   与任何 `w` 值无关（`frame_unchanged`）；若硬把 `w` 塞进帧才多 `W n` 格
   （`frame_cost_of_adding_w`）。
3. **空间账回来了**：`(k+1)·(3W) ≤ spaceBudget n`（`space_ok_again`，由
   `specSpace_le_budget` 直接 `exact`，不重证）。
4. **代价与不变量（⚠️ 未证，是下一步 δ 级工作）**：`scratch` 必须随层保存 → 每层一份
   `W n` 位；但它本来就在每层草稿里，所以总格数不新增。必须成立的不变量：
   进圈体时 `scratch` 前 `W n` 格恰是 `w` 的编码（`ScratchHoldsW`，**仅陈述**）。
5. **数字**：`(scratchW 4 5).length = 4`、读回 `some 5`；`4 ≠ 5`；`64 ≠ 52`（旧方案确实超预算）。
-/

import PvsNP.SavitchWField
import PvsNP.SavitchSpecSpace

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchScratchW

open SavitchStackTM SavitchRealTM SavitchFrameDepth SavitchWField SavitchSpecSpace
  SavitchGapBridge2

/-! ## §1 载体：`w` 住 `scratch`（偏移 0），不在帧里 -/

/-- `scratch` 上的 `w` 草稿：`wField` 逐格的带面写法。 -/
def scratchW (w k : ℕ) : List Alph := (wField w k).map symOf

/-- 从 `scratch` **开头**读 `w` 位（偏移 0；帧内偏移那套在这里不适用）。 -/
def readScratchW (s : List Alph) (w : ℕ) : Option ℕ :=
  if s.length < w then none else decVal (s.take w)

/-- **验收 1（长度）**：草稿恰 `w` 格。 -/
theorem scratchW_len (w k : ℕ) : (scratchW w k).length = w := by
  simp [scratchW, wField_len]

/-- **验收 2（读回）**：先放 `scratchW w k`，读回 `some k`（`k < 2^w`）。 -/
theorem readScratchW_read (rest : List Alph) (w k : ℕ) (hk : k < 2 ^ w) :
    readScratchW (scratchW w k ++ rest) w = some k := by
  unfold readScratchW
  have hcond : ¬ (scratchW w k ++ rest).length < w := by
    have h : (scratchW w k ++ rest).length = w + rest.length := by
      simp [scratchW_len]
    omega
  have htake : (scratchW w k ++ rest).take w = scratchW w k := by
    simp [scratchW_len]
  rw [ite_eq_right hcond, htake]
  exact decVal_wField w k hk

/-- `k = 0` 的读数（`0 < 2^w` 免费）。 -/
theorem readScratchW_zero (rest : List Alph) (w : ℕ) :
    readScratchW (scratchW w 0 ++ rest) w = some 0 :=
  readScratchW_read rest w 0 (Nat.two_pow_pos w)

/-- 草稿太短读不到：`none`（越界安全）。 -/
theorem readScratchW_short (s : List Alph) (w : ℕ) (h : s.length < w) :
    readScratchW s w = none := by
  unfold readScratchW
  rw [ite_eq_left h]

/-! ## §2 帧不变：`w` 不进帧，帧长仍是 `3W+1` -/

/-- L13d 口径的帧（三段式）：`md :: l 段 ++ r 段 ++ c 段`，**没有** `w` 段。 -/
def frameNoW (n l r c : ℕ) : List SG :=
  SG.md :: (encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c)

/-- **验收 3（帧长）**：`3·W n + 1`，公式里根本没有 `w`。 -/
theorem frame_unchanged (n l r c : ℕ) : (frameNoW n l r c).length = 3 * W n + 1 := by
  simp [frameNoW, encVal_length]
  omega

/-- **代价对照**：若硬把 `w` 塞进帧（L13l 的 `frameWithW`），帧恰好多 `W n` 格。
    这就是 L13l 空间账变坏的来源，也是本卡换载体的理由。 -/
theorem frame_cost_of_adding_w (n l r c e : ℕ) :
    (frameWithW n l r c e).length = (frameNoW n l r c).length + W n := by
  rw [frame_unchanged, frameWithW_len]
  omega

/-! ## §3 空间账：回到 `(k+1)·3W ≤ spaceBudget` -/

/-- **验收 4（空间账回来）**：`(k+1)·3W ≤ spaceBudget n`，直接引用
    `SavitchSpecSpace.specSpace_le_budget`（`specSpace` 就是左边这个式子），**不重证**。 -/
theorem space_ok_again (n k : ℕ) (hk : k + 1 ≤ W n) :
    (k + 1) * (3 * W n) ≤ spaceBudget n :=
  specSpace_le_budget n k hk

/-! ## §4 代价 + 不变量（⚠️ 仅陈述，未证） -/

/-- **必须成立的不变量（⚠️ 未证，是下一步 δ 级的工作）**：
    进圈体时，`scratch` 的前 `W n` 格恰是枚举进度 `w` 的草稿编码。
    这里是**陈述**，不是定理；本卡不证它（要证得先有「进圈体」的 δ 级定义与保持性）。 -/
def ScratchHoldsW (n : ℕ) (sc : List Alph) (w : ℕ) : Prop :=
  sc.take (W n) = scratchW (W n) w

/-- 条件桥（**不是**在证不变量）：**若**不变量成立且 `w < 2^(W n)`，
    则从 `scratch` 读回的就是 `some w`。不变量本身仍未证。 -/
theorem readScratchW_of_invariant (n : ℕ) (sc : List Alph) (w : ℕ)
    (h : ScratchHoldsW n sc w) (hw : w < 2 ^ W n) :
    readScratchW sc (W n) = some w := by
  unfold readScratchW
  have hlen : min (W n) sc.length = W n := by
    have := congrArg List.length h
    simpa [scratchW, wField_len, List.length_take] using this
  have hle : W n ≤ sc.length := le_of_eq_of_le hlen.symm (Nat.min_le_right _ _)
  have hcond : ¬ sc.length < W n := by omega
  rw [ite_eq_right hcond, h]
  exact decVal_wField (W n) w hw

/-! ## §5 数字（`#eval` + 定理） -/

#eval (scratchW 4 5).length
#eval readScratchW (scratchW 4 5) 4
#eval (frameNoW 4 0 0 0).length
#eval (frameWithW 4 0 0 0 0).length

/-- **`(scratchW 4 5).length = 4`**。 -/
theorem scratchW_len_four : (scratchW 4 5).length = 4 := by decide

/-- 读回 `some 5`。 -/
theorem readScratchW_five : readScratchW (scratchW 4 5) 4 = some 5 := by decide

/-- 读 `k = 0`：`some 0`。 -/
theorem readScratchW_five_zero : readScratchW (scratchW 4 0) 4 = some 0 := by decide

/-- 两个读数可分：`5 ≠ 0`。 -/
theorem readScratchW_five_ne_zero :
    readScratchW (scratchW 4 5) 4 ≠ readScratchW (scratchW 4 0) 4 := by
  rw [readScratchW_five, readScratchW_five_zero]
  exact fun h => (by decide : (5 : ℕ) ≠ 0) (Option.some_inj.mp h)

/-- **`4 ≠ 5`**（宽度 ≠ 字段值）。 -/
theorem four_ne_five_scratch : (4 : ℕ) ≠ 5 := by decide

/-- 旧方案实测：`n=4,k=3` 时 `4·(4·W 4) = 64`。 -/
theorem old_space_64 : wFrameSpace 4 3 = 64 := by decide

/-- 预算实测：`spaceBudget 4 = 52`。 -/
theorem budget_4_52 : spaceBudget 4 = 52 := by decide

/-- 旧方案确实超预算：`52 < 64`（引用 L13l）。 -/
theorem old_plan_over_budget : spaceBudget 4 < wFrameSpace 4 3 := wFrameSpace_gt_budget_4

/-- **`64 ≠ 52`**。 -/
theorem sixtyfour_ne_fiftytwo : (64 : ℕ) ≠ 52 := by decide

/-- 新方案在 `n=4,k=3`：`(3+1)·(3·4) = 48 ≤ 52`（账回来了）。 -/
theorem new_space_4_3 : (3 + 1) * (3 * W 4) = 48 := by decide

theorem new_space_4_3_le : (3 + 1) * (3 * W 4) ≤ spaceBudget 4 := by
  rw [new_space_4_3, budget_4_52]
  norm_num

/-- 帧对比：`13 ≠ 17`（不进帧 vs 进帧，`n=4`）。 -/
theorem frame_13_ne_17 : (13 : ℕ) ≠ 17 := by decide

theorem frame_noW_13 : (frameNoW 4 0 0 0).length = 13 := by decide

theorem frame_withW_17 : (frameWithW 4 0 0 0 0).length = 17 := by decide

/-! ## §6 公理表 -/

#print axioms scratchW_len
#print axioms readScratchW_read
#print axioms readScratchW_zero
#print axioms readScratchW_short
#print axioms frame_unchanged
#print axioms frame_cost_of_adding_w
#print axioms space_ok_again
#print axioms readScratchW_of_invariant
#print axioms scratchW_len_four
#print axioms readScratchW_five
#print axioms readScratchW_five_zero
#print axioms readScratchW_five_ne_zero
#print axioms four_ne_five_scratch
#print axioms old_space_64
#print axioms budget_4_52
#print axioms old_plan_over_budget
#print axioms sixtyfour_ne_fiftytwo
#print axioms new_space_4_3
#print axioms new_space_4_3_le
#print axioms frame_13_ne_17
#print axioms frame_noW_13
#print axioms frame_withW_17

end SavitchScratchW
end PvsNP
