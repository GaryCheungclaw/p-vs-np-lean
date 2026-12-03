/-
# L13l · 枚举计数器：给帧加一个 `w` 字段（布局 + 读写规格）

本文件**只新建**，不改任何已有文件；不动机器、不加相、不改 `δ`。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 为什么要有这张卡

L13g 的 `second_lap_not_enc13` 如实报了死结：帧里只有 `c`（深度）字段，
**没有枚举进度**，所以「还有下一个中点吗」没法判，只能无条件回圈（会死循环）。
本卡只做前置件：给帧加一个 `w` 字段的**布局与读写规格**，不动机器。

## 结果（先说结论）

1. **字段**：`wField w k` 与 `cField w k` 逐字同构（`wField_eq_cField`），长度 `w`。
2. **布局**：新帧 `md :: l段 ++ r段 ++ c段 ++ w段`，`w` 段起点 = `c` 段起点 + `W n`
   = `1 + 3·W n`（`frameW_offset_rel` / `frameW_offset`）。
3. **读写**：`frameW` 在 `1 + 3·W n` 处取 `w` 格解码；`frameW_read`（`k < 2^w`）、
   `frameW_zero` 均成立。
4. **空间账（❌ 这里是坏消息）**：每帧多 `W n` 格 ⇒ 每层多 `W n` 位，总账从
   `(k+1)·3W` 变成 `(k+1)·4W`。仅凭 `k+1 ≤ W n` **不够**（`n=4`：64 > 52 = budget）；
   须 `4(k+1) ≤ 3·W n + 1` 才落回 `spaceBudget`。差额恰为 `(k+1)·W n`。

## 数字

`(wField 4 5).length = 4`；`frameW … (wField 4 5) 4 = some 5`；**4 ≠ 5**、**5 ≠ 0**。
-/

import PvsNP.SavitchLapLoop
import PvsNP.SavitchCounterAudit
import PvsNP.SavitchFrameDepth
import PvsNP.SavitchSpecSpace

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchWField

open SavitchStackTM SavitchRealTM SavitchCounterAudit SavitchFrameDepth SavitchSpecSpace
  SavitchGapBridge2

/-! ## §1 字段：`wField`（与 `cField` 同构的独立名字） -/

/-- 枚举进度字段的 `w` 格编码：递归写法与 `cField` 逐字相同（`i` 从 0 起，低位在前）。 -/
def wField : ℕ → ℕ → List SG
  | 0, _ => []
  | w + 1, k => bitAt k 0 :: wField w (k / 2)

theorem wField_zero (k : ℕ) : wField 0 k = [] := rfl

theorem wField_succ (w k : ℕ) : wField (w + 1) k = bitAt k 0 :: wField w (k / 2) := rfl

/-- **同构**：`wField` 就是 `cField`（避免与已有名字冲突，故新起一名）。 -/
theorem wField_eq_cField (w k : ℕ) : wField w k = cField w k := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
      rw [wField_succ, cField_succ, ih]

theorem wField_zero_zero : wField 0 0 = [] := rfl

/-- **验收 3（长度）**：`w` 位字段恰 `w` 格。 -/
theorem wField_len (w k : ℕ) : (wField w k).length = w := by
  rw [wField_eq_cField]
  exact cField_length w k

/-- 解码：`w` 位读回来就是 `k`（`k < 2^w`），直接搬运 `decVal_cField`。 -/
theorem decVal_wField (w k : ℕ) (hk : k < 2 ^ w) :
    decVal ((wField w k).map symOf) = some k := by
  rw [wField_eq_cField]
  exact decVal_cField w k hk

/-! ## §2 布局：新帧 `md :: l ++ r ++ c ++ w`，`w` 段在 `1 + 3·W n` -/

/-- 新帧：在第 4 段（`c` 之后）再放一个 `W n` 格的 `w` 字段。 -/
def frameWithW (n l r c e : ℕ) : List SG :=
  SG.md :: (encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c ++ encVal (W n) e)

/-- 新帧宽：`4·W n + 1`（旧帧 `3·W n + 1` 再多一整段）。 -/
theorem frameWithW_len (n l r c e : ℕ) :
    (frameWithW n l r c e).length = 4 * W n + 1 := by
  simp [frameWithW, encVal_length]
  omega

/-- **`w` 段起点 = `c` 段起点（`1 + 2·W n`）+ `W n`**。 -/
theorem frameW_offset_rel (n : ℕ) : 1 + 3 * W n = (1 + 2 * W n) + W n := by omega

/-- **验收 1（偏移）**：从新帧偏移 `1 + 3·W n` 起，恰好是 `w` 段。 -/
theorem frameW_offset (n l r c e : ℕ) :
    (frameWithW n l r c e).drop (1 + 3 * W n) = encVal (W n) e := by
  have h1 : (frameWithW n l r c e).drop (1 + 3 * W n)
      = List.drop (3 * W n)
          (encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c ++ encVal (W n) e) := by
    simp only [frameWithW]
    rw [show 1 + 3 * W n = 3 * W n + 1 by omega, List.drop_succ_cons]
  rw [h1]
  have hcat : encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c ++ encVal (W n) e
      = ((encVal (W n) l ++ encVal (W n) r) ++ encVal (W n) c) ++ encVal (W n) e := by
    simp [List.append_assoc]
  rw [hcat]
  have hl2 : ((encVal (W n) l ++ encVal (W n) r) ++ encVal (W n) c).length = 3 * W n := by
    simp [encVal_length]
    omega
  rw [← hl2, List.drop_append_length]

/-- 同一件的「c 段起点 + W n」写法：与 `frameC_offset` 的偏移直接对接。 -/
theorem frameW_offset_from_c (n l r c e : ℕ) :
    (frameWithW n l r c e).drop ((1 + 2 * W n) + W n) = encVal (W n) e := by
  rw [← frameW_offset_rel]
  exact frameW_offset n l r c e

/-! ## §3 读写规格：`frameW` + 两条定理 -/

/-- **读 `w` 字段**：从偏移 `1 + 3·w` 取 `w` 格解码；越界 → `none`。 -/
def frameW (l : List Alph) (w : ℕ) : Option ℕ :=
  if (l.drop (1 + 3 * w)).length < w then none
  else decVal ((l.drop (1 + 3 * w)).take w)

/-- **验收 2a**：前缀长 `1 + 3·w` 时，读回 `some k`（`k < 2^w`）。 -/
theorem frameW_read (l rest : List Alph) (w k : ℕ) (hk : k < 2 ^ w)
    (hl : l.length = 1 + 3 * w) :
    frameW (l ++ (wField w k).map symOf ++ rest) w = some k := by
  unfold frameW
  have hdrop : (l ++ (wField w k).map symOf ++ rest).drop (1 + 3 * w)
      = (wField w k).map symOf ++ rest := by
    rw [List.append_assoc, ← hl, List.drop_append_length]
  have hcond : ¬ ((wField w k).map symOf ++ rest).length < w := by
    have hw : ((wField w k).map symOf ++ rest).length = w + rest.length := by
      simp [wField_len]
    omega
  have htake : ((wField w k).map symOf ++ rest).take w = (wField w k).map symOf := by
    simp [wField_len]
  rw [hdrop, ite_eq_right hcond, htake, decVal_wField w k hk]

/-- **验收 2b**：`k = 0` 的读数（`0 < 2^w` 免费）。 -/
theorem frameW_zero (l rest : List Alph) (w : ℕ) (hl : l.length = 1 + 3 * w) :
    frameW (l ++ (wField w 0).map symOf ++ rest) w = some 0 :=
  frameW_read l rest w 0 (Nat.two_pow_pos w) hl

/-- 前缀不足 `1 + 3·w` 格时读不到：`none`（越界安全）。 -/
theorem frameW_short (l : List Alph) (w : ℕ) (hw : 0 < w) (hl : l.length < 1 + 3 * w) :
    frameW l w = none := by
  unfold frameW
  have hcond : (l.drop (1 + 3 * w)).length < w := by
    rw [List.length_drop]
    omega
  rw [ite_eq_left hcond]

/-! ## §4 空间账：每帧多 `W n` 格，差额 `(k+1)·W n` -/

/-- 加字段后的规格表空间：`(k+1)` 层 × 每层 `3W + W = 4W` 位。 -/
def wFrameSpace (n k : ℕ) : ℕ := (k + 1) * (4 * W n)

/-- 拆解：`wFrameSpace = specSpace + (k+1)·W n`（即差额就是多出来的那一字段）。 -/
theorem wFrameSpace_eq (n k : ℕ) :
    wFrameSpace n k = specSpace n k + (k + 1) * W n := by
  unfold wFrameSpace specSpace
  ring

/-- **引用 `SavitchSpecSpace` 的不等式（不重证）**：深度 `k+1 ≤ W n` 时，
    新总账 ≤ 原预算 + 差额 `(k+1)·W n`。 -/
theorem wFrameSpace_le_budget_add (n k : ℕ) (hk : k + 1 ≤ W n) :
    wFrameSpace n k ≤ spaceBudget n + (k + 1) * W n := by
  rw [wFrameSpace_eq]
  have h := specSpace_le_budget n k hk
  omega

/-- **可行性判据**：补上差额（即 `4(k+1) ≤ 3·W n + 1`）后才落回原预算。 -/
theorem wFrameSpace_le_budget (n k : ℕ) (hk : 4 * (k + 1) ≤ 3 * W n + 1) :
    wFrameSpace n k ≤ spaceBudget n := by
  unfold wFrameSpace spaceBudget
  calc (k + 1) * (4 * W n) = 4 * (k + 1) * W n := by ring
    _ ≤ (3 * W n + 1) * W n := Nat.mul_le_mul_right _ hk
    _ = W n * (3 * W n + 1) := Nat.mul_comm _ _

/-- **❌ 坏消息（实测）**：`n = 4`（`W = 4`）满深 `k = 3` 时，仅 `k+1 ≤ W n`
    不够：`4·16 = 64 > 52 = spaceBudget 4`。 -/
theorem wFrameSpace_gt_budget_4 : spaceBudget 4 < wFrameSpace 4 3 := by decide

/-- 同一件的否定形：`n = 4, k = 3` 上新账超预算。 -/
theorem wFrameSpace_not_le_budget_4 : ¬ (wFrameSpace 4 3 ≤ spaceBudget 4) := by
  have := wFrameSpace_gt_budget_4
  omega

/-- 正例：`n = 1000`（`W = 11`）、深度 2（`k = 1`）时 `2·44 = 88 ≤ 374`，可行。 -/
theorem wFrameSpace_1000_k1 : wFrameSpace 1000 1 = 88 := by decide

theorem wFrameSpace_1000_k1_le : wFrameSpace 1000 1 ≤ spaceBudget 1000 := by
  rw [wFrameSpace_1000_k1, spaceBudget_1000]
  norm_num

/-! ## §5 数字（`#eval` + 定理） -/

/-- `w = 4` 的新帧前缀：`md` + `l`/`r`/`c` 各 4 格 = 13 格（`1 + 3·4`）。 -/
def frame4Prefix3 : List Alph := List.replicate 13 blankA

#eval (wField 4 5).length
#eval frameW (frame4Prefix3 ++ (wField 4 5).map symOf) 4
#eval frameW (frame4Prefix3 ++ (wField 4 0).map symOf) 4

/-- `(wField 4 5).length = 4`。 -/
theorem wField_len_four : (wField 4 5).length = 4 := by decide

/-- 读 `k = 5`：`some 5`。 -/
theorem frameW_five :
    frameW (frame4Prefix3 ++ (wField 4 5).map symOf) 4 = some 5 := by decide

/-- 读 `k = 0`：`some 0`。 -/
theorem frameW_zero_num :
    frameW (frame4Prefix3 ++ (wField 4 0).map symOf) 4 = some 0 := by decide

/-- 两个读数可分：`some 5 ≠ some 0`（枚举进度真读得出来）。 -/
theorem frameW_five_ne_zero :
    frameW (frame4Prefix3 ++ (wField 4 5).map symOf) 4
      ≠ frameW (frame4Prefix3 ++ (wField 4 0).map symOf) 4 := by
  rw [frameW_five, frameW_zero_num]
  exact fun h => (by decide : (5 : ℕ) ≠ 0) (Option.some_inj.mp h)

/-- **`4 ≠ 5`**（宽度 ≠ 字段值）。 -/
theorem four_ne_five_num : (4 : ℕ) ≠ 5 := by decide

/-- **`5 ≠ 0`**。 -/
theorem five_ne_zero_num : (5 : ℕ) ≠ 0 := by decide

/-- 字段内容确实随 `k` 变：`wField 4 4 ≠ wField 4 5`。 -/
theorem wField_four_five_ne : wField 4 4 ≠ wField 4 5 := by decide

/-! ## §6 公理表 -/

#print axioms wField_eq_cField
#print axioms wField_len
#print axioms decVal_wField
#print axioms frameWithW_len
#print axioms frameW_offset
#print axioms frameW_offset_from_c
#print axioms frameW_read
#print axioms frameW_zero
#print axioms frameW_short
#print axioms wFrameSpace_eq
#print axioms wFrameSpace_le_budget_add
#print axioms wFrameSpace_le_budget
#print axioms wFrameSpace_gt_budget_4
#print axioms wFrameSpace_not_le_budget_4
#print axioms wFrameSpace_1000_k1_le
#print axioms wField_len_four
#print axioms frameW_five
#print axioms frameW_zero_num
#print axioms frameW_five_ne_zero
#print axioms four_ne_five_num
#print axioms five_ne_zero_num
#print axioms wField_four_five_ne

end SavitchWField
end PvsNP
