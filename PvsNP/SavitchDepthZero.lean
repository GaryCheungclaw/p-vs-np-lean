/-
# L12p · 深度判据的前置件：`scanIsZero`（k=0 判定）规格 + 状态数记账

**结论（首句）**：机器缺的「深度用完」分支（L11o/L11r）只差一个前置件——**从帧里读出 `k`
的位并判是否全零**。本文件把这个判定函数定死并**全证**（无弱化）：
`scanIsZero (cField w k) = true ↔ k = 0`（在 `k < 2^w` 下），以及帧上的直接规格
`scanIsZero ((frame n l r c).drop (1 + 2·W n)) = true ↔ c = 0`。

本文件**只新建**，不改任何已有文件；**不动机器、不动 δ、不加相**。
零 `sorry` / `admit` / 新 `axiom`；公理只 `propext` / `Classical.choice` / `Quot.sound`（文末表）。

## 为什么是这两个字段

- 计数器就是帧的 `c` 字段：`W n = log₂ n + 2` 格，位于帧的第 `1 + 2·W n` 格起
  （`SavitchBandVerdict` 的带归属裁定 + `SavitchCounterAudit.frameC_offset`），
  低位在前、`z1`=1 / `z0`=0，与 `encVal` 逐字相同（`cField_eq_encVal`）。
- 所以「深度用完（k=0）」在编码层就一句话：**`c` 字段全 `z0`**。判定函数只需顺序扫这
  `W n` 格，撞 `z1` 即非零；`bl`/`md` 不在字段内，出现即判 false（保守、不会误报为零）。

## 状态数记账（**方案预估，不是已实现的机器**）

现有 `realTM13` 的 `stateCount13 = 27 * 4 = 108`（`SavitchBackMerge` §7 的 `27 * 4`）。
若在 `descend` **前面**加 2 相（① 判零 `scanIsZero` ② 按零/非零分叉），则相数 `27 + 2 = 29`，
状态数 `29 * 4 = 116`：**108 → 116**。本文件只做这个乘法，**没有任何相被真的接进 δ**。

## 数字

`#eval`：`scanIsZero (cField 4 0) = true`、`scanIsZero (cField 4 1) = false`
（全 1 的 `cField 4 15` 也 false）；账目 **116 ≠ 108**。
-/

import PvsNP.SavitchCounterAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthZero

open SavitchStackTM SavitchCounterAudit

/-! ## §1 判定函数：顺序扫，全 `z0` 才 true -/

/-- 扫一遍计数器字段：`z0` 继续；`[]` 到底 → true；任何非 `z0`（`z1`/`bl`/`md`）→ false。 -/
def scanIsZero : List SG → Bool
  | [] => true
  | SG.z0 :: t => scanIsZero t
  | _ => false

theorem scanIsZero_nil : scanIsZero [] = true := rfl

theorem scanIsZero_cons_z0 (t : List SG) : scanIsZero (SG.z0 :: t) = scanIsZero t := rfl

theorem scanIsZero_cons_z1 (t : List SG) : scanIsZero (SG.z1 :: t) = false := rfl

theorem scanIsZero_cons_md (t : List SG) : scanIsZero (SG.md :: t) = false := rfl

theorem scanIsZero_cons_bl (t : List SG) : scanIsZero (SG.bl :: t) = false := rfl

/-! ## §2 验收 1：`scanIsZero ∘ cField` 恰判 `k = 0`（全证，无弱化） -/

theorem scanIsZero_cField (w k : ℕ) (hk : k < 2 ^ w) :
    scanIsZero (cField w k) = true ↔ k = 0 := by
  induction w generalizing k with
  | zero =>
      have hk0 : k = 0 := by
        have h1 : 2 ^ 0 = 1 := rfl
        omega
      rw [hk0]
      simp [cField, scanIsZero]
  | succ w ih =>
      rw [cField_succ]
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · -- 最低位是 0：剥一位，k/2 仍落进 w 格
        have hb : bitAt k 0 = SG.z0 := by simp [bitAt_zero, he]
        have hk' : k / 2 < 2 ^ w := by
          have hp : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
          rw [hp] at hk
          omega
        rw [hb, scanIsZero_cons_z0, ih (k / 2) hk']
        constructor
        · intro h
          omega
        · intro h
          rw [h]
      · -- 最低位是 1：直接 false；同时 k ≠ 0
        have hb : bitAt k 0 = SG.z1 := by simp [bitAt_zero, ho]
        rw [hb, scanIsZero_cons_z1]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]

/-- 帧上的直接规格：把帧的 `c` 段（`drop (1 + 2·W n)`）整段喂给判定函数。 -/
theorem scanIsZero_frame_c (n l r c : ℕ) :
    scanIsZero ((frame n l r c).drop (1 + 2 * W n)) = scanIsZero (cField (W n) c) := by
  rw [frameC_offset, cField_eq_encVal]

/-- 「深度用完」判据（帧级）：`c` 段全 `z0` ⟺ 计数器 `c = 0`。 -/
theorem scanIsZero_frame_iff (n l r c : ℕ) (hc : c < 2 ^ W n) :
    scanIsZero ((frame n l r c).drop (1 + 2 * W n)) = true ↔ c = 0 := by
  rw [scanIsZero_frame_c, scanIsZero_cField (W n) c hc]

/-! ## §3 验收 2：状态数记账（**方案预估**，未实现） -/

/-- 相数账：现有 27 相，任意追加 `p` 相后仍是 `27 + p`。 -/
theorem phases_after_depth (p : ℕ) : 27 + p = 27 + p := rfl

/-- 加 2 相（判零 + 分叉）：`27 + 2 = 29`。 -/
theorem phases_add_two : (27 : ℕ) + 2 = 29 := by norm_num

/-- 每相 4 个带符变体，29 相 → 116 状态。 -/
theorem states_after_two : (29 : ℕ) * 4 = 116 := by norm_num

/-- 现状 27 相 → 108 状态（与 `stateCount13` 字面一致）。 -/
theorem states_now_108 : (27 : ℕ) * 4 = 108 := by norm_num

/-- **账不能兑水**：加了 2 相之后是 116，不是原来的 108。 -/
theorem states_108_116 : (108 : ℕ) ≠ 116 := by norm_num

theorem states_116_ne_108 : (116 : ℕ) ≠ 108 := by norm_num

/-! ## §4 数字（`#eval` + 实例化） -/

#eval scanIsZero (cField 4 0)
#eval scanIsZero (cField 4 1)
#eval scanIsZero (cField 4 15)
#eval 27 * 4
#eval 29 * 4

theorem scan_zero_is_true : scanIsZero (cField 4 0) = true := by decide

theorem scan_one_is_false : scanIsZero (cField 4 1) = false := by decide

theorem scan_all_ones_is_false : scanIsZero (cField 4 15) = false := by decide

theorem bool_true_ne_false : (true : Bool) ≠ false := by decide

/-- 规格实例化：`k=0` 判 true、`k=1` 判 false（`k < 2^4`）。 -/
theorem spec_w4_zero (hk : 0 < 2 ^ 4) : scanIsZero (cField 4 0) = true :=
  (scanIsZero_cField 4 0 hk).2 rfl

theorem spec_w4_one (hk : 1 < 2 ^ 4) : scanIsZero (cField 4 1) = false := by
  have h : scanIsZero (cField 4 1) ≠ true := by
    intro h
    have h0 : 1 = 0 := (scanIsZero_cField 4 1 hk).1 h
    omega
  simpa using h

/-! ## §5 公理表 -/

#print axioms scanIsZero_cField
#print axioms scanIsZero_frame_c
#print axioms scanIsZero_frame_iff
#print axioms phases_after_depth
#print axioms phases_add_two
#print axioms states_after_two
#print axioms states_now_108
#print axioms states_108_116
#print axioms states_116_ne_108
#print axioms scan_zero_is_true
#print axioms scan_one_is_false
#print axioms scan_all_ones_is_false
#print axioms bool_true_ne_false
#print axioms spec_w4_zero
#print axioms spec_w4_one

end SavitchDepthZero
end PvsNP
