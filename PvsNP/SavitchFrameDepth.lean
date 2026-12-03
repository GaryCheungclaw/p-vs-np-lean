/-
# L13d · 深度 = 帧里的 `c` 字段（带面读数，第三种口径）

**首句**：本文件把「深度」定义成**带面上的读数** `frameDepth`：从帧左带固定偏移
`1 + 2·w`（即 `c` 字段起点，`frameC_offset`）起取 `w` 格，按 `symOf` 的逆映射
（`z0 ↦ 0`、`z1 ↦ 1`，其它符号 → `none`）还原成 `ℕ`；越界返回 `none`。
并把它与 L12v2 的扫描机对齐：`frameDepth = some 0 ↔ 扫描进位 = z0`。

## 与两次失败口径的差别

- md 的**个数**会被搬栈污染（清栈 +1），md 的**位置**对近端插格不敏感（3→3）。
  本法直接读**帧里明写的 `c` 字段**（`frameC ⊂ frame`，L11s 已裁定），不受搬栈影响。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`frameDepth` 读 `cField 4 0` 得 `0`，读 `cField 4 5` 得 `5`；**5 ≠ 0**；`4 ≠ 3`。
-/

import PvsNP.SavitchCounterAudit
import PvsNP.SavitchDepthScan

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchFrameDepth

open SavitchStackTM SavitchRealTM SavitchCounterAudit SavitchDepthScan

/-! ## §1 带面读数：符号 → 位，LSB 在前 -/

/-- 带符号 → 位（`z0 ↦ 0`、`z1 ↦ 1`，其它 → `none`）。 -/
def bitOfA (g : Alph) : Option ℕ :=
  if g = symOf SG.z0 then some 0
  else if g = symOf SG.z1 then some 1
  else none

theorem bitOfA_z0 : bitOfA (symOf SG.z0) = some 0 := by decide

theorem bitOfA_z1 : bitOfA (symOf SG.z1) = some 1 := by decide

/-- 一字段的带面解码（低位在前）：`[] ↦ 0`，`b :: t ↦ b + 2·dec(t)`。 -/
def decVal : List Alph → Option ℕ
  | [] => some 0
  | g :: t => (bitOfA g).bind (fun b => (decVal t).map (fun v => b + 2 * v))

/-- `bitAt k 0` 的带面读数就是 `k % 2`。 -/
theorem bitOfA_bitAt (k : ℕ) : bitOfA (symOf (bitAt k 0)) = some (k % 2) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hb : bitAt k 0 = SG.z0 := by simp [bitAt_zero, h]
    rw [hb, h]
    exact bitOfA_z0
  · have hb : bitAt k 0 = SG.z1 := by simp [bitAt_zero, h]
    rw [hb, h]
    exact bitOfA_z1

/-- `cField` 的长度是字段宽度 `w`。 -/
theorem cField_length (w k : ℕ) : (cField w k).length = w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
      rw [cField_succ]
      simp [ih]

/-- **解码正确（验收 1 的核心）**：`w` 位编码读回来就是 `k`（`k < 2^w`）。 -/
theorem decVal_cField (w k : ℕ) (hk : k < 2 ^ w) :
    decVal ((cField w k).map symOf) = some k := by
  induction w generalizing k with
  | zero =>
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp [cField, decVal]
  | succ w ih =>
      have hk' : k / 2 < 2 ^ w := by
        have hp : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
        omega
      rw [cField_succ, List.map_cons]
      simp only [decVal, bitOfA_bitAt, ih (k / 2) hk']
      simp [Nat.mod_add_div]

/-! ## §2 深度：从 `c` 字段起点取 `w` 格 -/

/-- **深度**：从左带偏移 `1 + 2·w`（`c` 字段起点）取 `w` 格解码；
列表不够（越界）就 `none`。 -/
def frameDepth (l : List Alph) (w : ℕ) : Option ℕ :=
  if (l.drop (1 + 2 * w)).length < w then none
  else decVal ((l.drop (1 + 2 * w)).take w)

/-- **验收 1**：在 `l`（长度恰 `1 + 2·w`）之后拼 `cField w k`，读数 = `some k`。
（偏移与拼接照 `frameC_offset`：`frame = md :: l 段 ++ r 段 ++ c 段`。） -/
theorem frameDepth_cField (l rest : List Alph) (w k : ℕ) (hk : k < 2 ^ w)
    (hl : l.length = 1 + 2 * w) :
    frameDepth (l ++ (cField w k).map symOf ++ rest) w = some k := by
  unfold frameDepth
  have hdrop : (l ++ (cField w k).map symOf ++ rest).drop (1 + 2 * w)
      = (cField w k).map symOf ++ rest := by
    rw [List.append_assoc, ← hl, List.drop_append_length]
  have hcond : ¬ ((cField w k).map symOf ++ rest).length < w := by
    have hw : ((cField w k).map symOf ++ rest).length = w + rest.length := by
      simp [cField_length]
    omega
  have htake : ((cField w k).map symOf ++ rest).take w = (cField w k).map symOf := by
    simp [cField_length]
  rw [hdrop, ite_eq_right hcond, htake, decVal_cField w k hk]

/-! ## §3 与 L12v2 扫描对齐（验收 2） -/

/-- 扫描机读 `cField w k` 后落 `z0` 进位（`depthBrOf z0 = st114`）。 -/
theorem scan_cField_eq_z0_iff (w k : ℕ) (hk : k < 2 ^ w) :
    (scanRun st110 ((cField w k).map symOf ++ [blankA]) = depthBrOf SG.z0)
      ↔ k = 0 := by
  constructor
  · intro h
    by_cases hk0 : k = 0
    · exact hk0
    · exfalso
      rw [scanRun_cField_gen w k hk st110 (Or.inl rfl)] at h
      simp [hk0, depthBrOf_z0] at h
      exact (by decide : st115 ≠ st114) h
  · intro hk0
    subst hk0
    rw [scanRun_cField_gen w 0 (Nat.two_pow_pos w) st110 (Or.inl rfl)]
    simp [depthBrOf_z0]

/-- **验收 2**：带面读数 = `some 0` ⟺ 扫描进位 = `z0`。 -/
theorem frameDepth_zero_iff_carry (l rest : List Alph) (w k : ℕ) (hk : k < 2 ^ w)
    (hl : l.length = 1 + 2 * w) :
    frameDepth (l ++ (cField w k).map symOf ++ rest) w = some 0
      ↔ scanRun st110 ((cField w k).map symOf ++ [blankA]) = depthBrOf SG.z0 := by
  rw [frameDepth_cField l rest w k hk hl, scan_cField_eq_z0_iff w k hk]
  constructor
  · intro h; exact Option.some_inj.mp h
  · intro h; rw [h]

/-! ## §4 数字（`#eval` + 定理） -/

/-- `w = 4` 的帧前缀：`md` + `l`、`r` 各 4 格 = 9 格（`1 + 2·4`）。 -/
def frame4Prefix : List Alph := List.replicate 9 blankA

#eval frameDepth (frame4Prefix ++ (cField 4 0).map symOf) 4
#eval frameDepth (frame4Prefix ++ (cField 4 5).map symOf) 4
#eval frameDepth ((cField 4 5).map symOf) 4

/-- `k = 5` 的读数就是 `5`。 -/
theorem frameDepth_five :
    frameDepth (frame4Prefix ++ (cField 4 5).map symOf) 4 = some 5 := by decide

/-- `k = 0` 的读数就是 `0`。 -/
theorem frameDepth_zero :
    frameDepth (frame4Prefix ++ (cField 4 0).map symOf) 4 = some 0 := by decide

/-- 越界（前缀不足 `1 + 2·4` 格）读不到：返回 `none`。 -/
theorem frameDepth_short :
    frameDepth ((cField 4 5).map symOf) 4 = none := by decide

theorem five_ne_zero : (5 : ℕ) ≠ 0 := by norm_num

theorem four_ne_three : (4 : ℕ) ≠ 3 := by norm_num

/-- 两个读数可分：`some 5 ≠ some 0`。 -/
theorem frameDepth_five_ne_zero :
    frameDepth (frame4Prefix ++ (cField 4 5).map symOf) 4
      ≠ frameDepth (frame4Prefix ++ (cField 4 0).map symOf) 4 := by
  rw [frameDepth_five, frameDepth_zero]
  exact fun h => five_ne_zero (Option.some_inj.mp h)

/-! ## §5 公理自检 -/

#print axioms bitOfA_bitAt
#print axioms cField_length
#print axioms decVal_cField
#print axioms frameDepth_cField
#print axioms scan_cField_eq_z0_iff
#print axioms frameDepth_zero_iff_carry
#print axioms frameDepth_five
#print axioms frameDepth_zero
#print axioms frameDepth_short
#print axioms frameDepth_five_ne_zero

end SavitchFrameDepth
end PvsNP
