/-
# L11u · 深度计数器机制审计：`depthInc` / `depthDec` 到底怎么读写 k

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 反推结论（以 `SavitchRealTQBF2.delta` / `SavitchFinalLoop.delta10` 源码为准）

1. **位置与宽度**：计数器就是帧的 `c` 字段，`W n = log₂ n + 2` 格，位于帧的第
   `1 + 2·W n` 格起（`md` 之后第 3 段），**低位在前（LSB-first）**，`z1`=1、`z0`=0
   （与 `SavitchStackTM.encVal` 逐字相同）。`md` 是帧标记，`blankA` 是字段外空白。
2. **`depthInc` 是真二进制 +1**：读 `z0` 写 `z1`、`stay`、进 `postInc`（/`back`）；
   读 `z1` 写 `z0`、`right`、留本相。即自 LSB 向高位传播进位，遇 0 收官。
   最坏 `W n + 1` 微步（全 1 链式进位，最后一步跑出字段 = 死点，见 §3）。
3. **`depthDec` 实际不是 −1（❌ 源码级发现）**：读 `z1` **保持 `z1`**、`stay`、进 `back`；
   读 `z0` 写 `z1`、`right`、留本相。因此 `1 ↦ 1`（应 `0`）、`2 ↦ 3`（应 `1`）：
   它把「最低位的 1 以下的所有 0 填成 1 并保留那个 1」，不是借位减法。
   真正 −1 需要 `z1 → 写 z0、stay、收官`（`decIdeal`，§4）。
   故 `depthDec ∘ depthInc = id` 在**机器实现上不成立**；对 `decIdeal` 成立（`incDec_roundtrip`）。
4. **可达性**：`realTM7` 的 δ 里 `depthInc/depthDec` 除自环外无入边（§5，`decide`），
   即这两相在本层的编码里**不可达**；编码只能从 δ 单支反推，无法用入口对齐验证（L11p 已记）。

## 与 `descend` 的关系（验收 2）

`descend` 在 δ 里落默认支 `(q, g, .stay)`：**状态、头格、带面一格不动，且对读到的 `g`
无分支**。§5 给出 `delta_descend_ignore`（对任意 `g` 同一结果）与
`descend_step_fixpoint`（整步是恒等）。所以「k=0 → 基例」的分支必须加在 `descend`
**或它前面一个新相**；计数器的内容现在完全不影响 `descend`。

## 数字

`depthInc = 56 + c`、`depthDec = 60 + c`；`56 ≠ 60`。编码差：`cField 4 0 ≠ cField 4 1`。
-/

import PvsNP.SavitchDepthAlign
import PvsNP.SavitchRealTQBF2
import PvsNP.SavitchEnc13Shapes

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchCounterAudit

open SavitchStackTM SavitchRealTM SavitchRealTQBF2

/-! ## §1 编码：`W` 格、低位在前、`z1`=1 / `z0`=0 -/

/-- 第 `i` 位（`i=0` 是最低位）：与 `SavitchStackTM.encVal` 同一判定。 -/
def bitAt (k i : ℕ) : SG := if (k / 2 ^ i) % 2 = 1 then SG.z1 else SG.z0

/-- 计数器字段的 `w` 格编码（递归写法，便于进位归纳；`i` 从 0 起）。 -/
def cField : ℕ → ℕ → List SG
  | 0, _ => []
  | w + 1, k => bitAt k 0 :: cField w (k / 2)

theorem cField_zero (k : ℕ) : cField 0 k = [] := rfl

theorem cField_succ (w k : ℕ) : cField (w + 1) k = bitAt k 0 :: cField w (k / 2) := rfl

theorem bitAt_zero (k : ℕ) : bitAt k 0 = (if k % 2 = 1 then SG.z1 else SG.z0) := by
  simp [bitAt]

/-- `k / 2 / 2^i = k / 2^(i+1)`（进位递归要用的除法移位）。 -/
theorem div_two_pow_succ (k i : ℕ) : k / 2 / 2 ^ i = k / 2 ^ (i + 1) := by
  rw [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- 移位一位：`bitAt (k/2) i = bitAt k (i+1)`（`div_two_pow_succ` 的直接改写）。 -/
theorem bitAt_shift (k i : ℕ) : bitAt (k / 2) i = bitAt k (i + 1) := by
  simp only [bitAt, div_two_pow_succ]

/-- `cField` 就是 `List.range` 上的按位映射。 -/
theorem cField_eq_map (w k : ℕ) : cField w k = (List.range w).map (bitAt k) := by
  induction w generalizing k with
  | zero => simp [cField]
  | succ w ih =>
      rw [cField_succ, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact bitAt_shift k i

/-- **编码对齐**：本文件的 `cField` = 帧里用的 `encVal`（逐字同一函数）。 -/
theorem cField_eq_encVal (w k : ℕ) : cField w k = encVal w k := by
  rw [cField_eq_map]
  rfl

/-- 计数器字段在帧里的位置：`md` 后第 3 段，偏移 `1 + 2·W n`。 -/
theorem frameC_offset (n l r c : ℕ) :
    (frame n l r c).drop (1 + 2 * W n) = encVal (W n) c := by
  have h1 : (frame n l r c).drop (1 + 2 * W n)
      = List.drop (2 * W n)
          (encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c) := by
    simp only [frame]
    rw [show 1 + 2 * W n = 2 * W n + 1 by omega, List.drop_succ_cons]
  rw [h1]
  have h2 : (encVal (W n) l ++ encVal (W n) r).length = 2 * W n := by
    simp [encVal_length]
    omega
  rw [List.drop_append, h2, Nat.sub_self, List.drop_zero]
  simp [List.drop_eq_nil_of_le (Nat.le_of_eq h2)]

/-! ## §2 `depthInc`：真二进制 +1（进位自 LSB 向右 / 向高位） -/

/-- `depthInc` 的字段级扫描（照 δ 两支：`z0` → 写 `z1` 收官；`z1` → 写 `z0` 右移继续）。 -/
def incScan : List SG → Option (List SG)
  | [] => none
  | SG.z0 :: t => some (SG.z1 :: t)
  | SG.z1 :: t => Option.map (List.cons SG.z0) (incScan t)
  | _ :: _ => none

/-- **验收 1a**：`depthInc` 把 `c_k` 写成 `c_{k+1}`（不溢出时）。 -/
theorem depthInc_one (w k : ℕ) (h : k + 1 < 2 ^ w) :
    incScan (cField w k) = some (cField w (k + 1)) := by
  induction w generalizing k with
  | zero => omega
  | succ w ih =>
      rw [cField_succ, cField_succ]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · have hb0 : bitAt k 0 = SG.z0 := by simp [bitAt_zero, h0]
        have hb1 : bitAt (k + 1) 0 = SG.z1 := by
          simp [bitAt_zero]
          omega
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hb0, hb1, hdiv]
        rfl
      · have hb0 : bitAt k 0 = SG.z1 := by simp [bitAt_zero, h1]
        have hb1 : bitAt (k + 1) 0 = SG.z0 := by
          simp [bitAt_zero]
          omega
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hlt : k / 2 + 1 < 2 ^ w := by omega
        rw [hb0, hb1, hdiv]
        simp only [incScan]
        rw [ih (k / 2) hlt]
        rfl

/-- 链式进位实例：`0b0111 + 1 = 0b1000`（三位 `1` 全翻、最高位补 1）。 -/
theorem incScan_carry_chain : incScan (cField 4 7) = some (cField 4 8) := by decide

/-- 全 1 溢出：`0b1111 + 1` 跑出 `W=4` 字段 → 撞空白，机器进恒等自环（死点，非停机）。 -/
theorem incScan_overflow : incScan (cField 4 15) = none := by decide

/-! ## §3 `depthDec`：**源码实现的真实行为**（不是 −1） -/

/-- `depthDec` 的字段级扫描（照 δ 两支：`z1` → 保持 `z1` 收官；`z0` → 写 `z1` 右移继续）。 -/
def decScan : List SG → Option (List SG)
  | [] => none
  | SG.z1 :: t => some (SG.z1 :: t)
  | SG.z0 :: t => Option.map (List.cons SG.z1) (decScan t)
  | _ :: _ => none

/-- `k=0`（全 `z0`）：一路写 `z1` 直到跑出字段 → 撞空白，卡死（`none`）。 -/
theorem decScan_cField_zero : ∀ w : ℕ, decScan (cField w 0) = none
  | 0 => rfl
  | w + 1 => by
      have hb : bitAt 0 0 = SG.z0 := by decide
      rw [cField_succ, hb]
      simp [decScan, decScan_cField_zero w]

/-- 奇数 `k`：读数第一位就是 `z1` → **原地不动**（→ 不是 −1）。 -/
theorem decScan_cField_odd (w k : ℕ) (hk : k < 2 ^ w) (hodd : k % 2 = 1) :
    decScan (cField w k) = some (cField w k) := by
  induction w generalizing k with
  | zero => omega
  | succ w _ =>
      have hb : bitAt k 0 = SG.z1 := by simp [bitAt_zero, hodd]
      rw [cField_succ, hb]
      rfl

/-- **❌ 核心发现**：`depthDec` 在 `k=1` 上是恒等、在 `k=2` 上给 `3`，都不是减一。 -/
theorem depthDec_not_decrement :
    decScan (cField 4 1) = some (cField 4 1) ∧
    decScan (cField 4 2) = some (cField 4 3) := by decide

/-! ## §4 应有的 −1（`decIdeal`）与往返定理（验收 1c 的正确口径） -/

/-- 正确的 −1 扫描：`z1` → 写 `z0` 收官；`z0` → 写 `z1` 右移继续（借位）。 -/
def decIdeal : List SG → Option (List SG)
  | [] => none
  | SG.z1 :: t => some (SG.z0 :: t)
  | SG.z0 :: t => Option.map (List.cons SG.z1) (decIdeal t)
  | _ :: _ => none

/-- **验收 1b**：`decIdeal` 把 `c_k` 写成 `c_{k-1}`（`k > 0`）。 -/
theorem depthDec_one (w k : ℕ) (h0 : 0 < k) (h : k < 2 ^ w) :
    decIdeal (cField w k) = some (cField w (k - 1)) := by
  induction w generalizing k with
  | zero => omega
  | succ w ih =>
      rw [cField_succ, cField_succ]
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · have hb0 : bitAt k 0 = SG.z0 := by simp [bitAt_zero, he]
        have hb1 : bitAt (k - 1) 0 = SG.z1 := by
          simp [bitAt_zero]
          omega
        have hdiv : (k - 1) / 2 = k / 2 - 1 := by omega
        have hlt : k / 2 < 2 ^ w := by omega
        have hpos : 0 < k / 2 := by omega
        rw [hb0, hb1, hdiv]
        simp only [decIdeal]
        rw [ih (k / 2) hpos hlt]
        rfl
      · have hb0 : bitAt k 0 = SG.z1 := by simp [bitAt_zero, ho]
        have hb1 : bitAt (k - 1) 0 = SG.z0 := by
          simp [bitAt_zero]
          omega
        have hdiv : (k - 1) / 2 = k / 2 := by omega
        rw [hb0, hb1, hdiv]
        rfl

/-- **验收 1c**：`decIdeal ∘ incScan = id`（在编码态上；`k+1` 不溢出）。 -/
theorem inc_dec_roundtrip (w k : ℕ) (h : k + 1 < 2 ^ w) :
    (incScan (cField w k)).bind decIdeal = some (cField w k) := by
  rw [depthInc_one w k h]
  exact depthDec_one w (k + 1) (by omega) h

/-- 机器上的 `decScan` **不是**正确的 `decIdeal`（`k=1` 就分叉）。 -/
theorem decScan_ne_decIdeal : decScan (cField 4 1) ≠ decIdeal (cField 4 1) := by decide

/-! ## §5 与 `descend` 的关系：δ 不读计数器 -/

/-- δ 在 `descend` 相位上对读到的 `g` 无分支：任何 `g` 同结果。 -/
theorem delta_descend_ignore (c : SG) (g : Alph) :
    SavitchRealTQBF2.delta (st7 .descend c) g = (st7 .descend c, g, Dir.stay) := by
  simp [SavitchRealTQBF2.delta, phOf7_st]

/-- **整步恒等**：`descend` 一格也不动（任意带面/任意计数器内容）。 -/
theorem descend_step_fixpoint (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM7.step (⟨st7 .descend c, L, g, R⟩ : Cfg (Fin 64) Alph)
      = ⟨st7 .descend c, L, g, R⟩ := by
  have hlt := not_halted7 (p := .descend) (by decide) c L g R
  simp only [TM.step, hlt]
  simp [realTM7, delta_descend_ignore, TM.move]

/-- **验收 2**：改计数器（栈/草稿）内容不影响 `descend` 的转移（结果仍是原构型）。 -/
theorem descend_output_indep_of_counter (n : ℕ) (c : SG) (stk stk' scr scr' : List SG) :
    (realTM7.step (SavitchRealTQBF2.enc n ⟨c, .descend, stk, scr⟩)).state
      = (realTM7.step (SavitchRealTQBF2.enc n ⟨c, .descend, stk', scr'⟩)).state ∧
    (realTM7.step (SavitchRealTQBF2.enc n ⟨c, .descend, stk, scr⟩)).left = (stk.map symOf) ∧
    (realTM7.step (SavitchRealTQBF2.enc n ⟨c, .descend, stk, scr⟩)).right = (scr.tail.map symOf) := by
  have h1 : realTM7.step (SavitchRealTQBF2.enc n ⟨c, .descend, stk, scr⟩) =
      SavitchRealTQBF2.enc n ⟨c, .descend, stk, scr⟩ := by
    simp [SavitchRealTQBF2.enc, descend_step_fixpoint]
  have h2 : realTM7.step (SavitchRealTQBF2.enc n ⟨c, .descend, stk', scr'⟩) =
      SavitchRealTQBF2.enc n ⟨c, .descend, stk', scr'⟩ := by
    simp [SavitchRealTQBF2.enc, descend_step_fixpoint]
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-! ## §6 数字：`56 / 60`，`56 ≠ 60`，`c_0 ≠ c_1` -/

#eval (st7 .depthInc SG.bl).val
#eval (st7 .depthDec SG.bl).val
#eval cField 4 0
#eval cField 4 1
#eval cField 4 2

theorem st7_depthInc_val (c : SG) : (st7 .depthInc c).val = 56 + carryIdx c := rfl

theorem st7_depthDec_val (c : SG) : (st7 .depthDec c).val = 60 + carryIdx c := rfl

/-- **`56 ≠ 60`**：`depthInc` 与 `depthDec` 是两个不同状态。 -/
theorem depthInc_ne_depthDec_num : (56 : ℕ) ≠ 60 := by decide

/-- 编码差：`k=0` 与 `k=1` 的字段不同（`0 ≠ 1`）。 -/
theorem cField_zero_ne_one : cField 4 0 ≠ cField 4 1 := by decide

/-- 字段值确实不同（解码口径）：`fieldVal` 在 `k=0/1` 上给 `0/1`。 -/
def fieldVal : List SG → ℕ
  | [] => 0
  | a :: t => (if a = SG.z1 then 1 else 0) + 2 * fieldVal t

theorem fieldVal_zero_one : fieldVal (cField 4 0) = 0 ∧ fieldVal (cField 4 1) = 1 := by
  decide

/-! ## §7 可达性（支持「编码只能反推」）：两相在 `realTM7` 里无入边 -/

theorem no_entry_into_depthInc :
    ∀ (q : Fin 64) (g : Alph), (delta q g).1.val / 4 = 14 → q.val / 4 = 14 := by
  decide

theorem no_entry_into_depthDec :
    ∀ (q : Fin 64) (g : Alph), (delta q g).1.val / 4 = 15 → q.val / 4 = 15 := by
  decide

/-! ## §8 公理表 -/

#print axioms cField_eq_encVal
#print axioms frameC_offset
#print axioms depthInc_one
#print axioms incScan_carry_chain
#print axioms incScan_overflow
#print axioms decScan_cField_zero
#print axioms decScan_cField_odd
#print axioms depthDec_not_decrement
#print axioms depthDec_one
#print axioms inc_dec_roundtrip
#print axioms decScan_ne_decIdeal
#print axioms delta_descend_ignore
#print axioms descend_step_fixpoint
#print axioms descend_output_indep_of_counter
#print axioms depthInc_ne_depthDec_num
#print axioms cField_zero_ne_one
#print axioms no_entry_into_depthInc
#print axioms no_entry_into_depthDec

end SavitchCounterAudit
end PvsNP
