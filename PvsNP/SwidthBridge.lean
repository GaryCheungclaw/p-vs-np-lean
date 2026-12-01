/-
# S2-N95 · `swidth` 与 `MachineCode.m` 的桥（补 N92 剩的那一步）

`PvsNP/PeakVsAlphabet.lean`（`dd60ca7`）里 `peak_exponent_must_depend_machine`
把 `swidthOf : MachineCode → ℕ` 当**参数**传进来，其唯一假设是「字母表无界」
`hunb : ∀ r, ∃ M, r ≤ swidthOf M`——之前是白拿的。

本文件把这条桥钉死：块长取 `⌈log₂ m⌉`（这里记 `Nat.log2 c.m + 1`），
证明 (1) 信息论下界 `m ≤ 2^swidth`，(2) `symBits` 在该块长下是单射，
(3) `swidthOf` 无界（因为 `MachineCode.m` 是**自由字段**）。

不改任何已存在 `.lean`；零 `sorry`/新 `axiom`。
-/

import PvsNP.SymEncoding
import PvsNP.UniversalSpaceSim

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open PvsNP.UniversalSpaceSim (MachineCode)

/-! ## §1 信息论下界：`m` 个符号塞进 `swidth` 位必须 `m ≤ 2^swidth` -/

/-- 单射 `Fin m → Fin (2^swidth)` 存在 ⇒ `m ≤ 2^swidth`。（`m` 个值塞进 `2^swidth` 个槽。） -/
theorem card_le_two_pow_of_injective {m swidth : ℕ}
    (f : Fin m → Fin (2 ^ swidth)) (hf : Function.Injective f) :
    m ≤ 2 ^ swidth := by
  simpa using Fintype.card_le_of_injective f hf

/-- 反过来：`m ≤ 2^swidth` ⇒ 块长至少要 `⌈log₂ m⌉`，即 `Nat.log2 m ≤ swidth`。 -/
theorem log2_le_of_card_le {m swidth : ℕ} (h : m ≤ 2 ^ swidth) :
    Nat.log2 m ≤ swidth := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · rw [Nat.log2_eq_log_two]
    -- `m < 2^(swidth+1)`，于是 `log 2 m < swidth + 1`
    have hstep : 2 ^ swidth < 2 ^ (swidth + 1) := by
      simp [pow_succ]
    have hlt : m < 2 ^ (swidth + 1) := lt_of_le_of_lt h hstep
    have hlog : Nat.log 2 m < swidth + 1 :=
      Nat.log_lt_of_lt_pow (y := m) hm.ne' hlt
    omega

/-! ## §2 与 `MachineCode` 挂钩：块长 `Nat.log2 c.m + 1` -/

/-- 合法块长：`⌈log₂ m⌉ + 1`（多留一位保证 `m < 2^块长`，子集编码留余量）。 -/
def swidthOf (c : MachineCode) : ℕ := Nat.log2 c.m + 1

/-- `m` 个符号能用 `swidthOf c` 位块长**逐个放进互不相同的块**（`m ≤ 2^块长`）。 -/
theorem swidthOf_spec (c : MachineCode) : c.m ≤ 2 ^ swidthOf c := by
  unfold swidthOf
  rw [show Nat.log2 c.m = Nat.log 2 c.m from Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) c.m).le

/-- `symBits (swidthOf c) ·` 在 `Fin c.m` 上单射：不同符号 → 不同比特块。 -/
theorem symBits_injective (c : MachineCode) :
    Function.Injective (fun a : Fin c.m => SymEncoding.symBits (swidthOf c) a.val) := by
  intro a b hab
  have ha : a.val < 2 ^ swidthOf c := lt_of_lt_of_le a.isLt (swidthOf_spec c)
  have hb : b.val < 2 ^ swidthOf c := lt_of_lt_of_le b.isLt (swidthOf_spec c)
  have hab' : SymEncoding.symBits (swidthOf c) a.val
      = SymEncoding.symBits (swidthOf c) b.val := hab
  have hdec : SymEncoding.bitsToNat (SymEncoding.symBits (swidthOf c) a.val)
      = SymEncoding.bitsToNat (SymEncoding.symBits (swidthOf c) b.val) := by rw [hab']
  rw [SymEncoding.bitsToNat_symBits_of_lt ha,
      SymEncoding.bitsToNat_symBits_of_lt hb] at hdec
  exact Fin.ext hdec

/-! ## §3 把 N92 的假设兑现：`swidthOf` 无界（`m` 是自由字段） -/

/-- 取 `m = 2^r` 的机器：`swidthOf = r + 1 ≥ r`。故 `swidthOf` 无界。 -/
theorem swidthOf_unbounded : ∀ r : ℕ, ∃ c : MachineCode, r ≤ swidthOf c := by
  intro r
  refine ⟨⟨0, 2 ^ r, 0, 0, 0, 0, 0, 0, []⟩, ?_⟩
  unfold swidthOf
  rw [Nat.log2_two_pow]
  omega

#print axioms card_le_two_pow_of_injective
#print axioms log2_le_of_card_le
#print axioms swidthOf_spec
#print axioms symBits_injective
#print axioms swidthOf_unbounded

end PvsNP
