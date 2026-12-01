/-
# S2-N92 · `certPeak` 能不能吃下 `log|Γ|` 因子

卡 `CARD_S2-N92_certPeak与字母表.md`。前置：
`PvsNP/SliceGapCert.lean`（`certPeak` / `certPeak_le_pow`）与
`PvsNP/SymEncoding.lean`（`cells_blowup` / `carryBits_steps`）。

## 问题

符号编码把带子从 `cellsUsed` 格变成 `cellsUsed · swidth` 比特
（`swidth = ⌈log₂|Γ|⌉`，见 `SymEncoding.cells_blowup`）。于是「膨张后的峰值」
应是 `scaledPeak = swidth · certPeak q K n`。

`certPeak_le_pow` 只保证 `certPeak q K n ≤ n^D₀ + D₀`，`D₀` 只依赖 `q, K`。
问：能不能推到一个**不含 `|Γ|`** 的 `D`？即

    ∃ D, ∀ swidth n, swidth · certPeak q K n ≤ n^D + D ？

## 答案（两种都机检）

**§2 正面**：在「字母表不超过输入」的区间 `swidth ≤ n^D₀`（`n ≥ 2`）上，
统一指数仍然成立，`D = 2·D₀ + 1` **不含 `|Γ|`**。

**§3 反面**：全区间统一 `D` **不存在**。更强地，
`D ≥ swidth - 1`——即 `D` 必须含 `⌈log₂|Γ|⌉` 这一项。
失败点只在 `n < swidth`（最狠是 `n = 0, 1`），不是指数机制的锅，
而是「小输入 `n^D + D` 本身与 `swidth` 无关」这一形态的锅。

## 对 `SliceGapFor` 的含义

`SliceGapFor` 的形式是 `∃ s : SpaceDecider, ∀ x, 空间 ≤ |x|^{s.d} + s.d`，
其中 `s` 在 `(j, q)` 之后被**存在量化**。`s` 是一台固定字母表的机器，
`swidth` 是它的常数 ⇒ `s.d` **允许**随机器变（`s.d = 2·D₀ + 1` 在这个区间够用，
小输入由 `s.d` 自身吸收）。所以 §3 的「必须依赖」不破 `SliceGapFor`：
指数依赖的是**这台机器**的 `|Γ|`，而不是被全称量化的对象。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SliceGapCert
import PvsNP.SymEncoding
import PvsNP.UniversalSpaceSim

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial
open PvsNP.UniversalSpaceSim (MachineCode)

/-! ## §1 膨张比：编码后带长 = 原格数 × `swidth` -/

/-- 符号编码后带子长度的精确膨张比（直接引用 `SymEncoding.cells_blowup`）。 -/
theorem cells_scaled (swidth : ℕ) (w : List ℕ) :
    (SymEncoding.tapeToBits swidth w).length = w.length * swidth :=
  SymEncoding.cells_blowup swidth w

/-- 膨张后的峰值空间：`swidth` 乘上 §3 的 `certPeak`。 -/
noncomputable def scaledPeak (q : ℕ[X]) (K swidth n : ℕ) : ℕ :=
  swidth * certPeak q K n

@[simp] theorem scaledPeak_def (q : ℕ[X]) (K swidth n : ℕ) :
    scaledPeak q K swidth n = swidth * certPeak q K n := rfl

/-! ## §2 正面：字母表不超过输入时，统一指数不含 `|Γ|`

取 `certPeak_le_pow` 给的 `D₀`。在 `swidth ≤ n^D₀`（`n ≥ 2`）的区间上，
`swidth · (n^D₀ + D₀) ≤ 2·n^{2D₀} ≤ n^{2D₀+1}`，指数与 `swidth` 无关。 -/

/-- **§2**：在 `swidth ≤ n^D₀` 区间上，膨张后峰值仍被 `n^(2·D₀+1) + 0` 压住，
指数 `2·D₀+1` 只依赖 `q, K`，**不含 `|Γ|`**。 -/
theorem peak_exponent_indep_of_alphabet (q : ℕ[X]) (K : ℕ) :
    ∃ D : ℕ, ∀ (swidth n : ℕ), 2 ≤ n → swidth ≤ n ^ D →
      scaledPeak q K swidth n ≤ n ^ (2 * D + 1) := by
  obtain ⟨D, hD⟩ := certPeak_le_pow q K
  refine ⟨D, fun swidth n hn hs => ?_⟩
  have hDa : D ≤ n ^ D := Growth.le_pow_self D n hn
  have ha1 : 1 ≤ n ^ D := Nat.one_le_pow D n (by omega)
  -- 乘开
  have h1 : swidth * certPeak q K n ≤ n ^ D * (n ^ D + D) :=
    Nat.mul_le_mul hs (hD n)
  have h2 : n ^ D * (n ^ D + D) = n ^ D * n ^ D + n ^ D * D := Nat.mul_add _ _ _
  have hsq : n ^ D * n ^ D = n ^ (2 * D) := by
    rw [← pow_add]
    congr 1
    omega
  have h4 : n ^ D * D ≤ n ^ D * n ^ D := Nat.mul_le_mul_left _ hDa
  -- 收成 2·n^{2D}
  have hsum : swidth * certPeak q K n ≤ n ^ (2 * D) + n ^ (2 * D) := by
    calc swidth * certPeak q K n ≤ n ^ D * (n ^ D + D) := h1
      _ = n ^ D * n ^ D + n ^ D * D := h2
      _ ≤ n ^ D * n ^ D + n ^ D * n ^ D := Nat.add_le_add_left h4 _
      _ = n ^ (2 * D) + n ^ (2 * D) := by rw [hsq]
  -- 2·n^{2D} ≤ n^{2D}·n = n^{2D+1}
  have hdouble : n ^ (2 * D) + n ^ (2 * D) ≤ n ^ (2 * D) * n := by
    have : n ^ (2 * D) + n ^ (2 * D) = n ^ (2 * D) * 2 := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hn
  have hpow : n ^ (2 * D) * n = n ^ (2 * D + 1) := (pow_succ n (2 * D)).symm
  calc scaledPeak q K swidth n = swidth * certPeak q K n := rfl
    _ ≤ n ^ (2 * D) + n ^ (2 * D) := hsum
    _ ≤ n ^ (2 * D) * n := hdouble
    _ = n ^ (2 * D + 1) := hpow

/-! ## §3 反面：全区间统一 `D` 不存在，且 `D ≥ swidth - 1`

`n = 1` 处 `n^D + D = 1 + D`，而 `scaledPeak = swidth · certPeak q K 1`，
`certPeak q K 1 ≥ 1`，于是 `swidth ≤ 1 + D`，即 `D ≥ swidth - 1`。
`swidth = ⌈log₂|Γ|⌉` ⇒ `D` 必须含 `log|Γ|`。 -/

/-- `certPeak q K 1 ≥ 1`（峰值至少 1：`b+1` 那项就 ≥ 1）。 -/
theorem one_le_certPeak_one (q : ℕ[X]) (K : ℕ) : 1 ≤ certPeak q K 1 := by
  have hpos : 0 < certPeak q K 1 := by
    simp only [certPeak]
    positivity
  omega

/-- **§3 定量版**：若 `D` 对**所有** `n` 都压住 `scaledPeak`，则 `D ≥ swidth - 1`。
（取 `n = 1`：`swidth · certPeak q K 1 ≤ 1 + D` 且 `certPeak ≥ 1`。） -/
theorem exponent_lower_bound_of_one (q : ℕ[X]) (K swidth D : ℕ)
    (h : ∀ n : ℕ, scaledPeak q K swidth n ≤ n ^ D + D) :
    swidth ≤ D + 1 := by
  have hc : 1 ≤ certPeak q K 1 := one_le_certPeak_one q K
  have h1 := h 1
  simp only [scaledPeak_def, one_pow] at h1
  have : swidth ≤ swidth * certPeak q K 1 := by
    calc swidth = swidth * 1 := (Nat.mul_one _).symm
      _ ≤ swidth * certPeak q K 1 := Nat.mul_le_mul_left _ hc
  omega

/-- **§3**：不存在对所有 `swidth`、所有 `n` 统一的指数 `D`。
即膨张后的峰值**不能**被单一指数 `n^D + D`（`D` 与 `|Γ|` 无关）压住。 -/
theorem peak_exponent_must_depend (q : ℕ[X]) (K : ℕ) :
    ¬ ∃ D : ℕ, ∀ (swidth n : ℕ), scaledPeak q K swidth n ≤ n ^ D + D := by
  rintro ⟨D, hD⟩
  -- 取 swidth = D + 2，与 `D ≥ swidth - 1` 矛盾
  have hb := exponent_lower_bound_of_one q K (D + 2) D (fun n => hD (D + 2) n)
  omega

/-! ## §3b 装到 `MachineCode` 的形状（卡面原样）

`MachineCode`（`UniversalSpaceSim`）带字段 `m`（字母表大小），
`swidthOf : MachineCode → ℕ` 是它的 `⌈log₂ m⌉`（这里当参数传入，
**不假装已有** `swidthOf = ⌈log₂ m⌉` 这条桥——见文末卡点）。
需要的唯一假设是「字母表无界」：`∀ r, ∃ M, r ≤ swidthOf M`。
这条对 `MachineCode` 显然成立（`m` 是自由自然数），此处作为参数更省。 -/

/-- **§3b**：字母表无界时，不存在对**所有机器**统一的指数 `D`（卡面形状）。 -/
theorem peak_exponent_must_depend_machine (q : ℕ[X]) (K : ℕ)
    (swidthOf : MachineCode → ℕ) (hunb : ∀ r : ℕ, ∃ M : MachineCode, r ≤ swidthOf M) :
    ¬ ∃ D : ℕ, ∀ (M : MachineCode) (n : ℕ),
        scaledPeak q K (swidthOf M) n ≤ n ^ D + D := by
  rintro ⟨D, hD⟩
  obtain ⟨M, hM⟩ := hunb (D + 2)
  have hb := exponent_lower_bound_of_one q K (swidthOf M) D (fun n => hD M n)
  omega

/-- **§2b**：`MachineCode` 形状的正面版——当这台机器的 `swidth` 落在
`swidth ≤ n^D₀`（`n ≥ 2`）区间时，指数 `2·D₀+1` 不含 `|Γ|`。 -/
theorem peak_exponent_indep_of_alphabet_machine (q : ℕ[X]) (K : ℕ)
    (swidthOf : MachineCode → ℕ) :
    ∃ D : ℕ, ∀ (M : MachineCode) (n : ℕ), 2 ≤ n → swidthOf M ≤ n ^ D →
      scaledPeak q K (swidthOf M) n ≤ n ^ (2 * D + 1) := by
  obtain ⟨D, hD⟩ := peak_exponent_indep_of_alphabet q K
  exact ⟨D, fun M n hn hs => hD (swidthOf M) n hn hs⟩

/-! ## 公理自检 -/

#print axioms cells_scaled
#print axioms peak_exponent_indep_of_alphabet
#print axioms one_le_certPeak_one
#print axioms exponent_lower_bound_of_one
#print axioms peak_exponent_must_depend
#print axioms peak_exponent_must_depend_machine
#print axioms peak_exponent_indep_of_alphabet_machine

end PvsNP
