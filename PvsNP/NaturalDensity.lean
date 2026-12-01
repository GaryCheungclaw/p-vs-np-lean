/-
# Natural proofs, Step 2 站 B —— 密度/计数层（S2-N2-density）

本文件只做**纯组合计数**，不碰测度、不碰 PRG：

* `PrU C n`：性质 `C` 在第 `n` 层占所有布尔函数的**比例**（ℚ 值，分母 `2^(2^n)`）。
* `PrG k G C n`：生成器 `G` 的 seed 输出落在 `C n` 里的比例（分母 `2^(k n)`）。
* `PrU_le_one`、`prU_lower_of_large`：largeness 的等价「比例下界」读法。
* `ppoly_eventually_out`：usefulness 的纯逻辑展开（对 `f ∈ P/poly` 给一个**依赖 f** 的门槛 `N`）。
* `useful_not_pointwise`：usefulness **不**给出逐层排除（反例：只在第 0 层非空的 `C`）。

⚠️ `PrU` 里的 `card` 与 `NaturalProofs.Large` 里那个完全一致（`Finset.card`，经典可判定）。
-/

import PvsNP.NaturalProofs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

namespace PvsNP.Natural

attribute [local instance] Classical.propDecidable

/-- `C` 在第 `n` 层所占比例（分母 `2^(2^n)`，与 `Large` 的 `card` 同一来源）。 -/
noncomputable def PrU (C : Property) (n : ℕ) : ℚ :=
  ((Finset.univ.filter (· ∈ C n)).card : ℚ) / 2 ^ (2 ^ n)

/-- 生成器 `G` 的 seed 输出落在 `C n` 里的比例（分母 `2^(k n)`）。 -/
noncomputable def PrG (k : ℕ → ℕ) (G : ∀ n, Fin (2 ^ (k n)) → BoolFn n) (C : Property)
    (n : ℕ) : ℚ :=
  ((Finset.univ.filter (fun s => G n s ∈ C n)).card : ℚ) / 2 ^ (k n)

/-- 布尔函数的总数：`|BoolFn n| = 2^(2^n)`。（本文件自证一份，不跨文件引用。） -/
theorem card_boolFn (n : ℕ) : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
  simp [BoolFn, Fintype.card_fin, Fintype.card_bool]

/-- 比例不超过 1。 -/
theorem PrU_le_one (C : Property) (n : ℕ) : PrU C n ≤ 1 := by
  unfold PrU
  have hden : (0 : ℚ) < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  rw [div_le_one hden]
  have hcard : (Finset.univ.filter (· ∈ C n)).card ≤ 2 ^ (2 ^ n) := by
    calc (Finset.univ.filter (· ∈ C n)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = Fintype.card (BoolFn n) := Finset.card_univ
      _ = 2 ^ (2 ^ n) := card_boolFn n
  exact_mod_cast hcard

/-- **Largeness 的比例读法**：`2^(2^n) ≤ |C n| · 2^(c n)` 等价于「`C` 在这一层至少占 `2^{-cn}` 的比例」。
（这里直接收 `Large` 的展开式，`c`、`n₀` 显式给出；陈述与原 `Large` 逐字等价。） -/
theorem prU_lower_of_large (C : Property) {c n₀ : ℕ}
    (hC : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n)) :
    ∀ n ≥ n₀, (1 : ℚ) / 2 ^ (c * n) ≤ PrU C n := by
  intro n hn
  have hnat := hC n hn
  have hE : (0 : ℚ) < 2 ^ (c * n) := pow_pos (by norm_num) _
  have hD : (0 : ℚ) < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  have hQ : ((2 : ℚ) ^ (2 ^ n)) ≤
      ((Finset.univ.filter (· ∈ C n)).card : ℚ) * (2 : ℚ) ^ (c * n) := by
    exact_mod_cast hnat
  unfold PrU
  rw [div_le_div_iff₀ hE hD]
  simpa using hQ

/-- 上一条的 `Large` 包装版：`c`、`n₀` 从 `Large` 里取。 -/
theorem prU_lower_of_large' (C : Property) (hC : Large C) :
    ∃ c n₀, ∀ n ≥ n₀, (1 : ℚ) / 2 ^ (c * n) ≤ PrU C n := by
  obtain ⟨c, n₀, h⟩ := hC
  exact ⟨c, n₀, prU_lower_of_large C h⟩

/-- **Usefulness 的展开**：对 `f ∈ P/poly`，`f` 只在有限多层落进 `C`。
注意门槛 `N` **依赖 `f`**（这正是 usefulness 与「逐层排除」的区别，见 `useful_not_pointwise`）。 -/
theorem ppoly_eventually_out {C : Property} (hC : UsefulAgainstPPoly C) {f : BoolSeq}
    (hf : f ∈ PPoly) : ∃ N, ∀ n ≥ N, f n ∉ C n := by
  by_contra h
  push Not at h
  exact (hC f h) hf

/-- **Usefulness 不等于逐层排除**。

反例：`C n := univ`（仅 `n = 0`）`else ∅` —— 它在除第 0 层外全空，于是没有任何 `f`
在无穷多层落进它，usefulness 真空成立；但常值 `false` 族在 `P/poly` 里且 `f 0 ∈ C 0`。

（原卡要求打掉 `∀ C, Useful → ∀ f ∈ PPoly, ∀ n, f n ∉ C n`，这里保持原式，不削弱。） -/
theorem useful_not_pointwise :
    ¬ (∀ (C : Property), UsefulAgainstPPoly C →
        ∀ (f : BoolSeq), f ∈ PPoly → ∀ n, f n ∉ C n) := by
  intro h
  have hUse : UsefulAgainstPPoly (fun n => if n = 0 then (Set.univ : Set (BoolFn n)) else ∅) := by
    intro f hinf hfP
    obtain ⟨n, hn, hfn⟩ := hinf 1
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    simp [hn0] at hfn
  have hf : (fun _ _ => false : BoolSeq) ∈ PPoly := by
    refine ⟨0, fun n => ?_⟩
    simpa using const_false_has_circuit n
  exact h _ hUse (fun _ _ => false) hf 0 (by simp)

end PvsNP.Natural

#print axioms PvsNP.Natural.PrU
#print axioms PvsNP.Natural.PrG
#print axioms PvsNP.Natural.card_boolFn
#print axioms PvsNP.Natural.PrU_le_one
#print axioms PvsNP.Natural.prU_lower_of_large
#print axioms PvsNP.Natural.prU_lower_of_large'
#print axioms PvsNP.Natural.ppoly_eventually_out
#print axioms PvsNP.Natural.useful_not_pointwise
