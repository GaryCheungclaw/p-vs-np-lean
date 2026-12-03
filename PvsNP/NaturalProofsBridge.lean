/-
# Natural proofs：计数内核 ↔ 仓库 `Natural.Large` 的换桥

## 两个 `Large` 到底是什么（先给结论：不是同一个量）

* 仓库 `PvsNP.Natural.Large C`（`NaturalProofs.lean`）：
  `∃ c n₀, ∀ n ≥ n₀, 2^(2^n) ≤ |C n| · 2^(c·n)`。
  当 `n` 大时等价于 `|C n| ≥ 2^(2^n − c·n)`，即**相对密度 `2^{−c·n}`**。
  这是按 `c` 参数化的**弱密度**族：`c` 越大越弱。

* 计数内核 `PvsNP.RRCore.Large P`（`NaturalProofsCore.lean`）：
  `∃ n₀, ∀ n ≥ n₀, 2·|P n| ≥ 2^(2^n)`，即**固定密度 ≥ 1/2**（不参数化）。

两者**量纲相同**（都是「`|·|` 相对 `2^(2^n)` 的密度」），但**阈值不同**：
内核是固定的 `1/2`，仓库是 `2^{−c·n}` 一族。所以不是同一个量。

## 能证的单向换算

1. **内核 ⇒ 仓库（c = 1）**：`|P n| ≥ ½·2^(2^n)`，于是
   `|P n|·2^n ≥ 2^(2^n−1+n) ≥ 2^(2^n)`（`n ≥ 1`）。
   即 `2·|P n| ≥ 2^(2^n) ⇒ 2^(2^n) ≤ |P n|·2^(1·n)`。
   → 定理 `large_of_core_large`（含载体换算 `toProp` / `card_toProp`）。

2. **仓库 ⇒ 内核：一般不成立**。仓库阈值是 `2^(2^n−c·n)`；对 `c ≥ 1, n ≥ 2` 有
   `2·2^(2^n−c·n) < 2^(2^n)`（`repo_threshold_below_half`），
   即仓库 `Large` 允许的密度**严格低于一半**，故无法反推 `≥½`。
   仅在退化参数 `c = 0`（阈值＝全集）时才反推得到内核——只作边界说明，无独立价值。

⇒ **不是 iff**，只能 `内核 → 仓库(c=1)` 单向翻译。

## 主定理怎么接

`large_useful_half_not_small` 的结论是「**至少一半**真值表不是小电路」，
**必须**用内核的 `≥½` 密度；仓库 `Large`（`2^{−cn}`）不够——这正是上面第 2 条的算术缺口。

于是本文件给出**能证的最强形式**（仓库口径）：

* `repo_large_useful_count`：仓库 `Large C` + usefulness ⇒
  「非小电路」那一族的相对密度**同样**满足仓库 `Large`（同 `c`）。
  用 `Natural.Large.mono` 把 `C n` 搬到其「非小」超集上，几乎免费。
* `exists_not_small_of_repo_large_useful`：上述 + `Large` ⇒ 非空 ⇒
  每个足够大的层上**存在**（注意：**不是**「至少一半」）不是小电路的真值表。
* `exists_not_small_core_of_repo_large`：把上一条搬到内核的 `TruthTable`/`Small` 口径
  （沿 `ttEquiv` 换载体），结论仍是**存在**。

要真正恢复「一半」，只能用 `RRCore.Large`；仓库 `Large` 只能给到「非空 / 计数下界」。
-/

import PvsNP.NaturalProofsCore

namespace PvsNP.RRBridge

attribute [local instance] Classical.propDecidable

open scoped Classical
open PvsNP.Natural
open PvsNP.RRCore

/-! ## 1. 载体桥：`TruthTable` ↔ `BoolFn`（仓库 `Property` 载体） -/

/-- 把真值表性质沿 `ttEquiv` 搬到 `BoolFn` 上（仓库 `Property` 的载体）。 -/
noncomputable def toProp (P : ∀ n, Set (TruthTable n)) : Property :=
  fun n => {f | ttEquiv n f ∈ P n}

/-- 沿 `ttEquiv` 搬运后基数不变（`ttEquiv n` 是双射）。 -/
theorem card_toProp (P : ∀ n, Set (TruthTable n)) (n : ℕ) :
    (Finset.univ.filter (· ∈ toProp P n)).card
      = (Finset.univ.filter (· ∈ P n)).card := by
  classical
  refine Finset.card_bij (fun f _ => ttEquiv n f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf
  · intro f1 _ f2 _ he
    exact (ttEquiv n).injective he
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨(ttEquiv n).symm t, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (ttEquiv n) ((ttEquiv n).symm t) ∈ P n
      rw [Equiv.apply_symm_apply]
      exact ht, by simp⟩

/-- `Small`（内核，真值表口径）与 `HasCircuitOfSize`（仓库，函数口径）
在 `ttEquiv` 下一致。 -/
theorem small_iff_hasCircuit {n s : ℕ} {f : BoolFn n} :
    Small n s (ttEquiv n f) ↔ HasCircuitOfSize f s := by
  constructor
  · rintro ⟨f', hf', he⟩
    rw [show f' = f from (ttEquiv n).injective he] at hf'
    exact hf'
  · intro hf
    exact ⟨f, hf, rfl⟩

/-! ## 2. 两条算术：`2^(2^n)` 拆分 与 仓库阈值低于一半 -/

/-- `2^(2^n) = 2 · 2^(2^n − 1)`（`2^n ≥ 1` 恒成立）。 -/
theorem pow_two_pow_eq (n : ℕ) : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  calc 2 ^ (2 ^ n) = 2 ^ ((2 ^ n - 1) + 1) := by rw [Nat.sub_add_cancel h1]
    _ = 2 * 2 ^ (2 ^ n - 1) := pow_succ' 2 (2 ^ n - 1)

/-- 仓库阈值严格低于一半：`c ≥ 1, n ≥ 2` 时 `2 · 2^(2^n − c·n) < 2^(2^n)`。
这条精确说明了「仓库 `Large` 允许密度 < ½」，因此它推不出内核的 `≥½`。 -/
theorem repo_threshold_below_half {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    2 * 2 ^ (2 ^ n - c * n) < 2 ^ (2 ^ n) := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have h2nn : 2 ≤ 2 ^ n :=
    Nat.succ_le_of_lt (Nat.one_lt_pow (by omega : n ≠ 0) (by norm_num : (1 : ℕ) < 2))
  have hcn : 2 ≤ c * n := by
    have hnle : n ≤ c * n := by
      have h1 : n * 1 ≤ n * c := Nat.mul_le_mul_left n hc
      have h2 : n * 1 = n := Nat.mul_one n
      have h3 : n * c = c * n := Nat.mul_comm n c
      omega
    omega
  set k := 2 ^ n - c * n with hk
  have hk1 : k + 1 < 2 ^ n := by
    by_cases hle : c * n ≤ 2 ^ n
    · omega
    · push Not at hle
      omega
  have hsplit : 2 ^ (2 ^ n) = 2 ^ (k + 1) * 2 ^ (2 ^ n - (k + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk1)]
  calc 2 * 2 ^ (2 ^ n - c * n) = 2 * 2 ^ k := by rw [hk]
    _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    _ < 2 ^ (k + 1) * 2 ^ (2 ^ n - (k + 1)) := by
        have hb : 1 < 2 ^ (2 ^ n - (k + 1)) := by
          have hpos : 0 < 2 ^ n - (k + 1) := by omega
          exact Nat.one_lt_pow (by omega) (by norm_num : (1 : ℕ) < 2)
        simpa [Nat.mul_one] using
          (Nat.mul_lt_mul_of_pos_left hb (pow_pos (by norm_num : (0 : ℕ) < 2) (k + 1)))
    _ = 2 ^ (2 ^ n) := hsplit.symm

/-! ## 3. 单向换算：内核 `Large` ⇒ 仓库 `Large`（`c = 1`） -/

/-- **内核 ⇒ 仓库（c = 1）**：`≥½` 密度蕴含仓库的 `2^{−n}` 密度。 -/
theorem large_of_core_large {P : ∀ n, Set (TruthTable n)}
    (hL : RRCore.Large P) : PvsNP.Natural.Large (toProp P) := by
  classical
  obtain ⟨n₀, h⟩ := hL
  refine ⟨1, max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hP : 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n) := h n hn0
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have heq : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := pow_two_pow_eq n
  have hhalf : 2 ^ (2 ^ n - 1) ≤ (Finset.univ.filter (· ∈ P n)).card := by omega
  have hexp : 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ n - 1 + n) :=
    pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) (by omega)
  calc 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ n - 1 + n) := hexp
    _ = 2 ^ (2 ^ n - 1) * 2 ^ n := by rw [pow_add]
    _ ≤ (Finset.univ.filter (· ∈ P n)).card * 2 ^ n := Nat.mul_le_mul_right _ hhalf
    _ = (Finset.univ.filter (· ∈ toProp P n)).card * 2 ^ (1 * n) := by
        rw [card_toProp P n, Nat.one_mul]

/-! ## 4. 主定理的仓库版：只能到「存在 / 计数下界」，到不了「一半」 -/

/-- **计数版**：仓库 `Large C` + usefulness ⇒ 「非小电路」那一族的相对密度
同样满足仓库 `Large`（同 `c`）。用 `Natural.Large.mono` 把 `C n` 搬到超集上。 -/
theorem repo_large_useful_count {C : Property} {size : ℕ → ℕ}
    (hL : PvsNP.Natural.Large C)
    (hU : ∀ n (f : BoolFn n), f ∈ C n → ¬ HasCircuitOfSize f (size n)) :
    PvsNP.Natural.Large
      (fun n => {f : BoolFn n | ¬ HasCircuitOfSize f (size n)}) :=
  PvsNP.Natural.Large.mono (C := C) (fun n f hf => hU n f hf) hL

/-- **主定理（仓库 `Large` 版，存在性）**：仓库 `Large` + usefulness ⇒
每个足够大的层上**存在**不是 `size n` 电路能算的真值表。

⚠️ 结论只能是「存在」，**不能**是「至少一半」——仓库 `Large` 的密度 `2^{−cn}`
可能低于 `½`（见文件头与 `repo_threshold_below_half`）。「至少一半」需要 `RRCore.Large`。 -/
theorem exists_not_small_of_repo_large_useful {C : Property} {size : ℕ → ℕ}
    (hL : PvsNP.Natural.Large C)
    (hU : ∀ n (f : BoolFn n), f ∈ C n → ¬ HasCircuitOfSize f (size n)) :
    ∃ n₀, ∀ n ≥ n₀, ∃ f : BoolFn n, ¬ HasCircuitOfSize f (size n) := by
  classical
  obtain ⟨c, n₀, h⟩ := hL
  refine ⟨n₀, fun n hn => ?_⟩
  have hpos : 0 < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  have hc : 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n) := h n hn
  have hne : (Finset.univ.filter (· ∈ C n)).card ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at hc
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact ⟨f, hU n f hf⟩

/-- **内核口径的等价陈述**（沿 `ttEquiv`）：仓库 `Large` 下每大层存在非 `Small` 真值表。 -/
theorem exists_not_small_core_of_repo_large {P : ∀ n, Set (TruthTable n)}
    {size : ℕ → ℕ}
    (hL : PvsNP.Natural.Large (toProp P)) (hU : Useful P size) :
    ∃ n₀, ∀ n ≥ n₀, ∃ t : TruthTable n, ¬ Small n (size n) t := by
  classical
  obtain ⟨c, n₀, h⟩ := hL
  refine ⟨n₀, fun n hn => ?_⟩
  have hpos : 0 < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  have hc := h n hn
  have hne : (Finset.univ.filter (· ∈ toProp P n)).card ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at hc
    omega
  have hPne : (Finset.univ.filter (· ∈ P n)).card ≠ 0 := by
    rw [← card_toProp P n]; exact hne
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hPne)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact ⟨t, hU n t ht⟩

end PvsNP.RRBridge

#print axioms PvsNP.RRBridge.card_toProp
#print axioms PvsNP.RRBridge.small_iff_hasCircuit
#print axioms PvsNP.RRBridge.repo_threshold_below_half
#print axioms PvsNP.RRBridge.large_of_core_large
#print axioms PvsNP.RRBridge.repo_large_useful_count
#print axioms PvsNP.RRBridge.exists_not_small_of_repo_large_useful
#print axioms PvsNP.RRBridge.exists_not_small_core_of_repo_large
