/-
# Natural proofs, counting core (Razborov–Rudich 1997) — 计数内核

## ⚠️ 这份文件证的是什么 / 不是什么

**证的是**：Razborov–Rudich 论证里那块**纯有限组合的计数内核** ——
「一个密度 ≥ 1/2 的性质，其成员一定真实存在；若它同时是 useful 的（成员都不是小电路），
那么在每个足够大的层上，**至少一半**的真值表不是 `size n` 大小的电路能算的」。

**不是**：完整的自然证明屏障（"natural + useful ⇒ 该性质本身是 PRF 的区分器 ⇒ 无 PRF"）。
那一层需要 PRF、敌手、区分优势的形式化，本文件**没有**做，也不假装做过。
本文件里没有任何 PRF 概念；`RazborovRudichStatement`（在 `PvsNP.NaturalProofs` 里）仍然是
未证的 `Prop` 形状，这里既不引用它也不声称它。

## 口径

* `TruthTable n := Fin (2^n) → Bool`：长度 `2^n` 的真值表，直接用 `Fin` 保证有限。
* `Large P`：存在 `n₀`，对所有 `n ≥ n₀`，`2 * |P n| ≥ 2^(2^n)`（即"至少占一半"）。
* `Small n s t`：真值表 `t` 是某个电路规模 `≤ s` 的布尔函数的真值表。
  这里用仓库现成的 `PvsNP.Natural.Circuit` / `HasCircuitOfSize`（不是抽象占位），
  `BoolFn n` 与 `TruthTable n` 之间只用了一个显式双射 `ttEquiv n`（`Fintype.equivFin` 造）。
  ⚠️ `ttEquiv` 的具体枚举是任意的（`noncomputable`，来自选择），但本文件所有结论都是
  **基数**陈述：`Small` 在双射下的像是固定子集的像，基数与选哪个枚举无关。
* `Useful P size`：`P n` 的每个成员都不是 `size n` 电路算的。

## 降级成显式假设 / 修正的地方（诚实标注）

1. 任务卡原文「若 `P n` 至少占一半 ⇒ `P n` 非空**且补集非空**」——**补集非空这一半对所有 `P` 是假的**：
   `P n = univ` 也满足"至少一半"，但补集空。本文件因此给两个诚实的版本：
   * `half_nonempty`：至少一半 ⇒ `P n` 非空（真）；
   * `compl_nonempty_of_ne_univ`：`P n ≠ univ` ⇒ 补集非空（真）；
   * `useful_not_univ`：**在 `Useful` 下**由"至少一个真值表是小电路"（恒真：常值 `false` 是
     size 1 电路）推出 `P n ≠ univ`，于是补集非空。这条把"补集非空"补回到有用的场景里。
2. `Useful` 的定义比任务卡多了 `n` 的显式参数（任务卡 `∀ n f` 漏写 `n` 的全称量化位置），
   语义不变。
3. 没有任何 `sorry` / `admit` / 新增 `axiom`。唯一的非计算定义是 `ttEquiv` 用的 `Fintype.equivFin`。

命名空间用 `PvsNP.RRCore`，避免与 `PvsNP.Natural.Large`（`2^(2^n) ≤ |C|·2^(cn)` 那版）撞名。
-/

import PvsNP.NaturalProofs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

namespace PvsNP.RRCore

attribute [local instance] Classical.propDecidable

open scoped Classical
open PvsNP.Natural

/-! ## 1. 真值表与"小电路" -/

/-- 长度 `n` 的真值表：`2^n` 个输出位。 -/
abbrev TruthTable (n : ℕ) := Fin (2 ^ n) → Bool

/-- `(Fin n → Bool)` 的点数就是 `2^n`。 -/
theorem card_boolVec (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_fin, Fintype.card_bool]

/-- 输入向量到下标的一个枚举双射（任意选一个，只用于把 `BoolFn` 搬到真值表上）。 -/
noncomputable def boolVecFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans (finCongr (card_boolVec n))

/-- `n` 元布尔函数 ≃ 长度 `2^n` 的真值表。 -/
noncomputable def ttEquiv (n : ℕ) : BoolFn n ≃ TruthTable n :=
  (boolVecFin n).arrowCongr (Equiv.refl Bool)

/-- 真值表 `t` 能由规模 `≤ s` 的电路计算。 -/
def Small (n s : ℕ) (t : TruthTable n) : Prop :=
  ∃ f : BoolFn n, HasCircuitOfSize f s ∧ ttEquiv n f = t

/-! ## 2. 两个条件 -/

/-- **Largeness（至少一半版）**：某个 `n₀` 之后，`P n` 至少占全部真值表的一半。 -/
def Large (P : ∀ n, Set (TruthTable n)) : Prop :=
  ∃ n₀, ∀ n ≥ n₀, 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n)

/-- **Usefulness**：`P n` 的每个成员都不是 `size n` 电路能算的函数。 -/
def Useful (P : ∀ n, Set (TruthTable n)) (size : ℕ → ℕ) : Prop :=
  ∀ n (t : TruthTable n), t ∈ P n → ¬ Small n (size n) t

/-! ## 3. 总基数与"至少一半"的基本推论 -/

/-- 真值表总数：`2^(2^n)`。 -/
theorem card_truthTable (n : ℕ) : Fintype.card (TruthTable n) = 2 ^ (2 ^ n) := by
  simp [TruthTable, Fintype.card_fin, Fintype.card_bool]

/-- `P n` 的成员数不超过总数。 -/
theorem card_le_total (P : ∀ n, Set (TruthTable n)) (n : ℕ) :
    (Finset.univ.filter (· ∈ P n)).card ≤ 2 ^ (2 ^ n) := by
  calc (Finset.univ.filter (· ∈ P n)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = Fintype.card (TruthTable n) := Finset.card_univ
    _ = 2 ^ (2 ^ n) := card_truthTable n

/-- `P n` 与其补集的成员数相加等于总数。 -/
theorem card_add_compl (P : ∀ n, Set (TruthTable n)) (n : ℕ) :
    (Finset.univ.filter (· ∈ P n)).card
      + (Finset.univ.filter (fun t => ¬ t ∈ P n)).card = 2 ^ (2 ^ n) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (TruthTable n))) (p := fun t => t ∈ P n)
  rwa [Finset.card_univ, card_truthTable] at h

/-- 至少占一半 ⇒ 成员数 > 0。 -/
theorem half_card_pos {P : ∀ n, Set (TruthTable n)} {n : ℕ}
    (h : 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n)) :
    0 < (Finset.univ.filter (· ∈ P n)).card := by
  have hpos : 0 < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  omega

/-- **至少一半 ⇒ 非空**。（任务卡第 4 条的前半，真证完。） -/
theorem half_nonempty {P : ∀ n, Set (TruthTable n)} {n : ℕ}
    (h : 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n)) :
    ∃ t : TruthTable n, t ∈ P n := by
  have hpos := half_card_pos h
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact ⟨t, ht⟩

/-- **补集非空**：只需 `P n` 不是全集。 -/
theorem compl_nonempty_of_ne_univ {P : ∀ n, Set (TruthTable n)} {n : ℕ}
    (h : P n ≠ Set.univ) : ∃ t : TruthTable n, t ∉ P n := by
  by_contra hc
  push Not at hc
  exact h (Set.eq_univ_iff_forall.mpr hc)

/-- **一半 ⇒ 补集的人数不超过本集**（本集从"至少一半"变成"至少一样多"）。 -/
theorem compl_card_le_of_half {P : ∀ n, Set (TruthTable n)} {n : ℕ}
    (h : 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n)) :
    (Finset.univ.filter (fun t => ¬ t ∈ P n)).card
      ≤ (Finset.univ.filter (· ∈ P n)).card := by
  have hsplit := card_add_compl P n
  omega

/-! ## 4. `Large` 的直接推论 -/

/-- `Large` 的每一层（`n ≥ n₀`）都非空。 -/
theorem large_nonempty {P : ∀ n, Set (TruthTable n)} (hL : Large P) :
    ∃ n₀, ∀ n ≥ n₀, ∃ t : TruthTable n, t ∈ P n := by
  obtain ⟨n₀, h⟩ := hL
  exact ⟨n₀, fun n hn => half_nonempty (h n hn)⟩

/-- **主定理 A（存在性）**：`Large P` ⇒ 存在某一层、某个成员。 -/
theorem large_gives_random_member {P : ∀ n, Set (TruthTable n)} (hL : Large P) :
    ∃ n, ∃ t : TruthTable n, t ∈ P n := by
  obtain ⟨n₀, h⟩ := large_nonempty hL
  obtain ⟨t, ht⟩ := h n₀ le_rfl
  exact ⟨n₀, t, ht⟩

/-- **更强的版本**：`Large P` ⇒ 每层 `n ≥ n₀` 都既有成员，补集也非空
（后者只需该层 `P n ≠ univ`，见 `compl_nonempty_of_ne_univ`）。 -/
theorem large_nonempty_and_compl {P : ∀ n, Set (TruthTable n)} (hL : Large P) :
    ∃ n₀, ∀ n ≥ n₀, (∃ t : TruthTable n, t ∈ P n)
      ∧ (P n ≠ Set.univ → ∃ t : TruthTable n, t ∉ P n) := by
  obtain ⟨n₀, h⟩ := large_nonempty hL
  exact ⟨n₀, fun n hn => ⟨h n hn, fun hne => compl_nonempty_of_ne_univ hne⟩⟩

/-! ## 5. 与仓库 `Circuit` 的接线：常值函数是小电路 -/

/-- 常值 `false` 的真值表总由 size 1 的电路算出，故只要 `1 ≤ s` 它就在 `Small` 里。 -/
theorem small_const_false (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    Small n s (ttEquiv n (fun _ : Fin n → Bool => false)) := by
  obtain ⟨c, hc, hce⟩ := const_false_has_circuit n
  exact ⟨fun _ : Fin n → Bool => false, ⟨c, le_trans hc hs, hce⟩, rfl⟩

/-- **`Useful` 排除全集**：只要 `size n ≥ 1`，有用的性质在该层就不能吞下全部真值表
（因为常值 `false` 是小电路，必须被排除）。于是补集非空。 -/
theorem useful_not_univ {P : ∀ n, Set (TruthTable n)} {size : ℕ → ℕ}
    (hU : Useful P size) {n : ℕ} (hs : 1 ≤ size n) : P n ≠ Set.univ := by
  intro h
  have hmem : ttEquiv n (fun _ : Fin n → Bool => false) ∈ P n := by
    rw [h]; exact Set.mem_univ _
  exact hU n _ hmem (small_const_false n hs)

/-! ## 6. 主定理 B：Large + Useful ⇒ 至少一半真值表不是小电路 -/

/-- **计数核心（Main）**：若 `P` 大且有用，则在每个足够大的层上，
**至少一半**真值表不由 `size n` 电路计算。 -/
theorem large_useful_half_not_small {P : ∀ n, Set (TruthTable n)} {size : ℕ → ℕ}
    (hL : Large P) (hU : Useful P size) :
    ∃ n₀, ∀ n ≥ n₀,
      2 * (Finset.univ.filter (fun t : TruthTable n => ¬ Small n (size n) t)).card
        ≥ 2 ^ (2 ^ n) := by
  obtain ⟨n₀, h⟩ := hL
  refine ⟨n₀, fun n hn => ?_⟩
  have hP : 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n) := h n hn
  have hsub : (Finset.univ.filter (· ∈ P n))
      ⊆ (Finset.univ.filter (fun t : TruthTable n => ¬ Small n (size n) t)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact hU n t ht
  have hcard := Finset.card_le_card hsub
  omega

/-- **推论**：`Large + Useful` ⇒ 每个大层上都**存在**不是 `size n` 电路能算的真值表。 -/
theorem exists_not_small_of_large_useful {P : ∀ n, Set (TruthTable n)} {size : ℕ → ℕ}
    (hL : Large P) (hU : Useful P size) :
    ∃ n₀, ∀ n ≥ n₀, ∃ t : TruthTable n, ¬ Small n (size n) t := by
  obtain ⟨n₀, h⟩ := large_useful_half_not_small hL hU
  refine ⟨n₀, fun n hn => ?_⟩
  have hc := h n hn
  have hpos' : 0 < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  have h2 : 0 < 2 * (Finset.univ.filter
      (fun t : TruthTable n => ¬ Small n (size n) t)).card :=
    lt_of_lt_of_le hpos' hc
  have hne : (Finset.univ.filter
      (fun t : TruthTable n => ¬ Small n (size n) t)).card ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at h2
    exact lt_irrefl 0 h2
  have hpos : 0 < (Finset.univ.filter
      (fun t : TruthTable n => ¬ Small n (size n) t)).card := Nat.pos_of_ne_zero hne
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  exact ⟨t, ht⟩

/-- **对照（诚实标注的边界）**：光有 `Large` 推不出"补集非空"，
因为全集本身就是大的。这条把任务卡里那个过强的说法精确钉住。 -/
theorem large_univ_compl_empty :
    Large (fun n => (Set.univ : Set (TruthTable n)))
      ∧ ∀ n, ¬ ∃ t : TruthTable n, t ∉ (Set.univ : Set (TruthTable n)) := by
  refine ⟨⟨0, fun n _ => ?_⟩, fun n => ?_⟩
  · simp
  · push Not; intro t; exact Set.mem_univ t

end PvsNP.RRCore

#print axioms PvsNP.RRCore.card_truthTable
#print axioms PvsNP.RRCore.card_add_compl
#print axioms PvsNP.RRCore.half_nonempty
#print axioms PvsNP.RRCore.compl_card_le_of_half
#print axioms PvsNP.RRCore.large_gives_random_member
#print axioms PvsNP.RRCore.small_const_false
#print axioms PvsNP.RRCore.useful_not_univ
#print axioms PvsNP.RRCore.large_useful_half_not_small
#print axioms PvsNP.RRCore.exists_not_small_of_large_useful
#print axioms PvsNP.RRCore.large_univ_compl_empty
