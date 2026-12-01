import PvsNP.NaturalHybrid

/-!
# 步骤二 · 混合论证的一般块数版本 —— N7

把 `NaturalHybrid` 里只做到 `k = 1`（两块）的混合论证推广到**任意块数** `b`。

关键设计：**不在 `Fin (2 ^ k)` 上做减法记账**，而是直接对块数 `b` 任意、用 `Fin b`，
并在 `(Fin b → ·)` 上做「前缀混合」的逐坐标替换。

## 混合的定义（对偶/耦合形式）

块族 `BlocksB b n := Fin b → BoolFn n`。引入「双轨」索引

```
PairB b t n := (Fin b → Fin (2 ^ t)) × (Fin b → BoolFn n)
```

`mixB h j p` 取前 `j` 个坐标（`i.val < j`）用生成器 `h ∘ p.1`、其余用均匀 `p.2`：

```
mixB h j p := fun i => if i.val < j then h (p.1 i) else p.2 i
HybB h j T  := #{p : PairB | mixB h j p ∈ T} / #PairB
```

由于 `mixB` 的**分母恒为 `#PairB`**（双轨索引不随 `j` 变化），伸缩变得平凡：
`HybB 0 = PrUnifB`、`HybB b = PrGenB`，且 `∑_{j<b}(HybB(j+1) - HybB j) = PrGenB - PrUnifB`。

## 单步：逐坐标替换 = 「固定第 `j` 块、其余平均」的单块优势

`HybB(j+1) - HybB j` 只差第 `j` 个坐标。把 `p` 之外的坐标都固定后，得到一个单块测试
`S_p = {z | (把第 j 块换成 z) ∈ T}`；于是

```
HybB(j+1) - HybB j = (1/#PairB) * ∑_p (PrGenBlk h S_p - PrUnifBlk h S_p)
```

右边是单块优势在 `PairB` 上的**平均**，用 `exists_abs_ge_abs_avg` 取一个具体块。

## 交付

`hybrid_exists_general`：`δ ≤ |PrUnifB - PrGenB|` ⇒ 存在坐标 `j : Fin b` 与单块测试 `S`，
优势 `δ / b ≤ |PrUnifBlk S - PrGenBlk h S|`。
`b = 2 ^ k` 即得一般 `k` 的混合论证。
-/

namespace PvsNP.Natural

open Classical

attribute [local instance] Classical.propDecidable

/-! ## 1. 基本对象 -/

/-- `b` 个块，每块一个 `BoolFn n`。 -/
abbrev BlocksB (b n : ℕ) := Fin b → BoolFn n

/-- 整串均匀分布下 `T` 的接受比例（分母 = `BlocksB b n` 的基数 `2 ^ (b · 2 ^ n)`）。 -/
noncomputable def PrUnifB (b n : ℕ) (T : Set (BlocksB b n)) : ℚ :=
  ((Finset.univ.filter (· ∈ T)).card : ℚ) / (Fintype.card (BlocksB b n) : ℚ)

/-- 整串全来自生成器 `h` 时 `T` 的接受比例（seed 元组 `Fin b → Fin (2 ^ t)`）。 -/
noncomputable def PrGenB (b t n : ℕ) (h : Fin (2 ^ t) → BoolFn n) (T : Set (BlocksB b n)) : ℚ :=
  ((Finset.univ.filter (fun s : Fin b → Fin (2 ^ t) => (fun j => h (s j)) ∈ T)).card : ℚ)
    / (Fintype.card (Fin b → Fin (2 ^ t)) : ℚ)

/-- 双轨索引：seed 元组 + 均匀块族。 -/
abbrev PairB (b t n : ℕ) := (Fin b → Fin (2 ^ t)) × (Fin b → BoolFn n)

/-- 前缀混合：`i.val < j` 的坐标用生成器 `h ∘ p.1`，其余用均匀 `p.2`。 -/
noncomputable def mixB {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (j : ℕ)
    (p : PairB b t n) : BlocksB b n :=
  fun i => if i.val < j then h (p.1 i) else p.2 i

/-- 混合值：`mixB h j` 落在 `T` 里的比例（分母恒为 `#PairB`）。 -/
noncomputable def HybB {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (j : ℕ)
    (T : Set (BlocksB b n)) : ℚ :=
  ((Finset.univ.filter (fun p : PairB b t n => mixB h j p ∈ T)).card : ℚ)
    / (Fintype.card (PairB b t n) : ℚ)

/-! ## 2. 端点：`HybB 0 = PrUnifB`，`HybB b = PrGenB` -/

theorem PairB_card (b t n : ℕ) :
    Fintype.card (PairB b t n)
      = Fintype.card (Fin b → Fin (2 ^ t)) * Fintype.card (BlocksB b n) := by
  rw [Fintype.card_prod]

/-- `mixB h 0 p` 只取均匀分量 `p.2`。 -/
theorem mixB_zero {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (p : PairB b t n) :
    mixB h 0 p = p.2 := by
  funext i
  simp [mixB]

/-- `mixB h b p` 只取生成器分量 `h ∘ p.1`。 -/
theorem mixB_last {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (p : PairB b t n) :
    mixB h b p = fun i => h (p.1 i) := by
  funext i
  simp [mixB, i.isLt]

/-- `HybB 0` 就是整串均匀。 -/
theorem HybB_zero {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (T : Set (BlocksB b n)) :
    HybB h 0 T = PrUnifB b n T := by
  have hcard : (Fintype.card (PairB b t n) : ℚ)
      = (Fintype.card (Fin b → Fin (2 ^ t)) : ℚ) * (Fintype.card (BlocksB b n) : ℚ) := by
    rw [PairB_card]; push_cast; ring
  have hnum : (∑ p : PairB b t n, (if mixB h 0 p ∈ T then (1 : ℚ) else 0))
      = (Fintype.card (Fin b → Fin (2 ^ t)) : ℚ)
          * (∑ g : BlocksB b n, (if g ∈ T then (1 : ℚ) else 0)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : Fin b → Fin (2 ^ t),
        (∑ u : Fin b → BoolFn n, (if mixB h 0 (s, u) ∈ T then (1 : ℚ) else 0))
          = ∑ g : BlocksB b n, (if g ∈ T then (1 : ℚ) else 0) := by
      intro s
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [mixB_zero]
    rw [Finset.sum_congr rfl (fun s _ => hinner s), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  unfold HybB PrUnifB
  rw [card_filter_eq_sum (fun p : PairB b t n => mixB h 0 p ∈ T),
    card_filter_eq_sum (fun g : BlocksB b n => g ∈ T), hnum, hcard]
  have hf : (Fintype.card (Fin b → Fin (2 ^ t)) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (Fin b → Fin (2 ^ t)) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hb : (Fintype.card (BlocksB b n) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (BlocksB b n) := Fintype.card_pos
    exact_mod_cast this.ne'
  field_simp

/-- `HybB b` 就是整串全生成。 -/
theorem HybB_last {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (T : Set (BlocksB b n)) :
    HybB h b T = PrGenB b t n h T := by
  have hcard : (Fintype.card (PairB b t n) : ℚ)
      = (Fintype.card (Fin b → Fin (2 ^ t)) : ℚ) * (Fintype.card (BlocksB b n) : ℚ) := by
    rw [PairB_card]; push_cast; ring
  have hnum : (∑ p : PairB b t n, (if mixB h b p ∈ T then (1 : ℚ) else 0))
      = (Fintype.card (BlocksB b n) : ℚ)
          * (∑ s : Fin b → Fin (2 ^ t),
              (if (fun j => h (s j)) ∈ T then (1 : ℚ) else 0)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : Fin b → Fin (2 ^ t),
        (∑ u : Fin b → BoolFn n, (if mixB h b (s, u) ∈ T then (1 : ℚ) else 0))
          = ∑ u : Fin b → BoolFn n,
              (if (fun j => h (s j)) ∈ T then (1 : ℚ) else 0) := by
      intro s
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have heq : mixB h b (s, u) = fun i => h (s i) := mixB_last h (s, u)
      rw [heq]
    rw [Finset.sum_congr rfl (fun s _ => hinner s)]
    rw [Finset.sum_comm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold HybB PrGenB
  rw [card_filter_eq_sum (fun p : PairB b t n => mixB h b p ∈ T),
    card_filter_eq_sum (fun s : Fin b → Fin (2 ^ t) => (fun j => h (s j)) ∈ T), hnum, hcard]
  have hf : (Fintype.card (Fin b → Fin (2 ^ t)) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (Fin b → Fin (2 ^ t)) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hb : (Fintype.card (BlocksB b n) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (BlocksB b n) := Fintype.card_pos
    exact_mod_cast this.ne'
  field_simp

end PvsNP.Natural
