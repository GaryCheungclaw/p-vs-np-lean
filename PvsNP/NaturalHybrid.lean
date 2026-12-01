import PvsNP.NaturalProofs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# 步骤二 · 混合论证（hybrid argument）的纯计数版 —— N5

Razborov–Rudich 自然证明屏障的数学心脏：**混合论证**（也叫 hybrid / switching lemma 的
"逐块替换"计数形式）。本文件只做**有限集上的纯计数**，不引入任何概率测度。

把 `k + n` 位输入上的布尔函数看成 `2 ^ k` 个**块**，每块是一个 `BoolFn n`（真值表 `2 ^ n` 位）：

```
Blocks k n := Fin (2 ^ k) → BoolFn n
```

* `PrUnif T`：整串在 `Blocks` 上**均匀**时 `T` 的接受比例。
* `PrGen h T`：整串**全部来自生成器** `h : Fin (2^t) → BoolFn n` 时的接受比例
  （seed 元组 `s : Fin (2^k) → Fin (2^t)`，块族 `fun j => h (s j)`）。
* `PrUnifBlk S`：单块在 `BoolFn n` 上均匀时 `S` 的接受比例（分母 `2 ^ (2 ^ n)`）。
* `PrGenBlk h S`：单块取自 `h` 时 `S` 的接受比例（分母 `2 ^ t`）。

## 交付

1. **Stage 1（必做，已完成）**：`hybrid_exists_two` —— `k = 1`（两块）的完整混合论证：
   若整串接受率差 `≥ δ`，则存在一个块位置和一个单块测试，优势 `≥ δ / 2^1`。
2. **Stage 2（一般 `k`）**：见文件末尾说明。

## 证明路线（`k = 1`）

三个混合：`Hyb0 = PrUnif`（两块均匀）、`Hyb1`（第一块来自生成器、第二块均匀）、
`Hyb2 = PrGen`（两块都来自生成器）。三角不等式给出
`|Hyb2 - Hyb0| ≤ |Hyb1 - Hyb0| + |Hyb2 - Hyb1|`，故两段之一 `≥ δ / 2`。
每段之差都能写成「单块测试优势对某个有限集的平均」：
`Hyb1 - Hyb0 = (1/N) ∑_b d(b)`（`d` 是「列剖面」），
`Hyb2 - Hyb1 = (1/M) ∑_s e(s)`（`e` 是「行剖面」）。
用「平均的绝对值 ≤ 最大值」（`exists_abs_ge_abs_avg`，纯 `Finset` 求和）提取一个具体块测试。

⚠️ 分母里的 `2^k`（这里 `2^1`）只来自**混合段数** `2^k`，与块内平均无关。
-/

namespace PvsNP.Natural

open Classical

attribute [local instance] Classical.propDecidable

/-! ## 1. 基本对象 -/

/-- `k + n` 位真值表按 `2 ^ k` 个块分组，每块是一个 `BoolFn n`。 -/
abbrev Blocks (k n : ℕ) := Fin (2 ^ k) → BoolFn n

/-- 整串均匀分布下 `T` 的接受比例（分母 = `Blocks k n` 的基数）。 -/
noncomputable def PrUnif {k n : ℕ} (T : Set (Blocks k n)) : ℚ :=
  ((Finset.univ.filter (· ∈ T)).card : ℚ) / (Fintype.card (Blocks k n) : ℚ)

/-- 整串全来自生成器 `h` 时 `T` 的接受比例（seed 元组 `Fin (2^k) → Fin (2^t)`）。 -/
noncomputable def PrGen {k t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (T : Set (Blocks k n)) : ℚ :=
  ((Finset.univ.filter (fun s : Fin (2 ^ k) → Fin (2 ^ t) => (fun j => h (s j)) ∈ T)).card : ℚ)
    / (Fintype.card (Fin (2 ^ k) → Fin (2 ^ t)) : ℚ)

/-- 单块均匀分布下 `S` 的接受比例（分母 `2 ^ (2 ^ n)`，与 `Large` 的 `card` 同源）。 -/
noncomputable def PrUnifBlk {n : ℕ} (S : Set (BoolFn n)) : ℚ :=
  ((Finset.univ.filter (· ∈ S)).card : ℚ) / 2 ^ (2 ^ n)

/-- 单块取自生成器 `h` 时 `S` 的接受比例（分母 `2 ^ t`）。 -/
noncomputable def PrGenBlk {t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (S : Set (BoolFn n)) : ℚ :=
  ((Finset.univ.filter (fun i : Fin (2 ^ t) => h i ∈ S)).card : ℚ) / 2 ^ t

/-! ## 2. 计数 ↔ 求和：把 `filter.card` 换成指示函数之和 -/

/-- `|BoolFn n| = 2 ^ (2 ^ n)`。（本文件自证一份，名字带后缀以免与 `NaturalTruthTable` /
`NaturalDensity` 里的 `card_boolFn` 撞名。） -/
theorem fintype_card_boolFn (n : ℕ) : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
  simp [BoolFn, Fintype.card_fin, Fintype.card_bool]

/-- `filter` 的基数等于指示函数在 ℚ 上的和。 -/
theorem card_filter_eq_sum {α : Type*} [Fintype α] (p : α → Prop) :
    ((Finset.univ.filter p).card : ℚ) = ∑ x : α, (if p x then (1 : ℚ) else 0) := by
  rw [← Finset.sum_filter (s := (Finset.univ : Finset α)) (p := p) (f := fun _ => (1 : ℚ))]
  simp

/-! ## 3. 抽象「平均 ⇒ 存在」引理（纯 `Finset` 求和） -/

/-- **平均的绝对值 ≤ 最大值**：若 `D = (∑ x, d x) / card`，则存在某个 `i` 使 `|D| ≤ |d i|`。
这是「平均 ⇒ 存在」的核心，只用 `Finset` 求和，不引入概率测度。 -/
theorem exists_abs_ge_abs_avg {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℚ) :
    ∃ i, |(∑ x : ι, d x) / (Fintype.card ι : ℚ)| ≤ |d i| := by
  classical
  obtain ⟨i0, -, hi0⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) (fun i => |d i|) Finset.univ_nonempty
  refine ⟨i0, ?_⟩
  have hcard : (0 : ℚ) < (Fintype.card ι : ℚ) := by exact_mod_cast Fintype.card_pos
  have hle : |∑ x : ι, d x| ≤ (Fintype.card ι : ℚ) * |d i0| := by
    calc |∑ x : ι, d x| ≤ ∑ x : ι, |d x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ι, |d i0| := Finset.sum_le_sum (fun x _ => hi0 x (Finset.mem_univ x))
      _ = (Fintype.card ι : ℚ) * |d i0| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  rw [mul_comm (|d i0|) ((Fintype.card ι : ℚ))]
  exact hle

/-! ## 4. `Blocks 1 n ↔ BoolFn n × BoolFn n` 的双射与计数桥 -/

/-- `Fin 2 → α` 与 `α × α` 的双射（取两块 `g 0`、`g 1`）。 -/
def finTwoArrowEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun g := (g 0, g 1)
  invFun p := fun i => if (i : ℕ) = 0 then p.1 else p.2
  left_inv g := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    simp

/-- `N`（均匀单块的总质量）= `|BoolFn n|`。 -/
def Nq (n : ℕ) : ℚ := (Fintype.card (BoolFn n) : ℚ)

/-- `M`（生成器 seed 的总质量）= `|Fin (2^t)|`。 -/
def Mq (t : ℕ) : ℚ := (Fintype.card (Fin (2 ^ t)) : ℚ)

theorem Nq_pos (n : ℕ) : 0 < Nq n := by
  unfold Nq; exact_mod_cast Fintype.card_pos
theorem Mq_pos (t : ℕ) : 0 < Mq t := by
  unfold Mq; exact_mod_cast Fintype.card_pos

/-- `Nq n = 2 ^ (2 ^ n)`（在 ℚ 上）。 -/
theorem Nq_eq (n : ℕ) : Nq n = (2 : ℚ) ^ (2 ^ n) := by
  unfold Nq
  rw [fintype_card_boolFn, Nat.cast_pow, Nat.cast_ofNat]

/-- `Mq t = 2 ^ t`（在 ℚ 上）。 -/
theorem Mq_eq (t : ℕ) : Mq t = (2 : ℚ) ^ t := by
  unfold Mq
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- 单块指示函数。 -/
noncomputable def bag {β : Type*} (S : Set β) (x : β) : ℚ := if x ∈ S then 1 else 0

/-- `|BoolFn n|` 在 ℚ 上等于 `2 ^ (2 ^ n)`。 -/
theorem card_boolFn_cast (n : ℕ) :
    (Fintype.card (BoolFn n) : ℚ) = (2 : ℚ) ^ (2 ^ n) := by
  rw [fintype_card_boolFn, Nat.cast_pow, Nat.cast_ofNat]

/-- `PrUnifBlk` 的求和形式。 -/
theorem PrUnifBlk_eq {n : ℕ} (S : Set (BoolFn n)) :
    PrUnifBlk S = (∑ y : BoolFn n, bag S y) / Nq n := by
  unfold PrUnifBlk Nq
  rw [card_filter_eq_sum, card_boolFn_cast]
  simp [bag]

/-- `PrGenBlk` 的求和形式。 -/
theorem PrGenBlk_eq {t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (S : Set (BoolFn n)) :
    PrGenBlk h S = (∑ i : Fin (2 ^ t), bag S (h i)) / Mq t := by
  unfold PrGenBlk Mq
  rw [card_filter_eq_sum, Fintype.card_fin]
  push_cast
  simp [bag]

/-! ## 5. 三个混合值（`k = 1`）与伸缩恒等式

* `Hyb0`：两块都均匀；`Hyb1`：第一块来自 `h`、第二块均匀；`Hyb2`：两块都来自 `h`。
* `colSet T b`：固定第二块为 `b` 后的单块测试（变第一块）。
* `rowSet T a`：固定第一块为 `a` 后的单块测试（变第二块）。 -/

/-- 固定第二块为 `b`：第一块任取，得单块测试。 -/
def colSet {n : ℕ} (T : Set (BoolFn n × BoolFn n)) (b : BoolFn n) : Set (BoolFn n) :=
  {y | (y, b) ∈ T}

/-- 固定第一块为 `a`：第二块任取，得单块测试。 -/
def rowSet {n : ℕ} (T : Set (BoolFn n × BoolFn n)) (a : BoolFn n) : Set (BoolFn n) :=
  {y | (a, y) ∈ T}

/-- 两块都均匀下 `T` 的接受比例。 -/
noncomputable def Hyb0 {n : ℕ} (T : Set (BoolFn n × BoolFn n)) : ℚ :=
  (∑ a : BoolFn n, ∑ b : BoolFn n, bag T (a, b)) / (Nq n * Nq n)

/-- 第一块来自 `h`、第二块均匀下的接受比例。 -/
noncomputable def Hyb1 {n t : ℕ} (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (BoolFn n × BoolFn n)) : ℚ :=
  (∑ s : Fin (2 ^ t), ∑ b : BoolFn n, bag T (h s, b)) / (Mq t * Nq n)

/-- 两块都来自 `h` 下的接受比例。 -/
noncomputable def Hyb2 {n t : ℕ} (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (BoolFn n × BoolFn n)) : ℚ :=
  (∑ s : Fin (2 ^ t), ∑ s' : Fin (2 ^ t), bag T (h s, h s')) / (Mq t * Mq t)

/-- 把除数从 `∑` 里提出来：`∑ x, f x / a = (∑ x, f x) / a`（ℚ 上）。 -/
theorem sum_div_rat {ι : Type*} [Fintype ι] (f : ι → ℚ) (a : ℚ) :
    (∑ x : ι, f x / a) = (∑ x : ι, f x) / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- **伸缩第一步**：`Hyb1 - Hyb0` 等于「列剖面优势」对 `b` 的平均（分母 `N`）。 -/
theorem Hyb1_sub_Hyb0 {n t : ℕ} (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (BoolFn n × BoolFn n)) :
    Hyb1 h T - Hyb0 T
      = (∑ b : BoolFn n, (PrGenBlk h (colSet T b) - PrUnifBlk (colSet T b))) / Nq n := by
  have hN := (Nq_pos n).ne'
  have hM := (Mq_pos t).ne'
  simp only [Hyb1, Hyb0, PrGenBlk_eq, PrUnifBlk_eq, bag, colSet, Set.mem_ofPred_eq]
  rw [Finset.sum_sub_distrib, sum_div_rat, sum_div_rat,
    Finset.sum_comm (f := fun b s => if (h s, b) ∈ T then (1 : ℚ) else 0),
    Finset.sum_comm (f := fun b y => if (y, b) ∈ T then (1 : ℚ) else 0)]
  field_simp

/-- **伸缩第二步**：`Hyb2 - Hyb1` 等于「行剖面优势」对 `s` 的平均（分母 `M`）。 -/
theorem Hyb2_sub_Hyb1 {n t : ℕ} (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (BoolFn n × BoolFn n)) :
    Hyb2 h T - Hyb1 h T
      = (∑ s : Fin (2 ^ t),
          (PrGenBlk h (rowSet T (h s)) - PrUnifBlk (rowSet T (h s)))) / Mq t := by
  have hN := (Nq_pos n).ne'
  have hM := (Mq_pos t).ne'
  simp only [Hyb2, Hyb1, PrGenBlk_eq, PrUnifBlk_eq, bag, rowSet, Set.mem_ofPred_eq]
  rw [Finset.sum_sub_distrib, sum_div_rat, sum_div_rat]
  field_simp

/-! ## 6. `Blocks 1 n` ↔ 块对 的桥（把 `PrUnif`/`PrGen` 换成 `Hyb0`/`Hyb2`） -/

/-- `T : Set (Blocks 1 n)` 的块对视图：`p ∈ pairOf T ↔ e.symm p ∈ T`。 -/
def pairOf {n : ℕ} (T : Set (Blocks 1 n)) : Set (BoolFn n × BoolFn n) :=
  {p | (finTwoArrowEquiv (BoolFn n)).symm p ∈ T}

/-- `Fin 2 → α` 上的求和换到 `α × α`。 -/
theorem sum_fin_two_arrow {α : Type*} [Fintype α] (F : (Fin 2 → α) → ℚ) :
    (∑ g : Fin 2 → α, F g) = ∑ p : α × α, F ((finTwoArrowEquiv α).symm p) :=
  Fintype.sum_equiv (finTwoArrowEquiv α) F _ (fun g => by simp)

/-- `|Blocks 1 n| = Nq n * Nq n`（在 ℚ 上）。 -/
theorem Blocks_one_card (n : ℕ) :
    (Fintype.card (Blocks 1 n) : ℚ) = Nq n * Nq n := by
  unfold Blocks Nq
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

/-- `|Fin (2^1) → Fin (2^t)| = Mq t * Mq t`（在 ℚ 上）。 -/
theorem seed_card (t : ℕ) :
    (Fintype.card (Fin (2 ^ 1) → Fin (2 ^ t)) : ℚ) = Mq t * Mq t := by
  have h : (Fintype.card (Fin (2 ^ 1) → Fin (2 ^ t)) : ℚ)
      = (2 : ℚ) ^ t * (2 : ℚ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [h, Mq_eq]

/-- **`Hyb0` 就是整串均匀**：`PrUnif T = Hyb0 (pairOf T)`。 -/
theorem PrUnif_pairOf {n : ℕ} (T : Set (Blocks 1 n)) :
    PrUnif T = Hyb0 (pairOf T) := by
  have hnum : (∑ g : Blocks 1 n, (if g ∈ T then (1 : ℚ) else 0))
      = (∑ a : BoolFn n, ∑ b : BoolFn n, bag (pairOf T) (a, b)) := by
    change (∑ g : Fin 2 → BoolFn n, (if g ∈ T then (1 : ℚ) else 0))
      = (∑ a : BoolFn n, ∑ b : BoolFn n, bag (pairOf T) (a, b))
    rw [sum_fin_two_arrow (α := BoolFn n) (F := fun g => (if g ∈ T then (1 : ℚ) else 0)),
      Fintype.sum_prod_type (f := fun p : BoolFn n × BoolFn n =>
        (if ((finTwoArrowEquiv (BoolFn n)).symm p) ∈ T then (1 : ℚ) else 0))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases hp : ((finTwoArrowEquiv (BoolFn n)).symm (a, b)) ∈ T <;>
      simp [bag, pairOf, hp]
  unfold PrUnif Hyb0
  rw [card_filter_eq_sum, hnum, Blocks_one_card]

/-- **`Hyb2` 就是整串全生成**：`PrGen h T = Hyb2 h (pairOf T)`。 -/
theorem PrGen_pairOf {n t : ℕ} (h : Fin (2 ^ t) → BoolFn n) (T : Set (Blocks 1 n)) :
    PrGen h T = Hyb2 h (pairOf T) := by
  have hnum : (∑ s : Fin (2 ^ 1) → Fin (2 ^ t),
        (if (fun j => h (s j)) ∈ T then (1 : ℚ) else 0))
      = (∑ i : Fin (2 ^ t), ∑ i' : Fin (2 ^ t), bag (pairOf T) (h i, h i')) := by
    change (∑ s : Fin 2 → Fin (2 ^ t), (if (fun j => h (s j)) ∈ T then (1 : ℚ) else 0))
      = (∑ i : Fin (2 ^ t), ∑ i' : Fin (2 ^ t), bag (pairOf T) (h i, h i'))
    rw [sum_fin_two_arrow (α := Fin (2 ^ t))
          (F := fun s => (if (fun j => h (s j)) ∈ T then (1 : ℚ) else 0)),
        Fintype.sum_prod_type (f := fun p : Fin (2 ^ t) × Fin (2 ^ t) =>
          (if (fun j => h (((finTwoArrowEquiv (Fin (2 ^ t))).symm p) j)) ∈ T then (1 : ℚ) else 0))]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
    simp only [bag, pairOf, Set.mem_ofPred_eq]
    have hfun : (fun j => h (((finTwoArrowEquiv (Fin (2 ^ t))).symm (i, i')) j))
        = ((finTwoArrowEquiv (BoolFn n)).symm (h i, h i')) := by
      funext j; fin_cases j <;> simp [finTwoArrowEquiv]
    rw [hfun]
    by_cases hp : ((finTwoArrowEquiv (BoolFn n)).symm (h i, h i')) ∈ T <;> simp [hp]
  unfold PrGen Hyb2
  rw [card_filter_eq_sum, hnum, seed_card]

/-! ## 7. Stage 1：两块（`k = 1`）的完整混合论证 -/

/-- **混合论证（`k = 1`）**：若整串「均匀」与「全来自生成器 `h`」的接受率差 `≥ δ`，
则存在一个块位置和一个单块测试 `S`，优势 `≥ δ / 2`（即 `δ / 2^k`，`k = 1`）。

证明：三角不等式把 `|Hyb2 - Hyb0|` 分摊到两段 `|Hyb1 - Hyb0|`、`|Hyb2 - Hyb1|`，
两段之一 `≥ δ/2`；再把该段写成单块优势对某个有限集（列剖面 / 行剖面）的平均，
用 `exists_abs_ge_abs_avg` 提取一个具体块测试。 -/
theorem hybrid_exists_two {t n : ℕ} (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (Blocks 1 n)) (δ : ℚ)
    (hδ : δ ≤ |PrUnif T - PrGen h T|) :
    ∃ j : Fin (2 ^ 1), ∃ S : Set (BoolFn n),
      δ / 2 ≤ |PrUnifBlk S - PrGenBlk h S| := by
  set T' : Set (BoolFn n × BoolFn n) := pairOf T with hT'
  have hδ' : δ ≤ |Hyb0 T' - Hyb2 h T'| := by
    rw [hT']
    rw [PrUnif_pairOf T, PrGen_pairOf h T] at hδ
    exact hδ
  haveI hneF : Nonempty (BoolFn n) := ⟨fun _ => false⟩
  haveI hneS : Nonempty (Fin (2 ^ t)) := ⟨⟨0, Nat.two_pow_pos t⟩⟩
  have hAB : Hyb1 h T' - Hyb0 T' + (Hyb2 h T' - Hyb1 h T') = Hyb2 h T' - Hyb0 T' := by
    ring
  have htri : δ ≤ |Hyb1 h T' - Hyb0 T'| + |Hyb2 h T' - Hyb1 h T'| := by
    have h1 := abs_add_le (Hyb1 h T' - Hyb0 T') (Hyb2 h T' - Hyb1 h T')
    rw [hAB] at h1
    calc δ ≤ |Hyb0 T' - Hyb2 h T'| := hδ'
      _ = |Hyb2 h T' - Hyb0 T'| := abs_sub_comm _ _
      _ ≤ |Hyb1 h T' - Hyb0 T'| + |Hyb2 h T' - Hyb1 h T'| := h1
  by_cases hc : δ / 2 ≤ |Hyb1 h T' - Hyb0 T'|
  · -- 第一段（列剖面）：在块 0 上提取
    obtain ⟨b, hb⟩ := exists_abs_ge_abs_avg
      (fun b => PrGenBlk h (colSet T' b) - PrUnifBlk (colSet T' b))
    refine ⟨⟨0, by decide⟩, colSet T' b, ?_⟩
    have key : (∑ b, (PrGenBlk h (colSet T' b) - PrUnifBlk (colSet T' b)))
          / (Fintype.card (BoolFn n) : ℚ) = Hyb1 h T' - Hyb0 T' :=
      (Hyb1_sub_Hyb0 h T').symm
    rw [key] at hb
    rw [abs_sub_comm (PrUnifBlk (colSet T' b)) (PrGenBlk h (colSet T' b))]
    exact le_trans hc hb
  · -- 第二段（行剖面）：在块 1 上提取
    push_neg at hc
    have hr : δ / 2 ≤ |Hyb2 h T' - Hyb1 h T'| := by linarith
    obtain ⟨s, hs⟩ := exists_abs_ge_abs_avg
      (fun s => PrGenBlk h (rowSet T' (h s)) - PrUnifBlk (rowSet T' (h s)))
    refine ⟨⟨1, by decide⟩, rowSet T' (h s), ?_⟩
    have key : (∑ s, (PrGenBlk h (rowSet T' (h s)) - PrUnifBlk (rowSet T' (h s))))
          / (Fintype.card (Fin (2 ^ t)) : ℚ) = Hyb2 h T' - Hyb1 h T' :=
      (Hyb2_sub_Hyb1 h T').symm
    rw [key] at hs
    rw [abs_sub_comm (PrUnifBlk (rowSet T' (h s))) (PrGenBlk h (rowSet T' (h s)))]
    exact le_trans hr hs

/-! ## Stage 2（一般 `k`）—— 未完成，说明如下（不给假声明、不留 `sorry`）

把上面 `k = 1` 的做法推广到一般 `k` 需要：

1. 对 `j = 0..2^k` 定义**前缀混合** `Hyb j`：坐标 `i : Fin (2^k)` 中 `i.val < j` 的块来自生成器
   （部分 seed 赋值 `{i // i.val < j} → Fin (2^t)`），其余块均匀（`{i // ¬ i.val < j} → BoolFn n`）。
   需要用子类型 `{i // i.val < j}` 的组合函数、子类型基数（`|{i // i.val < j}| = j`）和
   `Hyb 0 = PrUnif`、`Hyb (2^k) = PrGen`。
2. **伸缩**：`Finset.sum_range_sub` 给 `∑_{j<2^k} (Hyb (j+1) - Hyb j) = Hyb (2^k) - Hyb 0 = PrGen - PrUnif`。
3. **和 ≤ 项数 × 最大**：`|PrGen - PrUnif| ≤ ∑_{j<2^k} |Hyb (j+1) - Hyb j| ≤ 2^k · max_j |…|`，
   于是存在 `j` 使 `|Hyb (j+1) - Hyb j| ≥ δ / 2^k`。
4. **单步提取**：第 `j` 块之外的所有坐标固定时，第 `j` 块上的单块测试 `S_rest`；
   `Hyb (j+1) - Hyb j` 正是 `S_rest` 优势对「其余坐标」的平均，再用 `exists_abs_ge_abs_avg` 提取。

目前的卡点在 **第 1 步的子类型组合与基数记账**（尤其 `Hyb 0`/`Hyb (2^k)` 的端点识别与
`|{i // i.val < j}| = j`），属于纯 `Fin`/`Finset` 机械活，但体量较大，本轮未完成。
本文件**不**声明 `hybrid_exists`，以免留下无法闭合的 `sorry`。
-/

end PvsNP.Natural

/-! ## 公理检查（应当只有 `propext` / `Classical.choice` / `Quot.sound`） -/
#print axioms PvsNP.Natural.hybrid_exists_two
#print axioms PvsNP.Natural.Hyb1_sub_Hyb0
#print axioms PvsNP.Natural.Hyb2_sub_Hyb1
#print axioms PvsNP.Natural.PrUnif_pairOf
#print axioms PvsNP.Natural.PrGen_pairOf
#print axioms PvsNP.Natural.exists_abs_ge_abs_avg
#print axioms PvsNP.Natural.PrUnifBlk_eq
#print axioms PvsNP.Natural.PrGenBlk_eq
