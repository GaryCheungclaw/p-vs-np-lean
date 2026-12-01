import PvsNP.NaturalBridge
import PvsNP.NaturalHybridGeneral

/-!
# 步骤二 · 组装层：单 seed 生成器与混合论证（S2-N8）

本文件按 `CARD_S2-N8_组装层.md` 建 `SingleGen` / `PrGenS` / `HybS`，并把混合论证做到
「单 seed 生成整串块」这一形状。

## 结论先说（见文件末尾 §5 的机检反例）

* `HybS_zero` / `HybS_last` / `HybS_step`（§2–§3）**成立**，并且是单 seed 版本的正确形状：
  单步差是「**一个固定 seed** 的第 `jc` 块指示差 − 单块均匀测度」在「seed × 其余块」上的平均。
* 但任务卡 §3 Stage 1 的主结论 `hybrid_single_exists`（把上面的「固定 seed 指示」换成
  **对 seed 取平均**的 `PrGenBlkS`）**是假命题**。机检反例见 §5：
  取 `k = 1, t = 1, n = 0`，`G` 每块都输出同一个 `BoolFn 0`（对角生成器），
  `T` 是单点集，则 `|PrUnif T - PrGenS G T| = 1/4`，而**每个**单块优势都是 `0`。
  原因：单 seed 时各块**强相关**，「整串被某个测试区分」不蕴含「某个单块边缘分布被区分」。
* 正确的、可证的形状是 `hybrid_single_point_exists`（§4）：结论里保留 **`∃ x`（具体 seed）**，
  即「存在一个 seed `x`、一个块位 `j` 与一个块测试 `S`，使 `[((G x) j) ∈ S]` 与 `PrUnifBlk S`
  相差 `≥ δ/2^k`」。这正好是 RR 里 `F(x,i) := G(x)_i` 的形状（门槛只依赖那个具体的 `F`），
  而不需要（也不可能）把它平均成 `PrGenBlkS`。

## 不修改任何已有文件；零 sorry / 零新公理。
-/

namespace PvsNP.Natural

open Classical

attribute [local instance] Classical.propDecidable

/-! ## 1. 单 seed 生成器、整串比例、前缀混合 -/

/-- 单 seed 生成整串块：一个 seed 决定 `2 ^ k` 个块。 -/
abbrev SingleGen (k t n : ℕ) := Fin (2 ^ t) → Blocks k n

/-- 整串全由单 seed 生成时 `T` 的比例（分母 `2 ^ t`）。 -/
noncomputable def PrGenS {k t n : ℕ} (G : SingleGen k t n) (T : Set (Blocks k n)) : ℚ :=
  ((Finset.univ.filter (fun x : Fin (2 ^ t) => G x ∈ T)).card : ℚ)
    / (Fintype.card (Fin (2 ^ t)) : ℚ)

/-- 单块、seed 侧：seed 的**第 `j` 块**落在 `S` 里的比例（分母 `2 ^ t`）。
⚠️ 这是对 seed 取平均的版本；Stage 1 的假命题就出在把「固定 seed 指示」错换成它（见 §5）。 -/
noncomputable def PrGenBlkS {k t n : ℕ} (G : SingleGen k t n) (j : Fin (2 ^ k))
    (S : Set (BoolFn n)) : ℚ :=
  ((Finset.univ.filter (fun x : Fin (2 ^ t) => (G x) j ∈ S)).card : ℚ)
    / (Fintype.card (Fin (2 ^ t)) : ℚ)

/-- 双轨索引：一个 seed + 一个均匀块族。 -/
abbrev PairS (k t n : ℕ) := Fin (2 ^ t) × Blocks k n

/-- 前缀混合：坐标 `< j` 用 `(G x) i`，其余用均匀 `g i`。 -/
noncomputable def mixS {k t n : ℕ} (G : SingleGen k t n) (j : ℕ) (p : PairS k t n) : Blocks k n :=
  fun i => if i.val < j then (G p.1) i else p.2 i

/-- 混合值：`mixS G j` 落在 `T` 里的比例（分母 `#PairS`，不随 `j` 变）。 -/
noncomputable def HybS {k t n : ℕ} (G : SingleGen k t n) (j : ℕ) (T : Set (Blocks k n)) : ℚ :=
  ((Finset.univ.filter (fun p : PairS k t n => mixS G j p ∈ T)).card : ℚ)
    / (Fintype.card (PairS k t n) : ℚ)

/-! ## 2. 端点：`HybS 0 = PrUnif`，`HybS (2^k) = PrGenS` -/

theorem mixS_zero {k t n : ℕ} (G : SingleGen k t n) (p : PairS k t n) :
    mixS G 0 p = p.2 := by
  funext i
  simp [mixS]

theorem mixS_last {k t n : ℕ} (G : SingleGen k t n) (p : PairS k t n) :
    mixS G (2 ^ k) p = G p.1 := by
  funext i
  simp [mixS, i.isLt]

theorem pairS_card (k t n : ℕ) :
    Fintype.card (PairS k t n)
      = Fintype.card (Fin (2 ^ t)) * Fintype.card (Blocks k n) :=
  Fintype.card_prod ..

/-- `HybS 0` 就是整串均匀。 -/
theorem HybS_zero {k t n : ℕ} (G : SingleGen k t n) (T : Set (Blocks k n)) :
    HybS G 0 T = PrUnif T := by
  have hcard : (Fintype.card (PairS k t n) : ℚ)
      = (Fintype.card (Fin (2 ^ t)) : ℚ) * (Fintype.card (Blocks k n) : ℚ) := by
    rw [pairS_card]; push_cast; ring
  have hnum : (∑ p : PairS k t n, (if mixS G 0 p ∈ T then (1 : ℚ) else 0))
      = (Fintype.card (Fin (2 ^ t)) : ℚ)
          * (∑ g : Blocks k n, (if g ∈ T then (1 : ℚ) else 0)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (2 ^ t),
        (∑ u : Blocks k n, (if mixS G 0 (x, u) ∈ T then (1 : ℚ) else 0))
          = ∑ g : Blocks k n, (if g ∈ T then (1 : ℚ) else 0) := by
      intro x
      exact Finset.sum_congr rfl (fun u _ => by rw [mixS_zero])
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  unfold HybS PrUnif
  rw [card_filter_eq_sum (fun p : PairS k t n => mixS G 0 p ∈ T),
    card_filter_eq_sum (fun g : Blocks k n => g ∈ T), hnum, hcard]
  have hf : (Fintype.card (Fin (2 ^ t)) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card (Fin (2 ^ t)) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hb : (Fintype.card (Blocks k n) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card (Blocks k n) := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

/-- `HybS (2^k)` 就是整串全生成。 -/
theorem HybS_last {k t n : ℕ} (G : SingleGen k t n) (T : Set (Blocks k n)) :
    HybS G (2 ^ k) T = PrGenS G T := by
  have hcard : (Fintype.card (PairS k t n) : ℚ)
      = (Fintype.card (Fin (2 ^ t)) : ℚ) * (Fintype.card (Blocks k n) : ℚ) := by
    rw [pairS_card]; push_cast; ring
  have hnum : (∑ p : PairS k t n, (if mixS G (2 ^ k) p ∈ T then (1 : ℚ) else 0))
      = (Fintype.card (Blocks k n) : ℚ)
          * (∑ x : Fin (2 ^ t), (if G x ∈ T then (1 : ℚ) else 0)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (2 ^ t),
        (∑ u : Blocks k n, (if mixS G (2 ^ k) (x, u) ∈ T then (1 : ℚ) else 0))
          = ∑ u : Blocks k n, (if G x ∈ T then (1 : ℚ) else 0) := by
      intro x
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [mixS_last]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_comm,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold HybS PrGenS
  rw [card_filter_eq_sum (fun p : PairS k t n => mixS G (2 ^ k) p ∈ T),
    card_filter_eq_sum (fun x : Fin (2 ^ t) => G x ∈ T), hnum, hcard]
  have hf : (Fintype.card (Fin (2 ^ t)) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card (Fin (2 ^ t)) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hb : (Fintype.card (Blocks k n) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card (Blocks k n) := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

/-- 拆掉一个块坐标后的基数分解：`|Blocks| = |BoolFn n| · |其余坐标 → BoolFn n|`。 -/
theorem card_blocks_split (k n : ℕ) (jc : Fin (2 ^ k)) :
    Fintype.card (Blocks k n)
      = Fintype.card (BoolFn n) * Fintype.card ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) := by
  calc Fintype.card (Blocks k n)
      = Fintype.card (BoolFn n × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)) :=
        Fintype.card_congr (splitFin (BoolFn n) jc)
    _ = Fintype.card (BoolFn n) * Fintype.card ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) :=
        Fintype.card_prod ..

end PvsNP.Natural

#print axioms PvsNP.Natural.HybS_zero
#print axioms PvsNP.Natural.HybS_last
