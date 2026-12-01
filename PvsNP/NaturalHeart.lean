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

/-! ## 3. 单步：`HybS (jc+1) - HybS jc` 的精确形状

关键事实：`mixS G (jc.val+1)` 不读均匀分量 `p.2` 的第 `jc` 块，而 `mixS G jc.val` 读它。
把 `p` 拆成「seed `x`」「其余块 `r`」「第 `jc` 块 `z`」，单步差就是

  `∑_{x,r} ([((G x) jc) ∈ S_{x,r}] - PrUnifBlk S_{x,r}) / (2^t · #其余块)`

其中 `S_{x,r}` 是「把第 `jc` 块换成自由变量 `z`」得到的**单块测试**。
注意方括号里是**固定 seed `x` 的指示**（点测度），**不是**对 seed 取平均的 `PrGenBlkS`：
这正是 §5 反例的根源（两者不等，见 §5）。
-/

/-- 把第 `jc` 块换成 `z`、`< jc` 的块取自 seed `x`、`> jc` 的块取自 `r`。 -/
noncomputable def mkS {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (x : Fin (2 ^ t)) (r : {i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) (z : BoolFn n) :
    Blocks k n :=
  fun i => if h : i = jc then z else if i.val < jc.val then (G x) i else r ⟨i, h⟩

/-- 固定 seed `x` 与其余块 `r` 时的单块测试（`z` 是自由变量）。 -/
noncomputable def blkSetS {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (T : Set (Blocks k n)) (q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)) :
    Set (BoolFn n) :=
  {z | mkS G jc q.1 q.2 z ∈ T}

theorem mkS_gen {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (x : Fin (2 ^ t)) (g : Blocks k n) :
    mkS G jc x (fun i => g i.1) ((G x) jc) = mixS G (jc.val + 1) (x, g) := by
  funext i
  simp only [mkS, mixS]
  by_cases hi : i = jc
  · subst hi; simp
  · have hv : i.val ≠ jc.val := fun hh => hi (Fin.ext hh)
    by_cases hlt : i.val < jc.val
    · rw [dif_neg hi, if_pos hlt, if_pos (by omega)]
    · rw [dif_neg hi, if_neg hlt, if_neg (by omega)]

theorem mkS_at {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (x : Fin (2 ^ t)) (g : Blocks k n) :
    mkS G jc x (fun i => g i.1) (g jc) = mixS G jc.val (x, g) := by
  funext i
  simp only [mkS, mixS]
  by_cases hi : i = jc
  · subst hi; simp
  · have hv : i.val ≠ jc.val := fun hh => hi (Fin.ext hh)
    by_cases hlt : i.val < jc.val
    · rw [dif_neg hi, if_pos hlt]
    · rw [dif_neg hi, if_neg hlt]

/-- `∑_y [y ∈ S] = |BoolFn n| · PrUnifBlk S`。 -/
theorem sum_ind_eq_card_mul_PrUnifBlk {n : ℕ} (S : Set (BoolFn n)) :
    (∑ y : BoolFn n, (if y ∈ S then (1 : ℚ) else 0))
      = (Fintype.card (BoolFn n) : ℚ) * PrUnifBlk S := by
  have hpos : (0 : ℚ) < Nq n := Nq_pos n
  rw [PrUnifBlk_eq]
  field_simp
  rw [card_boolFn_cast]
  simp [bag]
  rw [Nq_eq]
  ring

/-- 生成器端点：`HybS (jc+1)` 的分子 `= |BoolFn n| · ∑_{x,r} [点 ∈ 块测试]`。 -/
theorem HybS_succ_num {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (T : Set (Blocks k n)) :
    ((Finset.univ.filter (fun p : PairS k t n => mixS G (jc.val + 1) p ∈ T)).card : ℚ)
      = (Fintype.card (BoolFn n) : ℚ)
          * ((Finset.univ.filter (fun q : Fin (2 ^ t) ×
                ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
              mkS G jc q.1 q.2 ((G q.1) jc) ∈ T)).card : ℚ) := by
  rw [card_filter_eq_sum (fun p : PairS k t n => mixS G (jc.val + 1) p ∈ T),
    card_filter_eq_sum (fun q : Fin (2 ^ t) ×
      ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
      mkS G jc q.1 q.2 ((G q.1) jc) ∈ T)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 : (∑ g : Blocks k n,
        (if mixS G (jc.val + 1) (x, g) ∈ T then (1 : ℚ) else 0))
      = ∑ g : Blocks k n,
        (if mkS G jc x (fun i => g i.1) ((G x) jc) ∈ T then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl (fun g _ => by rw [mkS_gen])
  rw [h1]
  rw [sum_fin_split (α := BoolFn n) jc
    (fun g => (if mkS G jc x (fun i => g i.1) ((G x) jc) ∈ T then (1 : ℚ) else 0))]
  have hstep : ∀ (v : BoolFn n) (r : {i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
      (if mkS G jc x (fun i => (splitFin (BoolFn n) jc).symm (v, r) i.1) ((G x) jc) ∈ T
        then (1 : ℚ) else 0)
      = (if mkS G jc x r ((G x) jc) ∈ T then (1 : ℚ) else 0) := by
    intro v r
    rw [show (fun i : {i : Fin (2 ^ k) // i ≠ jc} =>
          (splitFin (BoolFn n) jc).symm (v, r) i.1) = r from
        splitFin_symm_apply_snd jc v r]
  rw [show (∑ v : BoolFn n, ∑ r : ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
        (if mkS G jc x (fun i => (splitFin (BoolFn n) jc).symm (v, r) i.1) ((G x) jc) ∈ T
          then (1 : ℚ) else 0))
      = (∑ v : BoolFn n, ∑ r : ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
        (if mkS G jc x r ((G x) jc) ∈ T then (1 : ℚ) else 0)) from
      Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun r _ => hstep v r))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (BoolFn n)))
    (t := (Finset.univ : Finset ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)))
    (f := fun (_ : BoolFn n) (_ : {i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
      (if mkS G jc x _ ((G x) jc) ∈ T then (1 : ℚ) else 0))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- 均匀端点：`HybS jc.val` 的分子 `= |BoolFn n| · ∑_{x,r} PrUnifBlk（块测试）`。 -/
theorem HybS_at_num {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (T : Set (Blocks k n)) :
    ((Finset.univ.filter (fun p : PairS k t n => mixS G jc.val p ∈ T)).card : ℚ)
      = (Fintype.card (BoolFn n) : ℚ)
          * (∑ q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
              PrUnifBlk (blkSetS G jc T q)) := by
  rw [card_filter_eq_sum (fun p : PairS k t n => mixS G jc.val p ∈ T)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 : (∑ g : Blocks k n,
        (if mixS G jc.val (x, g) ∈ T then (1 : ℚ) else 0))
      = ∑ g : Blocks k n,
        (if mkS G jc x (fun i => g i.1) (g jc) ∈ T then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl (fun g _ => by rw [mkS_at])
  rw [h1]
  rw [sum_fin_split (α := BoolFn n) jc
    (fun g => (if mkS G jc x (fun i => g i.1) (g jc) ∈ T then (1 : ℚ) else 0))]
  have hstep : ∀ (v : BoolFn n) (r : {i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
      (if mkS G jc x (fun i => (splitFin (BoolFn n) jc).symm (v, r) i.1)
          ((splitFin (BoolFn n) jc).symm (v, r) jc) ∈ T then (1 : ℚ) else 0)
      = (if v ∈ blkSetS G jc T (x, r) then (1 : ℚ) else 0) := by
    intro v r
    rw [splitFin_symm_apply_fst jc v r,
      show (fun i : {i : Fin (2 ^ k) // i ≠ jc} =>
          (splitFin (BoolFn n) jc).symm (v, r) i.1) = r from
        splitFin_symm_apply_snd jc v r]
    rfl
  rw [show (∑ v : BoolFn n, ∑ r : ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
        (if mkS G jc x (fun i => (splitFin (BoolFn n) jc).symm (v, r) i.1)
            ((splitFin (BoolFn n) jc).symm (v, r) jc) ∈ T then (1 : ℚ) else 0))
      = (∑ v : BoolFn n, ∑ r : ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
        (if v ∈ blkSetS G jc T (x, r) then (1 : ℚ) else 0)) from
      Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun r _ => hstep v r))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (BoolFn n)))
    (t := (Finset.univ : Finset ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)))
    (f := fun (v : BoolFn n) (r : {i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
      (if v ∈ blkSetS G jc T (x, r) then (1 : ℚ) else 0))]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => sum_ind_eq_card_mul_PrUnifBlk (blkSetS G jc T (x, r)))

/-- **单步恒等式（单 seed）**：
`HybS (jc+1) - HybS jc` 等于「固定 seed 的第 `jc` 块指示 − 单块均匀测度」在
「seed × 其余块」上的平均（分母 `2^t · #其余块`）。 -/
theorem HybS_step {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (T : Set (Blocks k n)) :
    HybS G (jc.val + 1) T - HybS G jc.val T
      = (∑ q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
          ((if mkS G jc q.1 q.2 ((G q.1) jc) ∈ T then (1 : ℚ) else 0)
            - PrUnifBlk (blkSetS G jc T q)))
        / ((Fintype.card (Fin (2 ^ t)) : ℚ)
            * Fintype.card ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)) := by
  have hpair : (Fintype.card (PairS k t n) : ℚ)
      = (Fintype.card (Fin (2 ^ t)) : ℚ)
        * ((Fintype.card (BoolFn n) : ℚ)
            * Fintype.card ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)) := by
    rw [pairS_card, card_blocks_split (k := k) (n := n) jc]
    push_cast; ring
  have hseed : (Fintype.card (Fin (2 ^ t)) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card (Fin (2 ^ t)) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hN : (Fintype.card (BoolFn n) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card (BoolFn n) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hrest : (Fintype.card ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) : ℚ) ≠ 0 := by
    have h : 0 < Fintype.card ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) := Fintype.card_pos
    exact_mod_cast h.ne'
  unfold HybS
  rw [div_sub_div_same, HybS_succ_num, HybS_at_num, hpair]
  have hkey : ((Fintype.card (BoolFn n) : ℚ)
        * ((Finset.univ.filter (fun q : Fin (2 ^ t) ×
              ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
            mkS G jc q.1 q.2 ((G q.1) jc) ∈ T)).card : ℚ)
      - (Fintype.card (BoolFn n) : ℚ)
        * (∑ q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
            PrUnifBlk (blkSetS G jc T q)))
      = (Fintype.card (BoolFn n) : ℚ)
        * (∑ q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
            ((if mkS G jc q.1 q.2 ((G q.1) jc) ∈ T then (1 : ℚ) else 0)
              - PrUnifBlk (blkSetS G jc T q))) := by
    rw [card_filter_eq_sum (fun q : Fin (2 ^ t) ×
      ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
      mkS G jc q.1 q.2 ((G q.1) jc) ∈ T)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => by ring)
  rw [hkey]
  field_simp

end PvsNP.Natural

#print axioms PvsNP.Natural.HybS_zero
#print axioms PvsNP.Natural.HybS_last
#print axioms PvsNP.Natural.HybS_step
