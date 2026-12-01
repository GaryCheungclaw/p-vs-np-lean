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
    · rw [dite_eq_right hi, ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [dite_eq_right hi, ite_eq_right hlt, ite_eq_right (by omega)]

theorem mkS_at {k t n : ℕ} (G : SingleGen k t n) (jc : Fin (2 ^ k))
    (x : Fin (2 ^ t)) (g : Blocks k n) :
    mkS G jc x (fun i => g i.1) (g jc) = mixS G jc.val (x, g) := by
  funext i
  simp only [mkS, mixS]
  by_cases hi : i = jc
  · subst hi; simp
  · have hv : i.val ≠ jc.val := fun hh => hi (Fin.ext hh)
    by_cases hlt : i.val < jc.val
    · rw [dite_eq_right hi, ite_eq_left hlt]
    · rw [dite_eq_right hi, ite_eq_right hlt]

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

/-! ## 4. 可证的主定理：保留具体 seed 的点测度版本 -/

/-- **单 seed 混合论证（正确、可证）**：整串优势 `δ` ⇒ 存在一个**具体 seed** `x`、一个块位
`j : Fin (2^k)` 与一个单块测试 `S : Set (BoolFn n)`，使

  `δ / 2^k ≤ | [((G x) j) ∈ S] - PrUnifBlk S |`

左边方括号是**固定 seed `x` 的指示**（0/1 点测度）。这一条是 RR 里 `F(x,i) := G(x)_i`
的形状：优势的门槛只用**一个** `F`，不需要对 seed 取平均。`δ / 2^k` 的分母 `2^k` 只来自
伸缩的步数（`k` 个块位），与块内测度无关。 -/
theorem hybrid_single_point_exists {k t n : ℕ} (hk : 0 < 2 ^ k)
    (G : SingleGen k t n) (T : Set (Blocks k n)) (δ : ℚ)
    (hδ : δ ≤ |PrUnif T - PrGenS G T|) :
    ∃ x : Fin (2 ^ t), ∃ j : Fin (2 ^ k), ∃ S : Set (BoolFn n),
      δ / 2 ^ k ≤ |(if (G x) j ∈ S then (1 : ℚ) else 0) - PrUnifBlk S| := by
  -- 1) 伸缩：`∑_{j<2^k} (HybS(j+1) - HybS j) = PrGenS - PrUnif`，再取绝对值
  have hsum : δ ≤ ∑ j ∈ Finset.range (2 ^ k), |HybS G (j + 1) T - HybS G j T| := by
    have hchain : (∑ j ∈ Finset.range (2 ^ k), (HybS G (j + 1) T - HybS G j T))
        = PrGenS G T - PrUnif T := by
      rw [Finset.sum_range_sub (fun j => HybS G j T) (2 ^ k), HybS_last, HybS_zero]
    calc δ ≤ |PrUnif T - PrGenS G T| := hδ
      _ = |PrGenS G T - PrUnif T| := abs_sub_comm _ _
      _ = |∑ j ∈ Finset.range (2 ^ k), (HybS G (j + 1) T - HybS G j T)| := by rw [hchain]
      _ ≤ ∑ j ∈ Finset.range (2 ^ k), |HybS G (j + 1) T - HybS G j T| :=
          Finset.abs_sum_le_sum_abs _ _
  -- 2) 鸽巢：某一步 ≥ δ / 2^k
  obtain ⟨j, hjmem, hjge⟩ :=
    exists_of_sum_abs hk (fun j => HybS G (j + 1) T - HybS G j T) δ hsum
  -- 3) 该步 = 单块点优势在「seed × 其余块」上的平均；用平均⇒存在取一项
  let jc : Fin (2 ^ k) := ⟨j, Finset.mem_range.mp hjmem⟩
  have hstep : HybS G (j + 1) T - HybS G j T
      = (∑ q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n),
          ((if mkS G jc q.1 q.2 ((G q.1) jc) ∈ T then (1 : ℚ) else 0)
            - PrUnifBlk (blkSetS G jc T q)))
        / (Fintype.card (Fin (2 ^ t) ×
            ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)) : ℚ) := by
    rw [HybS_step G jc T, Fintype.card_prod]
    push_cast
    ring_nf
  have hne : Nonempty (Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n)) :=
    ⟨⟨⟨0, Nat.two_pow_pos t⟩, fun _ => fun _ => false⟩⟩
  obtain ⟨q, hq⟩ :=
    @exists_abs_ge_abs_avg (Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n))
      (inferInstance) hne
      (fun q : Fin (2 ^ t) × ({i : Fin (2 ^ k) // i ≠ jc} → BoolFn n) =>
      ((if mkS G jc q.1 q.2 ((G q.1) jc) ∈ T then (1 : ℚ) else 0)
        - PrUnifBlk (blkSetS G jc T q)))
  refine ⟨q.1, jc, blkSetS G jc T q, ?_⟩
  rw [hstep] at hjge
  rw [Nat.cast_pow] at hjge
  exact le_trans hjge hq

/-! ## 5. 接 `C`：块化、避开性质、以及（点测度版的）心脏

⚠️ 任务卡 §3 的 `blockSet` 原文 `{g | blocksOf (concatFn g) ∈ C (k + n)}` 有两处类型错误
（`concatFn` 的值域是 `(Fin (2^k) × Fin (2^n)) → Bool`，不是 `BoolFn (k+n)`；且左边是 `Blocks`、
右边是 `Set (BoolFn (k+n))`）。这里取它在「块分解双射」下的正确含义：`concatFnSplit g ∈ C (k+n)`。 -/

/-- `C` 在 `k + n` 层的块化版本（用 `concatFnSplit`，与 `blocksOf` 互逆）。 -/
noncomputable def blockSet (C : Property) (k n : ℕ) : Set (Blocks k n) :=
  {g | concatFnSplit g ∈ C (k + n)}

/-- 块化不改变均匀测度：`PrUnif (blockSet C k n) = PrU C (k + n)`。 -/
theorem PrUnif_blockSet (C : Property) (k n : ℕ) :
    PrUnif (blockSet C k n) = PrU C (k + n) := by
  rw [PrUnif_eq_PrU]
  have hlev : unifLift (blockSet C k n) (k + n) = C (k + n) := by
    rw [unifLift_apply]
    ext f
    show blocksOf f ∈ blockSet C k n ↔ f ∈ C (k + n)
    unfold blockSet
    rw [Set.mem_ofPred_eq, concatFnSplit_blocksOf]
  unfold PrU
  rw [hlev]

/-- 生成器避开 `C`：每个 seed 拼出来的整串都不在 `C` 里。 -/
def AvoidsProperty {t : ℕ} (C : Property) (k n : ℕ) (G : SingleGen k t n) : Prop :=
  ∀ x, concatFnSplit (G x) ∉ C (k + n)

/-- 避开 `C` ⇒ 整串比例为零。 -/
theorem PrGenS_zero_of_avoids {k t n : ℕ} {C : Property} {G : SingleGen k t n}
    (h : AvoidsProperty C k n G) : PrGenS G (blockSet C k n) = 0 := by
  unfold PrGenS
  have hemp : (Finset.univ.filter (fun x : Fin (2 ^ t) => G x ∈ blockSet C k n)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    show concatFnSplit (G x) ∉ C (k + n)
    exact h x
  rw [hemp]
  simp

/-- `PrUnif` 非负。 -/
theorem PrUnif_nonneg {k n : ℕ} (T : Set (Blocks k n)) : (0 : ℚ) ≤ PrUnif T := by
  unfold PrUnif
  positivity

/-- **心脏（点测度版，可证）**：`Large C` + 生成器避开 `C` ⇒ 存在一个具体 seed `x`、块位 `j`
与块测试 `S`，使固定 seed 的第 `j` 块指示与单块均匀测度相差 `≥ 2^{-c(k+n)}/2^k`。

这正是 RR 的量化结论（`F(x,i) := G(x)_i` 的块位测试），也是 Stage 2 的**正确**替身：
任务卡把它写成 `PrGenBlkS`（对 seed 取平均）后就成了假命题（反例见 §6）。 -/
theorem heart_point_advantage {k t : ℕ} (hk : 0 < 2 ^ k) (C : Property) (hc : Large C) :
    ∃ c n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : SingleGen k t n), AvoidsProperty C k n G →
      ∃ x : Fin (2 ^ t), ∃ j : Fin (2 ^ k), ∃ S : Set (BoolFn n),
        (1 : ℚ) / 2 ^ (c * (k + n)) / 2 ^ k
          ≤ |(if (G x) j ∈ S then (1 : ℚ) else 0) - PrUnifBlk S| := by
  obtain ⟨c, n₀, hc'⟩ := hc
  refine ⟨c, n₀, fun n hn G hAvoid => ?_⟩
  have hkn : n₀ ≤ k + n := by omega
  have hlarge := prU_lower_of_large C hc' (k + n) hkn
  rw [← PrUnif_blockSet] at hlarge
  have hzero : PrGenS G (blockSet C k n) = 0 := PrGenS_zero_of_avoids hAvoid
  have hδ : (1 : ℚ) / 2 ^ (c * (k + n))
      ≤ |PrUnif (blockSet C k n) - PrGenS G (blockSet C k n)| := by
    rw [hzero, sub_zero, abs_of_nonneg (PrUnif_nonneg _)]
    exact hlarge
  obtain ⟨x, j, S, hS⟩ :=
    hybrid_single_point_exists hk G (blockSet C k n) ((1 : ℚ) / 2 ^ (c * (k + n))) hδ
  exact ⟨x, j, S, hS⟩

/-! ## 6. 机检反例：任务卡 Stage 1 的主结论是假命题

任务卡想要

```lean
∃ j S, δ / 2^k ≤ |PrUnifBlk S - PrGenBlkS G j S|      -- PrGenBlkS 对 seed 取平均
```

但单 seed 时各块**强相关**：整串被区分不蕴含任何单块**边缘分布**被区分。反例（k=1, t=1, n=0）：

* `BoolFn 0` 只有两个元素（常 false / 常 true），用双射 `eEquiv : Fin 2 ≃ BoolFn 0` 索引；
* 生成器 `G1 x := fun _ => eEquiv x`（两块都等于 `eEquiv x`，即「对角生成器」）；
* 测试 `T1 := {p1}`，`p1 := fun _ => eEquiv 0`（单点）；
* 则 `PrGenS G1 T1 = 1/2`（只有 `x = 0` 命中），`PrUnif T1 = 1/4`，优势 `δ = 1/4`；
* 但每个单块边缘都是**均匀**的：`PrGenBlkS G1 j S = |S|/2 = PrUnifBlk S`，优势恒为 `0`；
* 结论要求 `(1/4)/2 = 1/8 ≤ 0`，矛盾。

所以 Stage 1 的 `hybrid_single_exists` **不可证**；正确的可证形状是 §4 的 `hybrid_single_point_exists`
（保留 `∃ x`，把平均换成点指示）。Stage 2 的 `heart_advantage` 的**结论式子与上面同形**
（只把 `T` 换成 `blockSet C k n`、额外要求 `Large C` 与「避开」），§5 的 `heart_point_advantage`
是它的正确替身。Stage 2 版本的机检反例见 §7 第 4 条的说明（需要额外造一个 `Large` 的 `C`）。 -/

namespace HeartCounterexample

/-- 取值探针：`Fin 0 → Bool` 的唯一元素。 -/
def E0 : Fin 0 → Bool := fun i => i.elim0

/-- `Fin 2 ≃ BoolFn 0`（`BoolFn 0` 恰有两个元素）。 -/
noncomputable def eEquiv : Fin 2 ≃ BoolFn 0 :=
  (Fintype.equivOfCardEq (α := BoolFn 0) (β := Fin 2) (by
    rw [fintype_card_boolFn, Fintype.card_fin]
    norm_num)).symm

/-- 对角生成器：每个 seed 输出的两块都等于 `eEquiv x`。 -/
noncomputable def G1 : SingleGen 1 1 0 := fun x => fun _ => eEquiv x

/-- 单点：两块都等于 `eEquiv 0` 的整串。 -/
noncomputable def p1 : Blocks 1 0 := fun _ => eEquiv 0

/-- 单点集 `{p1}`。 -/
def T1 : Set (Blocks 1 0) := {p1}

/-- 单块边缘：seed 第 `j` 块落在 `S` 的比例 = `S` 的均匀测度（因为 `eEquiv` 是双射）。 -/
theorem card_seed_eq (S : Set (BoolFn 0)) :
    (Finset.univ.filter (fun x : Fin (2 ^ 1) => eEquiv x ∈ S)).card
      = (Finset.univ.filter (fun y : BoolFn 0 => y ∈ S)).card := by
  have h1 : (Finset.univ.filter (fun x : Fin (2 ^ 1) => eEquiv x ∈ S)).card
      = Fintype.card {x : Fin (2 ^ 1) // eEquiv x ∈ S} := (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter (fun y : BoolFn 0 => y ∈ S)).card
      = Fintype.card {y : BoolFn 0 // y ∈ S} := (Fintype.card_subtype _).symm
  rw [h1, h2]
  exact Fintype.card_congr (eEquiv.subtypeEquiv (fun x => Iff.rfl))

/-- 整串比例：`PrGenS G1 T1 = 1/2`（只有 `x = 0` 命中单点）。 -/
theorem PrGenS_G1 : PrGenS G1 T1 = 1 / 2 := by
  unfold PrGenS
  have hfilt : (Finset.univ.filter (fun x : Fin (2 ^ 1) => G1 x ∈ T1)) = ({0} : Finset (Fin (2 ^ 1))) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hx⟩
      simp only [T1, Set.mem_singleton_iff] at hx
      have h2 : eEquiv x = eEquiv 0 := by
        funext z
        have := congrFun (congrFun hx (0 : Fin (2 ^ 1))) z
        simpa [G1, p1] using this
      exact eEquiv.injective h2
    · rintro rfl
      refine ⟨Finset.mem_univ _, ?_⟩
      show G1 0 ∈ T1
      rw [T1]
      exact rfl
  rw [hfilt, Finset.card_singleton, Fintype.card_fin]
  norm_num

/-- 均匀比例：`PrUnif T1 = 1/4`（单点占 `Blocks 1 0` 的 1/4）。 -/
theorem PrUnif_T1 : PrUnif T1 = 1 / 4 := by
  unfold PrUnif
  have hcard : (Finset.univ.filter (fun g : Blocks 1 0 => g ∈ T1)).card = 1 := by
    have hset : (Finset.univ.filter (fun g : Blocks 1 0 => g ∈ T1))
        = ({p1} : Finset (Blocks 1 0)) := by
      ext g
      simp [T1]
    rw [hset]
    simp
  have htot : Fintype.card (Blocks 1 0) = 4 := by
    show Fintype.card (Fin 2 → BoolFn 0) = 4
    rw [Fintype.card_fun, fintype_card_boolFn, Fintype.card_fin]
    norm_num
  rw [hcard, htot]
  norm_num

/-- 单块边缘**恒等**：`PrGenBlkS G1 j S = PrUnifBlk S`（所以单块优势恒为 `0`）。 -/
theorem PrGenBlkS_G1 (j : Fin (2 ^ 1)) (S : Set (BoolFn 0)) :
    PrGenBlkS G1 j S = PrUnifBlk S := by
  unfold PrGenBlkS PrUnifBlk
  have hG : ∀ x : Fin (2 ^ 1), (G1 x) j = eEquiv x := fun x => rfl
  simp only [hG]
  rw [card_seed_eq S, Fintype.card_fin]
  norm_num

end HeartCounterexample

/-- **任务卡 Stage 1 主结论（`hybrid_single_exists`，用 `PrGenBlkS` 的版本）是假命题。** -/
theorem hybrid_single_exists_false :
    ¬ (∀ (k t n : ℕ), 0 < 2 ^ k →
        ∀ (G : SingleGen k t n) (T : Set (Blocks k n)) (δ : ℚ),
          δ ≤ |PrUnif T - PrGenS G T| →
          ∃ j : Fin (2 ^ k), ∃ S : Set (BoolFn n),
            δ / 2 ^ k ≤ |PrUnifBlk S - PrGenBlkS G j S|) := by
  intro H
  have hδ : (1 / 4 : ℚ) ≤ |PrUnif HeartCounterexample.T1 - PrGenS HeartCounterexample.G1 HeartCounterexample.T1| := by
    rw [HeartCounterexample.PrUnif_T1, HeartCounterexample.PrGenS_G1]
    norm_num
  obtain ⟨j, S, hS⟩ :=
    H 1 1 0 (by norm_num) HeartCounterexample.G1 HeartCounterexample.T1 (1 / 4) hδ
  rw [HeartCounterexample.PrGenBlkS_G1 j S, sub_self, abs_zero] at hS
  norm_num at hS

/-! ## 7. Stage 3 与整体状态（说明，不是定理）

1. **Stage 3（usefulness ⇒ 避开）本身没问题，但它救不了 Stage 1/2。** 把生成器族打包成一个
   `BoolSeq` 后可证 `UsefulAgainstPPoly C → ∃ N, ∀ n ≥ N, AvoidsProperty C k n (G n)`：
   门槛只依赖那**一个** `BoolSeq`（正是 `NOTES_S2_NATURAL_SPEC.md` §2 强调的「必须固定一个
   不依赖 seed 的门槛」）。这一步与组合心脏正交，可随时补。
2. 但卡里 `natural_heart` 的**结论形状**
   （`∃ j S, 1/2^{c(k+n)+k} ≤ |PrUnifBlk S - PrGenBlkS (G n) j S|`）与 §6 反例同形，
   仍然为假：`PrGenBlkS` 对 seed 取平均，会把「具体 seed 的块」优势抹平。
3. 正确的拼法（RR 的真实形状，本文件已给出可证的前半）：`heart_point_advantage`（§5）给出
   「存在具体 seed `x`、块位 `j`、块测试 `S`，点指示优势 `≥ 2^{-c(k+n)}/2^k`」；
   要接回 PRG 还需两步，均**不在本卡范围**：(a) 把「块位 `j`」与「seed `j`」认同
   （RR 里块索引就是 seed：`G : {0,1}^n → {0,1}^{2n}`，第 `x` 块 = `G(x)`）；
   (b) 用 `C` 的**构造性**把测试 `S` 在 `2^{O(n)}` 时间内判定出来——这才是 RR 只挡
   `2^{O(n)}`-安全 PRG 的原因（卡 §4 明确不做 PRG）。
4. **未机检的一步**：卡 Stage 2 的 `heart_advantage`（`PrGenBlkS` 版）为假。本文件机检了
   与之同形的 Stage 1 版本（§6）；Stage 2 的机检反例需要额外造一个 `Large` 的 `C`：
   取 `C 1 := 非常数布尔函数`（`card = 2`）、其余层 `Set.univ`，`Large` 取 `c = 1, n₀ = 1` 可验；
   再用对角生成器 `G1`（每块都是 `eEquiv x`，全部落在常数里 ⇒ 避开 `C`）与
   `δ = 1/2^{c·1} = 1/2`（`PrUnif (blockSet C 1 0) = PrU C 1 = 2/4 = 1/2`，`PrGenS = 0`）
   得到同一矛盾（单块优势恒为 0 但要求 `≥ 1/4`）。本轮未做，留作后续接口。
-/

end PvsNP.Natural

#print axioms PvsNP.Natural.HybS_zero
#print axioms PvsNP.Natural.HybS_last
#print axioms PvsNP.Natural.HybS_step
#print axioms PvsNP.Natural.hybrid_single_point_exists
#print axioms PvsNP.Natural.PrUnif_blockSet
#print axioms PvsNP.Natural.PrGenS_zero_of_avoids
#print axioms PvsNP.Natural.heart_point_advantage
#print axioms PvsNP.Natural.hybrid_single_exists_false
