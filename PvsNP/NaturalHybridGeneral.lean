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

/-! ## 3. 在单个坐标处拆开 `Fin b → α` -/

section Split

variable {b : ℕ}

/-- 把 `Fin b → α` 在坐标 `jc` 处拆成「第 `jc` 个值」×「其余坐标上的函数」。 -/
noncomputable def splitFin (α : Type*) (jc : Fin b) :
    (Fin b → α) ≃ α × ({i : Fin b // i ≠ jc} → α) where
  toFun s := (s jc, fun i => s i.1)
  invFun p := fun i => if h : i = jc then p.1 else p.2 ⟨i, h⟩
  left_inv s := by
    funext i
    by_cases hi : i = jc
    · subst hi; simp
    · simp [hi]
  right_inv p := by
    obtain ⟨v, r⟩ := p
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      simp [i.2]

/-- `splitFin` 的逆的第一个分量：`jc` 处的值。 -/
theorem splitFin_symm_apply_fst {α : Type*} (jc : Fin b)
    (v : α) (r : {i : Fin b // i ≠ jc} → α) :
    (splitFin α jc).symm (v, r) jc = v := by
  have hp := (splitFin α jc).apply_symm_apply (v, r)
  exact congrArg Prod.fst hp

/-- `splitFin` 的逆在其余坐标上只依赖 `r`。 -/
theorem splitFin_symm_apply_snd {α : Type*} (jc : Fin b)
    (v : α) (r : {i : Fin b // i ≠ jc} → α) :
    (fun i : {i : Fin b // i ≠ jc} => (splitFin α jc).symm (v, r) i.1) = r := by
  have hp := (splitFin α jc).apply_symm_apply (v, r)
  exact congrArg Prod.snd hp

/-- `symm(v,r)` 与 `symm(v',r)` 只在 `jc` 处不同。 -/
theorem splitFin_symm_congr {α : Type*} (jc : Fin b) (v v' : α)
    (r : {i : Fin b // i ≠ jc} → α) :
    (splitFin α jc).symm (v, r)
      = fun k => if k = jc then v else (splitFin α jc).symm (v', r) k := by
  funext k
  by_cases hk : k = jc
  · subst hk; rw [if_pos rfl, splitFin_symm_apply_fst]
  · rw [if_neg hk]
    have h1 : (splitFin α jc).symm (v, r) k = r ⟨k, hk⟩ := by
      have hh := congrFun (splitFin_symm_apply_snd jc v r) ⟨k, hk⟩
      simpa using hh
    have h2 : (splitFin α jc).symm (v', r) k = r ⟨k, hk⟩ := by
      have hh := congrFun (splitFin_symm_apply_snd jc v' r) ⟨k, hk⟩
      simpa using hh
    rw [h1, h2]

/-- 在 `∑ s : Fin b → α` 上按坐标 `jc` 拆成两重和。 -/
theorem sum_fin_split {α : Type*} [Fintype α] (jc : Fin b) (F : (Fin b → α) → ℚ) :
    (∑ s : Fin b → α, F s)
      = ∑ v : α, ∑ r : ({i : Fin b // i ≠ jc} → α),
          F ((splitFin α jc).symm (v, r)) := by
  rw [← Fintype.sum_prod_type
    (f := fun p : α × ({i : Fin b // i ≠ jc} → α) => F ((splitFin α jc).symm p))]
  exact Fintype.sum_equiv (splitFin α jc) F
    (fun p => F ((splitFin α jc).symm p))
    (fun s => by simp)

end Split

/-! ## 4. 「固定第 `j` 块」的单块测试 `mkB` 与它的坐标无感性 -/

/-- 把 `p` 的第 `jc` 块换成 `z`，其余不变，得到一个新的块族。 -/
noncomputable def mkB {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (p : PairB b t n) (z : BoolFn n) : BlocksB b n :=
  fun i => if i.val < jc.val then h (p.1 i) else if i = jc then z else p.2 i

/-- `mkB` 不读 `p.1 jc`。 -/
theorem mkB_ignores_fst {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (p : PairB b t n) (σ : Fin (2 ^ t)) (z : BoolFn n) :
    mkB h jc ((fun i => if i = jc then σ else p.1 i), p.2) z = mkB h jc p z := by
  funext k
  unfold mkB
  by_cases hk : k = jc
  · subst hk; simp
  · simp [hk]

/-- `mkB` 不读 `p.2 jc`。 -/
theorem mkB_ignores_snd {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (p : PairB b t n) (τ : BoolFn n) (z : BoolFn n) :
    mkB h jc (p.1, (fun i => if i = jc then τ else p.2 i)) z = mkB h jc p z := by
  funext k
  unfold mkB
  by_cases hk : k = jc
  · subst hk; simp
  · simp [hk]

/-! ## 5. 抽象「坐标无感 ⇒ 平均 = 端点」引理 -/

/-- 若 `Φ` 在第一个分量的 `jc` 坐标上无感，则
`∑_p ∑_i Φ p i = (#α) · ∑_p Φ p (p.1 jc)`。 -/
theorem sum_indep_first {b : ℕ} {α γ : Type*} [Fintype α] [Fintype γ] [Nonempty α]
    (jc : Fin b) (Φ : (Fin b → α) × (Fin b → γ) → α → ℚ)
    (hΦ : ∀ (v v' : α) (r : {i : Fin b // i ≠ jc} → α) (u : Fin b → γ) (i : α),
            Φ ((splitFin α jc).symm (v, r), u) i
              = Φ ((splitFin α jc).symm (v', r), u) i) :
    (∑ p : (Fin b → α) × (Fin b → γ), ∑ i : α, Φ p i)
      = (Fintype.card α : ℚ)
          * (∑ p : (Fin b → α) × (Fin b → γ), Φ p (p.1 jc)) := by
  classical
  set z : α := Classical.arbitrary α with hz
  have hL : (∑ p : (Fin b → α) × (Fin b → γ), ∑ i : α, Φ p i)
      = (Fintype.card α : ℚ)
          * (∑ r : ({i : Fin b // i ≠ jc} → α), ∑ u : Fin b → γ, ∑ i : α,
              Φ ((splitFin α jc).symm (z, r), u) i) := by
    rw [Fintype.sum_prod_type]
    rw [sum_fin_split jc (fun s => ∑ u : Fin b → γ, ∑ i : α, Φ (s, u) i)]
    rw [Finset.sum_congr rfl (fun v _ =>
      Finset.sum_congr rfl (fun r _ =>
        Finset.sum_congr rfl (fun u _ =>
          Finset.sum_congr rfl (fun i _ => hΦ v z r u i))))]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR : (∑ p : (Fin b → α) × (Fin b → γ), Φ p (p.1 jc))
      = ∑ r : ({i : Fin b // i ≠ jc} → α), ∑ u : Fin b → γ, ∑ v : α,
          Φ ((splitFin α jc).symm (z, r), u) v := by
    rw [Fintype.sum_prod_type]
    rw [sum_fin_split jc (fun s => ∑ u : Fin b → γ, Φ (s, u) (s jc))]
    rw [Finset.sum_congr rfl (fun v _ =>
      Finset.sum_congr rfl (fun r _ =>
        Finset.sum_congr rfl (fun u _ =>
          by rw [splitFin_symm_apply_fst])))]
    rw [Finset.sum_congr rfl (fun v _ =>
      Finset.sum_congr rfl (fun r _ =>
        Finset.sum_congr rfl (fun u _ =>
          hΦ v z r u v)))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset α))
          (t := (Finset.univ : Finset ({i : Fin b // i ≠ jc} → α)))
          (f := fun (v : α) (r : {i : Fin b // i ≠ jc} → α) =>
            ∑ u : Fin b → γ, Φ ((splitFin α jc).symm (z, r), u) v)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm (s := (Finset.univ : Finset α))
          (t := (Finset.univ : Finset (Fin b → γ)))
          (f := fun (v : α) (u : Fin b → γ) =>
            Φ ((splitFin α jc).symm (z, r), u) v)]
  rw [hL, hR]

/-! ## 6. 两个具体求和恒等式（生成器分量 / 均匀分量） -/

/-- 生成器侧：`∑_p ∑_i [mkB p (h i) ∈ T] = #ι · ∑_p [mkB p (h (p.1 jc)) ∈ T]`。 -/
theorem mkB_sum_gen {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (T : Set (BlocksB b n)) :
    (∑ p : PairB b t n, ∑ i : Fin (2 ^ t),
        (if mkB h jc p (h i) ∈ T then (1 : ℚ) else 0))
      = (Fintype.card (Fin (2 ^ t)) : ℚ)
          * (∑ p : PairB b t n,
              (if mkB h jc p (h (p.1 jc)) ∈ T then (1 : ℚ) else 0)) := by
  refine sum_indep_first (α := Fin (2 ^ t)) (γ := BoolFn n) jc
    (Φ := fun p i => if mkB h jc p (h i) ∈ T then (1 : ℚ) else 0) ?_
  intro v v' r u i
  have heq : mkB h jc ((splitFin (Fin (2 ^ t)) jc).symm (v, r), u) (h i)
      = mkB h jc ((splitFin (Fin (2 ^ t)) jc).symm (v', r), u) (h i) := by
    rw [splitFin_symm_congr jc v v' r]
    exact mkB_ignores_fst h jc ((splitFin (Fin (2 ^ t)) jc).symm (v', r), u) v (h i)
  rw [heq]

/-- 均匀侧：`∑_p ∑_y [mkB p y ∈ T] = #β · ∑_p [mkB p (p.2 jc) ∈ T]`。 -/
theorem mkB_sum_unif {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (T : Set (BlocksB b n)) :
    (∑ p : PairB b t n, ∑ y : BoolFn n,
        (if mkB h jc p y ∈ T then (1 : ℚ) else 0))
      = (Fintype.card (BoolFn n) : ℚ)
          * (∑ p : PairB b t n,
              (if mkB h jc p (p.2 jc) ∈ T then (1 : ℚ) else 0)) := by
  have key := sum_indep_first (b := b) (α := BoolFn n) (γ := Fin (2 ^ t)) jc
    (Φ := fun (p' : (Fin b → BoolFn n) × (Fin b → Fin (2 ^ t))) (y : BoolFn n) =>
      if mkB h jc (p'.2, p'.1) y ∈ T then (1 : ℚ) else 0)
    (by
      intro v v' r u i
      have heq : mkB h jc (u, (splitFin (BoolFn n) jc).symm (v, r)) i
          = mkB h jc (u, (splitFin (BoolFn n) jc).symm (v', r)) i := by
        rw [splitFin_symm_congr jc v v' r]
        exact mkB_ignores_snd h jc (u, (splitFin (BoolFn n) jc).symm (v', r)) v i
      rw [heq])
  have hcomm1 : (∑ p : PairB b t n, ∑ y : BoolFn n,
        (if mkB h jc p y ∈ T then (1 : ℚ) else 0))
      = ∑ p' : (Fin b → BoolFn n) × (Fin b → Fin (2 ^ t)), ∑ y : BoolFn n,
          (if mkB h jc (p'.2, p'.1) y ∈ T then (1 : ℚ) else 0) :=
    Fintype.sum_equiv (Equiv.prodComm (Fin b → Fin (2 ^ t)) (Fin b → BoolFn n))
      (fun p => ∑ y : BoolFn n, (if mkB h jc p y ∈ T then (1 : ℚ) else 0))
      (fun p' => ∑ y : BoolFn n, (if mkB h jc (p'.2, p'.1) y ∈ T then (1 : ℚ) else 0))
      (by intro p; simp)
  have hcomm2 : (∑ p : PairB b t n,
        (if mkB h jc p (p.2 jc) ∈ T then (1 : ℚ) else 0))
      = ∑ p' : (Fin b → BoolFn n) × (Fin b → Fin (2 ^ t)),
          (if mkB h jc (p'.2, p'.1) (p'.1 jc) ∈ T then (1 : ℚ) else 0) :=
    Fintype.sum_equiv (Equiv.prodComm (Fin b → Fin (2 ^ t)) (Fin b → BoolFn n))
      (fun p => (if mkB h jc p (p.2 jc) ∈ T then (1 : ℚ) else 0))
      (fun p' => (if mkB h jc (p'.2, p'.1) (p'.1 jc) ∈ T then (1 : ℚ) else 0))
      (by intro p; simp)
  rw [hcomm1, key, ← hcomm2]

/-! ## 7. 单步：`HybB(j+1) - HybB j` = 单块优势在 `PairB` 上的平均 -/

/-- 固定 `p`、把第 `jc` 块自由变化得到的单块测试。 -/
def blkSet {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (T : Set (BlocksB b n)) (p : PairB b t n) : Set (BoolFn n) :=
  {z | mkB h jc p z ∈ T}

/-- `mkB` 取生成器值等于 `mixB (jc.val+1)`。 -/
theorem mkB_succ {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (p : PairB b t n) :
    mkB h jc p (h (p.1 jc)) = mixB h (jc.val + 1) p := by
  funext i
  simp only [mkB, mixB]
  by_cases hi : i = jc
  · subst hi; simp
  · have hv : i.val ≠ jc.val := fun hh => hi (Fin.ext hh)
    by_cases hlt : i.val < jc.val
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg hi, if_neg (by omega)]

/-- `mkB` 取均匀值等于 `mixB jc.val`。 -/
theorem mkB_at {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (p : PairB b t n) :
    mkB h jc p (p.2 jc) = mixB h jc.val p := by
  funext i
  simp only [mkB, mixB]
  by_cases hi : i = jc
  · subst hi; simp
  · have hv : i.val ≠ jc.val := fun hh => hi (Fin.ext hh)
    by_cases hlt : i.val < jc.val
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hi, if_neg (by omega)]

/-- `HybB` 的分子化为指示函数之和（生成器端点）。 -/
theorem HybB_succ_eq {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (T : Set (BlocksB b n)) :
    HybB h (jc.val + 1) T
      = (∑ p : PairB b t n,
          (if mkB h jc p (h (p.1 jc)) ∈ T then (1 : ℚ) else 0))
          / (Fintype.card (PairB b t n) : ℚ) := by
  unfold HybB
  rw [card_filter_eq_sum (fun p : PairB b t n => mixB h (jc.val + 1) p ∈ T)]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => by rw [← mkB_succ])

/-- `HybB` 的分子化为指示函数之和（均匀端点）。 -/
theorem HybB_at_eq {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (T : Set (BlocksB b n)) :
    HybB h jc.val T
      = (∑ p : PairB b t n,
          (if mkB h jc p (p.2 jc) ∈ T then (1 : ℚ) else 0))
          / (Fintype.card (PairB b t n) : ℚ) := by
  unfold HybB
  rw [card_filter_eq_sum (fun p : PairB b t n => mixB h jc.val p ∈ T)]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => by rw [← mkB_at])

/-- **单步恒等式**：`HybB(j+1) - HybB j` = 单块优势在全部 `p` 上的平均。 -/
theorem HybB_step {b t n : ℕ} (h : Fin (2 ^ t) → BoolFn n) (jc : Fin b)
    (T : Set (BlocksB b n)) :
    HybB h (jc.val + 1) T - HybB h jc.val T
      = (∑ p : PairB b t n,
          (PrGenBlk h (blkSet h jc T p) - PrUnifBlk (blkSet h jc T p)))
          / (Fintype.card (PairB b t n) : ℚ) := by
  have hcp : (Fintype.card (PairB b t n) : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card (PairB b t n) := Fintype.card_pos
    exact_mod_cast hpos.ne'
  rw [HybB_succ_eq, HybB_at_eq]
  rw [div_sub_div_same]
  congr 1
  -- 目标：∑p [gen] - ∑p [unif] = ∑p (PrGenBlk - PrUnifBlk)
  rw [Finset.sum_sub_distrib]
  congr 1
  · -- ∑p PrGenBlk (blkSet p) = ∑p [gen]
    rw [Finset.sum_congr rfl (fun p _ => PrGenBlk_eq h (blkSet h jc T p))]
    rw [sum_div_rat]
    have hnum : (∑ p : PairB b t n, ∑ i : Fin (2 ^ t), bag (blkSet h jc T p) (h i))
        = (∑ p : PairB b t n, ∑ i : Fin (2 ^ t),
            (if mkB h jc p (h i) ∈ T then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => ?_))
      simp only [bag, blkSet, Set.mem_setOf_eq]
    rw [hnum, mkB_sum_gen h jc T]
    rw [show (Fintype.card (Fin (2 ^ t)) : ℚ) = Mq t from rfl]
    have hM : Mq t ≠ 0 := (Mq_pos t).ne'
    rw [eq_div_iff hM]
    ring
  · -- ∑p PrUnifBlk (blkSet p) = ∑p [unif]
    rw [Finset.sum_congr rfl (fun p _ => PrUnifBlk_eq (blkSet h jc T p))]
    rw [sum_div_rat]
    have hnum : (∑ p : PairB b t n, ∑ y : BoolFn n, bag (blkSet h jc T p) y)
        = (∑ p : PairB b t n, ∑ y : BoolFn n,
            (if mkB h jc p y ∈ T then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun y _ => ?_))
      simp only [bag, blkSet, Set.mem_setOf_eq]
    rw [hnum, mkB_sum_unif h jc T]
    rw [show (Fintype.card (BoolFn n) : ℚ) = Nq n from rfl]
    have hN : Nq n ≠ 0 := (Nq_pos n).ne'
    rw [eq_div_iff hN]
    ring

/-! ## 8. 鸽巢：`∑_{j<b} |f j| ≥ δ` ⇒ 存在 `j` 使 `δ/b ≤ |f j|` -/

theorem exists_of_sum_abs {b : ℕ} (hb : 0 < b) (f : ℕ → ℚ) (δ : ℚ)
    (h : δ ≤ ∑ j ∈ Finset.range b, |f j|) :
    ∃ j ∈ Finset.range b, δ / b ≤ |f j| := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hmem : (0 : ℕ) ∈ Finset.range b := Finset.mem_range.mpr hb
  have hlt : (∑ j ∈ Finset.range b, |f j|) < ∑ j ∈ Finset.range b, (δ / b) := by
    refine Finset.sum_lt_sum (fun j hj => le_of_lt (hcon j hj)) ⟨0, hmem, hcon 0 hmem⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [mul_div_cancel₀ δ hbne] at hlt
  linarith

/-! ## 9. 主定理：一般块数的混合论证 -/

/-- **混合论证（一般块数 `b`）**：若整串「均匀」与「全来自生成器 `h`」的接受率差 ≥ `δ`，
则存在一个块位置 `j : Fin b` 与一个单块测试 `S`，优势 `δ / b ≤ |PrUnifBlk S - PrGenBlk h S|`。

证明：前缀混合 `HybB` 从 `j=0`（全均匀）到 `j=b`（全生成）伸缩；
三角不等式 + 鸽巢给出某一步 `|HybB(j+1)-HybB j| ≥ δ/b`；
再由单步恒等式，该差值 = 单块优势在 `PairB` 上的平均，用 `exists_abs_ge_abs_avg` 提取一个块。 -/
theorem hybrid_exists_general (b t n : ℕ) (hb : 0 < b)
    (h : Fin (2 ^ t) → BoolFn n) (T : Set (BlocksB b n)) (δ : ℚ)
    (hδ : δ ≤ |PrUnifB b n T - PrGenB b t n h T|) :
    ∃ j : Fin b, ∃ S : Set (BoolFn n),
      δ / b ≤ |PrUnifBlk S - PrGenBlk h S| := by
  -- 1) 伸缩 + 三角不等式
  have hsum_abs : δ ≤ ∑ j ∈ Finset.range b, |HybB h (j + 1) T - HybB h j T| := by
    have hchain : (∑ j ∈ Finset.range b, (HybB h (j + 1) T - HybB h j T))
        = PrGenB b t n h T - PrUnifB b n T := by
      rw [Finset.sum_range_sub (fun j => HybB h j T) b, HybB_last, HybB_zero]
    calc δ ≤ |PrUnifB b n T - PrGenB b t n h T| := hδ
      _ = |PrGenB b t n h T - PrUnifB b n T| := abs_sub_comm _ _
      _ = |∑ j ∈ Finset.range b, (HybB h (j + 1) T - HybB h j T)| := by rw [hchain]
      _ ≤ ∑ j ∈ Finset.range b, |HybB h (j + 1) T - HybB h j T| :=
          Finset.abs_sum_le_sum_abs _ _
  -- 2) 鸽巢：某一步 ≥ δ/b
  obtain ⟨j, hjmem, hjge⟩ :=
    exists_of_sum_abs hb (fun j => HybB h (j + 1) T - HybB h j T) δ hsum_abs
  -- 3) 定位坐标 jc : Fin b，应用单步恒等式 + 平均 ⇒ 存在
  let jc : Fin b := ⟨j, Finset.mem_range.mp hjmem⟩
  have hstep : HybB h (j + 1) T - HybB h j T
      = (∑ p : PairB b t n,
          (PrGenBlk h (blkSet h jc T p) - PrUnifBlk (blkSet h jc T p)))
          / (Fintype.card (PairB b t n) : ℚ) := HybB_step h jc T
  haveI : Nonempty (PairB b t n) :=
    ⟨⟨fun _ => ⟨0, Nat.two_pow_pos t⟩, fun _ => fun _ => false⟩⟩
  have hge : δ / b ≤ |(∑ p : PairB b t n,
        (PrGenBlk h (blkSet h jc T p) - PrUnifBlk (blkSet h jc T p)))
        / (Fintype.card (PairB b t n) : ℚ)| := by
    rw [← hstep]; exact hjge
  obtain ⟨p, hp⟩ := exists_abs_ge_abs_avg
    (fun p : PairB b t n =>
      PrGenBlk h (blkSet h jc T p) - PrUnifBlk (blkSet h jc T p))
  refine ⟨jc, blkSet h jc T p, ?_⟩
  rw [abs_sub_comm]
  exact le_trans hge hp

/-! ## 10. Stage A / Stage B：对接 `NaturalHybrid` 的 `Blocks` / `PrUnif` / `PrGen` -/

/-- **Stage A**：`b = 2` 的实例，与 `NativeHybrid.hybrid_exists_two` 同形（`Blocks 1 n = BlocksB 2 n`）。 -/
theorem hybrid_exists_general_two {t n : ℕ} (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (Blocks 1 n)) (δ : ℚ) (hδ : δ ≤ |PrUnif T - PrGen h T|) :
    ∃ j : Fin (2 ^ 1), ∃ S : Set (BoolFn n),
      δ / 2 ≤ |PrUnifBlk S - PrGenBlk h S| := by
  have key : δ ≤ |PrUnifB 2 n T - PrGenB 2 t n h T| :=
    hδ
  have hres := hybrid_exists_general 2 t n (by norm_num) h T δ key
  simpa using hres

/-- **Stage B / 一般 `k`**：`b = 2 ^ k` 代入，直接给出 `NaturalHybrid.Blocks k n` 上的混合论证。 -/
theorem hybrid_exists_general_blocks (k t n : ℕ) (h : Fin (2 ^ t) → BoolFn n)
    (T : Set (Blocks k n)) (δ : ℚ) (hδ : δ ≤ |PrUnif T - PrGen h T|) :
    ∃ j : Fin (2 ^ k), ∃ S : Set (BoolFn n),
      δ / 2 ^ k ≤ |PrUnifBlk S - PrGenBlk h S| := by
  have key : δ ≤ |PrUnifB (2 ^ k) n T - PrGenB (2 ^ k) t n h T| :=
    hδ
  obtain ⟨j, S, hS⟩ := hybrid_exists_general (2 ^ k) t n (Nat.two_pow_pos k) h T δ key
  refine ⟨j, S, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat] at hS
  exact hS

end PvsNP.Natural

/-! ## 公理检查（应当只有 `propext` / `Classical.choice` / `Quot.sound`） -/
#print axioms PvsNP.Natural.hybrid_exists_general_blocks
#print axioms PvsNP.Natural.hybrid_exists_general_two
#print axioms PvsNP.Natural.hybrid_exists_general
#print axioms PvsNP.Natural.HybB_step
#print axioms PvsNP.Natural.mkB_sum_gen
#print axioms PvsNP.Natural.mkB_sum_unif
#print axioms PvsNP.Natural.sum_indep_first
#print axioms PvsNP.Natural.HybB_zero
#print axioms PvsNP.Natural.HybB_last
#print axioms PvsNP.Natural.exists_of_sum_abs
