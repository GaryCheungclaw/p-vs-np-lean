import PvsNP.NaturalProofs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Log

/-!
# 非空性见证（S2-N4-witness）：`Large ∧ UsefulAgainstPPoly` 有具体模型

主定理：`exists_large_useful : ∃ C : Property, Large C ∧ UsefulAgainstPPoly C`。

具体取

```
hardProperty : Property := fun n => {f | ¬ HasCircuitOfSize f (2 ^ (n / 2))}
```

三条腿：

1. **计数核心**（§1–§3）：规模 `= s` 的公式树个数 `≤ (αₙ³(s+2)²)^s`，
   其中 `αₙ = 2n+8` 是字母表大小。
2. **`Large`**（§4）：`2^(2^n) ≤ |{f | ¬ HasCircuitOfSize f s}| * 2^(c·n)`，取 `s = 2^(n/2)`、`c = 1`。
3. **`UsefulAgainstPPoly`**（§5）：`P/poly` 的规模界 `n^k + k` 最终小于 `2^(n/2)`。

零 `sorry`；公理只允许 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP.Natural

attribute [local instance] Classical.propDecidable

/-! ## §1 字母表与计数界的定义 -/

/-- 公式字母表大小：每个节点最多 `2n+8` 种「符号」。 -/
def alpha (n : ℕ) : ℕ := 2 * n + 8

/-- 计数界的底：`αₙ³(s+2)²`。 -/
def sizeBase (n s : ℕ) : ℕ := (alpha n) ^ 3 * (s + 2) ^ 2

/-- 规模恰为 `s` 的公式树个数的上界：`(αₙ³(s+2)²)^s`。 -/
def sizeBound (n s : ℕ) : ℕ := (sizeBase n s) ^ s

theorem alpha_pos (n : ℕ) : 0 < alpha n := by
  unfold alpha; omega

theorem alpha_ge (n : ℕ) : n + 2 ≤ alpha n := by
  unfold alpha; omega

/-! ## §2 按规模枚举公式的有限集 -/

open Classical in
/-- `exGen s`：规模**恰为** `s` 的公式组成的有限集。 -/
noncomputable def exGen {n : ℕ} (s : ℕ) : Finset (Circuit n) :=
  match s with
  | 0 => ∅
  | 1 => (Finset.univ.image (fun i : Fin n => Circuit.var i)) ∪
         (Finset.univ.image (fun b : Bool => Circuit.const b))
  | (k + 2) =>
      (exGen (k + 1)).image Circuit.not ∪
      ((Finset.range (k + 2)).attach.biUnion
        (fun i => (exGen i.1) ×ˢ (exGen (k + 1 - i.1)))).image
          (fun p => Circuit.and p.1 p.2) ∪
      ((Finset.range (k + 2)).attach.biUnion
        (fun i => (exGen i.1) ×ˢ (exGen (k + 1 - i.1)))).image
          (fun p => Circuit.or p.1 p.2)
termination_by s
decreasing_by
  · omega
  all_goals
    have hi := Finset.mem_range.mp i.2
    omega

theorem exGen_zero {n : ℕ} : exGen (n := n) 0 = ∅ := by simp [exGen]

/-- 每个公式都出现在「规模 = 自身规模」的那一层里。 -/
theorem mem_exGen_self {n : ℕ} (c : Circuit n) : c ∈ exGen (n := n) c.size := by
  induction c with
  | var i =>
      simp only [Circuit.size, exGen]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  | const b =>
      simp only [Circuit.size, exGen]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  | not c ih =>
      obtain ⟨k, hk⟩ : ∃ k, c.size = k + 1 :=
        ⟨c.size - 1, by have := Circuit.size_pos c; omega⟩
      have hsz : (Circuit.not c).size = k + 2 := by simp [Circuit.size, hk]
      rw [hsz, exGen]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_image_of_mem _ ?_
      rwa [hk] at ih
  | and c d ihc ihd =>
      obtain ⟨a, ha⟩ : ∃ a, c.size = a + 1 :=
        ⟨c.size - 1, by have := Circuit.size_pos c; omega⟩
      obtain ⟨b, hb⟩ : ∃ b, d.size = b + 1 :=
        ⟨d.size - 1, by have := Circuit.size_pos d; omega⟩
      rw [ha] at ihc
      rw [hb] at ihd
      have hsz : (Circuit.and c d).size = (a + b + 1) + 2 := by
        simp only [Circuit.size, ha, hb]; omega
      rw [hsz, exGen]
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨(c, d), ?_, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨⟨a + 1, by simp only [Finset.mem_range]; omega⟩, Finset.mem_attach _ _, ?_⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact ihc
      · have hsub : (a + b + 1) + 1 - (a + 1) = b + 1 := by omega
        rw [hsub]
        exact ihd
  | or c d ihc ihd =>
      obtain ⟨a, ha⟩ : ∃ a, c.size = a + 1 :=
        ⟨c.size - 1, by have := Circuit.size_pos c; omega⟩
      obtain ⟨b, hb⟩ : ∃ b, d.size = b + 1 :=
        ⟨d.size - 1, by have := Circuit.size_pos d; omega⟩
      rw [ha] at ihc
      rw [hb] at ihd
      have hsz : (Circuit.or c d).size = (a + b + 1) + 2 := by
        simp only [Circuit.size, ha, hb]; omega
      rw [hsz, exGen]
      refine Finset.mem_union_right _ ?_
      refine Finset.mem_image.mpr ⟨(c, d), ?_, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨⟨a + 1, by simp only [Finset.mem_range]; omega⟩, Finset.mem_attach _ _, ?_⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact ihc
      · have hsub : (a + b + 1) + 1 - (a + 1) = b + 1 := by omega
        rw [hsub]
        exact ihd

theorem exGen_one_card {n : ℕ} : (exGen (n := n) 1).card ≤ alpha n := by
  simp only [exGen]
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 : (Finset.univ.image (fun i : Fin n => Circuit.var i)).card ≤ n := by
    rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h)]
    simp
  have h2 : (Finset.univ.image (fun b : Bool => Circuit.const (n := n) b)).card ≤ 2 := by
    rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h)]
    simp
  unfold alpha
  omega

/-- `B(i) · B(j) ≤ B(i+j)`。 -/
theorem sizeBound_mul_le (n i j : ℕ) :
    sizeBound n i * sizeBound n j ≤ sizeBound n (i + j) := by
  unfold sizeBound sizeBase
  set Z := (alpha n) ^ 3 * (i + j + 2) ^ 2
  have hXZ : (alpha n) ^ 3 * (i + 2) ^ 2 ≤ Z := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 2
  have hYZ : (alpha n) ^ 3 * (j + 2) ^ 2 ≤ Z := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 2
  calc ((alpha n) ^ 3 * (i + 2) ^ 2) ^ i * ((alpha n) ^ 3 * (j + 2) ^ 2) ^ j
      ≤ Z ^ i * Z ^ j := Nat.mul_le_mul (Nat.pow_le_pow_left hXZ i) (Nat.pow_le_pow_left hYZ j)
    _ = Z ^ (i + j) := by rw [← Nat.pow_add]

/-- `(2k+5) · B(k+1) ≤ B(k+2)`。 -/
theorem sizeBound_step (n k : ℕ) : (2 * k + 5) * sizeBound n (k + 1) ≤ sizeBound n (k + 2) := by
  unfold sizeBound sizeBase
  set Z := (alpha n) ^ 3 * (k + 4) ^ 2
  have hAZ : (alpha n) ^ 3 * (k + 3) ^ 2 ≤ Z := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 2
  have hle1 : ((alpha n) ^ 3 * (k + 3) ^ 2) ^ (k + 1) ≤ Z ^ (k + 1) :=
    Nat.pow_le_pow_left hAZ (k + 1)
  have h2k : 2 * k + 5 ≤ Z := by
    have h1 : 2 * k + 5 ≤ (k + 4) ^ 2 := by nlinarith
    have h2 : (k + 4) ^ 2 ≤ Z := by
      have hp : 0 < (alpha n) ^ 3 := pow_pos (alpha_pos n) 3
      have := Nat.le_mul_of_pos_left ((k + 4) ^ 2) hp
      simpa [Z] using this
    exact le_trans h1 h2
  calc (2 * k + 5) * ((alpha n) ^ 3 * (k + 3) ^ 2) ^ (k + 1)
      ≤ Z * Z ^ (k + 1) := Nat.mul_le_mul h2k hle1
    _ = Z ^ (k + 1) * Z := by rw [mul_comm]
    _ = Z ^ (k + 2) := by rw [← pow_succ]

/-- `sizeBound` 关于规模单调（固定 `n`）。 -/
theorem sizeBound_mono (n : ℕ) {i s : ℕ} (h : i ≤ s) : sizeBound n i ≤ sizeBound n s := by
  unfold sizeBound
  have hbase : sizeBase n i ≤ sizeBase n s := by
    unfold sizeBase
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hpos : 1 ≤ sizeBase n i := by
    unfold sizeBase
    have h1 : 1 ≤ alpha n := alpha_pos n
    have := Nat.pow_le_pow_left h1 3
    nlinarith
  calc sizeBase n i ^ i ≤ sizeBase n i ^ s := Nat.pow_le_pow_right hpos h
    _ ≤ sizeBase n s ^ s := Nat.pow_le_pow_left hbase s

set_option maxHeartbeats 2000000 in
/-- **计数核心**：规模恰为 `s` 的公式树个数不超过 `sizeBound n s`。 -/
theorem exGen_card_le (n : ℕ) (s : ℕ) : (exGen (n := n) s).card ≤ sizeBound n s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  match s with
  | 0 => simp [exGen, sizeBound]
  | 1 =>
      refine le_trans exGen_one_card ?_
      unfold sizeBound sizeBase
      have hpos : 0 < alpha n := alpha_pos n
      have hcube : alpha n ≤ (alpha n) ^ 3 := by
        calc alpha n = (alpha n) ^ 1 := by simp
          _ ≤ (alpha n) ^ 3 := Nat.pow_le_pow_right hpos (by norm_num)
      have hmul : (alpha n) ^ 3 ≤ (alpha n) ^ 3 * (1 + 2) ^ 2 :=
        Nat.le_mul_of_pos_right ((alpha n) ^ 3) (by norm_num)
      simpa using le_trans hcube hmul
  | (k + 2) =>
      have hk1 : (exGen (n := n) (k + 1)).card ≤ sizeBound n (k + 1) := ih (k + 1) (by omega)
      have hbin : ∀ i, i < k + 2 →
          ((exGen (n := n) i) ×ˢ (exGen (n := n) (k + 1 - i))).card ≤ sizeBound n (k + 1) := by
        intro i hi
        rw [Finset.card_product]
        calc (exGen (n := n) i).card * (exGen (n := n) (k + 1 - i)).card
            ≤ sizeBound n i * sizeBound n (k + 1 - i) :=
              Nat.mul_le_mul (ih i (by omega)) (ih (k + 1 - i) (by omega))
          _ ≤ sizeBound n (i + (k + 1 - i)) := sizeBound_mul_le n i (k + 1 - i)
          _ = sizeBound n (k + 1) := by rw [show i + (k + 1 - i) = k + 1 by omega]
      rw [exGen]
      set A := (exGen (n := n) (k + 1)).image Circuit.not with hA
      set B := ((Finset.range (k + 2)).attach.biUnion
        (fun i => (exGen (n := n) i.1) ×ˢ (exGen (n := n) (k + 1 - i.1)))).image
          (fun p => Circuit.and p.1 p.2) with hB
      set C := ((Finset.range (k + 2)).attach.biUnion
        (fun i => (exGen (n := n) i.1) ×ˢ (exGen (n := n) (k + 1 - i.1)))).image
          (fun p => Circuit.or p.1 p.2) with hC
      have hAcard : A.card ≤ sizeBound n (k + 1) := by
        rw [hA, Finset.card_image_of_injective _ (by intro x y h; simpa using h)]
        exact hk1
      have hBsum : B.card ≤ (k + 2) * sizeBound n (k + 1) := by
        rw [hB]
        refine le_trans Finset.card_image_le ?_
        refine le_trans Finset.card_biUnion_le ?_
        calc ∑ i ∈ (Finset.range (k + 2)).attach, ((exGen (n := n) i.1) ×ˢ (exGen (n := n) (k + 1 - i.1))).card
            ≤ ∑ _i ∈ (Finset.range (k + 2)).attach, sizeBound n (k + 1) := by
              apply Finset.sum_le_sum
              intro i _
              exact hbin i.1 (Finset.mem_range.mp i.2)
          _ = (k + 2) * sizeBound n (k + 1) := by
              rw [Finset.sum_const, Finset.card_attach, Finset.card_range, smul_eq_mul]
      have hCsum : C.card ≤ (k + 2) * sizeBound n (k + 1) := by
        rw [hC]
        refine le_trans Finset.card_image_le ?_
        refine le_trans Finset.card_biUnion_le ?_
        calc ∑ i ∈ (Finset.range (k + 2)).attach, ((exGen (n := n) i.1) ×ˢ (exGen (n := n) (k + 1 - i.1))).card
            ≤ ∑ _i ∈ (Finset.range (k + 2)).attach, sizeBound n (k + 1) := by
              apply Finset.sum_le_sum
              intro i _
              exact hbin i.1 (Finset.mem_range.mp i.2)
          _ = (k + 2) * sizeBound n (k + 1) := by
              rw [Finset.sum_const, Finset.card_attach, Finset.card_range, smul_eq_mul]
      calc (A ∪ B ∪ C).card
          ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
        _ ≤ (A.card + B.card) + C.card := Nat.add_le_add_right (Finset.card_union_le A B) _
        _ ≤ (sizeBound n (k + 1) + (k + 2) * sizeBound n (k + 1)) +
              (k + 2) * sizeBound n (k + 1) := by
            exact Nat.add_le_add (Nat.add_le_add hAcard hBsum) hCsum
        _ = (2 * k + 5) * sizeBound n (k + 1) := by ring
        _ ≤ sizeBound n (k + 2) := sizeBound_step n k

/-! ## §3′ 从「公式个数」到「布尔函数个数」 -/

/-- 规模 `≤ s` 的公式全体（各层的并）。 -/
noncomputable def allGen (n s : ℕ) : Finset (Circuit n) :=
  (Finset.range (s + 1)).biUnion (exGen (n := n))

theorem mem_allGen {n s : ℕ} {c : Circuit n} (h : c.size ≤ s) : c ∈ allGen n s := by
  rw [allGen, Finset.mem_biUnion]
  exact ⟨c.size, by simp only [Finset.mem_range]; omega, mem_exGen_self c⟩

theorem allGen_card_le (n s : ℕ) : (allGen n s).card ≤ (s + 1) * sizeBound n s := by
  rw [allGen]
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ i ∈ Finset.range (s + 1), (exGen (n := n) i).card
      ≤ ∑ _i ∈ Finset.range (s + 1), sizeBound n s := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_trans (exGen_card_le n i) (sizeBound_mono n (by simp only [Finset.mem_range] at hi; omega))
    _ = (s + 1) * sizeBound n s := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- 规模 `≤ s` 的公式树总数不超过 `(s+1) * sizeBound n s`。 -/
theorem card_circuits_le (n s : ℕ) :
    Nat.card {c : Circuit n // c.size ≤ s} ≤ (s + 1) * sizeBound n s := by
  have hinj : Function.Injective
      (fun x : {c : Circuit n // c.size ≤ s} =>
        (⟨x.1, mem_allGen x.2⟩ : {c : Circuit n // c ∈ allGen n s})) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : {c : Circuit n // c ∈ allGen n s} => z.1) h)
  calc Nat.card {c : Circuit n // c.size ≤ s}
      ≤ Nat.card {c : Circuit n // c ∈ allGen n s} := Nat.card_le_card_of_injective _ hinj
    _ = (allGen n s).card := by simp
    _ ≤ (s + 1) * sizeBound n s := allGen_card_le n s

/-- 有规模 `≤ s` 电路的布尔函数个数也不超过 `(s+1) * sizeBound n s`。 -/
theorem card_functions_le (n s : ℕ) :
    Nat.card {f : BoolFn n // HasCircuitOfSize f s} ≤ (s + 1) * sizeBound n s := by
  have hinj : Function.Injective
      (fun x : {c : Circuit n // c.size ≤ s} =>
        (⟨x.1, mem_allGen x.2⟩ : {c : Circuit n // c ∈ allGen n s})) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : {c : Circuit n // c ∈ allGen n s} => z.1) h)
  have : Finite {c : Circuit n // c.size ≤ s} := Finite.of_injective _ hinj
  have hsurj : Function.Surjective
      (fun c : {c : Circuit n // c.size ≤ s} =>
        (⟨Circuit.eval c.1, ⟨c.1, c.2, rfl⟩⟩ : {f : BoolFn n // HasCircuitOfSize f s})) := by
    intro f
    obtain ⟨c, hc, hev⟩ := f.2
    exact ⟨⟨c, hc⟩, Subtype.ext hev⟩
  calc Nat.card {f : BoolFn n // HasCircuitOfSize f s}
      ≤ Nat.card {c : Circuit n // c.size ≤ s} := Nat.card_le_card_of_surjective _ hsurj
    _ ≤ (s + 1) * sizeBound n s := card_circuits_le n s

/-- 用 `Finset` 过滤写的同一件事（`Large` 里用的是这个形式）。 -/
theorem filter_card_le (n s : ℕ) :
    (Finset.univ.filter (fun f : BoolFn n => HasCircuitOfSize f s)).card
      ≤ (s + 1) * sizeBound n s := by
  have h : Nat.card {f : BoolFn n // HasCircuitOfSize f s}
      = (Finset.univ.filter (fun f : BoolFn n => HasCircuitOfSize f s)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← h]
  exact card_functions_le n s

/-! ## §4 计数界 → `Large` -/

theorem card_boolFn (n : ℕ) : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by
  simp [BoolFn, Fintype.card_fin, Fintype.card_bool]

/-- 线性 vs 指数（两个同余类一起归纳）。 -/
theorem linear_le_two_pow_aux (k : ℕ) (hk : 10 ≤ k) :
    20 * (2 * k) + 40 ≤ 2 ^ k ∧ 20 * (2 * k + 1) + 40 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => constructor <;> norm_num
  | succ n _ ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · have hstep : 20 * (2 * (n + 1)) + 40 ≤ 2 * (20 * (2 * n) + 40) := by nlinarith
        calc 20 * (2 * (n + 1)) + 40 ≤ 2 * (20 * (2 * n) + 40) := hstep
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
      · have hstep : 20 * (2 * (n + 1) + 1) + 40 ≤ 2 * (20 * (2 * n + 1) + 40) := by nlinarith
        calc 20 * (2 * (n + 1) + 1) + 40 ≤ 2 * (20 * (2 * n + 1) + 40) := hstep
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 h2
          _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- `20n+40 ≤ 2^(n/2)`（`n ≥ 20`）。 -/
theorem linear_le_two_pow_half (n : ℕ) (hn : 20 ≤ n) : 20 * n + 40 ≤ 2 ^ (n / 2) := by
  have hk : 10 ≤ n / 2 := by omega
  obtain ⟨-, h2⟩ := linear_le_two_pow_aux (n / 2) hk
  have hle : n ≤ 2 * (n / 2) + 1 := by
    have := Nat.div_add_mod n 2
    omega
  have hmono : 20 * n + 40 ≤ 20 * (2 * (n / 2) + 1) + 40 := by nlinarith
  exact le_trans hmono h2

/-- `2^(n/2) · 2^(n/2) ≤ 2^n`。 -/
theorem two_pow_half_sq (n : ℕ) : 2 ^ (n / 2) * 2 ^ (n / 2) ≤ 2 ^ n := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `2s ≤ 2^s`（`s ≥ 2`）。 -/
theorem two_mul_le_two_pow (s : ℕ) (hs : 2 ≤ s) : 2 * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
      have hstep : 2 * (n + 1) ≤ 2 * (2 * n) := by omega
      calc 2 * (n + 1) ≤ 2 * (2 * n) := hstep
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- `alpha n ≤ 2^(n+3)`。 -/
theorem alpha_le_two_pow (n : ℕ) : alpha n ≤ 2 ^ (n + 3) := by
  induction n with
  | zero => norm_num [alpha]
  | succ k ih =>
      have hstep : 2 * (k + 1) + 8 ≤ 2 * (2 * k + 8) := by omega
      calc alpha (k + 1) = 2 * (k + 1) + 8 := rfl
        _ ≤ 2 * (2 * k + 8) := hstep
        _ = 2 * alpha k := rfl
        _ ≤ 2 * 2 ^ (k + 3) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 3) := by rw [show k + 1 + 3 = k + 3 + 1 by omega, pow_succ]; ring

/-- `(alpha n)^3 ≤ 2^(3n+9)`。 -/
theorem alpha_cube_le (n : ℕ) : (alpha n) ^ 3 ≤ 2 ^ (3 * n + 9) := by
  have h := alpha_le_two_pow n
  have h3 := Nat.pow_le_pow_left h 3
  calc (alpha n) ^ 3 ≤ (2 ^ (n + 3)) ^ 3 := h3
    _ = 2 ^ ((n + 3) * 3) := by rw [← pow_mul]
    _ = 2 ^ (3 * n + 9) := by rw [show (n + 3) * 3 = 3 * n + 9 by ring]

/-- `(2^(n/2) + 2)^2 ≤ 2^(n+4)`。 -/
theorem half_plus_two_sq_le (n : ℕ) : (2 ^ (n / 2) + 2) ^ 2 ≤ 2 ^ (n + 4) := by
  have hs : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
  have h1 : 2 ^ (n / 2) + 2 ≤ 3 * 2 ^ (n / 2) := by omega
  have h2 : (2 ^ (n / 2) + 2) ^ 2 ≤ (3 * 2 ^ (n / 2)) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (3 * 2 ^ (n / 2)) ^ 2 ≤ 2 ^ (n + 4) := by
    have hsq := two_pow_half_sq n
    calc (3 * 2 ^ (n / 2)) ^ 2 = 9 * (2 ^ (n / 2) * 2 ^ (n / 2)) := by ring
      _ ≤ 16 * (2 ^ (n / 2) * 2 ^ (n / 2)) := by nlinarith
      _ = (2 ^ (n / 2) * 2 ^ (n / 2)) * 16 := by ring
      _ ≤ 2 ^ n * 16 := Nat.mul_le_mul_right 16 hsq
      _ = 2 ^ (n + 4) := by rw [pow_add]; norm_num
  exact le_trans h2 h3

/-- 计数界：`sizeBound n (2^(n/2)) ≤ 2^(2^(n/2) * (4n+13))`（`n ≥ 20`）。 -/
theorem sizeBound_le (n : ℕ) (_hn : 20 ≤ n) :
    sizeBound n (2 ^ (n / 2)) ≤ 2 ^ (2 ^ (n / 2) * (4 * n + 13)) := by
  unfold sizeBound sizeBase
  have hA := alpha_cube_le n
  have hB := half_plus_two_sq_le n
  have hbase : (alpha n) ^ 3 * (2 ^ (n / 2) + 2) ^ 2 ≤ 2 ^ (4 * n + 13) := by
    refine le_trans (Nat.mul_le_mul hA hB) ?_
    have h1 : 2 ^ (3 * n + 9) * 2 ^ (n + 4) = 2 ^ (4 * n + 13) := by
      rw [← pow_add, show 3 * n + 9 + (n + 4) = 4 * n + 13 by ring]
    rw [h1]
  calc ((alpha n) ^ 3 * (2 ^ (n / 2) + 2) ^ 2) ^ (2 ^ (n / 2))
      ≤ (2 ^ (4 * n + 13)) ^ (2 ^ (n / 2)) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((4 * n + 13) * 2 ^ (n / 2)) := by rw [← pow_mul]
    _ = 2 ^ (2 ^ (n / 2) * (4 * n + 13)) := by rw [mul_comm]

/-- `(s+1) * sizeBound n s ≤ 2^(s * (4n+14))`（`s = 2^(n/2)`，`n ≥ 20`）。 -/
theorem succ_mul_sizeBound_le (n : ℕ) (hn : 20 ≤ n) :
    (2 ^ (n / 2) + 1) * sizeBound n (2 ^ (n / 2)) ≤
      2 ^ (2 ^ (n / 2) * (4 * n + 14)) := by
  have hB := sizeBound_le n hn
  have hs2 : 2 ≤ 2 ^ (n / 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlin : 2 ^ (n / 2) + 1 ≤ 2 ^ (2 ^ (n / 2)) := by
    have h2s : 2 ^ (n / 2) + 1 ≤ 2 * 2 ^ (n / 2) := by omega
    exact le_trans h2s (two_mul_le_two_pow _ hs2)
  calc (2 ^ (n / 2) + 1) * sizeBound n (2 ^ (n / 2))
      ≤ 2 ^ (2 ^ (n / 2)) * 2 ^ (2 ^ (n / 2) * (4 * n + 13)) := Nat.mul_le_mul hlin hB
    _ = 2 ^ (2 ^ (n / 2) + 2 ^ (n / 2) * (4 * n + 13)) := by rw [← pow_add]
    _ = 2 ^ (2 ^ (n / 2) * (4 * n + 14)) := by
        rw [show 2 ^ (n / 2) + 2 ^ (n / 2) * (4 * n + 13) = 2 ^ (n / 2) * (4 * n + 14) by ring]

/-! ## §5 多项式 vs 指数：`n^k + k ≤ 2^(n/2)`（充分大 `n`） -/

/-- `(L+1)^2 + 1 ≤ 2^(L-1)`（`L ≥ 8`）。 -/
theorem sq_succ_le_two_pow_pred (L : ℕ) (hL : 8 ≤ L) : (L + 1) ^ 2 + 1 ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
      have hstep : (m + 1 + 1) ^ 2 + 1 ≤ 2 * ((m + 1) ^ 2 + 1) := by nlinarith
      have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, mul_comm]
      calc (m + 1 + 1) ^ 2 + 1 ≤ 2 * ((m + 1) ^ 2 + 1) := hstep
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 - 1) := by rw [hpow]

/-- `k*(L+1) + 1 ≤ 2^(L-1)`，从阈值 `L₀ = max (2k+4) 8` 起逐步归纳。 -/
theorem coeff_le_two_pow_pred_aux (k m : ℕ) :
    k * ((max (2 * k + 4) 8 + m) + 1) + 1 ≤ 2 ^ ((max (2 * k + 4) 8 + m) - 1) := by
  induction m with
  | zero =>
      set L := max (2 * k + 4) 8 with hLdef
      have hk : k ≤ L + 1 := by
        have h1 : k ≤ 2 * k + 4 := by omega
        have h2 : 2 * k + 4 ≤ L := le_max_left _ _
        omega
      have hL8 : 8 ≤ L := le_max_right _ _
      have h1 : k * (L + 1) + 1 ≤ (L + 1) * (L + 1) + 1 := by
        have hle := Nat.mul_le_mul_right (L + 1) hk
        omega
      have h2 : (L + 1) * (L + 1) + 1 ≤ 2 ^ (L - 1) := by
        have := sq_succ_le_two_pow_pred L hL8
        simpa [pow_two] using this
      exact le_trans h1 h2
  | succ m ih =>
      set L := max (2 * k + 4) 8 + m with hLdef
      have hstep : k * ((L + 1) + 1) + 1 ≤ 2 * (k * (L + 1) + 1) := by nlinarith
      have hL1 : 1 ≤ L := by omega
      have hpow : 2 ^ ((L + 1) - 1) = 2 * 2 ^ (L - 1) := by
        rw [show (L + 1) - 1 = (L - 1) + 1 by omega, pow_succ, mul_comm]
      calc k * ((L + 1) + 1) + 1 ≤ 2 * (k * (L + 1) + 1) := hstep
        _ ≤ 2 * 2 ^ (L - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ ((L + 1) - 1) := by rw [hpow]

/-- `k*(L+1) + 1 ≤ 2^(L-1)`（`L ≥ max (2k+4) 8`）。 -/
theorem coeff_le_two_pow_pred (k : ℕ) {L : ℕ} (hL : max (2 * k + 4) 8 ≤ L) :
    k * (L + 1) + 1 ≤ 2 ^ (L - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = max (2 * k + 4) 8 + m := ⟨L - max (2 * k + 4) 8, by omega⟩
  exact coeff_le_two_pow_pred_aux k m

/-- `6+2m ≤ 2^(3+m)` 与 `7+2m ≤ 2^(3+m)`。 -/
theorem self_le_aux : ∀ m : ℕ, 6 + 2 * m ≤ 2 ^ (3 + m) ∧ 7 + 2 * m ≤ 2 ^ (3 + m) := by
  intro m
  induction m with
  | zero => constructor <;> norm_num
  | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · have hstep : 6 + 2 * (m + 1) ≤ 2 * (6 + 2 * m) := by omega
        have hpow : 2 ^ (3 + (m + 1)) = 2 * 2 ^ (3 + m) := by
          rw [show 3 + (m + 1) = (3 + m) + 1 by omega, pow_succ, mul_comm]
        calc 6 + 2 * (m + 1) ≤ 2 * (6 + 2 * m) := hstep
          _ ≤ 2 * 2 ^ (3 + m) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (3 + (m + 1)) := by rw [hpow]
      · have hstep : 7 + 2 * (m + 1) ≤ 2 * (7 + 2 * m) := by omega
        have hpow : 2 ^ (3 + (m + 1)) = 2 * 2 ^ (3 + m) := by
          rw [show 3 + (m + 1) = (3 + m) + 1 by omega, pow_succ, mul_comm]
        calc 7 + 2 * (m + 1) ≤ 2 * (7 + 2 * m) := hstep
          _ ≤ 2 * 2 ^ (3 + m) := Nat.mul_le_mul_left 2 h2
          _ = 2 ^ (3 + (m + 1)) := by rw [hpow]

/-- `n ≤ 2^(n/2)`（`n ≥ 6`）。 -/
theorem self_le_two_pow_half (n : ℕ) (hn : 6 ≤ n) : n ≤ 2 ^ (n / 2) := by
  have hdm := Nat.div_add_mod n 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  have hk : 3 ≤ n / 2 := by omega
  obtain ⟨m, hm⟩ : ∃ m, n / 2 = 3 + m := ⟨n / 2 - 3, by omega⟩
  rcases hmod with h | h <;> rw [h] at hdm
  · have hn' : n = 6 + 2 * m := by omega
    have hdiv : (6 + 2 * m) / 2 = 3 + m := by omega
    rw [hn', hdiv]
    exact (self_le_aux m).1
  · have hn' : n = 7 + 2 * m := by omega
    have hdiv : (7 + 2 * m) / 2 = 3 + m := by omega
    rw [hn', hdiv]
    exact (self_le_aux m).2

/-- `2 * n^k ≤ 2^(n/2)`（`n` 足够大，门槛显式）。 -/
theorem two_mul_pow_le (k n : ℕ) (h1 : 2 ^ (2 * k + 4) ≤ n) (h2 : 8 ≤ Nat.log 2 n) :
    2 * n ^ k ≤ 2 ^ (n / 2) := by
  have hn : n ≠ 0 := by
    have hpos : 1 ≤ n := le_trans (Nat.one_le_two_pow) h1
    omega
  have hL : max (2 * k + 4) 8 ≤ Nat.log 2 n :=
    max_le (Nat.le_log_of_pow_le (by norm_num) h1) h2
  have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  -- n ≤ 2^(log n + 1)
  have hlt : n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
  have hnk : n ^ k ≤ (2 ^ (Nat.log 2 n + 1)) ^ k := Nat.pow_le_pow_left hlt k
  have hkey : k * (Nat.log 2 n + 1) + 1 ≤ 2 ^ (Nat.log 2 n - 1) := coeff_le_two_pow_pred k hL
  have hlog1 : 1 ≤ Nat.log 2 n := le_trans (by norm_num) hL
  -- 2^(log n - 1) ≤ n/2
  have hhalf : 2 ^ (Nat.log 2 n - 1) ≤ n / 2 := by
    have hp : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn
    have hdecomp : 2 ^ (Nat.log 2 n) = 2 ^ (Nat.log 2 n - 1) * 2 := by
      conv_lhs => rw [show Nat.log 2 n = (Nat.log 2 n - 1) + 1 by omega]
      rw [pow_succ]
    rw [Nat.le_div_iff_mul_le (by norm_num), ← hdecomp]
    exact hp
  calc 2 * n ^ k ≤ 2 * (2 ^ (Nat.log 2 n + 1)) ^ k := Nat.mul_le_mul_left 2 hnk
    _ = 2 * 2 ^ (k * (Nat.log 2 n + 1)) := by rw [← pow_mul]; ring_nf
    _ = 2 ^ (k * (Nat.log 2 n + 1) + 1) := by rw [← pow_succ']
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) (le_trans hkey hhalf)

/-- **多项式 vs 指数**：`n^k + k ≤ 2^(n/2)` 对充分大 `n` 成立（门槛显式）。 -/
theorem poly_add_le_two_pow_half (k : ℕ) :
    ∃ N, ∀ n ≥ N, n ^ k + k ≤ 2 ^ (n / 2) := by
  refine ⟨max (max (2 ^ (2 * k + 4)) 256) (2 * k + 6), fun n hn => ?_⟩
  have hNA : 2 ^ (2 * k + 4) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hN256 : 256 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hN2k : 2 * k + 6 ≤ n := le_trans (le_max_right _ _) hn
  have h8 : 8 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num : 2 ^ 8 ≤ 256) hN256)
  have hA : 2 * n ^ k ≤ 2 ^ (n / 2) := two_mul_pow_le k n hNA h8
  have hB : 2 * k ≤ 2 ^ (n / 2) := by
    calc 2 * k ≤ 2 * k + 6 := by omega
      _ ≤ n := hN2k
      _ ≤ 2 ^ (n / 2) := self_le_two_pow_half n (by omega)
  omega

/-! ## §6 主结论：`Large ∧ UsefulAgainstPPoly` 的非空性见证 -/

/-- 「难函数」性质：没有规模 `2^(n/2)` 的电路。 -/
def hardProperty : Property := fun n => {f | ¬ HasCircuitOfSize f (2 ^ (n / 2))}

theorem hasCircuitOfSize_mono {n s t : ℕ} {f : BoolFn n} (hst : s ≤ t)
    (h : HasCircuitOfSize f s) : HasCircuitOfSize f t := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, le_trans hc hst, he⟩

/-- `n + 1 ≤ 2^(n-1)`（`n ≥ 4`）。 -/
theorem succ_le_two_pow_pred (n : ℕ) (hn : 4 ≤ n) : n + 1 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
      have hstep : m + 1 + 1 ≤ 2 * (m + 1) := by omega
      have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      calc m + 1 + 1 ≤ 2 * (m + 1) := hstep
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 - 1) := hpow.symm

/-- `2^m ≤ (2^m - b) * 2^n`（`b ≤ 2^(m-n-1)`，`n ≥ 1`，`m ≥ n+1`）。 -/
theorem two_pow_sub_mul_le (m n b : ℕ) (hn : 1 ≤ n) (hm : n + 1 ≤ m)
    (hb : b ≤ 2 ^ (m - n - 1)) : 2 ^ m ≤ (2 ^ m - b) * 2 ^ n := by
  have hdecomp : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  have hhalf : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by
    rw [hdecomp, show 2 ^ (m - 1) * 2 = 2 ^ (m - 1) + 2 ^ (m - 1) by ring]
    omega
  have hle1 : 2 ^ (m - n - 1) ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc1 : 2 ^ m - 2 ^ (m - 1) ≤ 2 ^ m - 2 ^ (m - n - 1) := Nat.sub_le_sub_left hle1 _
  have hc2 : 2 ^ m - 2 ^ (m - n - 1) ≤ 2 ^ m - b := Nat.sub_le_sub_left hb _
  have htarget : 2 ^ m ≤ 2 ^ (m - 1) * 2 ^ n := by
    calc 2 ^ m = 2 ^ (m - 1) * 2 := hdecomp
      _ ≤ 2 ^ (m - 1) * 2 ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
  calc 2 ^ m ≤ 2 ^ (m - 1) * 2 ^ n := htarget
    _ = (2 ^ m - 2 ^ (m - 1)) * 2 ^ n := by rw [hhalf]
    _ ≤ (2 ^ m - b) * 2 ^ n := Nat.mul_le_mul_right _ (le_trans hc1 hc2)

/-- `2^(n/2) * (4n+14) ≤ 2^n - n - 1`（`n ≥ 20`）。 -/
theorem s_mul_le (n : ℕ) (hn : 20 ≤ n) :
    2 ^ (n / 2) * (4 * n + 14) ≤ 2 ^ n - n - 1 := by
  have hlin := linear_le_two_pow_half n hn
  have hcoef : 2 * (4 * n + 14) ≤ 2 ^ (n / 2) := by nlinarith
  have h2 : 2 * (2 ^ (n / 2) * (4 * n + 14)) ≤ 2 ^ n := by
    calc 2 * (2 ^ (n / 2) * (4 * n + 14)) = 2 ^ (n / 2) * (2 * (4 * n + 14)) := by ring
      _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul_left _ hcoef
      _ ≤ 2 ^ n := two_pow_half_sq n
  have hpow2 : 2 ^ (n - 1) * 2 = 2 ^ n := by
    rw [← pow_succ]
    congr 1
    omega
  have ha : 2 ^ (n / 2) * (4 * n + 14) ≤ 2 ^ (n - 1) := by
    rw [← hpow2] at h2
    rw [mul_comm 2 (2 ^ (n / 2) * (4 * n + 14))] at h2
    exact Nat.le_of_mul_le_mul_right h2 (by norm_num)
  have h1 : n + 1 ≤ 2 ^ (n - 1) := succ_le_two_pow_pred n (by omega)
  have hsum : 2 ^ (n - 1) + (n + 1) ≤ 2 ^ n := by
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      rw [← hpow2, show 2 ^ (n - 1) * 2 = 2 ^ (n - 1) + 2 ^ (n - 1) by ring]
    omega
  omega

/-- **`Large`**：`hardProperty` 在第 `n` 层至少占 `2^{-n}` 的比例。 -/
theorem large_hard : Large hardProperty := by
  refine ⟨1, 20, fun n hn => ?_⟩
  have hcard : (Finset.univ.filter (fun f : BoolFn n => HasCircuitOfSize f (2 ^ (n / 2)))).card
      ≤ (2 ^ (n / 2) + 1) * sizeBound n (2 ^ (n / 2)) := filter_card_le n _
  have hB : (2 ^ (n / 2) + 1) * sizeBound n (2 ^ (n / 2))
      ≤ 2 ^ (2 ^ (n / 2) * (4 * n + 14)) := succ_mul_sizeBound_le n hn
  have hkey : 2 ^ (2 ^ (n / 2) * (4 * n + 14)) ≤ 2 ^ (2 ^ n - n - 1) :=
    Nat.pow_le_pow_right (by norm_num) (s_mul_le n hn)
  have hsmall : (Finset.univ.filter (fun f : BoolFn n => HasCircuitOfSize f (2 ^ (n / 2)))).card
      ≤ 2 ^ (2 ^ n - n - 1) := le_trans hcard (le_trans hB hkey)
  have hsmall' : (Finset.univ.filter (fun f : BoolFn n => ¬ (f ∈ hardProperty n))).card
      ≤ 2 ^ (2 ^ n - n - 1) := by
    simpa [hardProperty, Set.mem_ofPred_eq] using hsmall
  have htop : (Finset.univ : Finset (BoolFn n)).card = 2 ^ (2 ^ n) := by
    rw [Finset.card_univ, card_boolFn n]
  have hsumC : (Finset.univ.filter (fun f : BoolFn n => f ∈ hardProperty n)).card
      + (Finset.univ.filter (fun f : BoolFn n => ¬ (f ∈ hardProperty n))).card = 2 ^ (2 ^ n) := by
    rw [← htop]
    exact Finset.card_filter_add_card_filter_not (p := fun f : BoolFn n => f ∈ hardProperty n)
  have hcomplC : (Finset.univ.filter (fun f : BoolFn n => f ∈ hardProperty n)).card
      = 2 ^ (2 ^ n) - (Finset.univ.filter (fun f : BoolFn n => ¬ (f ∈ hardProperty n))).card :=
    Nat.eq_sub_of_add_eq hsumC
  rw [hcomplC]
  have hmain := two_pow_sub_mul_le (2 ^ n) n
    ((Finset.univ.filter (fun f : BoolFn n => ¬ (f ∈ hardProperty n))).card)
    (by omega : 1 ≤ n) (by have := Nat.lt_two_pow_self (n := n); omega) hsmall'
  simpa using hmain

/-- **`UsefulAgainstPPoly`**：`f ∈ P/poly` 不可能在无穷多层落在 `hardProperty` 里。 -/
theorem useful_hard : UsefulAgainstPPoly hardProperty := by
  intro f hcof hfP
  obtain ⟨k, hk⟩ := hfP
  obtain ⟨N, hN⟩ := poly_add_le_two_pow_half k
  obtain ⟨n, hnN, hfn⟩ := hcof N
  have hle : n ^ k + k ≤ 2 ^ (n / 2) := hN n hnN
  obtain ⟨c, hc, hev⟩ := hk n
  exact hfn (hasCircuitOfSize_mono hle ⟨c, hc, hev⟩)

/-- **主定理**：`Large ∧ UsefulAgainstPPoly` 有具体模型（`hardProperty`）。 -/
theorem exists_large_useful : ∃ C : Property, Large C ∧ UsefulAgainstPPoly C :=
  ⟨hardProperty, large_hard, useful_hard⟩

end PvsNP.Natural

#print axioms PvsNP.Natural.exGen_card_le
#print axioms PvsNP.Natural.card_functions_le
#print axioms PvsNP.Natural.sizeBound_le
#print axioms PvsNP.Natural.poly_add_le_two_pow_half
#print axioms PvsNP.Natural.large_hard
#print axioms PvsNP.Natural.useful_hard
#print axioms PvsNP.Natural.exists_large_useful
