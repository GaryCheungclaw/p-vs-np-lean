/-
  PvsNP/Width3Capacity5Upper.lean — §JJ1 上界核心：每个 9 奇点子集有 M ≥ 22

  【手法】纯计数 + Cauchy–Schwarz，无大枚举。

  记 V = 16 个奇重量点（Nat < 32，`OddSet5`），距离 2 关系 `d2`。
  图 G 是 10-正则、且任意两个不同顶点恰有 6 个公共距离-2 邻居
  （`degV`、`commV`，`decide` 验 16 个点 / 16×16 对，代价极小）。

  固定 S ⊆ V，|S| = 9。令 c(y) = #(S 中与 y 距离 2 的点)（`nbz`）。
  * 主恒等式（`sq_ident`）：∑_{y∈V} c(y)² = 6·|S|² + 4·|S|
    （展开：∑_{x,z∈S} #common(x,z)；对角 10、非对角 6）。
  * 因 ∑_{y∈V} c(y) = 10·|S| = 90，且 S / V\S 分块：
      ∑_{S} c = 2M（M = S 内距离-2 无序点对数，`hA2M`），∑_{V\S} c = 90 − 2M。
  * 对 S、V\S 各用一次 Cauchy–Schwarz：
      (2M)² ≤ 9·∑_S c²， (90−2M)² ≤ 7·∑_{V\S} c²。
  * 相加消去平方和：7(2M)² + 9(90−2M)² ≤ 63·522 = 32886。
  * 但 M ≤ 21 时左端 ≥ 28·21²+9·48² = 33084 > 32886，矛盾。故 M ≥ 22。
-/
import Mathlib.Tactic

namespace PvsNP.Width3Capacity5Upper
open Finset

/-! ## 0 编码 -/

def bit (k i : Nat) : Nat := (k / 2 ^ i) % 2
def w5 (k : Nat) : Nat := bit k 0 + bit k 1 + bit k 2 + bit k 3 + bit k 4

/-- 16 个奇重量点。 -/
def OddSet5 : Finset Nat := (Finset.range 32).filter (fun x => w5 x % 2 = 1)
theorem OddSet5_card : OddSet5.card = 16 := by decide

/-- Hamming 距离恰为 2。 -/
def d2 (x y : Nat) : Prop := w5 (x ^^^ y) = 2
instance d2dec (x y : Nat) : Decidable (d2 x y) := inferInstanceAs (Decidable (w5 (x ^^^ y) = 2))

theorem d2_comm (x y : Nat) : d2 x y ↔ d2 y x := by
  unfold d2; rw [Nat.xor_comm]

/-- 0/1 指示（ℤ 值）。 -/
def adz (x y : Nat) : ℤ := if d2 x y then 1 else 0
theorem adz_comm (x y : Nat) : adz x y = adz y x := by
  unfold adz
  by_cases h : d2 x y
  · rw [if_pos h, if_pos ((d2_comm x y).mp h)]
  · rw [if_neg h, if_neg (fun hh => h ((d2_comm x y).mpr hh))]
theorem adz_self (x : Nat) : adz x x = 0 := by
  unfold adz d2; simp [w5, bit]

/-- 邻居计数。 -/
def nbz (S : Finset Nat) (y : Nat) : ℤ := ∑ x ∈ S, adz x y

/-- 距离 2 的无序点对数。 -/
def d2pairs (S : Finset Nat) : Nat :=
  ((S.product S).filter (fun p => p.1 < p.2 ∧ d2 p.1 p.2)).card

/-! ## 1 图结构事实（小 `decide`） -/

theorem degV : ∀ x ∈ OddSet5, (∑ y ∈ OddSet5, adz x y) = 10 := by decide
theorem diagV : ∀ x ∈ OddSet5, (∑ y ∈ OddSet5, adz x y * adz x y) = 10 := by decide
theorem commV : ∀ x ∈ OddSet5, ∀ z ∈ OddSet5, x ≠ z →
    (∑ y ∈ OddSet5, adz x y * adz z y) = 6 := by decide

/-! ## 2 主恒等式 ∑_V c² = 6|S|² + 4|S| -/

/-- ∑_{x,z∈S} (if x=z then 10 else 6) = 6|S|² + 4|S|。 -/
theorem arith (S : Finset Nat) :
    (∑ x ∈ S, ∑ z ∈ S, (if x = z then (10 : ℤ) else 6))
      = 6 * (S.card : ℤ) ^ 2 + 4 * (S.card : ℤ) := by
  have h1 : ∀ x z : Nat, (if x = z then (10 : ℤ) else 6)
      = 6 + (if x = z then 4 else 0) := by
    intro x z; split_ifs <;> norm_num
  simp only [h1]
  have step : ∀ x : Nat, (∑ z ∈ S, (6 + if x = z then (4 : ℤ) else 0))
      = (S.card : ℤ) * 6 + (if x ∈ S then 4 else 0) := by
    intro x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun x _ => step x)]
  have step2 : ∀ x ∈ S, ((S.card : ℤ) * 6 + (if x ∈ S then 4 else 0))
      = (S.card : ℤ) * 6 + 4 := by
    intro x hx; rw [if_pos hx]
  rw [Finset.sum_congr rfl step2, Finset.sum_const]
  simp
  ring

theorem sq_ident (S : Finset Nat) (hS : S ⊆ OddSet5) :
    (∑ y ∈ OddSet5, (nbz S y) ^ 2) = 6 * (S.card : ℤ) ^ 2 + 4 * (S.card : ℤ) := by
  have expand : (∑ y ∈ OddSet5, (nbz S y) ^ 2)
      = ∑ x ∈ S, ∑ z ∈ S, ∑ y ∈ OddSet5, adz x y * adz z y := by
    simp only [pow_two, nbz]
    rw [Finset.sum_congr rfl (fun y (_ : y ∈ OddSet5) =>
      Finset.sum_mul_sum S S (fun x => adz x y) (fun z => adz z y))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x (_ : x ∈ S) => Finset.sum_comm)
  rw [expand]
  have inner : ∀ x ∈ S, ∀ z ∈ S,
      (∑ y ∈ OddSet5, adz x y * adz z y) = (if x = z then 10 else 6) := by
    intro x hx z hz
    have hxV : x ∈ OddSet5 := hS hx
    have hzV : z ∈ OddSet5 := hS hz
    by_cases h : x = z
    · subst h; rw [if_pos rfl]; exact diagV x hxV
    · rw [if_neg h]; exact commV x hxV z hzV h
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun z hz => inner x hx z hz))]
  exact arith S

/-! ## 3 桥：∑_S c = 2·M -/

theorem sum_prod_adz (S : Finset Nat) :
    (∑ p ∈ S.product S, adz p.1 p.2) = 2 * (d2pairs S : ℤ) := by
  -- pointwise: adz = (if p1<p2 then adz else 0) + (if p2<p1 then adz else 0) + (if p1=p2 then adz else 0)
  have hpt : ∀ p : Nat × Nat, adz p.1 p.2
      = (if p.1 < p.2 then adz p.1 p.2 else 0)
        + (if p.2 < p.1 then adz p.1 p.2 else 0)
        + (if p.1 = p.2 then adz p.1 p.2 else 0) := by
    rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | h | h
    · have h1 : ¬ b < a := by omega
      have h2 : ¬ a = b := by omega
      simp [h, h1, h2]
    · subst h; simp
    · have h1 : ¬ a < b := by omega
      have h2 : ¬ a = b := by omega
      simp [h, h1, h2]
  rw [Finset.sum_congr rfl (fun p (_ : p ∈ S.product S) => hpt p)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- 三块化为 filter 上的和
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  -- 对角块 = 0
  have hdiag : (∑ p ∈ (S.product S).filter (fun p => p.1 = p.2), adz p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [hp.2, adz_self]
  -- 第一块 = d2pairs
  have hfirst : (∑ p ∈ (S.product S).filter (fun p => p.1 < p.2), adz p.1 p.2)
      = (d2pairs S : ℤ) := by
    rw [show (∑ p ∈ (S.product S).filter (fun p => p.1 < p.2), adz p.1 p.2)
          = (∑ p ∈ (S.product S).filter (fun p => p.1 < p.2),
              (if d2 p.1 p.2 then (1 : ℤ) else 0)) from by
          apply Finset.sum_congr rfl; intro p _; rfl]
    rw [Finset.sum_boole]
    congr 1
    rw [d2pairs, Finset.filter_filter]
  -- 第三块 = 第一块（交换 x,z）
  have hthird : (∑ p ∈ (S.product S).filter (fun p => p.2 < p.1), adz p.1 p.2)
      = (∑ p ∈ (S.product S).filter (fun p => p.1 < p.2), adz p.1 p.2) := by
    refine Finset.sum_nbij' (fun p : Nat × Nat => (p.2, p.1)) (fun p : Nat × Nat => (p.2, p.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨?_, hp.2⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp.1).2, (Finset.mem_product.mp hp.1).1⟩
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨?_, hp.2⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp.1).2, (Finset.mem_product.mp hp.1).1⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; exact adz_comm p.1 p.2
  rw [hthird, hfirst, hdiag]
  ring

theorem hA2M (S : Finset Nat) :
    (∑ y ∈ S, nbz S y) = 2 * (d2pairs S : ℤ) := by
  have h1 : (∑ y ∈ S, nbz S y) = ∑ p ∈ S.product S, adz p.2 p.1 := by
    simp only [nbz]
    exact (Finset.sum_product S S (fun p : Nat × Nat => adz p.2 p.1)).symm
  rw [h1]
  rw [show (∑ p ∈ S.product S, adz p.2 p.1) = ∑ p ∈ S.product S, adz p.1 p.2 from
      Finset.sum_congr rfl (fun p (_ : p ∈ S.product S) => adz_comm p.2 p.1)]
  exact sum_prod_adz S

/-! ## 4 主定理：每个 9 奇点子集 M ≥ 22 -/

theorem n5_upper_le (S : Finset Nat) (hS : S ⊆ OddSet5) (hcard : S.card = 9) :
    22 ≤ d2pairs S := by
  set a := ∑ y ∈ S, nbz S y with ha
  set b := ∑ y ∈ OddSet5 \ S, nbz S y with hbdef
  -- 桥 a = 2M
  have hM : a = 2 * (d2pairs S : ℤ) := hA2M S
  -- 总邻居数 ∑_V c = 90
  have hsumV : (∑ y ∈ OddSet5, nbz S y) = 90 := by
    simp only [nbz]
    rw [Finset.sum_comm]
    have hdeg : ∀ x ∈ S, (∑ y ∈ OddSet5, adz x y) = 10 := fun x hx => degV x (hS hx)
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, hcard]
    norm_num
  -- 分块：a + b = 90
  have hsplit_sum : (∑ x ∈ OddSet5 \ S, nbz S x) + (∑ x ∈ S, nbz S x)
      = ∑ x ∈ OddSet5, nbz S x := Finset.sum_sdiff (f := fun x => nbz S x) hS
  have hab : a + b = 90 := by rw [ha, hbdef]; linarith [hsplit_sum, hsumV]
  -- 平方和 = 522
  have hsqV : (∑ y ∈ OddSet5, (nbz S y) ^ 2) = 522 := by
    rw [sq_ident S hS, hcard]; norm_num
  have hsplit_sq : (∑ x ∈ OddSet5 \ S, (nbz S x) ^ 2) + (∑ x ∈ S, (nbz S x) ^ 2)
      = ∑ x ∈ OddSet5, (nbz S x) ^ 2 := Finset.sum_sdiff (f := fun x => (nbz S x) ^ 2) hS
  have hsumsq : (∑ x ∈ S, (nbz S x) ^ 2) + (∑ x ∈ OddSet5 \ S, (nbz S x) ^ 2) = 522 :=
    by linarith [hsplit_sq, hsqV]
  -- 基数 7
  have hTcard : (OddSet5 \ S).card = 7 := by
    have hinter : S ∩ OddSet5 = S := by
      ext x; simp only [Finset.mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hS h⟩⟩
    rw [Finset.card_sdiff, hinter, OddSet5_card, hcard]
  -- Cauchy–Schwarz 两侧
  have csS : a ^ 2 ≤ (∑ y ∈ S, (nbz S y) ^ 2) * 9 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := S) (f := fun y => nbz S y) (g := fun _ => (1 : ℤ))
    have h1 : (∑ y ∈ S, nbz S y * 1) = a := by rw [ha]; simp
    have h2 : (∑ y ∈ S, ((1 : ℤ)) ^ 2) = 9 := by simp [hcard]
    rw [h1, h2] at h; exact h
  have csT : b ^ 2 ≤ (∑ y ∈ OddSet5 \ S, (nbz S y) ^ 2) * 7 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := OddSet5 \ S) (f := fun y => nbz S y) (g := fun _ => (1 : ℤ))
    have h1 : (∑ y ∈ OddSet5 \ S, nbz S y * 1) = b := by rw [hbdef]; simp
    have h2 : (∑ y ∈ OddSet5 \ S, ((1 : ℤ)) ^ 2) = 7 := by simp [hTcard]
    rw [h1, h2] at h; exact h
  -- 合并：7a² + 9b² ≤ 32886
  have hineq : 7 * a ^ 2 + 9 * b ^ 2 ≤ 32886 := by
    have h1 : 7 * a ^ 2 ≤ 63 * (∑ y ∈ S, (nbz S y) ^ 2) := by nlinarith [csS]
    have h2 : 9 * b ^ 2 ≤ 63 * (∑ y ∈ OddSet5 \ S, (nbz S y) ^ 2) := by nlinarith [csT]
    nlinarith [h1, h2, hsumsq]
  -- 反证：若 M ≤ 21 则左边 > 32886
  by_contra hcon
  have hMle : d2pairs S ≤ 21 := by omega
  have hMleZ : (d2pairs S : ℤ) ≤ 21 := by exact_mod_cast hMle
  have hM0 : (0 : ℤ) ≤ (d2pairs S : ℤ) := by positivity
  have hb2 : b = 90 - 2 * (d2pairs S : ℤ) := by linarith [hab, hM]
  rw [hM, hb2] at hineq
  nlinarith [hineq, hMleZ, hM0, sq_nonneg ((d2pairs S : ℤ) - 21)]

end PvsNP.Width3Capacity5Upper
