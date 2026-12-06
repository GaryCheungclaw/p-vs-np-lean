/-
  PvsNP/Width3Capacity7Extremal.lean — §AG1 极值核（n = 7 精确容量的关键上界）第 1 部分

  目标（下一文件完成拼装）：6-cube `{0..63}` 上任 25 点集 `T`，「Hamming 距离 1 或 2」的
  有序点数 ≤ 310（无序对数 ≤ 155 < 158）。

  本文件把 6-bit 距离分解到 4-bit 低投影（同块 / 相邻块 / 对角块），
  并把两张 16 点精确表（`Width3Capacity7Tables`）转成两块核心界：
  * `bound_same16`：同块内距离 1/2 的有序对数 ≤ 2·f4tab；
  * `bound_cross16`：两集合间「Q4 距离 ≤ 1」有序对数 ≤ U4tab。
-/
import Mathlib.Tactic
import PvsNP.Width3Capacity7Tables
open Finset

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace PvsNP.Width3Capacity7Ext

open PvsNP.Width3Capacity7Tab

/-! ## 2 6-bit 点与 4-bit 低投影 -/

/-- `a` 的第 `i` 位。 -/
def bt (a i : Nat) : Nat := (a / 2 ^ i) % 2

/-- 低 6 位重量。 -/
def w6 (a : Nat) : Nat := bt a 0 + bt a 1 + bt a 2 + bt a 3 + bt a 4 + bt a 5

/-- 6-bit Hamming 距离（`a, b < 64` 时成立）。 -/
def d6 (a b : Nat) : Nat := w6 (a ^^^ b)

/-- 低 4 位投影。 -/
def lo (a : Nat) : Nat := a % 16

/-- 同块（bit4、bit5 都相同）：6-bit 距离 = 低 4 位距离。 -/
theorem arith_same : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 = bt b 4 → bt a 5 = bt b 5 → d6 a b = pc16 (lo a ^^^ lo b) := by
  native_decide

/-- 相邻块（bit4 同、bit5 不同）：6-bit 距离 = 1 + 低 4 位距离。 -/
theorem arith_adj : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 = bt b 4 → bt a 5 ≠ bt b 5 → d6 a b = 1 + pc16 (lo a ^^^ lo b) := by
  native_decide

/-- 对角块（bit4、bit5 都不同）：6-bit 距离 = 2 + 低 4 位距离。 -/
theorem arith_opp : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 ≠ bt b 4 → bt a 5 ≠ bt b 5 → d6 a b = 2 + pc16 (lo a ^^^ lo b) := by
  native_decide

theorem lo_mem : ∀ a ∈ Finset.range 64, lo a ∈ Finset.range 16 := by
  decide

/-- `lo` 在同一块上单射。 -/
theorem lo_inj : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 = bt b 4 → bt a 5 = bt b 5 → lo a = lo b → a = b := by
  decide

/-- 点对计数 = 双和。 -/
theorem pair_sum (X Y : Finset Nat) (P : Nat → Nat → Prop) [DecidableRel P] :
    ((X.product Y).filter (fun p => P p.1 p.2)).card
      = ∑ x ∈ X, ∑ y ∈ Y, (if P x y then (1 : Nat) else 0) := by
  rw [Finset.card_filter]
  exact Finset.sum_product' X Y (fun x y => if P x y then (1 : Nat) else 0)

/-! ## 3 两块的核心界（投影形式） -/

/-- 同块内距离 1 或 2 的有序对数 ≤ 2 · f4tab。 -/
theorem bound_same16 (X : Finset Nat) (hX : X ⊆ Finset.range 16) :
    (∑ x ∈ X, ∑ y ∈ X,
      (if 1 ≤ pc16 (x ^^^ y) ∧ pc16 (x ^^^ y) ≤ 2 then (1 : Nat) else 0))
      ≤ 2 * f4tab X.card := by
  rw [← pair_sum]
  exact f4_fact X (Finset.mem_powerset.mpr hX)

/-- `v_S(y) ≤ 5`（`y` 在 16 点内）。 -/
theorem vS_le_five (X : Finset Nat) (hX : X ⊆ Finset.range 16) (y : Nat)
    (hy : y ∈ Finset.range 16) : vS X y ≤ 5 := by
  unfold vS dg
  have h1 : (X.filter (fun i => pc16 (i ^^^ y) = 1)).card ≤ 4 :=
    le_trans (Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨hX (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩))
      (dg_le_four y hy)
  have h2 : (if y ∈ X then (1 : Nat) else 0) ≤ 1 := by split <;> simp
  omega

/-- 位式恒等：`[pc16 ≤ 1] = [pc16 = 1] + [x = y]`（16 点内）。 -/
theorem step_pt : ∀ x ∈ Finset.range 16, ∀ y ∈ Finset.range 16,
    (if pc16 (x ^^^ y) ≤ 1 then (1 : Nat) else 0)
      = (if pc16 (x ^^^ y) = 1 then (1 : Nat) else 0) + (if x = y then (1 : Nat) else 0) := by
  native_decide

/-! ## 2b `lay` 的 `Finset.sum` 形式（原来缺这一环，`bound_cross16` 末步用不上 `u4_fact`） -/

theorem foldl_add_range (f : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Finset.sum_range_succ]

theorem countP_range (p : Nat → Bool) (n : Nat) :
    (List.range n).countP p = ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs : ([n] : List Nat).countP p = (if p n then 1 else 0) := by
        simp [List.countP_cons]
      rw [List.range_succ, List.countP_append, ih, hs, Finset.range_add_one, Finset.filter_insert]
      by_cases h : p n = true
      · simp [h]
      · simp [h]

/-- `lay` = 层积的 `Finset.sum` 形式。 -/
theorem lay_eq_sum (S : Finset Nat) (q : Nat) :
    lay S q = ∑ j ∈ Finset.range 5,
      min (((Finset.range 16).filter (fun y => j + 1 ≤ vS S y)).card) q := by
  unfold lay layFrom vls
  rw [foldl_add_range (fun j => min ((List.range 16 |>.map (vS S)).countP
    (fun w => decide (j + 1 ≤ w))) q)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [List.countP_map, countP_range]
  congr 1

/-- 两集合间「Q4 距离 ≤ 1」的有序对数 ≤ U4tab。 -/
theorem bound_cross16 (X Y : Finset Nat) (hX : X ⊆ Finset.range 16)
    (hY : Y ⊆ Finset.range 16) :
    (∑ x ∈ X, ∑ y ∈ Y, (if pc16 (x ^^^ y) ≤ 1 then (1 : Nat) else 0))
      ≤ U4tab X.card Y.card := by
  have hYc : Y.card ≤ 16 := by simpa using Finset.card_le_card hY
  have hstep : ∀ y ∈ Finset.range 16,
      (∑ x ∈ X, (if pc16 (x ^^^ y) ≤ 1 then (1 : Nat) else 0)) = vS X y := by
    intro y hy
    have h1 : (∑ x ∈ X, (if pc16 (x ^^^ y) = 1 then (1 : Nat) else 0)) = dg X y := by
      rw [dg, ← Finset.card_filter]
    have h2 : (∑ x ∈ X, (if x = y then (1 : Nat) else 0))
        = (if y ∈ X then (1 : Nat) else 0) := by
      rw [← Finset.card_filter]
      by_cases hyX : y ∈ X
      · have hset : X.filter (fun x => x = y) = {y} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · intro h; subst h; exact ⟨hyX, rfl⟩
        rw [hset]; simp [hyX]
      · have hset : X.filter (fun x => x = y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hxy
          exact hyX (hxy ▸ hx)
        rw [hset]; simp [hyX]
    calc (∑ x ∈ X, (if pc16 (x ^^^ y) ≤ 1 then (1 : Nat) else 0))
        = ∑ x ∈ X, ((if pc16 (x ^^^ y) = 1 then (1 : Nat) else 0)
            + (if x = y then (1 : Nat) else 0)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact step_pt x (hX hx) y hy
      _ = (∑ x ∈ X, (if pc16 (x ^^^ y) = 1 then (1 : Nat) else 0))
            + (∑ x ∈ X, (if x = y then (1 : Nat) else 0)) := Finset.sum_add_distrib
      _ = dg X y + (if y ∈ X then (1 : Nat) else 0) := by rw [h1, h2]
      _ = vS X y := rfl
  calc (∑ x ∈ X, ∑ y ∈ Y, (if pc16 (x ^^^ y) ≤ 1 then (1 : Nat) else 0))
      = ∑ y ∈ Y, ∑ x ∈ X, (if pc16 (x ^^^ y) ≤ 1 then (1 : Nat) else 0) := Finset.sum_comm
    _ = ∑ y ∈ Y, vS X y := by
        apply Finset.sum_congr rfl
        intro y hy
        exact hstep y (hY hy)
    _ = ∑ y ∈ Y, ∑ j ∈ Finset.range 5, (if j + 1 ≤ vS X y then (1 : Nat) else 0) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact layer_cake (vS X y) (vS_le_five X hX y (hY hy))
    _ = ∑ j ∈ Finset.range 5, ∑ y ∈ Y, (if j + 1 ≤ vS X y then (1 : Nat) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range 5, min (((Finset.range 16).filter (fun y => j + 1 ≤ vS X y)).card) Y.card := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.card_filter]
        apply le_min
        · apply Finset.card_le_card
          intro y hy
          exact Finset.mem_filter.mpr ⟨hY (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
        · exact Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ U4tab X.card Y.card := by
        rw [← lay_eq_sum X Y.card]
        exact u4_fact X (Finset.mem_powerset.mpr hX) Y.card (Finset.mem_range.mpr (by omega))

end PvsNP.Width3Capacity7Ext
