/-
  PvsNP/Width3Capacity7Assembly.lean — §AG1 极值核第 2 部分：6-cube 25 点装配

  主定理（`assembly`）：`T ⊆ {0..63}`、`#T = 25` ⇒
  「Hamming 距离 1 或 2」的**有序**点数 ≤ 310（即无序对数 ≤ 155 < 158）。

  做法：按 bit4/bit5 把 `T` 分成四块 `B00 B01 B10 B11`（块大小 `p0..p3`，各 ≤ 16，和 = 25），
  有序对按 (块, 块) 分成 16 组：
  * 同块：距离 = 低 4 位距离，≤ `2 · f4tab pᵢ`；
  * 相邻块（bit4/bit5 恰差一位）：距离 = 1 + 低距，≤ 2 ⇔ 低距 ≤ 1，≤ `U4tab pᵢ pⱼ`；
  * 对角块（bit4/bit5 都差）：距离 = 2 + 低距，≤ 2 ⇔ 低距 = 0 ⇔ `lo` 相等，≤ `min pᵢ pⱼ`。

  最后一步是纯算术：`2Σf4tab + ΣU4tab + Σmin ≤ 310`（2616 组 `(p0..p3)` 穷举，
  最大值 310，在 `(8,8,8,1)` / `(1,8,8,8)` 等 20 组达到；`native_decide` 机检）。

  注意（2026-12-06，当天已更新）：`Width3Capacity7Extremal` 原来的两个毛病——`decide` 在 `pc16`
  改良基递归后不可归约、`bound_cross16` 末步缺 `lay` 的 `Finset.sum` 桥接——已在本文件写出后
  于 Extremal 里修好（4 处 `decide`→`native_decide`，补 `foldl_add_range` / `countP_range` /
  `lay_eq_sum` 三件，`lake build` 通过）。本文件仍沿用「只 import Tables + 本地重证」的形式
  （两者名字不同命名空间，互不冲突）；若要瘦身，可直接改 import Extremal 并删掉第 1-3 节。

  公理账（`#print axioms`，2026-12-06 实测）：主定理除 `propext / Classical.choice / Quot.sound`
  外，只依赖 `native_decide` 生成的 `_native.native_decide.ax_1_1` 型公理（每个
  `native_decide` 一条，本文件 9 条：arith_same / arith_adj / arith_adj5 / arith_opp /
  lo_mem / lo_inj / pc16_zero / step_pt / arith_bound）。这与 `Width3Capacity7Tables` 本身一致——
  那里的 `f4_fact` / `u4_vec` / `dg_le_four` 用的也是同一机制（`pc16` 良基递归使 `decide`
  无法归约，这是唯一可行的机检路径）。本文件没有 `sorry`，没有任何自声明的 `axiom`。
-/
import PvsNP.Width3Capacity7Tables
open Finset

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace PvsNP.Width3Capacity7Asm

open PvsNP.Width3Capacity7Tab

/-! ## 1 6-bit 点、H点距与低 4 位投影 -/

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

/-- 相邻块（bit5 同、bit4 不同）：6-bit 距离 = 1 + 低 4 位距离。 -/
theorem arith_adj5 : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 ≠ bt b 4 → bt a 5 = bt b 5 → d6 a b = 1 + pc16 (lo a ^^^ lo b) := by
  native_decide

/-- 对角块（bit4、bit5 都不同）：6-bit 距离 = 2 + 低 4 位距离。 -/
theorem arith_opp : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 ≠ bt b 4 → bt a 5 ≠ bt b 5 → d6 a b = 2 + pc16 (lo a ^^^ lo b) := by
  native_decide

theorem lo_mem : ∀ a ∈ Finset.range 64, lo a ∈ Finset.range 16 := by
  native_decide

/-- `lo` 在同一块上单射。 -/
theorem lo_inj : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64,
    bt a 4 = bt b 4 → bt a 5 = bt b 5 → lo a = lo b → a = b := by
  native_decide

/-- 16 点内 `pc16 (u ^^^ v) = 0 ↔ u = v`。 -/
theorem pc16_zero : ∀ u ∈ Finset.range 16, ∀ v ∈ Finset.range 16,
    (pc16 (u ^^^ v) = 0 ↔ u = v) := by
  native_decide

/-! ## 2 点对计数 = 双和；同块界 -/

/-- 点对计数 = 双和。 -/
theorem pair_sum (X Y : Finset Nat) (P : Nat → Nat → Prop) [DecidableRel P] :
    ((X.product Y).filter (fun p => P p.1 p.2)).card
      = ∑ x ∈ X, ∑ y ∈ Y, (if P x y then (1 : Nat) else 0) := by
  rw [Finset.card_filter]
  exact Finset.sum_product' X Y (fun x y => if P x y then (1 : Nat) else 0)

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

/-! ## 3 `lay`（`List.foldl` / `countP` 形式）↔ `Finset.sum` 形式 的桥接

`Width3Capacity7Tables` 里 `lay S q = (List.range 5).foldl … (vls S) …`，
而层积论证的自然形式是 `∑ j ∈ range 5, min (#{y : j+1 ≤ v_S y}) q`。下面两个引理把两者连起来。 -/

/-- `foldl` 求和 ↔ `Finset.sum`。 -/
theorem foldl_add_range (f : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Finset.sum_range_succ]

/-- `List.countP` over `List.range` ↔ 过滤集的大小。 -/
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

/-! ## 4 分块与三类块对界 -/

/-- 6-bit 距离 1 或 2 的指示函数。 -/
def good (x y : Nat) : Nat := if 1 ≤ d6 x y ∧ d6 x y ≤ 2 then 1 else 0

/-- 低 4 位距离 1 或 2 的指示函数。 -/
def gd (u v : Nat) : Nat := if 1 ≤ pc16 (u ^^^ v) ∧ pc16 (u ^^^ v) ≤ 2 then 1 else 0

/-- 低 4 位距离 ≤ 1 的指示函数。 -/
def gl1 (u v : Nat) : Nat := if pc16 (u ^^^ v) ≤ 1 then 1 else 0

/-- 按 bit4/bit5 切块。 -/
def blk (T : Finset Nat) (b4 b5 : Nat) : Finset Nat :=
  T.filter (fun a => bt a 4 = b4 ∧ bt a 5 = b5)

theorem mem_blk {T : Finset Nat} {b4 b5 x : Nat} :
    x ∈ blk T b4 b5 ↔ x ∈ T ∧ bt x 4 = b4 ∧ bt x 5 = b5 :=
  Finset.mem_filter

theorem blk_sub (T : Finset Nat) (hT : T ⊆ Finset.range 64) (b4 b5 : Nat) :
    blk T b4 b5 ⊆ Finset.range 64 :=
  fun _ hx => hT (mem_blk.mp hx).1

theorem blk_bt4 (T : Finset Nat) (b4 b5 x : Nat) (hx : x ∈ blk T b4 b5) : bt x 4 = b4 :=
  (mem_blk.mp hx).2.1

theorem blk_bt5 (T : Finset Nat) (b4 b5 x : Nat) (hx : x ∈ blk T b4 b5) : bt x 5 = b5 :=
  (mem_blk.mp hx).2.2

/-- 四块拼成 `T`。 -/
theorem blk_part (T : Finset Nat) :
    T = (blk T 0 0 ∪ blk T 0 1) ∪ (blk T 1 0 ∪ blk T 1 1) := by
  ext a
  simp only [mem_blk, Finset.mem_union]
  constructor
  · intro ha
    have h4 : bt a 4 = 0 ∨ bt a 4 = 1 := by
      unfold bt
      have hlt : (a / 2 ^ 4) % 2 < 2 := Nat.mod_lt _ (by decide : (0 : Nat) < 2)
      omega
    have h5 : bt a 5 = 0 ∨ bt a 5 = 1 := by
      unfold bt
      have hlt : (a / 2 ^ 5) % 2 < 2 := Nat.mod_lt _ (by decide : (0 : Nat) < 2)
      omega
    rcases h5 with h5 | h5 <;> rcases h4 with h4 | h4 <;> simp [ha, h4, h5]
  · intro h
    tauto

theorem blk_disj_row (T : Finset Nat) :
    Disjoint (blk T 0 0 ∪ blk T 0 1) (blk T 1 0 ∪ blk T 1 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [mem_blk, Finset.mem_union] at ha hb
  rcases ha with ⟨_, h4, _⟩ | ⟨_, h4, _⟩ <;> rcases hb with ⟨_, h4', _⟩ | ⟨_, h4', _⟩ <;> omega

theorem blk_disj_00_01 (T : Finset Nat) : Disjoint (blk T 0 0) (blk T 0 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [mem_blk] at ha hb
  omega

theorem blk_disj_10_11 (T : Finset Nat) : Disjoint (blk T 1 0) (blk T 1 1) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [mem_blk] at ha hb
  omega

/-- 单层求和按四块拆开。 -/
theorem sum_blk4 (T : Finset Nat) (f : Nat → Nat) :
    (∑ x ∈ T, f x)
      = (((∑ x ∈ blk T 0 0, f x) + (∑ x ∈ blk T 0 1, f x))
          + (∑ x ∈ blk T 1 0, f x)) + (∑ x ∈ blk T 1 1, f x) := by
  conv_lhs => rw [blk_part T]
  rw [Finset.sum_union (blk_disj_row T), Finset.sum_union (blk_disj_00_01 T),
      Finset.sum_union (blk_disj_10_11 T)]
  ring

/-- 内层求和按四块拆开（外层固定）。 -/
theorem sum_blk4_pull (T X : Finset Nat) (g : Nat → Nat → Nat) :
    (∑ x ∈ X, ∑ y ∈ T, g x y)
      = (((∑ x ∈ X, ∑ y ∈ blk T 0 0, g x y) + (∑ x ∈ X, ∑ y ∈ blk T 0 1, g x y))
          + (∑ x ∈ X, ∑ y ∈ blk T 1 0, g x y)) + (∑ x ∈ X, ∑ y ∈ blk T 1 1, g x y) := by
  have h : ∀ x, (∑ y ∈ T, g x y)
      = (((∑ y ∈ blk T 0 0, g x y) + (∑ y ∈ blk T 0 1, g x y))
          + (∑ y ∈ blk T 1 0, g x y)) + (∑ y ∈ blk T 1 1, g x y) :=
    fun x => sum_blk4 T (fun y => g x y)
  calc (∑ x ∈ X, ∑ y ∈ T, g x y)
      = ∑ x ∈ X, ((((∑ y ∈ blk T 0 0, g x y) + (∑ y ∈ blk T 0 1, g x y))
          + (∑ y ∈ blk T 1 0, g x y)) + (∑ y ∈ blk T 1 1, g x y)) :=
        Finset.sum_congr rfl (fun x _ => h x)
    _ = (((∑ x ∈ X, ∑ y ∈ blk T 0 0, g x y) + (∑ x ∈ X, ∑ y ∈ blk T 0 1, g x y))
          + (∑ x ∈ X, ∑ y ∈ blk T 1 0, g x y)) + (∑ x ∈ X, ∑ y ∈ blk T 1 1, g x y) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- `lo` 在单块上单射。 -/
theorem blk_lo_inj (T : Finset Nat) (hT : T ⊆ Finset.range 64) (b4 b5 : Nat) :
    ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4 b5, lo x = lo y → x = y := by
  intro x hx y hy h
  exact lo_inj x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
    (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4 b5 y hy])
    (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4 b5 y hy]) h

/-- `lo` 把块送进 16 点。 -/
theorem image_lo_sub (X : Finset Nat) (hX : X ⊆ Finset.range 64) :
    X.image lo ⊆ Finset.range 16 := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  exact lo_mem x (hX hx)

/-- 双和的双射搬运：`lo` 在两侧都单射时换成像集上的和。 -/
theorem transfer2 (X Y : Finset Nat) (F : Nat → Nat → Nat)
    (hX : ∀ x ∈ X, ∀ y ∈ X, lo x = lo y → x = y)
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, lo x = lo y → x = y) :
    (∑ x ∈ X, ∑ y ∈ Y, F (lo x) (lo y))
      = ∑ u ∈ X.image lo, ∑ v ∈ Y.image lo, F u v := by
  calc (∑ x ∈ X, ∑ y ∈ Y, F (lo x) (lo y))
      = ∑ u ∈ X.image lo, ∑ y ∈ Y, F u (lo y) :=
        (Finset.sum_image (g := lo) (f := fun u => ∑ y ∈ Y, F u (lo y)) hX).symm
    _ = ∑ u ∈ X.image lo, ∑ v ∈ Y.image lo, F u v := by
        apply Finset.sum_congr rfl
        intro u _
        exact (Finset.sum_image (g := lo) (f := fun v => F u v) hY).symm

/-- 同块：有序对数 ≤ 2 · f4tab。 -/
theorem same_blk (T : Finset Nat) (hT : T ⊆ Finset.range 64) (b4 b5 : Nat) :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5, good x y)
      ≤ 2 * f4tab (blk T b4 b5).card := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4 b5, good x y = gd (lo x) (lo y) := by
    intro x hx y hy
    have hd := arith_same x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4 b5 y hy])
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4 b5 y hy])
    unfold good gd
    rw [hd]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5, good x y)
      = ∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5, gd (lo x) (lo y) := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1, transfer2 _ _ gd (blk_lo_inj T hT b4 b5) (blk_lo_inj T hT b4 b5)]
  have hle : (∑ u ∈ (blk T b4 b5).image lo, ∑ v ∈ (blk T b4 b5).image lo, gd u v)
      ≤ 2 * f4tab ((blk T b4 b5).image lo).card := by
    apply bound_same16
    exact image_lo_sub _ (blk_sub T hT b4 b5)
  rwa [Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5)] at hle

/-- 相邻块（bit4 同、bit5 异）：有序对数 ≤ U4tab。 -/
theorem cross_adj5 (T : Finset Nat) (hT : T ⊆ Finset.range 64)
    (b4 b5 b5' : Nat) (hne : b5 ≠ b5') :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5', good x y)
      ≤ U4tab (blk T b4 b5).card (blk T b4 b5').card := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4 b5', good x y = gl1 (lo x) (lo y) := by
    intro x hx y hy
    have hd := arith_adj x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4 b5' y hy])
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4 b5' y hy]; exact hne)
    unfold good gl1
    rw [hd]
    by_cases h : pc16 (lo x ^^^ lo y) ≤ 1
    · have hk : 1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2 := by omega
      simp only [ite_eq_left hk, ite_eq_left h]
    · have hk : ¬ (1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2) := by omega
      simp only [ite_eq_right hk, ite_eq_right h]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5', good x y)
      = ∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5', gl1 (lo x) (lo y) := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1, transfer2 _ _ gl1 (blk_lo_inj T hT b4 b5) (blk_lo_inj T hT b4 b5')]
  have hle : (∑ u ∈ (blk T b4 b5).image lo, ∑ v ∈ (blk T b4 b5').image lo, gl1 u v)
      ≤ U4tab ((blk T b4 b5).image lo).card ((blk T b4 b5').image lo).card := by
    apply bound_cross16
    · exact image_lo_sub _ (blk_sub T hT b4 b5)
    · exact image_lo_sub _ (blk_sub T hT b4 b5')
  rw [Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5),
      Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5')] at hle
  exact hle

/-- 相邻块（bit5 同、bit4 异）：有序对数 ≤ U4tab。 -/
theorem cross_adj4 (T : Finset Nat) (hT : T ⊆ Finset.range 64)
    (b5 b4 b4' : Nat) (hne : b4 ≠ b4') :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5, good x y)
      ≤ U4tab (blk T b4 b5).card (blk T b4' b5).card := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4' b5, good x y = gl1 (lo x) (lo y) := by
    intro x hx y hy
    have hd := arith_adj5 x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4' b5 y hy]; exact hne)
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4' b5 y hy])
    unfold good gl1
    rw [hd]
    by_cases h : pc16 (lo x ^^^ lo y) ≤ 1
    · have hk : 1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2 := by omega
      simp only [ite_eq_left hk, ite_eq_left h]
    · have hk : ¬ (1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2) := by omega
      simp only [ite_eq_right hk, ite_eq_right h]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5, good x y)
      = ∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5, gl1 (lo x) (lo y) := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1, transfer2 _ _ gl1 (blk_lo_inj T hT b4 b5) (blk_lo_inj T hT b4' b5)]
  have hle : (∑ u ∈ (blk T b4 b5).image lo, ∑ v ∈ (blk T b4' b5).image lo, gl1 u v)
      ≤ U4tab ((blk T b4 b5).image lo).card ((blk T b4' b5).image lo).card := by
    apply bound_cross16
    · exact image_lo_sub _ (blk_sub T hT b4 b5)
    · exact image_lo_sub _ (blk_sub T hT b4' b5)
  rw [Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5),
      Finset.card_image_of_injOn (blk_lo_inj T hT b4' b5)] at hle
  exact hle

/-- 对角块（bit4、bit5 都异）：有序对数 ≤ min。 -/
theorem cross_diag (T : Finset Nat) (hT : T ⊆ Finset.range 64)
    (b4 b5 b4' b5' : Nat) (h4 : b4 ≠ b4') (h5 : b5 ≠ b5') :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5', good x y)
      ≤ min (blk T b4 b5).card (blk T b4' b5').card := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4' b5',
      good x y = (if lo x = lo y then (1 : Nat) else 0) := by
    intro x hx y hy
    have hx64 := hT (mem_blk.mp hx).1
    have hy64 := hT (mem_blk.mp hy).1
    have hd := arith_opp x hx64 y hy64
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4' b5' y hy]; exact h4)
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4' b5' y hy]; exact h5)
    unfold good
    rw [hd]
    by_cases h : lo x = lo y
    · have hz : pc16 (lo x ^^^ lo y) = 0 :=
        (pc16_zero (lo x) (lo_mem x hx64) (lo y) (lo_mem y hy64)).mpr h
      have hk : 1 ≤ 2 + pc16 (lo x ^^^ lo y) ∧ 2 + pc16 (lo x ^^^ lo y) ≤ 2 := by omega
      simp only [ite_eq_left hk, ite_eq_left h]
    · have hz : pc16 (lo x ^^^ lo y) ≠ 0 := fun hz =>
        h ((pc16_zero (lo x) (lo_mem x hx64) (lo y) (lo_mem y hy64)).mp hz)
      have hk : ¬ (1 ≤ 2 + pc16 (lo x ^^^ lo y) ∧ 2 + pc16 (lo x ^^^ lo y) ≤ 2) := by omega
      simp only [ite_eq_right hk, ite_eq_right h]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5', good x y)
      = ∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5', (if lo x = lo y then (1 : Nat) else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1]
  have hX : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5', (if lo x = lo y then (1 : Nat) else 0))
      ≤ (blk T b4 b5).card := by
    have hin : ∀ x ∈ blk T b4 b5,
        (∑ y ∈ blk T b4' b5', (if lo x = lo y then (1 : Nat) else 0)) ≤ 1 := by
      intro x hx
      rw [← Finset.card_filter, Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact blk_lo_inj T hT b4' b5' a ha.1 b hb.1 (by rw [← ha.2, ← hb.2])
    calc (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5', (if lo x = lo y then (1 : Nat) else 0))
        ≤ ∑ x ∈ blk T b4 b5, 1 := Finset.sum_le_sum hin
      _ = (blk T b4 b5).card := by simp
  have hY : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5', (if lo x = lo y then (1 : Nat) else 0))
      ≤ (blk T b4' b5').card := by
    rw [Finset.sum_comm]
    have hin : ∀ y ∈ blk T b4' b5',
        (∑ x ∈ blk T b4 b5, (if lo x = lo y then (1 : Nat) else 0)) ≤ 1 := by
      intro y hy
      rw [← Finset.card_filter, Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact blk_lo_inj T hT b4 b5 a ha.1 b hb.1 (by rw [ha.2, hb.2])
    calc (∑ y ∈ blk T b4' b5', ∑ x ∈ blk T b4 b5, (if lo x = lo y then (1 : Nat) else 0))
        ≤ ∑ y ∈ blk T b4' b5', 1 := Finset.sum_le_sum hin
      _ = (blk T b4' b5').card := by simp
  exact le_min hX hY

/-- 块大小 ≤ 16。 -/
theorem blk_card_le (T : Finset Nat) (hT : T ⊆ Finset.range 64) (b4 b5 : Nat) :
    (blk T b4 b5).card ≤ 16 := by
  have hinj := blk_lo_inj T hT b4 b5
  have hcard : ((blk T b4 b5).image lo).card = (blk T b4 b5).card :=
    Finset.card_image_of_injOn hinj
  have hsub : (blk T b4 b5).image lo ⊆ Finset.range 16 := image_lo_sub _ (blk_sub T hT b4 b5)
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  simpa using hle

/-! ## 5 纯算术：四块大小 25 时上界 310 -/

theorem arith_bound :
    ∀ p0 ∈ Finset.range 17, ∀ p1 ∈ Finset.range 17, ∀ p2 ∈ Finset.range 17,
      ∀ p3 ∈ Finset.range 17, p0 + p1 + p2 + p3 = 25 →
        2 * f4tab p0 + 2 * f4tab p1 + 2 * f4tab p2 + 2 * f4tab p3
          + U4tab p0 p1 + U4tab p1 p0 + U4tab p0 p2 + U4tab p2 p0
          + U4tab p1 p3 + U4tab p3 p1 + U4tab p2 p3 + U4tab p3 p2
          + min p0 p3 + min p3 p0 + min p1 p2 + min p2 p1 ≤ 310 := by
  native_decide

/-! ## 6 装配 -/

theorem assembly_25_le_310 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) :
    ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card ≤ 310 := by
  have hN : ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card
      = ∑ x ∈ T, ∑ y ∈ T, good x y := by
    simpa [good] using pair_sum T T (fun x y => 1 ≤ d6 x y ∧ d6 x y ≤ 2)
  rw [hN]
  have s1 : (∑ x ∈ T, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 0 0, ∑ y ∈ T, good x y) + (∑ x ∈ blk T 0 1, ∑ y ∈ T, good x y))
         + (∑ x ∈ blk T 1 0, ∑ y ∈ T, good x y)) + (∑ x ∈ blk T 1 1, ∑ y ∈ T, good x y) :=
    sum_blk4 T (fun x => ∑ y ∈ T, good x y)
  have eA : (∑ x ∈ blk T 0 0, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 0 0, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 0 0, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 0 0, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 0 0, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 0 0) good
  have eB : (∑ x ∈ blk T 0 1, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 0 1, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 0 1, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 0 1, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 0 1, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 0 1) good
  have eC : (∑ x ∈ blk T 1 0, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 1 0, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 1 0, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 1 0, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 1 0, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 1 0) good
  have eD : (∑ x ∈ blk T 1 1, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 1 1, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 1 1, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 1 1, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 1 1, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 1 1) good
  rw [s1, eA, eB, eC, eD]
  have b00 := same_blk T hT 0 0
  have b11 := same_blk T hT 0 1
  have b22 := same_blk T hT 1 0
  have b33 := same_blk T hT 1 1
  have b01 := cross_adj5 T hT 0 0 1 (by norm_num)
  have b10 := cross_adj5 T hT 0 1 0 (by norm_num)
  have b02 := cross_adj4 T hT 0 0 1 (by norm_num)
  have b20 := cross_adj4 T hT 0 1 0 (by norm_num)
  have b13 := cross_adj4 T hT 1 0 1 (by norm_num)
  have b31 := cross_adj4 T hT 1 1 0 (by norm_num)
  have b23 := cross_adj5 T hT 1 0 1 (by norm_num)
  have b32 := cross_adj5 T hT 1 1 0 (by norm_num)
  have b03 := cross_diag T hT 0 0 1 1 (by norm_num) (by norm_num)
  have b30 := cross_diag T hT 1 1 0 0 (by norm_num) (by norm_num)
  have b12 := cross_diag T hT 0 1 1 0 (by norm_num) (by norm_num)
  have b21 := cross_diag T hT 1 0 0 1 (by norm_num) (by norm_num)
  have h0 : (blk T 0 0).card ∈ Finset.range 17 := Finset.mem_range.mpr (by have := blk_card_le T hT 0 0; omega)
  have h1 : (blk T 0 1).card ∈ Finset.range 17 := Finset.mem_range.mpr (by have := blk_card_le T hT 0 1; omega)
  have h2 : (blk T 1 0).card ∈ Finset.range 17 := Finset.mem_range.mpr (by have := blk_card_le T hT 1 0; omega)
  have h3 : (blk T 1 1).card ∈ Finset.range 17 := Finset.mem_range.mpr (by have := blk_card_le T hT 1 1; omega)
  have hs : (blk T 0 0).card + (blk T 0 1).card + (blk T 1 0).card + (blk T 1 1).card = 25 := by
    have ht := hc
    rw [blk_part T] at ht
    rw [Finset.card_union_of_disjoint (blk_disj_row T),
        Finset.card_union_of_disjoint (blk_disj_00_01 T),
        Finset.card_union_of_disjoint (blk_disj_10_11 T)] at ht
    omega
  have harith := arith_bound (blk T 0 0).card h0 (blk T 0 1).card h1
    (blk T 1 0).card h2 (blk T 1 1).card h3 hs
  omega

/-! ## 7 非平凡实例与紧性证书 -/

/-- 非平凡实例：`{0,…,24}`（25 个连续点）上距离 1/2 的有序对数实值 = 306。 -/
theorem range25_count :
    (((Finset.range 25).product (Finset.range 25)).filter
        (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card = 306 := by
  native_decide

/-- 主定理在 `{0,…,24}` 上的应用（非空实例检查）。 -/
theorem range25_bound :
    (((Finset.range 25).product (Finset.range 25)).filter
        (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card ≤ 310 :=
  assembly_25_le_310 (Finset.range 25)
    (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    (by simp)

/-- 界是紧的：四块大小 `(p0,p1,p2,p3) = (1,8,8,8)` 处表达式恰为 310（与穷举最大值一致）。 -/
theorem arith_tight :
    2 * f4tab 1 + 2 * f4tab 8 + 2 * f4tab 8 + 2 * f4tab 8
      + U4tab 1 8 + U4tab 8 1 + U4tab 1 8 + U4tab 8 1
      + U4tab 8 8 + U4tab 8 8 + U4tab 8 8 + U4tab 8 8
      + min 1 8 + min 8 1 + min 8 8 + min 8 8 = 310 := by
  native_decide

end PvsNP.Width3Capacity7Asm
