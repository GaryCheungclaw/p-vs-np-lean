import PvsNP.DupCycle

/-!
# 一元加倍机（brick 2）：单轮循环与收尾

主定理分三段：
1. `init_reaches`：`1^a` 的初始格局 → 规范起点 `⟨6, (Tap a 0).reverse, 0, []⟩`
2. `cycle`：`i → i+1` 一轮（`Tap a i` 是「`1^(a-i) X^i # C^i`」这条带子）
3. `finish_reaches_accept`：`i = a` 的规范格局 → 接受

带上一元计数：`unaryCount (Tap a a) = 2a`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Relation

namespace DupProof2

/-- 带子内容（从左到右）。 -/
def content (c : Cfg (Fin 7) Γ₅) : List Γ₅ := c.left.reverse ++ c.head :: c.right

/-- 规范带子：`1^(a-i) ++ X^i ++ [#] ++ C^i`。 -/
def Tap (a i : ℕ) : List Γ₅ :=
  List.replicate (a - i) c1 ++ List.replicate i cX ++ [cH] ++ List.replicate i cC

/-- 一元计数：记号 + 已标记 + 拷贝。 -/
def unaryCount (l : List Γ₅) : ℕ := l.count c1 + l.count cX + l.count cC

theorem Tap_rev (a i : ℕ) :
    (Tap a i).reverse = List.replicate i cC ++ [cH] ++ List.replicate i cX ++ List.replicate (a - i) c1 := by
  simp [Tap, List.reverse_append]

/-- 状态 1 往右扫、末尾有空白：停在空白上。 -/
theorem walkR1_blank (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      Reaches2 (Cfg.mk ⟨1, by decide⟩ L g (R ++ [0]))
        (Cfg.mk ⟨1, by decide⟩ (R.reverse ++ g :: L) 0 []) := by
  induction R with
  | nil =>
    intro _ L g hg
    exact reaches_single (step1_right (g := g) hg L [0])
  | cons x xs ih =>
    intro hR L g hg
    have hx0 : x ≠ 0 := hR x (by simp)
    have hxs0 : ∀ y ∈ xs, y ≠ 0 := fun y hy => hR y (by simp [hy])
    have hstep : Reaches2 (Cfg.mk ⟨1, by decide⟩ L g (x :: (xs ++ [0])))
        (Cfg.mk ⟨1, by decide⟩ (g :: L) x (xs ++ [0])) :=
      reaches_single (step1_right (g := g) hg L (x :: (xs ++ [0])))
    simpa [List.reverse_cons, List.append_assoc] using
      Reaches2_trans hstep (ih hxs0 (g :: L) x hx0)

/-- 规范起点 + 一个 `1` 块：往左扫到那个 `1` 并进状态 2。 -/
theorem sweep6 (x : Γ₅) (xs : List Γ₅) (hx1 : x ≠ c1) (hx0 : x ≠ 0)
    (hxs1 : ∀ y ∈ xs, y ≠ c1) (hxs0 : ∀ y ∈ xs, y ≠ 0)
    (bb : ℕ) (hbb : 0 < bb) :
    Reaches2 (Cfg.mk ⟨6, by decide⟩ ((x :: xs) ++ List.replicate bb c1) 0 [])
      (Cfg.mk ⟨2, by decide⟩ (List.replicate (bb - 1) c1) c1 (xs.reverse ++ x :: [0])) := by
  have hrep : List.replicate bb c1 = c1 :: List.replicate (bb - 1) c1 := by
    cases bb with
    | zero => omega
    | succ n =>
      rw [show n + 1 - 1 = n from by omega]
      rfl
  have s1 : Reaches2 (Cfg.mk ⟨6, by decide⟩ ((x :: xs) ++ List.replicate bb c1) 0 [])
      (Cfg.mk ⟨3, by decide⟩ (xs ++ List.replicate bb c1) x [0]) :=
    reaches_single (step6_left ((x :: xs) ++ List.replicate bb c1) 0 [])
  have s2 : Reaches2 (Cfg.mk ⟨3, by decide⟩ (xs ++ List.replicate bb c1) x [0])
      (Cfg.mk ⟨3, by decide⟩ (List.replicate (bb - 1) c1) c1 (xs.reverse ++ x :: [0])) := by
    have h := walkL xs hxs1 hxs0 (List.replicate (bb - 1) c1) [0] x hx1 hx0
    rw [hrep]
    simpa using h
  have s3 : Reaches2 (Cfg.mk ⟨3, by decide⟩ (List.replicate (bb - 1) c1) c1 (xs.reverse ++ x :: [0]))
      (Cfg.mk ⟨2, by decide⟩ (List.replicate (bb - 1) c1) c1 (xs.reverse ++ x :: [0])) :=
    reaches_single (step3_one (List.replicate (bb - 1) c1) (xs.reverse ++ x :: [0]))
  exact Reaches2_trans s1 (Reaches2_trans s2 s3)

/-- 状态 2 停下后：标记、跑到尾、写拷贝、回到规范起点。 -/
theorem markAppend (L : List Γ₅) (y : Γ₅) (ys : List Γ₅)
    (hy0 : y ≠ 0) (hys0 : ∀ z ∈ ys, z ≠ 0) :
    Reaches2 (Cfg.mk ⟨2, by decide⟩ L c1 ((y :: ys) ++ [0]))
      (Cfg.mk ⟨6, by decide⟩ (cC :: (ys.reverse ++ y :: (cX :: L))) 0 []) := by
  have s1 : Reaches2 (Cfg.mk ⟨2, by decide⟩ L c1 ((y :: ys) ++ [0]))
      (Cfg.mk ⟨1, by decide⟩ (cX :: L) y (ys ++ [0])) :=
    reaches_single (step2_mark L ((y :: ys) ++ [0]))
  have s2 : Reaches2 (Cfg.mk ⟨1, by decide⟩ (cX :: L) y (ys ++ [0]))
      (Cfg.mk ⟨1, by decide⟩ (ys.reverse ++ y :: (cX :: L)) 0 []) :=
    walkR1_blank ys hys0 (cX :: L) y hy0
  have s3 : Reaches2 (Cfg.mk ⟨1, by decide⟩ (ys.reverse ++ y :: (cX :: L)) 0 [])
      (Cfg.mk ⟨6, by decide⟩ (cC :: (ys.reverse ++ y :: (cX :: L))) 0 []) :=
    reaches_single (step1_blank (ys.reverse ++ y :: (cX :: L)) [])
  exact Reaches2_trans s1 (Reaches2_trans s2 s3)

/-- 初始化：`1^a` 起步 → 规范起点 `i = 0`。 -/
theorem init_reaches (a : ℕ) (ha : 0 < a) :
    Reaches2 (Cfg.mk ⟨0, by decide⟩ [] c1 (List.replicate (a - 1) c1))
      (Cfg.mk ⟨6, by decide⟩ (Tap a 0).reverse 0 []) := by
  have hrep : List.replicate (a - 1) c1 ++ c1 :: ([] : List Γ₅) = List.replicate a c1 := by
    cases a with
    | zero => omega
    | succ n =>
      rw [show n + 1 - 1 = n from by omega, List.replicate_succ']
  have s1 : Reaches2 (Cfg.mk ⟨0, by decide⟩ [] c1 (List.replicate (a - 1) c1))
      (Cfg.mk ⟨0, by decide⟩ (List.replicate a c1) 0 []) := by
    have h := walkR0 (List.replicate (a - 1) c1)
      (fun x hx => by
        have : x = c1 := List.eq_of_mem_replicate hx
        rw [this]; decide)
      [] c1 (by decide)
    simpa [hrep] using h
  have s2 : Reaches2 (Cfg.mk ⟨0, by decide⟩ (List.replicate a c1) 0 [])
      (Cfg.mk ⟨6, by decide⟩ (cH :: List.replicate a c1) 0 []) :=
    reaches_single (step0_blank (List.replicate a c1) [])
  have htap : (Tap a 0).reverse = cH :: List.replicate a c1 := by
    simp [Tap]
  rw [htap]
  exact Reaches2_trans s1 s2

end DupProof2

end PvsNP
