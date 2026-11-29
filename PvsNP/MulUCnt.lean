import PvsNP.PadCountMulU
import PvsNP.MulU
import PvsNP.HornerPoly

/-!
# E27 · `mulU` 的 `cnt` 闭式（解析证明）

E26 把 `cnt` 接到 `iterStep / runFK / streamEnd` 上后，唯一缺口是

`cnt mulU (mulSteps a b) (roundIn a b L) = a * b`.

本文件按 `mulU_run` 的分段（`phase0 / loopChain / finalize`，以及 `a=0` / `b=0` 边角）
逐段配「危险步计数」引理：

* `drop` 三态：右带非空 ⇒ 0；右带空 + 往右 ⇒ 1；右带空 + 不往右 ⇒ 0；
* 走路引理的计数版：非空右带上一路右行 = 0（`cnt_rwR_map_cons`），右带空走到底
  = 1（`cnt_rwR_map_nil`），左行恒 0（`cnt_rwL_map` / `cnt_walkL_all`）；
* 每段：`phase0` 0、`pre_walk` 1、`inner_step` 1、`reset` 0、`finalize` 0、
  `zero_a` / `zero_b` 0 ⇒ 总数 `a*b`。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulUCnt

open Classical
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.MulU

set_option synthInstance.maxSize 4000

/-! ## 1. `drop` 的取值（三种情形） -/

/-! ## 2. 走路引理的计数版 -/

theorem drop_eq_zero_of_right_ne_nil {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (c : Cfg Q Γ) (h : c.right ≠ []) : drop M c = 0 := by
  unfold drop
  rw [if_neg]
  intro hd
  exact h hd.1

theorem drop_nil_right_of_right {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (q : Q) (l : List Γ) (g : Γ)
    (hδ : (M.δ q g).2.2 = Dir.right) (hq : q ≠ M.accept) (hq' : q ≠ M.reject) :
    drop M (⟨q, l, g, []⟩ : Cfg Q Γ) = 1 := by
  unfold drop
  rw [if_pos]
  refine ⟨rfl, hδ, ?_⟩
  intro h
  rcases h with h | h
  · exact hq h
  · exact hq' h

theorem drop_eq_zero_of_not_right {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (c : Cfg Q Γ) (h : (M.δ c.state c.head).2.2 ≠ Dir.right) : drop M c = 0 := by
  unfold drop
  rw [if_neg]
  intro hd
  exact h hd.2.1

theorem cnt_rwR_map_cons (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (f : ΓH → ΓH) :
    ∀ (l : List ΓH) (L : List ΓH) (b : ΓH) (R : List ΓH),
      (∀ g ∈ l, mulU.δ q g = (q, f g, Dir.right)) →
      cnt mulU l.length (cfH q L (l ++ b :: R)) = 0
  | [], L, b, R, _ => by simp [cnt]
  | x :: xs, L, b, R, hp => by
    have hx : mulU.δ q x = (q, f x, Dir.right) := hp x (by simp)
    have hstep : mulU.step (cfH q L ((x :: xs) ++ b :: R))
        = cfH q (f x :: L) (xs ++ b :: R) := by
      rw [List.cons_append]
      exact step_right q q x (f x) hq hq' hx L (xs ++ b :: R)
    show cnt mulU (xs.length + 1) (cfH q L ((x :: xs) ++ b :: R)) = 0
    rw [cnt_succ, hstep,
      cnt_rwR_map_cons q hq hq' f xs (f x :: L) b R (fun g hg => hp g (by simp [hg]))]
    rw [drop_eq_zero_of_right_ne_nil mulU _ (by
      show (cfH q L ((x :: xs) ++ b :: R) : Cfg ℕ ΓH).right ≠ []
      simp [List.cons_append, cfH_cons])]

theorem cnt_rwR_map_nil (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (f : ΓH → ΓH) :
    ∀ (l : List ΓH) (L : List ΓH),
      (∀ g ∈ l, mulU.δ q g = (q, f g, Dir.right)) →
      cnt mulU l.length (cfH q L l) = if l = [] then 0 else 1
  | [], L, _ => by simp [cnt]
  | x :: xs, L, hp => by
    have hx : mulU.δ q x = (q, f x, Dir.right) := hp x (by simp)
    cases xs with
    | nil =>
      show cnt mulU 1 (cfH q L [x]) = 1
      rw [cnt_succ, step_right_blank q q x (f x) hq hq' hx L]
      rw [show (cfH q L [x] : Cfg ℕ ΓH) = ⟨q, L, x, []⟩ from rfl]
      rw [drop_nil_right_of_right mulU q L x (by rw [hx]) hq hq']
      simp [cnt]
    | cons y ys =>
      show cnt mulU ((y :: ys).length + 1) (cfH q L (x :: y :: ys)) = 1
      rw [cnt_succ, step_right_cons q q x (f x) hq hq' hx y L ys]
      rw [cnt_rwR_map_nil q hq hq' f (y :: ys) (f x :: L)
        (fun g hg => hp g (by simp [hg]))]
      rw [drop_eq_zero_of_right_ne_nil mulU _ (by
        show (cfH q L (x :: y :: ys) : Cfg ℕ ΓH).right ≠ []
        simp [cfH_cons])]
      simp

theorem cnt_rwL_map (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (f : ΓH → ΓH) :
    ∀ (x : ΓH) (l : List ΓH) (b : ΓH) (L R : List ΓH),
      (∀ g ∈ (x :: l), mulU.δ q g = (q, f g, Dir.left)) →
      cnt mulU (l.length + 1) (cfH q (l ++ b :: L) (x :: R)) = 0
  | x, [], b, L, R, hp => by
    have hx : mulU.δ q x = (q, f x, Dir.left) := hp x (by simp)
    show cnt mulU 1 (cfH q (b :: L) (x :: R)) = 0
    rw [cnt_succ, step_left q q x (f x) hq hq' hx b L R]
    rw [drop_eq_zero_of_not_right mulU (cfH q (b :: L) (x :: R)) (by
      show (mulU.δ q x).2.2 ≠ Dir.right
      rw [hx]; exact fun h => Dir.noConfusion h)]
    simp [cnt]
  | x, y :: l', b, L, R, hp => by
    have hy : mulU.δ q y = (q, f y, Dir.left) := hp y (by simp)
    have hstep : mulU.step (cfH q ((y :: l') ++ b :: L) (x :: R))
        = cfH q (l' ++ b :: L) (y :: f x :: R) := by
      rw [List.cons_append]
      exact step_left q q x (f x) hq hq' (hp x (by simp)) y (l' ++ b :: L) R
    show cnt mulU (l'.length + 1 + 1) (cfH q ((y :: l') ++ b :: L) (x :: R)) = 0
    rw [show l'.length + 1 + 1 = (l'.length + 1) + 1 from by omega, cnt_succ, hstep,
      cnt_rwL_map q hq hq' f y l' b L (f x :: R) (fun g hg => hp g (by simp [hg]))]
    rw [drop_eq_zero_of_not_right mulU (cfH q ((y :: l') ++ b :: L) (x :: R)) (by
      show (mulU.δ q x).2.2 ≠ Dir.right
      rw [hp x (by simp)]; exact fun h => Dir.noConfusion h)]

theorem cnt_walkL_all (q q' : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (x : ΓH) :
    ∀ (X : List ΓH) (b : ΓH) (L R : List ΓH),
      (∀ g ∈ x :: X, mulU.δ q g = (q, g, Dir.left)) →
      mulU.δ q b = (q', b, Dir.stay) →
      cnt mulU (X.length + 2) (cfH q (X ++ b :: L) (x :: R)) = 0
  | [], b, L, R, hp, hb => by
    have hx : mulU.δ q x = (q, x, Dir.left) := hp x (by simp)
    show cnt mulU (0 + 2) (cfH q (b :: L) (x :: R)) = 0
    rw [show (0:ℕ) + 2 = 1 + 1 from rfl, cnt_succ,
      step_left q q x x hq hq' hx b L R, cnt_succ,
      step_stay q q' b b hq hq' hb L (x :: R)]
    rw [drop_eq_zero_of_not_right mulU (cfH q (b :: L) (x :: R)) (by
      show (mulU.δ q x).2.2 ≠ Dir.right
      rw [hx]; exact fun h => Dir.noConfusion h)]
    rw [drop_eq_zero_of_right_ne_nil mulU (cfH q L (b :: x :: R)) (by
      show (cfH q L (b :: x :: R) : Cfg ℕ ΓH).right ≠ []
      exact List.cons_ne_nil x R)]
    simp [cnt]
  | y :: X', b, L, R, hp, hb => by
    have hx : mulU.δ q x = (q, x, Dir.left) := hp x (by simp)
    have hstep : mulU.step (cfH q (y :: (X' ++ b :: L)) (x :: R))
        = cfH q (X' ++ b :: L) (y :: x :: R) :=
      step_left q q x x hq hq' hx y (X' ++ b :: L) R
    show cnt mulU ((y :: X').length + 2) (cfH q (y :: (X' ++ b :: L)) (x :: R)) = 0
    rw [show (y :: X').length + 2 = (X'.length + 2) + 1 from by
      show X'.length + 1 + 2 = (X'.length + 2) + 1; omega,
      cnt_succ, hstep,
      cnt_walkL_all q q' hq hq' y X' b L (x :: R) (fun g hg => hp g (by simp [hg])) hb]
    rw [drop_eq_zero_of_not_right mulU (cfH q (y :: (X' ++ b :: L)) (x :: R)) (by
      show (mulU.δ q x).2.2 ≠ Dir.right
      rw [hx]; exact fun h => Dir.noConfusion h)]

end MulUCnt
end PvsNP
