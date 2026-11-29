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
open PvsNP.PadCountMulU

set_option synthInstance.maxSize 4000

/-! ## 1. `drop` 的取值（三种情形） -/

/-- 单步 = `drop`（`cnt M 1 c = drop M c`）。 -/
theorem cnt_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    cnt M 1 c = drop M c := by
  rw [show (1:ℕ) = 0 + 1 from rfl, cnt_succ]
  simp [cnt]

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

/-- 右行穿过 `l`（右带任意 `R`）：一般式（`R` 空时最后一步恰 1）。 -/
theorem cnt_rwR_map_gen (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (f : ΓH → ΓH) (l : List ΓH) (L R : List ΓH)
    (hp : ∀ g ∈ l, mulU.δ q g = (q, f g, Dir.right)) :
    cnt mulU l.length (cfH q L (l ++ R)) = if l = [] then 0 else (if R = [] then 1 else 0) := by
  cases R with
  | nil => simpa using cnt_rwR_map_nil q hq hq' f l L hp
  | cons b R' =>
    rw [cnt_rwR_map_cons q hq hq' f l L b R' hp]
    simp

/-- 右行穿过 `x^n`（右带 `b :: R` 非空）：0。 -/
theorem cnt_walkR_rep_cons (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (x : ΓH) (hdx : mulU.δ q x = (q, x, Dir.right))
    (n : ℕ) (L : List ΓH) (b : ΓH) (R : List ΓH) :
    cnt mulU n (cfH q L (List.replicate n x ++ b :: R)) = 0 := by
  have := cnt_rwR_map_cons q hq hq' id (List.replicate n x) L b R (by
    intro g hg; rw [List.eq_of_mem_replicate hg]; exact hdx)
  simpa using this

/-- 右行穿过 `x^n`（右带空）：`n = 0` 时 0，否则 1。 -/
theorem cnt_walkR_rep_nil (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (x : ΓH) (hdx : mulU.δ q x = (q, x, Dir.right))
    (n : ℕ) (L : List ΓH) :
    cnt mulU n (cfH q L (List.replicate n x)) = if n = 0 then 0 else 1 := by
  have := cnt_rwR_map_nil q hq hq' id (List.replicate n x) L (by
    intro g hg; rw [List.eq_of_mem_replicate hg]; exact hdx)
  rw [List.length_replicate] at this
  cases n with
  | zero => simpa using this
  | succ m => simpa using this

/-- 右行穿过 `x^n`（每格改写成 `y`，右带 `b :: R` 非空）：0。 -/
theorem cnt_walkR_rep_map_cons (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (x y : ΓH) (hdx : mulU.δ q x = (q, y, Dir.right))
    (n : ℕ) (L : List ΓH) (b : ΓH) (R : List ΓH) :
    cnt mulU n (cfH q L (List.replicate n x ++ b :: R)) = 0 := by
  have := cnt_rwR_map_cons q hq hq' (fun _ => y) (List.replicate n x) L b R (by
    intro g hg; rw [List.eq_of_mem_replicate hg]; exact hdx)
  simpa using this

/-! ## 3. 起始相：`phase0` 的 0 贡献 -/

/-- `phase0`（`a+2` 步）无危险步。 -/
theorem cnt_phase0 (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    cnt mulU (a + 2)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))) = 0 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [show List.replicate (a' + 1) hw = hw :: List.replicate a' hw from rfl]
  rw [show a' + 1 + 2 = 1 + (a' + 1 + 1) from by omega, cnt_run_add]
  have hrun1 : mulU.run 1
      (cfH 0 L ((hw :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfH 1 L (hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz])))) := by
    rw [run_one]
    rw [show (hw :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ [hz]))
        = hw :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz]))) from rfl]
    exact step_stay 0 1 hw hs (by decide) (by decide) d0_hw L _
  rw [hrun1]
  rw [show cnt mulU 1
      (cfH 0 L ((hw :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ [hz])))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
    simp [cnt]]
  rw [show a' + 1 + 1 = (a' + 1) + 1 from by omega, cnt_run_add]
  have hrun2 : mulU.run (a' + 1)
      (cfH 1 L (hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz])))))
      = cfH 1 (List.replicate a' hw ++ hs :: L) (hx :: (List.replicate b hw ++ [hz])) := by
    rw [show hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz])))
        = (hs :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ [hz])) from rfl]
    rw [show a' + 1 = (hs :: List.replicate a' hw).length from by simp]
    rw [rwR_map 1 (by decide) (by decide) id (hs :: List.replicate a' hw) L
          (hx :: (List.replicate b hw ++ [hz])) (by
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg'
            · rw [d1_hs]; rfl
            · rw [List.eq_of_mem_replicate hg', d1_hw]; rfl)]
    rw [List.map_id, List.reverse_cons, rev_rep, List.append_assoc, List.singleton_append]
  rw [hrun2]
  rw [show cnt mulU (a' + 1)
      (cfH 1 L (hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz]))))) = 0 from by
    rw [show hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz])))
        = (hs :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ [hz])) from rfl]
    simpa using cnt_rwR_map_cons 1 (by decide) (by decide) id (hs :: List.replicate a' hw) L hx
      (List.replicate b hw ++ [hz]) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · rw [d1_hs]; rfl
        · rw [List.eq_of_mem_replicate hg', d1_hw]; rfl)]
  rw [show cnt mulU 1 (cfH 1 (List.replicate a' hw ++ hs :: L)
      (hx :: (List.replicate b hw ++ [hz]))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
    simp [cnt]]

/-! ## 7. 归零相：0 贡献 -/
/-- `resetSteps (a+2) k`：0 个危险步。 -/
theorem cnt_reset_ge (a b k : ℕ) (L : List ΓH) (hbk : k + 1 ≤ b) :
    cnt mulU (resetSteps (a+2) k) (E (a+2) b k (a+1) L) = 0 := by
  have hka : k * (a+2) + 1 + (a+1) = (k+1) * (a+2) := by
    rw [Nat.succ_mul]; omega
  have ha0 : a + 2 - 1 - (a + 1) = 0 := by omega
  rw [show resetSteps (a+2) k
      = 1 + ((a+1) + (1 + ((a+1) + (1 + ((a+1) + (1 + ((k+1) + 1))))))) from by
    rw [resetSteps]; omega]
  simp only [E, ha0, hka, List.replicate_zero, List.nil_append, Nat.add_zero]
  -- 段 1：`hs` 右移（0）
  rw [cnt_run_add (n₁ := 1)]
  have hg1 : mulU.run 1 (cfH 5 L (hs :: (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))))
      = cfH 5 (hs :: L) (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))) := by
    rw [run_one]; exact step_right 5 5 hs hs (by decide) (by decide) d5_hs L _
  rw [hg1]
  rw [show cnt mulU 1 (cfH 5 L (hs :: (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 2：跳过模板 `hy^{a+1}`（0）
  rw [cnt_run_add (n₁ := a + 1)]
  have hg2 : mulU.run (a+1) (cfH 5 (hs :: L) (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))))
      = cfH 5 (List.replicate (a+1) hy ++ (hs :: L)) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))) :=
    walkR_rep 5 (by decide) (by decide) hy d5_hy (a+1) _ _
  rw [hg2]
  rw [show cnt mulU (a+1) (cfH 5 (hs :: L) (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))) = 0 from by
    exact cnt_walkR_rep_cons 5 (by decide) (by decide) hy d5_hy (a+1) (hs :: L) hx
      (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
        ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))]
  -- 段 3：跨过 `hx` 左移（0）
  rw [cnt_run_add (n₁ := 1)]
  have hg3 : mulU.run 1 (cfH 5 (List.replicate (a+1) hy ++ (hs :: L)) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))
      = cfH 7 (List.replicate a hy ++ (hs :: L)) (hy :: (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))) := by
    rw [run_one, List.replicate_succ, List.cons_append]
    exact step_left 5 7 hx hx (by decide) (by decide) d5_hx hy _ _
  rw [hg3]
  rw [show cnt mulU 1 (cfH 5 (List.replicate (a+1) hy ++ (hs :: L)) (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 4：状态 7 左行过 `hy^a`（0）
  rw [cnt_run_add (n₁ := a + 1)]
  have hg4 : mulU.run (a+1) (cfH 7 (List.replicate a hy ++ (hs :: L)) (hy :: (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))))
      = cfH 7 L (hs :: (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))) := by
    have := walkL_gen 7 (by decide) (by decide) hy (List.replicate a hy) hs L
      (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
        ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))
      (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact MulU.d7_hy
        · rw [List.eq_of_mem_replicate hg']; exact MulU.d7_hy)
    simp only [List.length_replicate, List.reverse_cons, rev_rep, rep_append_single,
      List.cons_append] at this
    exact this
  rw [hg4]
  rw [show cnt mulU (a+1) (cfH 7 (List.replicate a hy ++ (hs :: L)) (hy :: (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))) = 0 from by
    have := cnt_rwL_map 7 (by decide) (by decide) id hy (List.replicate a hy) hs L
      (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
        ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))
      (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact MulU.d7_hy
        · rw [List.eq_of_mem_replicate hg']; exact MulU.d7_hy)
    simp only [List.length_replicate, List.reverse_cons, rev_rep, rep_append_single,
      List.cons_append] at this
    exact this]
  -- 段 5：`hs` 转 8（0）
  rw [cnt_run_add (n₁ := 1)]
  have hg5 : mulU.run 1 (cfH 7 L (hs :: (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))))
      = cfH 8 (hs :: L) (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))) := by
    rw [run_one]; exact step_right 7 8 hs hs (by decide) (by decide) d7_hs L _
  rw [hg5]
  rw [show cnt mulU 1 (cfH 7 L (hs :: (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 6：`hy → hw`（0）
  rw [cnt_run_add (n₁ := a + 1)]
  have hg6 : mulU.run (a+1) (cfH 8 (hs :: L) (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))))
      = cfH 8 (List.replicate (a+1) hw ++ hs :: L) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))) := by
    have := walkR_rep_map 8 (by decide) (by decide) hy hw d8_hy (a+1) (hs :: L)
      (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
        ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))
    exact this
  rw [hg6]
  rw [show cnt mulU (a+1) (cfH 8 (hs :: L) (List.replicate (a+1) hy ++ (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))) = 0 from by
    exact cnt_walkR_rep_map_cons 8 (by decide) (by decide) hy hw MulU.d8_hy (a+1) (hs :: L) hx
      (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
        ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))]
  -- 段 7：过 `hx`（0）
  rw [cnt_run_add (n₁ := 1)]
  have hg7 : mulU.run 1 (cfH 8 (List.replicate (a+1) hw ++ hs :: L) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))))
      = cfH 8 (hx :: (List.replicate (a+1) hw ++ hs :: L)) (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))) := by
    rw [run_one]; exact step_right 8 8 hx hx (by decide) (by decide) d8_hx _ _
  rw [hg7]
  rw [show cnt mulU 1 (cfH 8 (List.replicate (a+1) hw ++ hs :: L) (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 8：过计数器（0）
  rw [cnt_run_add (n₁ := k + 1)]
  have hg8 : mulU.run (k+1) (cfH 8 (hx :: (List.replicate (a+1) hw ++ hs :: L)) (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))))
      = cfH 8 (List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)))
        (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])) :=
    walkR_rep 8 (by decide) (by decide) hm MulU.d8_hm (k+1) _ _
  rw [hg8]
  rw [show cnt mulU (k+1) (cfH 8 (hx :: (List.replicate (a+1) hw ++ hs :: L)) (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))) = 0 from by
    have := cnt_rwR_map_gen 8 (by decide) (by decide) id (List.replicate (k+1) hm)
      (hx :: (List.replicate (a+1) hw ++ hs :: L))
      (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])) (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; exact MulU.d8_hm)
    simpa using this]
  -- 段 9：停在首格回轮首（0，两种情形）
  rcases Nat.eq_zero_or_pos (b-k-1) with h0 | hp
  · rw [h0, List.replicate_zero, List.nil_append,
      rep_succ₀ (by omega : 1 ≤ (k+1)*(a+2)) ho, List.cons_append]
    rw [show cnt mulU 1 (cfH 8 (List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)))
        (ho :: (List.replicate ((k+1)*(a+2) - 1) ho ++ [hz]))) = 0 from by
      rw [show (cfH 8 (List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)))
          (ho :: (List.replicate ((k+1)*(a+2) - 1) ho ++ [hz])) : Cfg ℕ ΓH)
          = (⟨8, List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)), ho,
              List.replicate ((k+1)*(a+2) - 1) ho ++ [hz]⟩ : Cfg ℕ ΓH) from rfl]
      rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
        show (mulU.δ 8 ho).2.2 ≠ Dir.right
        rw [MulU.d8_ho]; exact fun h => Dir.noConfusion h)]
      simp [cnt]]
  · rw [rep_succ₀ hp hw, List.cons_append]
    rw [show cnt mulU 1 (cfH 8 (List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)))
        (hw :: (List.replicate (b-k-1-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])))) = 0 from by
      rw [show (cfH 8 (List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)))
          (hw :: (List.replicate (b-k-1-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz]))) : Cfg ℕ ΓH)
          = (⟨8, List.replicate (k+1) hm ++ (hx :: (List.replicate (a+1) hw ++ hs :: L)), hw,
              List.replicate (b-k-1-1) hw ++ (List.replicate ((k+1)*(a+2)) ho ++ [hz])⟩ :
              Cfg ℕ ΓH) from rfl]
      rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
        show (mulU.δ 8 hw).2.2 ≠ Dir.right
        rw [MulU.d8_hw]; exact fun h => Dir.noConfusion h)]
      simp [cnt]]



/-- `resetSteps 1 k`：0 个危险步。 -/
theorem cnt_reset_one (b k : ℕ) (L : List ΓH) (hbk : k + 1 ≤ b) :
    cnt mulU (resetSteps 1 k) (E 1 b k 0 L) = 0 := by
  rw [show resetSteps 1 k = 1 + (1 + (1 + (1 + (k + 1 + 1)))) from by
    rw [resetSteps]; omega]
  simp only [E, Nat.sub_self, Nat.zero_mul, Nat.mul_one, Nat.add_zero,
    List.replicate_zero, List.nil_append]
  -- 段 1：`hs` 右移（0）
  rw [cnt_run_add (n₁ := 1)]
  have hs1 : mulU.run 1 (cfH 5 L (hs :: (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))))))
      = cfH 5 (hs :: L) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))) := by
    rw [run_one]; exact step_right 5 5 hs hs (by decide) (by decide) MulU.d5_hs L _
  rw [hs1]
  rw [show cnt mulU 1 (cfH 5 L (hs :: (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 2：`hx` 左移（0）
  rw [cnt_run_add (n₁ := 1)]
  have hs2 : mulU.run 1 (cfH 5 (hs :: L) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))))
      = cfH 7 L (hs :: (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))))) := by
    rw [run_one]; exact step_left 5 7 hx hx (by decide) (by decide) MulU.d5_hx hs L _
  rw [hs2]
  rw [show cnt mulU 1 (cfH 5 (hs :: L) (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 3：`hs` 右移（0）
  rw [cnt_run_add (n₁ := 1)]
  have hs3 : mulU.run 1 (cfH 7 L (hs :: (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))))))
      = cfH 8 (hs :: L) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))) := by
    rw [run_one]; exact step_right 7 8 hs hs (by decide) (by decide) MulU.d7_hs L _
  rw [hs3]
  rw [show cnt mulU 1 (cfH 7 L (hs :: (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 4：状态 8 过 `hx`（0）
  rw [cnt_run_add (n₁ := 1)]
  have hs4 : mulU.run 1 (cfH 8 (hs :: L) (hx :: (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))))
      = cfH 8 (hx :: hs :: L) (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))) := by
    rw [run_one]; exact step_right 8 8 hx hx (by decide) (by decide) MulU.d8_hx (hs :: L) _
  rw [hs4]
  rw [show cnt mulU 1 (cfH 8 (hs :: L) (hx :: (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]; simp [cnt]]
  -- 段 5：状态 8 过计数器（0）
  rw [cnt_run_add (n₁ := k + 1)]
  have hs5 : mulU.run (k+1) (cfH 8 (hx :: hs :: L) (List.replicate (k+1) hm
        ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))))
      = cfH 8 (hm :: (List.replicate k hm ++ (hx :: hs :: L)))
        (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])) :=
    walkR_rep 8 (by decide) (by decide) hm MulU.d8_hm (k+1) _ _
  rw [hs5]
  rw [show cnt mulU (k+1) (cfH 8 (hx :: hs :: L) (List.replicate (k+1) hm
      ++ (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz])))) = 0 from by
    have := cnt_rwR_map_gen 8 (by decide) (by decide) id (List.replicate (k+1) hm)
      (hx :: hs :: L) (List.replicate (b-k-1) hw ++ (List.replicate (k+1) ho ++ [hz]))
      (by intro g hg; rw [List.eq_of_mem_replicate hg]; exact MulU.d8_hm)
    simpa using this]
  -- 段 6：停在首格回轮首（0，`b-k-1` 两种情形）
  rcases Nat.eq_zero_or_pos (b-k-1) with hz0 | hzp
  · rw [show List.replicate (b-k-1) hw = [] from by rw [hz0, List.replicate_zero]]
    rw [List.nil_append, List.replicate_succ, List.cons_append]
    rw [show cnt mulU 1 (cfH 8 (hm :: (List.replicate k hm ++ (hx :: hs :: L)))
        (ho :: (List.replicate k ho ++ [hz]))) = 0 from by
      rw [show (cfH 8 (hm :: (List.replicate k hm ++ (hx :: hs :: L)))
          (ho :: (List.replicate k ho ++ [hz])) : Cfg ℕ ΓH)
          = (⟨8, hm :: (List.replicate k hm ++ (hx :: hs :: L)), ho,
              List.replicate k ho ++ [hz]⟩ : Cfg ℕ ΓH) from rfl]
      rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
        show (mulU.δ 8 ho).2.2 ≠ Dir.right
        rw [MulU.d8_ho]; exact fun h => Dir.noConfusion h)]
      simp [cnt]]
  · rw [rep_succ₀ hzp hw, List.cons_append]
    rw [show cnt mulU 1 (cfH 8 (hm :: (List.replicate k hm ++ (hx :: hs :: L)))
        (hw :: (List.replicate (b-k-1-1) hw ++ (List.replicate (k+1) ho ++ [hz])))) = 0 from by
      rw [show (cfH 8 (hm :: (List.replicate k hm ++ (hx :: hs :: L)))
          (hw :: (List.replicate (b-k-1-1) hw ++ (List.replicate (k+1) ho ++ [hz]))) : Cfg ℕ ΓH)
          = (⟨8, hm :: (List.replicate k hm ++ (hx :: hs :: L)), hw,
              List.replicate (b-k-1-1) hw ++ (List.replicate (k+1) ho ++ [hz])⟩ :
              Cfg ℕ ΓH) from rfl]
      rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
        show (mulU.δ 8 hw).2.2 ≠ Dir.right
        rw [MulU.d8_hw]; exact fun h => Dir.noConfusion h)]
      simp [cnt]]

/-! ## 6. `inner_step`：内层一拍恰 1 个危险步 -/

/-- 内层一拍（`innerSteps`）掉 1 格（唯一危险步是「写新拷贝 `ho`」）。 -/
theorem cnt_inner_step (a b k j : ℕ) (L : List ΓH) (hj2 : j + 2 ≤ a) (hbk : k + 1 ≤ b) :
    cnt mulU (innerSteps a b k j) (E a b k j L) = 1 := by
  have hj1 : 1 ≤ a - 1 - j := by omega
  simp only [E, innerSteps]
  rw [rep_succ₀ hj1 hw, List.cons_append]
  -- 段 1：`hs` 右移（0）
  rw [cnt_run_add (n₁ := 1)]
  have h1 : mulU.run 1
      (cfH 5 L (hs :: (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz])))))))))
      = cfH 5 (hs :: L) (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))) := by
    rw [run_one]
    exact step_right 5 5 hs hs (by decide) (by decide) MulU.d5_hs L _
  rw [h1]
  rw [show cnt mulU 1
      (cfH 5 L (hs :: (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
    simp [cnt]]
  -- 段 2：跳过 `hy^j` + 标记一格 `hw → hy`（0）
  rw [cnt_run_add (n₁ := j + 1)]
  have h2 : mulU.run (j + 1)
      (cfH 5 (hs :: L) (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))))
      = cfH 6 (hy :: (List.replicate j hy ++ (hs :: L))) (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz]))))) := by
    rw [TM.run_add (m := j)]
    have hw1 := rwR_map 5 (by decide) (by decide) id (List.replicate j hy) (hs :: L)
      (hw :: (List.replicate (a-1-j-1) hw
        ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz])))))) (by
        intro g hg
        rw [List.eq_of_mem_replicate hg, d5_hy]; rfl)
    rw [show (List.replicate j hy).length = j from by simp, List.map_id, rev_rep] at hw1
    rw [hw1, run_one]
    exact step_right 5 6 hw hy (by decide) (by decide) d5_hw _ _
  rw [h2]
  rw [show cnt mulU (j + 1)
      (cfH 5 (hs :: L) (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
        ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz])))))))) = 0 from by
    rw [cnt_run_add (n₁ := j)]
    rw [show cnt mulU j
        (cfH 5 (hs :: L) (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz])))))))) = 0 from by
      have := cnt_rwR_map_gen 5 (by decide) (by decide) id (List.replicate j hy) (hs :: L)
        (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz])))))) (by
          intro g hg
          rw [List.eq_of_mem_replicate hg, d5_hy]; rfl)
      simpa using this]
    rw [show cnt mulU 1 (mulU.run j
        (cfH 5 (hs :: L) (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))))) = 0 from by
      rw [show mulU.run j (cfH 5 (hs :: L) (List.replicate j hy ++ (hw :: (List.replicate (a-1-j-1) hw
            ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))))
          = cfH 5 (List.replicate j hy ++ (hs :: L)) (hw :: (List.replicate (a-1-j-1) hw
            ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate (k*a+1+j) ho ++ [hz])))))) from by
        have := rwR_map 5 (by decide) (by decide) id (List.replicate j hy) (hs :: L)
          (hw :: (List.replicate (a-1-j-1) hw
            ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate (k*a+1+j) ho ++ [hz])))))) (by
            intro g hg
            rw [List.eq_of_mem_replicate hg, d5_hy]; rfl)
        simpa [List.map_id, rev_rep] using this]
      rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
      simp [cnt]]]
  -- 段 3：状态 6 右行过剩余模板（0）
  rw [cnt_run_add (n₁ := a-1-j-1)]
  have h3 : mulU.run (a-1-j-1)
      (cfH 6 (hy :: (List.replicate j hy ++ (hs :: L))) (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))
      = cfH 6 (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))
          (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz])))) :=
    walkR_rep 6 (by decide) (by decide) hw (d6_other hw (by decide)) (a-1-j-1) _ _
  rw [h3]
  rw [show cnt mulU (a-1-j-1)
      (cfH 6 (hy :: (List.replicate j hy ++ (hs :: L))) (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k*a+1+j) ho ++ [hz])))))) = 0 from by
    have := cnt_rwR_map_gen 6 (by decide) (by decide) id (List.replicate (a-1-j-1) hw)
      (hy :: (List.replicate j hy ++ (hs :: L)))
      (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
        ++ (List.replicate (k*a+1+j) ho ++ [hz])))) (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; exact d6_other hw (by decide))
    simpa using this]
  -- 段 4：跨过 `hx`（0）
  rw [cnt_run_add (n₁ := 1)]
  have h4 : mulU.run 1
      (cfH 6 (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))
        (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz])))))
      = cfH 6 (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))
        (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz]))) := by
    rw [run_one]
    exact step_right 6 6 hx hx (by decide) (by decide) (d6_other hx (by decide)) _ _
  rw [h4]
  rw [show cnt mulU 1
      (cfH 6 (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))
        (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz]))))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
    simp [cnt]]
  -- 段 5：过计数器已消耗段（0）
  rw [cnt_run_add (n₁ := k+1)]
  have h5 : mulU.run (k+1)
      (cfH 6 (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))
        (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz]))))
      = cfH 6 (List.replicate (k+1) hm
          ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a+1+j) ho ++ [hz])) :=
    walkR_rep 6 (by decide) (by decide) hm (d6_other hm (by decide)) (k+1) _ _
  rw [h5]
  rw [show cnt mulU (k+1)
      (cfH 6 (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))
        (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz])))) = 0 from by
    have := cnt_rwR_map_gen 6 (by decide) (by decide) id (List.replicate (k+1) hm)
      (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))
      (List.replicate (b-k-1) hw ++ (List.replicate (k*a+1+j) ho ++ [hz])) (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; exact d6_other hm (by decide))
    simpa using this]
  -- 段 6：过计数器未消耗段（0）
  rw [cnt_run_add (n₁ := b-k-1)]
  have h6 : mulU.run (b-k-1)
      (cfH 6 (List.replicate (k+1) hm
          ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a+1+j) ho ++ [hz])))
      = cfH 6 (List.replicate (b-k-1) hw
          ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))
        (List.replicate (k*a+1+j) ho ++ [hz]) :=
    walkR_rep 6 (by decide) (by decide) hw (d6_other hw (by decide)) (b-k-1) _ _
  rw [h6]
  rw [show cnt mulU (b-k-1)
      (cfH 6 (List.replicate (k+1) hm
          ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a+1+j) ho ++ [hz]))) = 0 from by
    have := cnt_rwR_map_gen 6 (by decide) (by decide) id (List.replicate (b-k-1) hw)
      (List.replicate (k+1) hm
        ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))
      (List.replicate (k*a+1+j) ho ++ [hz]) (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; exact d6_other hw (by decide))
    simpa using this]
  -- 段 7：过拷贝段（0）
  rw [cnt_run_add (n₁ := k*a+1+j)]
  have h7 : mulU.run (k*a+1+j)
      (cfH 6 (List.replicate (b-k-1) hw
          ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))
        (List.replicate (k*a+1+j) ho ++ [hz]))
      = cfH 6 (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        [hz] :=
    walkR_rep 6 (by decide) (by decide) ho (d6_other ho (by decide)) (k*a+1+j) _ _
  rw [h7]
  rw [show cnt mulU (k*a+1+j)
      (cfH 6 (List.replicate (b-k-1) hw
          ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))
        (List.replicate (k*a+1+j) ho ++ [hz])) = 0 from by
    have := cnt_rwR_map_gen 6 (by decide) (by decide) id (List.replicate (k*a+1+j) ho)
      (List.replicate (b-k-1) hw
        ++ (List.replicate (k+1) hm
          ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))
      [hz] (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; exact d6_other ho (by decide))
    simpa using this]
  -- 段 8：写新拷贝（危险，1）
  rw [cnt_run_add (n₁ := 1)]
  have h8 : mulU.run 1
      (cfH 6 (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        [hz])
      = cfH 4 (ho :: (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))))
        ([] : List ΓH) := by
    rw [run_one]
    exact step_right 6 4 hz ho (by decide) (by decide) MulU.d6_hz _ []
  rw [h8]
  rw [show cnt mulU 1
      (cfH 6 (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        [hz]) = 1 from by
    rw [show (cfH 6 (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        [hz]) = (⟨6, List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))),
          hz, []⟩ : Cfg ℕ ΓH) from rfl]
    rw [cnt_succ, drop_nil_right_of_right mulU 6 _ hz (by rw [d6_hz]) (by decide) (by decide)]
    simp [cnt]]
  -- 段 9：左移一格踩上拷贝（0）
  rw [cnt_run_add (n₁ := 1)]
  have h9 : mulU.run 1
      (cfH 4 (ho :: (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))))
        ([] : List ΓH))
      = cfH 4 (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        (ho :: [hz]) := by
    rw [run_one, show (cfH 4 (ho :: _) ([] : List ΓH)) = cfH 4 (ho :: _) [hz] from rfl]
    exact step_left 4 4 hz hz (by decide) (by decide) (MulU.d4_other hz (by decide)) ho _ []
  rw [h9]
  rw [show cnt mulU 1
      (cfH 4 (ho :: (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))))
        ([] : List ΓH)) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
      show (mulU.δ 4 hz).2.2 ≠ Dir.right
      rw [MulU.d4_other hz (by decide)]
      exact fun h => Dir.noConfusion h)]
    simp [cnt]]
  -- 段 10：状态 4 左行穿到尾（0）
  rw [show (List.replicate (k*a+1+j) ho
          ++ (List.replicate (b-k-1) hw
            ++ (List.replicate (k+1) hm
              ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        = inTail a b k j ++ (hs :: L) from by
        simp only [inTail, List.append_assoc, List.cons_append, List.replicate_succ]]
  rw [cnt_walkL_all 4 5 (by decide) (by decide) ho (inTail a b k j) hs L [hz]
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact MulU.d4_other ho (by decide)
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other ho (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hw (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hm (by decide)
          rcases List.mem_cons.mp h with rfl | h
          · exact MulU.d4_other hx (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hw (by decide)
          rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hy (by decide))
        (d4_hs)]

/-! ## 5. `pre_walk`：一轮开头恰 1 个危险步 -/

/-- `S a b k L → E a b k 0 L` 掉 1 格（唯一危险步是「写第一个拷贝 `ho`」）。 -/
theorem cnt_pre_walk (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    cnt mulU (preSteps a b k) (S a b k L) = 1 := by
  have hb1 : 1 ≤ b - k := by omega
  simp only [S, preSteps]
  rw [rep_succ₀ hb1 hw, List.cons_append]
  -- 段 1：状态 2 消耗一格计数器（右带非空，0）
  rw [cnt_run_add]
  have h1 : mulU.run 1
      (cfH 2 (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
        (hw :: (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz]))))
      = cfH 3 (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz])) := by
    rw [run_one]
    exact step_right 2 3 hw hm (by decide) (by decide) d2_hw _
      (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz]))
  rw [h1]
  rw [show cnt mulU 1
      (cfH 2 (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
        (hw :: (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz])))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
    simp [cnt]]
  -- 段 2：状态 3 右行过剩余计数器（0）
  rw [cnt_run_add]
  have h2 : mulU.run (b-k-1)
      (cfH 3 (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz])))
      = cfH 3 (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))
        (List.replicate (k*a) ho ++ [hz]) :=
    walkR_rep 3 (by decide) (by decide) hw MulU.d3_hw (b-k-1) _ _
  rw [h2]
  rw [show cnt mulU (b-k-1)
      (cfH 3 (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz]))) = 0 from by
    have := cnt_rwR_map_gen 3 (by decide) (by decide) id (List.replicate (b-k-1) hw)
      (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))
      (List.replicate (k*a) ho ++ [hz]) (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; rfl)
    simpa using this]
  -- 段 3：状态 3 右行过已写拷贝（0）
  rw [cnt_run_add]
  have h3 : mulU.run (k*a)
      (cfH 3 (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))
        (List.replicate (k*a) ho ++ [hz]))
      = cfH 3 (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        [hz] :=
    walkR_rep 3 (by decide) (by decide) ho MulU.d3_ho (k*a) _ [hz]
  rw [h3]
  rw [show cnt mulU (k*a)
      (cfH 3 (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))
        (List.replicate (k*a) ho ++ [hz]))
      = 0 from by
    have := cnt_rwR_map_gen 3 (by decide) (by decide) id (List.replicate (k*a) ho)
      (List.replicate (b-k-1) hw
        ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))
      [hz] (by
        intro g hg; rw [List.eq_of_mem_replicate hg]; rfl)
    simpa using this]
  -- 段 4：写第一个拷贝（危险，1）
  rw [cnt_run_add]
  have h4 : mulU.run 1
      (cfH 3 (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        [hz])
      = cfH 4 (ho :: (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))))
        ([] : List ΓH) := by
    rw [run_one]
    exact step_right 3 4 hz ho (by decide) (by decide) d3_hz _ []
  rw [h4]
  rw [show cnt mulU 1
      (cfH 3 (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        [hz]) = 1 from by
    rw [show (cfH 3 (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        [hz]) = (⟨3, List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))), hz, []⟩ :
          Cfg ℕ ΓH) from rfl]
    rw [cnt_succ, drop_nil_right_of_right mulU 3 _ hz (by rw [d3_hz]) (by decide) (by decide)]
    simp [cnt]]
  -- 段 5：左移一格踩上拷贝（0）
  rw [cnt_run_add]
  have h5 : mulU.run 1
      (cfH 4 (ho :: (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))))
        ([] : List ΓH))
      = cfH 4 (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        (ho :: [hz]) := by
    rw [run_one, show (cfH 4 (ho :: _) ([] : List ΓH)) = cfH 4 (ho :: _) [hz] from rfl]
    exact step_left 4 4 hz hz (by decide) (by decide) (d4_other hz (by decide)) ho _ []
  rw [h5]
  rw [show cnt mulU 1
      (cfH 4 (ho :: (List.replicate (k*a) ho
          ++ (List.replicate (b-k-1) hw
            ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))))
        ([] : List ΓH)) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
      show (mulU.δ 4 hz).2.2 ≠ Dir.right
      rw [MulU.d4_other hz (by decide)]
      exact fun h => Dir.noConfusion h)]
    simp [cnt]]
  -- 段 6：状态 4 左行穿到尾（0）
  rw [show (List.replicate (k*a) ho ++ (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        = preTail a b k ++ (hs :: L) from by
        simp only [preTail, List.append_assoc, List.cons_append, List.replicate_succ]]
  rw [cnt_walkL_all 4 5 (by decide) (by decide) ho (preTail a b k) hs L [hz]
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact MulU.d4_other ho (by decide)
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other ho (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hw (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hm (by decide)
          rcases List.mem_cons.mp h with rfl | h
          · exact MulU.d4_other hx (by decide)
          rw [List.eq_of_mem_replicate h]; exact MulU.d4_other hw (by decide))
        (d4_hs)]

/-! ## 4. `a = 0` 清零路：0 贡献 -/

theorem cnt_zero_a (b : ℕ) (L : List ΓH) :
    cnt mulU (b + 2) (cfH 0 L (hx :: (List.replicate b hw ++ [hz]))) = 0 := by
  rw [show b + 2 = 1 + (b + 1) from by omega, cnt_run_add]
  have hrun1 : mulU.run 1 (cfH 0 L (hx :: (List.replicate b hw ++ [hz])))
      = cfH 30 (hz :: L) (List.replicate b hw ++ [hz]) := by
    rw [run_one]
    exact step_right 0 30 hx hz (by decide) (by decide) d0_hx L (List.replicate b hw ++ [hz])
  rw [hrun1]
  rw [show cnt mulU 1 (cfH 0 L (hx :: (List.replicate b hw ++ [hz]))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
    simp [cnt]]
  rw [show b + 1 = b + 1 from rfl, cnt_run_add]
  have hrunB : mulU.run b (cfH 30 (hz :: L) (List.replicate b hw ++ [hz]))
      = cfH 30 (List.replicate b hz ++ hz :: L) ([hz] : List ΓH) := by
    have h := walkR_rep_map 30 (by decide) (by decide) hw hz d30_hw b (hz :: L) ([hz] : List ΓH)
    simpa using h
  rw [hrunB]
  rw [show cnt mulU b (cfH 30 (hz :: L) (List.replicate b hw ++ [hz])) = 0 from by
    simpa using cnt_rwR_map_cons 30 (by decide) (by decide) (fun _ => hz) (List.replicate b hw)
      (hz :: L) hz [] (by
        intro g hg
        rw [List.eq_of_mem_replicate hg]
        exact d30_hw)]
  rw [show cnt mulU 1 (cfH 30 (List.replicate b hz ++ hz :: L) ([hz] : List ΓH)) = 0 from by
    rw [show (cfH 30 (List.replicate b hz ++ hz :: L) ([hz] : List ΓH))
        = (⟨30, List.replicate b hz ++ hz :: L, hz, []⟩ : Cfg ℕ ΓH) from rfl]
    rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
      show (mulU.δ 30 hz).2.2 ≠ Dir.right
      rw [d30_hz]
      exact fun h => Dir.noConfusion h)]
    simp [cnt]]

/-- `b = 0` 清零路：0 个危险步。 -/
theorem cnt_zero_b (a : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    cnt mulU (zeroBSteps a) (S a 0 0 L) = 0 := by
  rw [zeroBSteps]
  simp only [S, Nat.sub_zero, Nat.zero_mul, List.replicate_zero, List.nil_append]
  -- 段 1：状态 2 见空白左移（0）
  rw [cnt_run_add (n₁ := 1)]
  have z1 : mulU.run 1 (cfH 2 (hx :: (List.replicate (a-1) hw ++ (hs :: L))) [hz])
      = cfH 20 (List.replicate (a-1) hw ++ (hs :: L)) (hx :: (ho :: ([] : List ΓH))) := by
    rw [run_one]
    exact step_left 2 20 hz ho (by decide) (by decide) d2_hz hx _ []
  rw [z1]
  rw [show cnt mulU 1 (cfH 2 (hx :: (List.replicate (a-1) hw ++ (hs :: L))) [hz]) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
      show (mulU.δ 2 hz).2.2 ≠ Dir.right
      rw [d2_hz]; exact fun h => Dir.noConfusion h)]
    simp [cnt]]
  -- 段 2：状态 20 左行改写（0）
  rw [cnt_run_add (n₁ := (List.replicate (a-1) hw).length + 1)]
  have h20 : ∀ g ∈ (hx :: List.replicate (a-1) hw), mulU.δ 20 g = (20, hz, Dir.left) := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact d20_other hx (by decide)
    rw [List.eq_of_mem_replicate hg]; exact d20_other hw (by decide)
  have z2 : mulU.run ((List.replicate (a-1) hw).length + 1)
      (cfH 20 (List.replicate (a-1) hw ++ (hs :: L)) (hx :: (ho :: ([] : List ΓH))))
      = cfH 20 L (hs :: (List.map (fun _ => hz) (hx :: List.replicate (a-1) hw).reverse
          ++ [ho])) := by
    rw [show (hx :: (ho :: ([] : List ΓH))) = (hx :: (ho :: ([] : List ΓH))) from rfl]
    exact rwL_map 20 (by decide) (by decide) (fun _ => hz) hx (List.replicate (a-1) hw) hs L
      (ho :: ([] : List ΓH)) h20
  rw [z2]
  rw [show cnt mulU ((List.replicate (a-1) hw).length + 1)
      (cfH 20 (List.replicate (a-1) hw ++ (hs :: L)) (hx :: (ho :: ([] : List ΓH)))) = 0 from by
    exact cnt_rwL_map 20 (by decide) (by decide) (fun _ => hz) hx (List.replicate (a-1) hw) hs L
      (ho :: ([] : List ΓH)) h20]
  -- 段 3：`hs` 转 21（0）
  rw [cnt_run_add (n₁ := 1)]
  have z3 : mulU.run 1 (cfH 20 L (hs :: (List.map (fun _ => hz)
        (hx :: List.replicate (a-1) hw).reverse ++ [ho])))
      = cfH 21 (hz :: L) (List.map (fun _ => hz)
        (hx :: List.replicate (a-1) hw).reverse ++ [ho]) := by
    rw [run_one]
    exact step_right 20 21 hs hz (by decide) (by decide) d20_hs L
      (List.map (fun _ => hz) (hx :: List.replicate (a-1) hw).reverse ++ [ho])
  rw [z3]
  rw [show cnt mulU 1 (cfH 20 L (hs :: (List.map (fun _ => hz)
      (hx :: List.replicate (a-1) hw).reverse ++ [ho]))) = 0 from by
    rw [cnt_succ, drop_eq_zero_of_right_ne_nil mulU _ (by
      show (cfH 20 L (hs :: (List.map (fun _ => hz)
        (hx :: List.replicate (a-1) hw).reverse ++ [ho])) : Cfg ℕ ΓH).right ≠ []
      simp [cfH_cons])]
    simp [cnt]]
  -- 段 4：状态 21 右行过 `hz^a`（0）
  rw [cnt_run_add (n₁ := a)]
  have zmap : List.map (fun _ => hz) (hx :: List.replicate (a-1) hw).reverse
      = List.replicate a hz := by
    rw [rev_cons_map]; congr 1; simp only [List.length_replicate]; omega
  have z4 : mulU.run a (cfH 21 (hz :: L) (List.map (fun _ => hz)
        (hx :: List.replicate (a-1) hw).reverse ++ [ho]))
      = cfH 21 (List.replicate a hz ++ (hz :: L)) (ho :: ([] : List ΓH)) := by
    rw [zmap]
    exact walkR_rep 21 (by decide) (by decide) hz d21_hz a (hz :: L) (ho :: [])
  rw [z4]
  rw [show cnt mulU a (cfH 21 (hz :: L) (List.map (fun _ => hz)
      (hx :: List.replicate (a-1) hw).reverse ++ [ho])) = 0 from by
    rw [zmap]
    exact cnt_walkR_rep_cons 21 (by decide) (by decide) hz d21_hz a (hz :: L) ho []]
  -- 段 5：标记格改 `hz` 接受（0）
  rw [rep_cons_eq a hz L]
  rw [show cnt mulU 1 (cfH 21 (List.replicate (a+1) hz ++ L)
      ([ho] : List ΓH)) = 0 from by
    rw [show (cfH 21 (List.replicate (a+1) hz ++ L) ([ho] : List ΓH) : Cfg ℕ ΓH)
        = (⟨21, List.replicate (a+1) hz ++ L, ho, []⟩ : Cfg ℕ ΓH) from rfl]
    rw [cnt_succ, drop_eq_zero_of_not_right mulU _ (by
      show (mulU.δ 21 ho).2.2 ≠ Dir.right
      rw [d21_ho]; exact fun h => Dir.noConfusion h)]
    simp [cnt]]

/-! ## 9. 折叠：一轮 / 整个循环 -/

/-- 内层链累计：`innerChain` 的计数 = `j`。 -/
theorem cnt_inner_aux (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    ∀ (j : ℕ), j ≤ a - 1 → cnt mulU (innerChain a b k j) (E a b k 0 L) = j
  | 0, _ => by simp [innerChain, cnt]
  | (j+1), hj => by
    have hj2 : j + 2 ≤ a := by omega
    have hj' : j ≤ a - 1 := by omega
    rw [innerChain, cnt_run_add (n₁ := innerChain a b k j)]
    rw [cnt_inner_aux a b k L ha hbk j hj']
    rw [inner_aux a b k L ha hbk j (by omega)]
    rw [cnt_inner_step a b k j L hj2 hbk]

/-- 归零相总表（按 `a` 分派）。 -/
theorem cnt_reset (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    cnt mulU (resetSteps a k) (E a b k (a-1) L) = 0 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rcases a' with _ | a''
  · simpa using cnt_reset_one b k L hbk
  · simpa using cnt_reset_ge a'' b k L hbk

/-- 一整轮：计数 = `a`。 -/
theorem cnt_round (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    cnt mulU (roundSteps a b k) (S a b k L) = a := by
  rw [roundSteps, cnt_run_add (n₁ := preSteps a b k)]
  rw [pre_walk a b k L ha hbk, cnt_pre_walk a b k L ha hbk]
  rw [cnt_run_add (n₁ := innerChain a b k (a-1))]
  rw [inner_aux a b k L ha hbk (a-1) (by omega)]
  rw [cnt_inner_aux a b k L ha hbk (a-1) (by omega)]
  rw [cnt_reset a b k L ha hbk]
  omega

/-- 整个外层循环：计数 = `j*a`。 -/
theorem cnt_loop_aux (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    ∀ (j : ℕ), k + j ≤ b → cnt mulU (loopChain a b k j) (S a b k L) = j * a
  | 0, _ => by simp [loopChain, cnt]
  | (j+1), hj => by
    have hj' : k + j ≤ b := by omega
    have hbk : k + j + 1 ≤ b := by omega
    rw [loopChain, cnt_run_add (n₁ := loopChain a b k j)]
    rw [cnt_loop_aux a b k L ha j hj']
    rw [loop_aux a b k L ha j hj']
    rw [cnt_round a b (k+j) L ha hbk]
    ring


/-! ## 10. 收尾相：0 贡献 -/

/-- `finalize`（`finSteps`）0 个危险步（收尾全程只在既有格上走）。 -/
theorem cnt_finalize (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cnt mulU (finSteps a b) (S a b b L) = 0 := by
  have hba : 1 ≤ b * a := Nat.mul_pos (by omega) (by omega)
  have hlen : finLen a b = a + b := by
    simp only [finLen, List.length_append, List.length_cons, List.length_replicate]; omega
  have hL : (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)).length + 1 = a + b := by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega
  rw [show finSteps a b
      = 1 + ((a+b) + (1 + ((a+b) + (1 + ((b*a - 1) + (1 + (b*a + 1))))))) from by
    rw [finSteps, hlen]]
  simp only [S, Nat.sub_self, List.replicate_zero, List.nil_append]
  rw [rep_succ₀ hb hm, rep_succ₀ hba ho, List.cons_append, List.cons_append]
  -- 段 1：状态 2 见 `ho` 左移（0）
  rw [cnt_run_add (n₁ := 1)]
  rw [run_one, step_left 2 10 ho ho (by decide) (by decide) d2_ho hm _ _]
  rw [cnt_one, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
  simp only [Nat.zero_add]
  -- 段 2：状态 10 左行把材料改 `hz`（0）；用 `show` 把右带写清楚
  have h10 : ∀ g ∈ (hm :: (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw))),
      mulU.δ 10 g = (10, hz, Dir.left) := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · show mulU.δ 10 hm = (10, hz, Dir.left)
      decide
    rcases List.mem_append.mp hg' with h | h
    · rw [List.eq_of_mem_replicate h]
      show mulU.δ 10 hm = (10, hz, Dir.left)
      decide
    rcases List.mem_cons.mp h with rfl | h
    · show mulU.δ 10 hx = (10, hz, Dir.left)
      decide
    rw [List.eq_of_mem_replicate h]
    show mulU.δ 10 hw = (10, hz, Dir.left)
    decide
  rw [cnt_run_add (n₁ := a + b)]
  rw [show (List.replicate (b-1) hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
      = ((List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)) ++ (hs :: L)) from by
      simp [List.append_assoc]]
  rw [show a + b = (List.replicate (b-1) hm
      ++ (hx :: List.replicate (a-1) hw)).length + 1 from hL.symm]
  rw [rwL_map 10 (by decide) (by decide) (fun _ => hz) hm
      (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)) hs L
      (ho :: (List.replicate (b*a - 1) ho ++ [hz])) h10]
  have hmap : List.map (fun x => hz)
        (hm :: (List.replicate (b-1) hm ++ hx :: List.replicate (a-1) hw)).reverse
      = List.replicate (a+b) hz := by
    rw [rev_cons_map, hL]
  rw [cnt_rwL_map 10 (by decide) (by decide) (fun _ => hz) hm
      (List.replicate (b-1) hm ++ (hx :: List.replicate (a-1) hw)) hs L
      (ho :: (List.replicate (b*a - 1) ho ++ [hz])) h10]
  rw [hmap, List.cons_append]
  -- 段 3：`hs → hz` 掉头（0）
  rw [cnt_run_add (n₁ := 1)]
  rw [run_one, step_right 10 11 hs hz (by decide) (by decide) d10_hs _ _]
  rw [cnt_one, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
  simp only [Nat.zero_add]
  -- 段 4：状态 11 右行过 `hz^{a+b}`（0）
  rw [hL]
  rw [cnt_run_add (n₁ := a + b)]
  rw [walkR_rep 11 (by decide) (by decide) hz d11_hz (a+b) _ _]
  rw [cnt_walkR_rep_cons 11 (by decide) (by decide) hz d11_hz (a+b) _ _ _]
  -- 段 5：第一个 `ho → hw`（0）
  rw [cnt_run_add (n₁ := 1)]
  rw [run_one, step_right 11 12 ho hw (by decide) (by decide) d11_ho _ _]
  rw [cnt_one, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]
  simp only [Nat.zero_add]
  -- 段 6：状态 12 把 `ho` 全改 `hw`（0）
  rw [cnt_run_add (n₁ := b*a - 1)]
  rw [walkR_rep_map 12 (by decide) (by decide) ho hw d12_ho (b*a - 1) _ [hz]]
  rw [cnt_walkR_rep_map_cons 12 (by decide) (by decide) ho hw d12_ho (b*a - 1) _ hz []]
  -- 段 7：撞空白回头踩上最后一个 `hw`（0）
  rw [cnt_run_add (n₁ := 1)]
  rw [rep_cons_eq (b*a - 1) hw _]
  rw [show b*a - 1 + 1 = b*a from Nat.sub_one_add_one_eq_of_pos hba, rep_succ₀ hba hw,
    List.cons_append]
  rw [run_one, step_left 12 13 hz hz (by decide) (by decide) d12_hz hw _ _]
  rw [cnt_one, drop_eq_zero_of_not_right mulU _ (by
    show (mulU.δ 12 hz).2.2 ≠ Dir.right
    rw [d12_hz]; exact fun h => Dir.noConfusion h)]
  -- 段 8：状态 13 左行过 `hw^{b*a}`（0）
  rw [cnt_run_add (n₁ := b * a)]
  rw [show b * a = (List.replicate (b*a - 1) hw).length + 1 from by
    simp only [List.length_replicate]; omega]
  rw [show (List.replicate (b*a - 1) hw).length + 1 - 1 = b*a - 1 from by
    simp only [List.length_replicate]; omega]
  rw [rep_succ₀ (by omega : 1 ≤ a + b) hz]
  rw [show (List.replicate (b*a-1) hw ++ (hz :: List.replicate (a+b-1) hz ++ hz :: L))
      = (List.replicate (b*a-1) hw ++ hz :: (List.replicate (a+b-1) hz ++ hz :: L)) from rfl]
  rw [cnt_rwL_map 13 (by decide) (by decide) id hw (List.replicate (b*a - 1) hw) hz
      (List.replicate (a+b-1) hz ++ hz :: L) (hz :: ([] : List ΓH))
      (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact MulU.d13_hw
        · rw [List.eq_of_mem_replicate hg']
          exact MulU.d13_hw)]
  rw [walkL_gen 13 (by decide) (by decide) hw (List.replicate (b*a - 1) hw) hz
      (List.replicate (a+b-1) hz ++ hz :: L) (hz :: ([] : List ΓH))
      (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact MulU.d13_hw
        · rw [List.eq_of_mem_replicate hg']
          exact MulU.d13_hw)]
  -- 段 9：`hz` 右移一格接受（0）
  rw [cnt_one, drop_eq_zero_of_right_ne_nil mulU _ (by simp [cfH_cons])]

/-! ## 11. 主定理：`mulU` 的危险步总数 = `a*b` -/

/-- **`mulU_cnt`**：整台机器从 `roundIn a b L` 起跑 `mulSteps a b` 步，恰有 `a*b` 个危险步。 -/
theorem mulU_cnt (a b : ℕ) (L : List ΓH) :
    cnt mulU (mulSteps a b) (HornerPoly.roundIn a b L) = a * b := by
  rw [mulSteps]
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · subst ha0
    rw [if_pos rfl]
    rw [show HornerPoly.roundIn 0 b L = cfH 0 L (hx :: (List.replicate b hw ++ [hz])) from by
      simp [HornerPoly.roundIn, List.replicate_zero, List.nil_append]]
    rw [cnt_zero_a b L]
    simp
  · rw [if_neg (by omega : ¬ a = 0)]
    rcases Nat.eq_zero_or_pos b with hb0 | hb
    · subst hb0
      rw [if_pos rfl]
      rw [show HornerPoly.roundIn a 0 L
          = cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate 0 hw ++ [hz]))) from rfl]
      rw [show (a + 2) + zeroBSteps a = (a + 2) + zeroBSteps a from rfl]
      rw [cnt_run_add (n₁ := a + 2)]
      rw [cnt_phase0 a 0 L ha]
      rw [phase0 a 0 L ha]
      rw [cnt_zero_b a L ha]
      simp
    · rw [if_neg (by omega : ¬ b = 0)]
      rw [show HornerPoly.roundIn a b L
          = cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))) from rfl]
      rw [cnt_run_add (n₁ := a + 2)]
      rw [cnt_phase0 a b L ha]
      rw [phase0 a b L ha]
      rw [cnt_run_add (n₁ := loopChain a b 0 b)]
      rw [cnt_loop_aux a b 0 L ha b (by omega)]
      rw [loop_aux a b 0 L ha b (by omega)]
      rw [show S a b (0 + b) L = S a b b L from by rw [Nat.zero_add]]
      rw [cnt_finalize a b L ha hb]
      rw [Nat.mul_comm]
      omega

/-! ## 12. `cntFullMulU`：`mulU` 整趟计数的显式分段式 -/

/-- 整趟（`phase0` + 外层循环 + `finalize`）的危险步计数，显式分段和。 -/
noncomputable def cntFullMulU (a b : ℕ) (L : List ΓH) : ℕ :=
  cnt mulU (a + 2) (HornerPoly.roundIn a b L)
    + cnt mulU (loopChain a b 0 b) (S a b 0 L)
    + cnt mulU (finSteps a b) (S a b b L)

/-- **`cntFullMulU` 的显式值**：三段各算清后 `= a*b`。 -/
theorem cntFullMulU_eq (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cntFullMulU a b L = a * b := by
  have h1 : cnt mulU (a + 2) (HornerPoly.roundIn a b L) = 0 := by
    rw [show HornerPoly.roundIn a b L
        = cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))) from rfl]
    exact cnt_phase0 a b L ha
  rw [cntFullMulU, h1, cnt_loop_aux a b 0 L ha b (by omega), cnt_finalize a b L ha hb]
  ring

/-- 分段和 = 整跑：`cnt mulU (mulSteps a b)` 与 `cntFullMulU` 相等。 -/
theorem mulU_cnt_eq_cntFullMulU (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cnt mulU (mulSteps a b) (HornerPoly.roundIn a b L) = cntFullMulU a b L := by
  rw [mulU_cnt a b L, cntFullMulU_eq a b L ha hb]

end MulUCnt
end PvsNP
