import PvsNP.CntFullUncond

/-!
# E31 · 三段危险步的**精确**计数（`hrest` 被证伪，改成闭式）

`CntFullUncond` 把 `hrest : ∀ c a L, Erest a n c (roundIn a n L) = 0` 当作唯一剩余义务。
本文件（新文件，不改任何已存在 `.lean`）直接**算出** `roundMove` 段的危险步数：

* `roundMove` 段（`mulOut → addIn`）= `c + 1`
* `addU` 段 = `0`（这一段确实非危险）
* `tmplReemit` 段（`roundMove n`）= `n + 1`

于是 `Erest a n c (roundIn a n L) = c + n + 2`，**`hrest` 是假命题**（`hrest_false`），
`Eiter` 也不是 `a*n` 而是 `a*n + c + n + 2`（数值探针 `scratch/probe_e31b.lean`）。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace HrestProof

open Classical
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.PadCountMulU
open PvsNP.CntFullExplicit
open PvsNP.RoundMove

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 计数通用件 -/

theorem drop_eq_zero (M : TM Q Γ) (c : Cfg Q Γ) (h : ¬ danger M c) : drop M c = 0 := by
  unfold drop; exact if_neg h

theorem drop_eq_one (M : TM Q Γ) (c : Cfg Q Γ) (h : danger M c) : drop M c = 1 := by
  unfold drop; exact if_pos h

/-- 右带永不为空 ⇒ 无危险步 ⇒ 计数为 0。 -/
theorem cnt_zero_of_right_ne (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), (∀ i < n, (M.run i c).right ≠ []) → cnt M n c = 0
  | 0, _, _ => rfl
  | n + 1, c, h => by
    rw [cnt_succ, drop_eq_zero M c (fun hd => h 0 (Nat.succ_pos n) hd.1), Nat.add_zero]
    exact cnt_zero_of_right_ne M n (M.step c) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-- 步步皆危险 ⇒ 计数 = 步数。 -/
theorem cnt_of_all_danger (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), (∀ i < n, danger M (M.run i c)) → cnt M n c = n
  | 0, _, _ => rfl
  | n + 1, c, h => by
    rw [cnt_succ, drop_eq_one M c (h 0 (Nat.succ_pos n)),
      cnt_of_all_danger M n (M.step c) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

/-! ## 2. `ΓH` 侧的单步骨架 -/

theorem rm_accept_one (c : ℕ) : (roundMove c).accept = 1 := rfl

theorem rm_reject_two (c : ℕ) : (roundMove c).reject = 2 := rfl

theorem nine_ne_accept (c : ℕ) : 9 ≠ (roundMove c).accept := by
  show (9 : ℕ) ≠ 1
  omega

theorem nine_ne_reject (c : ℕ) : 9 ≠ (roundMove c).reject := by
  show (9 : ℕ) ≠ 2
  omega

theorem rm_not_halted_of (c q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ (roundMove c).halted (cfH q L (g :: R)) := by
  intro h
  have h' : q = (roundMove c).accept ∨ q = (roundMove c).reject := h
  rcases h' with h' | h'
  · rw [rm_accept_one] at h'; exact hq h'
  · rw [rm_reject_two] at h'; exact hq' h'

theorem rm_not_halted_nil (c q : ℕ) (hq : q ≠ 1) (hq' : q ≠ 2) (L : List ΓH) :
    ¬ (roundMove c).halted (cfH q L ([] : List ΓH)) :=
  rm_not_halted_of c q hq hq' L hz []

theorem step_cfH_gen (M : TM ℕ ΓH) (q : ℕ) (hq : q ≠ M.accept) (hq' : q ≠ M.reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    M.step (cfH q L (g :: R)) = (let r := M.δ q g; M.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ M.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

/-- 右移一格（任意机器，`cfH` 形，右带可空）。 -/
theorem step_right_gen (M : TM ℕ ΓH) (hb : M.blank = hz) (q q' : ℕ) (a a' : ΓH)
    (L R : List ΓH) (hq : q ≠ M.accept) (hq' : q ≠ M.reject)
    (hd : M.δ q a = (q', a', Dir.right)) :
    M.step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  rw [step_cfH_gen M q hq hq' L a R, hd]
  cases R with
  | nil => simp [TM.move, cfH, hb]
  | cons b R' => simp [TM.move, cfH]

/-! ## 3. 危险 / 非危险单步判据（`roundMove` 专用，全部用 `change` 过定义还原） -/

theorem not_danger_left (c q q' : ℕ) (a a' : ΓH) (L R : List ΓH)
    (hd : (roundMove c).δ q a = (q', a', Dir.left)) :
    ¬ danger (roundMove c) (cfH q L (a :: R)) := by
  intro h
  have h2 := h.2.1
  change ((roundMove c).δ q a).2.2 = Dir.right at h2
  rw [hd] at h2
  exact absurd h2 (by intro h; cases h)

theorem not_danger_left_nil (c q q' : ℕ) (L : List ΓH)
    (hd : (roundMove c).δ q hz = (q', hz, Dir.left)) :
    ¬ danger (roundMove c) (cfH q L ([] : List ΓH)) := by
  intro h
  have h2 := h.2.1
  change ((roundMove c).δ q hz).2.2 = Dir.right at h2
  rw [hd] at h2
  exact absurd h2 (by intro h; cases h)

theorem not_danger_right_ne (c q : ℕ) (a : ΓH) (L R : List ΓH) (hR : R ≠ []) :
    ¬ danger (roundMove c) (cfH q L (a :: R)) := by
  intro h
  exact hR h.1

/-- `hz` 上右转、右带为空 ⇒ 危险步。 -/
theorem danger_turn (c q q' : ℕ) (a' : ΓH) (L : List ΓH)
    (hnd : ¬ (roundMove c).halted (cfH q L ([] : List ΓH)))
    (hd : (roundMove c).δ q hz = (q', a', Dir.right)) :
    danger (roundMove c) (cfH q L ([] : List ΓH)) := by
  refine ⟨rfl, ?_, hnd⟩
  change ((roundMove c).δ q hz).2.2 = Dir.right
  rw [hd]

/-! ## 4. 右行走的计数 = 0 -/

theorem cnt_walkR_zero (M : TM ℕ ΓH) (hb : M.blank = hz) (q : ℕ) (x : ΓH)
    (hq : q ≠ M.accept) (hq' : q ≠ M.reject)
    (hδ : M.δ q x = (q, x, Dir.right)) :
    ∀ (n : ℕ) (L R : List ΓH), R ≠ [] →
      cnt M n (cfH q L (List.replicate n x ++ R)) = 0
  | 0, L, R, _ => rfl
  | n + 1, L, R, hR => by
    have hstep : M.step (cfH q L (List.replicate (n + 1) x ++ R))
        = cfH q (x :: L) (List.replicate n x ++ R) :=
      step_right_gen M hb q q x x L (List.replicate n x ++ R) hq hq' hδ
    have hdrop : drop M (cfH q L (List.replicate (n + 1) x ++ R)) = 0 := by
      refine drop_eq_zero M _ ?_
      intro hd
      have h1 := hd.1
      have hd1 : (cfH q L (List.replicate (n + 1) x ++ R)).right
          = (List.replicate n x ++ R) := rfl
      rw [hd1] at h1
      exact hR (List.append_eq_nil_iff.mp h1).2
    rw [cnt_succ, hstep, hdrop, Nat.add_zero]
    exact cnt_walkR_zero M hb q x hq hq' hδ n (x :: L) R hR

/-! ## 5. `roundMove` 四相各自的计数 -/

/-- 相 A+B（扫 `an` 个 `hw` + 在 `hz` 上右转）：恰好 1 个危险步。 -/
theorem cnt_scan (c an : ℕ) (P' : List ΓH) :
    cnt (roundMove c) (an + 1)
      (cfH 9 (hz :: P') (List.replicate an hw ++ [hz])) = 1 := by
  have hwalk : (roundMove c).run an (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
      = cfH 9 (List.replicate an hw ++ hz :: P') [hz] :=
    walkR_rep c 9 (nine_ne_accept c) (nine_ne_reject c)
      hw (d9_hw c) an (hz :: P') [hz]
  have hzero : cnt (roundMove c) an (cfH 9 (hz :: P') (List.replicate an hw ++ [hz])) = 0 :=
    cnt_walkR_zero (roundMove c) rfl 9 hw
      (nine_ne_accept c) (nine_ne_reject c) (d9_hw c)
      an (hz :: P') [hz] (by simp)
  have hone : cnt (roundMove c) 1 (cfH 9 (List.replicate an hw ++ hz :: P') [hz]) = 1 := by
    have hd : danger (roundMove c) (cfH 9 (List.replicate an hw ++ hz :: P') [hz]) := by
      refine ⟨rfl, ?_, ?_⟩
      · change ((roundMove c).δ 9 hz).2.2 = Dir.right
        rw [d9_hz c]
      · exact rm_not_halted_nil c 9 (nine_ne_accept c) (nine_ne_reject c) _
    rw [cnt_succ, drop_eq_one _ _ hd]
    rfl
  rw [cnt_run_add, hzero, Nat.zero_add, hwalk, hone]

/-- 单步脚手架：`cnt 1 X = drop X`（形状无关）。 -/
theorem cnt_one_of_drop_zero (c : ℕ) (X Y : Cfg ℕ ΓH)
    (hstep : (roundMove c).step X = Y) (hdrop : drop (roundMove c) X = 0) :
    cnt (roundMove c) 1 X = 0 := by
  rw [cnt_succ, hstep, hdrop]
  rfl

theorem cnt_one_of_drop_one (c : ℕ) (X Y : Cfg ℕ ΓH)
    (hstep : (roundMove c).step X = Y) (hdrop : drop (roundMove c) X = 1) :
    cnt (roundMove c) 1 X = 1 := by
  rw [cnt_succ, hstep, hdrop]
  rfl

/-- 相 C（在片尾吐 `c` 格 `hw`）：每步都危险，计数 = `c`。 -/
theorem cnt_emit (c : ℕ) : ∀ (k i : ℕ) (L : List ΓH), 10 ≤ i → i + k = 10 + c →
    cnt (roundMove c) k (cfH i L ([] : List ΓH)) = k
  | 0, i, L, _, _ => rfl
  | k + 1, i, L, hi, hik => by
    have hlt : i < 10 + c := by omega
    have hstep : (roundMove c).step (cfH i L ([] : List ΓH)) = cfH (i + 1) (hw :: L) [] :=
      step_right c i (i + 1) hz hw (by omega) (by omega) (d_emit c i hi hlt) L []
    have hdrop : drop (roundMove c) (cfH i L ([] : List ΓH)) = 1 := by
      refine drop_eq_one (roundMove c) _ ⟨rfl, ?_, ?_⟩
      · change ((roundMove c).δ i hz).2.2 = Dir.right
        rw [d_emit c i hi hlt]
      · exact rm_not_halted_nil c i (by omega) (by omega) L
    rw [cnt_succ, hstep, hdrop, cnt_emit c k (i + 1) (hw :: L) (by omega) (by omega)]

/-- 状态 `11+c` 左行走过 `k` 个 `hw`：计数 0。 -/
theorem cnt_walkL_hw (c : ℕ) (L' : List ΓH) :
    ∀ (k : ℕ) (R : List ΓH),
      cnt (roundMove c) k (cfH (11 + c) (List.replicate k hw ++ L') (hw :: R)) = 0
  | 0, R => rfl
  | k + 1, R => by
    have hstep : (roundMove c).step
        (cfH (11 + c) (List.replicate (k + 1) hw ++ L') (hw :: R))
        = cfH (11 + c) (List.replicate k hw ++ L') (hw :: hw :: R) := by
      rw [List.replicate_succ, List.cons_append]
      exact step_left c (11 + c) (11 + c) hw hw (by omega)
        (by omega) (d_walk_hw c) hw (List.replicate k hw ++ L') R
    have hdrop : drop (roundMove c)
        (cfH (11 + c) (List.replicate (k + 1) hw ++ L') (hw :: R)) = 0 :=
      drop_eq_zero (roundMove c) _ (not_danger_left c _ _ hw hw _ _ (d_walk_hw c))
    rw [cnt_succ, hstep, hdrop, Nat.add_zero]
    exact cnt_walkL_hw c L' k (hw :: R)

/-- 相 D（`c ≥ 1`）：1 步左转 + `c` 步左行 + 1 步左行，计数 0。 -/
theorem cnt_approach_pos (c : ℕ) (hc : 1 ≤ c) (an : ℕ) (P' : List ΓH) :
    cnt (roundMove c) (c + 1)
      (cfH (10 + c) (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P')))
        ([] : List ΓH)) = 0 := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have hstep1 : (roundMove (c' + 1)).step
      (cfH (10 + (c' + 1)) (List.replicate (c' + 1) hw ++
        (hx :: (List.replicate an hw ++ hz :: P'))) ([] : List ΓH))
      = cfH (11 + (c' + 1)) (List.replicate c' hw ++
        (hx :: (List.replicate an hw ++ hz :: P'))) (hw :: hz :: []) := by
    rw [List.replicate_succ, List.cons_append]
    exact step_left_hz_nil (c' + 1) (10 + (c' + 1)) (11 + (c' + 1)) (by omega) (by omega)
      (d_fin (c' + 1)) hw (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P')))
  have hdrop1 : drop (roundMove (c' + 1))
      (cfH (10 + (c' + 1)) (List.replicate (c' + 1) hw ++
        (hx :: (List.replicate an hw ++ hz :: P'))) ([] : List ΓH)) = 0 := by
    refine drop_eq_zero (roundMove (c' + 1)) _ ?_
    intro hd
    have h2 := hd.2.1
    change ((roundMove (c' + 1)).δ (10 + (c' + 1)) hz).2.2 = Dir.right at h2
    rw [d_fin (c' + 1)] at h2
    exact absurd h2 (by intro h; cases h)
  have hfirst : cnt (roundMove (c' + 1)) 1
      (cfH (10 + (c' + 1)) (List.replicate (c' + 1) hw ++
        (hx :: (List.replicate an hw ++ hz :: P'))) ([] : List ΓH)) = 0 :=
    cnt_one_of_drop_zero _ _ _ hstep1 hdrop1
  rw [show c' + 1 + 1 = 1 + (c' + 1) from by omega, cnt_run_add, hfirst, Nat.zero_add,
    run_one, hstep1, cnt_run_add]
  have htail : cnt (roundMove (c' + 1)) c'
      (cfH (11 + (c' + 1)) (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P')))
        (hw :: hz :: [])) = 0 :=
    cnt_walkL_hw (c' + 1) (hx :: (List.replicate an hw ++ hz :: P')) c' [hz]
  rw [htail, Nat.zero_add]
  have hwalk : (roundMove (c' + 1)).run c'
      (cfH (11 + (c' + 1)) (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P')))
        (hw :: hz :: []))
      = cfH (11 + (c' + 1)) (hx :: (List.replicate an hw ++ hz :: P'))
          (List.replicate c' hw ++ hw :: hz :: []) :=
    walkL_hw (c' + 1) (hx :: (List.replicate an hw ++ hz :: P')) c' [hz]
  rw [hwalk, MulU.rep_cons_eq c' hw [hz]]
  have hstep2 : (roundMove (c' + 1)).step
      (cfH (11 + (c' + 1)) (hx :: (List.replicate an hw ++ hz :: P'))
        (List.replicate (c' + 1) hw ++ [hz]))
      = cfH (11 + (c' + 1)) (List.replicate an hw ++ hz :: P')
          (hx :: hw :: (List.replicate c' hw ++ [hz])) := by
    rw [List.replicate_succ, List.cons_append]
    exact step_left (c' + 1) (11 + (c' + 1)) (11 + (c' + 1)) hw hw (by omega) (by omega)
      (d_walk_hw (c' + 1)) hx (List.replicate an hw ++ hz :: P')
      (List.replicate c' hw ++ [hz])
  have hdrop2 : drop (roundMove (c' + 1))
      (cfH (11 + (c' + 1)) (hx :: (List.replicate an hw ++ hz :: P'))
        (List.replicate (c' + 1) hw ++ [hz])) = 0 := by
    refine drop_eq_zero (roundMove (c' + 1)) _ ?_
    intro hd
    have h2 := hd.2.1
    change ((roundMove (c' + 1)).δ (11 + (c' + 1)) hw).2.2 = Dir.right at h2
    rw [d_walk_hw (c' + 1)] at h2
    exact absurd h2 (by intro h; cases h)
  exact cnt_one_of_drop_zero _ _ _ hstep2 hdrop2

/-- 相 D（`c = 0`）：1 步左移 ⇒ 计数 0。 -/
theorem cnt_approach_zero (an : ℕ) (P' : List ΓH) :
    cnt (roundMove 0) 1 (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) []) = 0 := by
  have hstep : (roundMove 0).step (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [])
      = cfH 11 (List.replicate an hw ++ hz :: P') (hx :: hz :: []) :=
    step_left_hz_nil 0 10 11 (by omega) (by omega) (d_fin 0) hx
      (List.replicate an hw ++ hz :: P')
  have hdrop : drop (roundMove 0) (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) []) = 0 := by
    refine drop_eq_zero (roundMove 0) _ ?_
    intro hd
    have h2 := hd.2.1
    change ((roundMove 0).δ 10 hz).2.2 = Dir.right at h2
    rw [d_fin 0] at h2
    exact absurd h2 (by intro h; cases h)
  exact cnt_one_of_drop_zero 0 _ _ hstep hdrop

/-- 相 D（统一：`c + 1` 步全左移 ⇒ 计数 0，含 `c = 0`）。 -/
theorem cnt_approach (c an : ℕ) (P' : List ΓH) :
    cnt (roundMove c) (c + 1)
      (cfH (10 + c) (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P')))
        ([] : List ΓH)) = 0 := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h
    simpa using cnt_approach_zero an P'
  · exact cnt_approach_pos c h an P'

/-- 相 D 的整段 run（统一）。 -/
theorem approach_run (c an : ℕ) (P' : List ΓH) :
    (roundMove c).run (c + 1)
        (cfH (10 + c) (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P')))
          ([] : List ΓH))
      = cfH (11 + c) (List.replicate an hw ++ hz :: P')
          (hx :: (List.replicate c hw ++ [hz])) := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h
    simpa using approach_zero an P'
  · exact approach_pos c h an P'

/-- 回程尾两格（`hw` 左移 + `hz` 右移，右带非空）：计数 0。 -/
theorem cnt_back_tail2 (c : ℕ) (P' : List ΓH) (R : List ΓH) :
    cnt (roundMove c) 2 (cfH (11 + c) (hz :: P') (hw :: R)) = 0 := by
  have hstep1 : (roundMove c).step (cfH (11 + c) (hz :: P') (hw :: R))
      = cfH (11 + c) P' (hz :: hw :: R) :=
    step_left c (11 + c) (11 + c) hw hw (by omega) (by omega) (d_walk_hw c) hz P' R
  have hd1 : drop (roundMove c) (cfH (11 + c) (hz :: P') (hw :: R)) = 0 :=
    drop_eq_zero (roundMove c) _ (not_danger_left c _ _ hw hw _ _ (d_walk_hw c))
  have hstep2 : (roundMove c).step (cfH (11 + c) P' (hz :: hw :: R))
      = cfH 0 (hz :: P') (hw :: R) :=
    step_right c (11 + c) 0 hz hz (by omega) (by omega) (d_walk_hz c) P' (hw :: R)
  have hd2 : drop (roundMove c) (cfH (11 + c) P' (hz :: hw :: R)) = 0 :=
    drop_eq_zero (roundMove c) _ (not_danger_right_ne c _ hz _ _ (by simp))
  rw [cnt_succ, hstep1, hd1, Nat.add_zero, cnt_succ, hstep2, hd2, Nat.add_zero]
  rfl

/-- 相 E，`an = 0`：左移（`hx`）+ 非空右带上右移 ⇒ 计数 0。 -/
theorem cnt_back_zero (c : ℕ) (P' : List ΓH) (R : List ΓH) :
    cnt (roundMove c) 2 (cfH (11 + c) (hz :: P') (hx :: R)) = 0 := by
  have hstep1 : (roundMove c).step (cfH (11 + c) (hz :: P') (hx :: R))
      = cfH (11 + c) P' (hz :: hx :: R) :=
    step_left c (11 + c) (11 + c) hx hx (by omega) (by omega) (d_walk_hx c) hz P' R
  have hd1 : drop (roundMove c) (cfH (11 + c) (hz :: P') (hx :: R)) = 0 :=
    drop_eq_zero (roundMove c) _ (not_danger_left c _ _ hx hx _ _ (d_walk_hx c))
  have hstep2 : (roundMove c).step (cfH (11 + c) P' (hz :: hx :: R))
      = cfH 0 (hz :: P') (hx :: R) :=
    step_right c (11 + c) 0 hz hz (by omega) (by omega) (d_walk_hz c) P' (hx :: R)
  have hd2 : drop (roundMove c) (cfH (11 + c) P' (hz :: hx :: R)) = 0 :=
    drop_eq_zero (roundMove c) _ (not_danger_right_ne c _ hz _ _ (by simp))
  rw [cnt_succ, hstep1, hd1, Nat.add_zero, cnt_succ, hstep2, hd2, Nat.add_zero]
  rfl

/-- 相 E（任意 `an`）：计数 0。 -/
theorem cnt_back (c an : ℕ) (P' : List ΓH) (R : List ΓH) :
    cnt (roundMove c) (an + 2)
      (cfH (11 + c) (List.replicate an hw ++ hz :: P') (hx :: R)) = 0 := by
  induction an generalizing R with
  | zero => exact cnt_back_zero c P' R
  | succ k ih =>
    have hstep1 : (roundMove c).step
        (cfH (11 + c) (List.replicate (k + 1) hw ++ hz :: P') (hx :: R))
        = cfH (11 + c) (List.replicate k hw ++ hz :: P') (hw :: hx :: R) := by
      rw [List.replicate_succ, List.cons_append]
      exact step_left c (11 + c) (11 + c) hx hx (by omega) (by omega) (d_walk_hx c)
        hw (List.replicate k hw ++ hz :: P') R
    have hd1 : drop (roundMove c)
        (cfH (11 + c) (List.replicate (k + 1) hw ++ hz :: P') (hx :: R)) = 0 := by
      refine drop_eq_zero (roundMove c) _ ?_
      intro hd
      have h2 := hd.2.1
      change ((roundMove c).δ (11 + c) hx).2.2 = Dir.right at h2
      rw [d_walk_hx c] at h2
      exact absurd h2 (by intro h; cases h)
    rw [show k + 1 + 2 = (k + 2) + 1 from by omega, cnt_succ, hstep1, hd1, Nat.add_zero,
      cnt_run_add]
    have hz0 : cnt (roundMove c) k
        (cfH (11 + c) (List.replicate k hw ++ hz :: P') (hw :: hx :: R)) = 0 :=
      cnt_walkL_hw c (hz :: P') k (hx :: R)
    rw [hz0, Nat.zero_add]
    have hwalk : (roundMove c).run k
        (cfH (11 + c) (List.replicate k hw ++ hz :: P') (hw :: hx :: R))
        = cfH (11 + c) (hz :: P') (List.replicate k hw ++ hw :: hx :: R) :=
      walkL_hw c (hz :: P') k (hx :: R)
    rw [hwalk, MulU.rep_cons_eq k hw (hx :: R)]
    exact cnt_back_tail2 c P' (List.replicate k hw ++ hx :: R)

/-! ## 5b. `addU` 段：计数 0（所有右移都在非空右带上） -/

theorem cnt_one_drop0 (M : TM ℕ ΓH) (X Y : Cfg ℕ ΓH)
    (hstep : M.step X = Y) (hdrop : drop M X = 0) : cnt M 1 X = 0 := by
  rw [cnt_succ, hstep, hdrop]
  rfl

theorem not_danger_right_ne_gen (M : TM ℕ ΓH) (q : ℕ) (a : ΓH) (L R : List ΓH)
    (hR : R ≠ []) : ¬ danger M (cfH q L (a :: R)) :=
  fun h => hR h.1

theorem not_danger_left_gen (M : TM ℕ ΓH) (q q' : ℕ) (a a' : ΓH) (L R : List ΓH)
    (hd : M.δ q a = (q', a', Dir.left)) : ¬ danger M (cfH q L (a :: R)) := by
  intro h
  have h2 := h.2.1
  change (M.δ q a).2.2 = Dir.right at h2
  rw [hd] at h2
  exact absurd h2 (by intro hh; cases hh)

/-- 相 A（`p = s+1`）：1 步右移 + `s` 步右行 + 1 步右移 + `q` 步右行 ⇒ 计数 0。 -/
theorem addU_cnt_A_p1 (s q : ℕ) (L : List ΓH) :
    cnt AddU.addU (1 + (s + 1 + q))
      (cfH 0 L (hw :: (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz]))))) = 0 := by
  rw [show 1 + (s + 1 + q) = 1 + (s + (1 + q)) from by omega]
  have hstep0 : AddU.addU.step
      (cfH 0 L (hw :: (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz])))))
      = cfH 1 (hz :: L) (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz]))) :=
    AddU.step_right 0 1 hw hz (by decide) (by decide) AddU.d0_hw L _
  have hd0 : drop AddU.addU
      (cfH 0 L (hw :: (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz]))))) = 0 :=
    drop_eq_zero AddU.addU _
      (not_danger_right_ne_gen AddU.addU 0 hw L _ (by simp))
  have hfirst : cnt AddU.addU 1
      (cfH 0 L (hw :: (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz]))))) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep0 hd0
  have hwalk1 : cnt AddU.addU s
      (cfH 1 (hz :: L) (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz])))) = 0 :=
    cnt_walkR_zero AddU.addU rfl 1 hw (by decide) (by decide) AddU.d1_hw s (hz :: L)
      (hx :: (List.replicate q hw ++ [hz])) (by simp)
  have hrun1 : AddU.addU.run s
      (cfH 1 (hz :: L) (List.replicate s hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH 1 (List.replicate s hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz])) :=
    AddU.walkR_rep 1 (by decide) (by decide) hw AddU.d1_hw s (hz :: L)
      (hx :: (List.replicate q hw ++ [hz]))
  have hstep1 : AddU.addU.step
      (cfH 1 (List.replicate s hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz])))
      = cfH 1 (hw :: (List.replicate s hw ++ hz :: L)) (List.replicate q hw ++ [hz]) :=
    AddU.step_right 1 1 hx hw (by decide) (by decide) AddU.d1_hx _
      (List.replicate q hw ++ [hz])
  have hd1 : drop AddU.addU
      (cfH 1 (List.replicate s hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz]))) = 0 :=
    drop_eq_zero AddU.addU _
      (not_danger_right_ne_gen AddU.addU 1 hx _ (List.replicate q hw ++ [hz]) (by simp))
  have hsecond : cnt AddU.addU 1
      (cfH 1 (List.replicate s hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz]))) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep1 hd1
  have hwalk2 : cnt AddU.addU q
      (cfH 1 (hw :: (List.replicate s hw ++ hz :: L)) (List.replicate q hw ++ [hz])) = 0 :=
    cnt_walkR_zero AddU.addU rfl 1 hw (by decide) (by decide) AddU.d1_hw q
      (hw :: (List.replicate s hw ++ hz :: L)) [hz] (by simp)
  rw [cnt_run_add, hfirst, Nat.zero_add, AddU.run_one, hstep0]
  rw [show s + (1 + q) = s + (1 + q) from rfl, cnt_run_add, hwalk1, Nat.zero_add, hrun1]
  rw [cnt_run_add, hsecond, Nat.zero_add, AddU.run_one, hstep1, hwalk2]

/-- 相 A（`p = 0`）：1 步右移（吃 `hx`）+ `q` 步右行 ⇒ 计数 0。 -/
theorem addU_cnt_A_p0 (q : ℕ) (L : List ΓH) :
    cnt AddU.addU (1 + q) (cfH 0 L (hx :: (List.replicate q hw ++ [hz]))) = 0 := by
  have hstep0 : AddU.addU.step (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))
      = cfH 1 (hz :: L) (List.replicate q hw ++ [hz]) :=
    AddU.step_right 0 1 hx hz (by decide) (by decide) AddU.d0_hx L (List.replicate q hw ++ [hz])
  have hd0 : drop AddU.addU (cfH 0 L (hx :: (List.replicate q hw ++ [hz]))) = 0 :=
    drop_eq_zero AddU.addU _
      (not_danger_right_ne_gen AddU.addU 0 hx L (List.replicate q hw ++ [hz]) (by simp))
  have hfirst : cnt AddU.addU 1 (cfH 0 L (hx :: (List.replicate q hw ++ [hz]))) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep0 hd0
  have hwalk : cnt AddU.addU q (cfH 1 (hz :: L) (List.replicate q hw ++ [hz])) = 0 :=
    cnt_walkR_zero AddU.addU rfl 1 hw (by decide) (by decide) AddU.d1_hw q (hz :: L) [hz]
      (by simp)
  rw [cnt_run_add, hfirst, Nat.zero_add, AddU.run_one, hstep0, hwalk]

/-- 状态 2 左行走过 `k` 个 `hw` 再吃一格 `hz`（`k+1` 步）：计数 0。 -/
theorem addU_cnt_walkL_hz (L' : List ΓH) :
    ∀ (k : ℕ) (R : List ΓH),
      cnt AddU.addU (k + 1) (cfH 2 (List.replicate k hw ++ hz :: L') (hw :: R)) = 0
  | 0, R => by
    have hstep : AddU.addU.step (cfH 2 (hz :: L') (hw :: R))
        = cfH 2 L' (hz :: hw :: R) :=
      AddU.step_left 2 2 hw hw (by decide) (by decide) AddU.d2_hw hz L' R
    exact cnt_one_drop0 AddU.addU _ _
      (by simpa using hstep)
      (drop_eq_zero AddU.addU _ (not_danger_left_gen AddU.addU 2 2 hw hw (hz :: L') R AddU.d2_hw))
  | k + 1, R => by
    have hstep : AddU.addU.step
        (cfH 2 (List.replicate (k + 1) hw ++ hz :: L') (hw :: R))
        = cfH 2 (List.replicate k hw ++ hz :: L') (hw :: hw :: R) := by
      rw [List.replicate_succ, List.cons_append]
      exact AddU.step_left 2 2 hw hw (by decide) (by decide) AddU.d2_hw hw
        (List.replicate k hw ++ hz :: L') R
    have hd : drop AddU.addU
        (cfH 2 (List.replicate (k + 1) hw ++ hz :: L') (hw :: R)) = 0 :=
      drop_eq_zero AddU.addU _
        (not_danger_left_gen AddU.addU 2 2 hw hw _ _ AddU.d2_hw)
    rw [cnt_succ, hstep, hd, Nat.add_zero]
    exact addU_cnt_walkL_hz L' k (hw :: R)

/-- 相 B（`s ≥ 1`）：1 步左移 + `s` 步左行 + 1 步右移（非空右带）⇒ 计数 0。 -/
theorem addU_cnt_B (s : ℕ) (hs : 1 ≤ s) (L : List ΓH) :
    cnt AddU.addU (s + 2) (cfH 1 (List.replicate s hw ++ hz :: L) [hz]) = 0 := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hrep : List.replicate (s' + 1) hw ++ hz :: L = hw :: (List.replicate s' hw ++ hz :: L) := by
    rw [List.replicate_succ, List.cons_append]
  have hstep1 : AddU.addU.step (cfH 1 (List.replicate (s' + 1) hw ++ hz :: L) [hz])
      = cfH 2 (List.replicate s' hw ++ hz :: L) (hw :: hz :: []) := by
    rw [hrep]
    exact AddU.step_left 1 2 hz hz (by decide) (by decide) AddU.d1_hz hw
      (List.replicate s' hw ++ hz :: L) []
  have hd1 : drop AddU.addU (cfH 1 (List.replicate (s' + 1) hw ++ hz :: L) [hz]) = 0 := by
    refine drop_eq_zero AddU.addU _ ?_
    intro h
    have h2 := h.2.1
    change (AddU.addU.δ 1 hz).2.2 = Dir.right at h2
    rw [AddU.d1_hz] at h2
    exact absurd h2 (by intro hh; cases hh)
  have hfirst : cnt AddU.addU 1 (cfH 1 (List.replicate (s' + 1) hw ++ hz :: L) [hz]) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep1 hd1
  have hwalk : cnt AddU.addU (s' + 1)
      (cfH 2 (List.replicate s' hw ++ hz :: L) (hw :: hz :: [])) = 0 :=
    addU_cnt_walkL_hz L s' [hz]
  have hrun : AddU.addU.run (s' + 1)
      (cfH 2 (List.replicate s' hw ++ hz :: L) (hw :: hz :: []))
      = cfH 2 L (hz :: (List.replicate s' hw ++ hw :: hz :: [])) :=
    AddU.walkL_hz L s' [hz]
  have hstep3 : AddU.addU.step (cfH 2 L (hz :: (List.replicate s' hw ++ hw :: hz :: [])))
      = cfH 9 (hz :: L) (List.replicate s' hw ++ hw :: hz :: []) :=
    AddU.step_right 2 9 hz hz (by decide) (by decide) AddU.d2_hz L _
  have hd3 : drop AddU.addU (cfH 2 L (hz :: (List.replicate s' hw ++ hw :: hz :: []))) = 0 :=
    drop_eq_zero AddU.addU _
      (not_danger_right_ne_gen AddU.addU 2 hz L _ (by simp))
  have hlast : cnt AddU.addU 1 (cfH 2 L (hz :: (List.replicate s' hw ++ hw :: hz :: []))) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep3 hd3
  rw [show s' + 1 + 2 = 1 + (s' + 2) from by omega, cnt_run_add, hfirst, Nat.zero_add,
    AddU.run_one, hstep1]
  rw [show s' + 2 = (s' + 1) + 1 from by omega, cnt_run_add, hwalk, Nat.zero_add, hrun,
    hlast]

/-- 相 B（`s = 0`）：1 步左移 + 1 步右移（非空右带）⇒ 计数 0。 -/
theorem addU_cnt_B0 (L : List ΓH) :
    cnt AddU.addU 2 (cfH 1 (hz :: L) [hz]) = 0 := by
  have hstep1 : AddU.addU.step (cfH 1 (hz :: L) [hz]) = cfH 2 L (hz :: hz :: []) :=
    AddU.step_left 1 2 hz hz (by decide) (by decide) AddU.d1_hz hz L []
  have hd1 : drop AddU.addU (cfH 1 (hz :: L) [hz]) = 0 := by
    refine drop_eq_zero AddU.addU _ ?_
    intro h
    have h2 := h.2.1
    change (AddU.addU.δ 1 hz).2.2 = Dir.right at h2
    rw [AddU.d1_hz] at h2
    exact absurd h2 (by intro hh; cases hh)
  have hfirst : cnt AddU.addU 1 (cfH 1 (hz :: L) [hz]) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep1 hd1
  have hstep2 : AddU.addU.step (cfH 2 L (hz :: hz :: [])) = cfH 9 (hz :: L) (hz :: []) :=
    AddU.step_right 2 9 hz hz (by decide) (by decide) AddU.d2_hz L [hz]
  have hd2 : drop AddU.addU (cfH 2 L (hz :: hz :: [])) = 0 :=
    drop_eq_zero AddU.addU _ (not_danger_right_ne_gen AddU.addU 2 hz L [hz] (by simp))
  have hsecond : cnt AddU.addU 1 (cfH 2 L (hz :: hz :: [])) = 0 :=
    cnt_one_drop0 AddU.addU _ _ hstep2 hd2
  rw [show 2 = 1 + 1 from rfl, cnt_run_add, hfirst, Nat.zero_add, AddU.run_one, hstep1, hsecond]

/-- **`addU_cnt_zero`**：`addU` 段（在自身入口上）危险步数恒为 0。 -/
theorem addU_cnt_zero (p q : ℕ) (L : List ΓH) :
    cnt AddU.addU (AddU.addSteps p q)
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))) = 0 := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · subst hp0
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · subst hq0
      simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
      have hA := addU_cnt_A_p0 0 L
      have hB := addU_cnt_B0 L
      simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at hA
      rw [show AddU.addSteps 0 0 = (1 + 0) + (0 + 2) from by unfold AddU.addSteps; omega,
        cnt_run_add, hA, Nat.zero_add]
      rw [show AddU.addU.run (1 + 0) (cfH 0 L (hx :: [hz])) = cfH 1 (hz :: L) [hz] from by
        simpa using AddU.phaseA_p0 0 L, hB]
    · rw [show AddU.addSteps 0 q = (1 + q) + (q + 2) from by unfold AddU.addSteps; omega,
        cnt_run_add, addU_cnt_A_p0 q L, Nat.zero_add]
      rw [show AddU.addU.run (1 + q) (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))
            = cfH 1 (List.replicate q hw ++ hz :: L) [hz] from AddU.phaseA_p0 q L]
      exact addU_cnt_B q hq L
  · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [show Nat.succ p' = p' + 1 from rfl]
    have hphaseA := AddU.phaseA_p1 (p' + 1) q L hp
    rw [show AddU.addSteps (p' + 1) q = (1 + (p' + 1 + q)) + ((p' + 1 + q) + 2) from by
        unfold AddU.addSteps; omega, cnt_run_add]
    rw [show cnt AddU.addU (1 + (p' + 1 + q))
          (cfH 0 L (List.replicate (p' + 1) hw ++
            (hx :: (List.replicate q hw ++ [hz])))) = 0 from addU_cnt_A_p1 p' q L,
      Nat.zero_add]
    rw [show AddU.addU.run (1 + (p' + 1 + q))
          (cfH 0 L (List.replicate (p' + 1) hw ++ (hx :: (List.replicate q hw ++ [hz]))))
          = cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz] from hphaseA]
    exact addU_cnt_B (p' + 1 + q) (by omega) L

/-! ## 6. 主定理：`roundMove` 段 = `c + 1` -/

/-- **`roundMove_cnt_exact`**：`mulOut` 形 → `addIn` 形这一段恰有 `c + 1` 个危险步。 -/
theorem roundMove_cnt_exact (an c : ℕ) (P' : List ΓH) :
    cnt (roundMove c) (roundMoveSteps an c)
      (cfH 9 (hz :: P') (List.replicate an hw ++ [hz])) = c + 1 := by
  rw [show roundMoveSteps an c = (an + 1) + (c + ((c + 1) + (an + 2))) from by
    unfold roundMoveSteps; omega]
  rw [cnt_run_add, cnt_scan c an P']
  rw [show (roundMove c).run (an + 1) (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
        = cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [] from scan_phase c an P']
  rw [cnt_run_add, cnt_emit c c 10 (hx :: (List.replicate an hw ++ hz :: P'))
    (by omega) (by omega)]
  rw [show (roundMove c).run c (cfH 10 (hx :: (List.replicate an hw ++ hz :: P')) [])
        = cfH (10 + c)
            (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [] from
      emit_run c (hx :: (List.replicate an hw ++ hz :: P'))]
  rw [cnt_run_add, cnt_approach c an P']
  rw [show (roundMove c).run (c + 1)
        (cfH (10 + c) (List.replicate c hw ++
          (hx :: (List.replicate an hw ++ hz :: P'))) [])
        = cfH (11 + c) (List.replicate an hw ++ hz :: P')
            (hx :: (List.replicate c hw ++ [hz])) from approach_run c an P']
  rw [cnt_back c an P' (List.replicate c hw ++ [hz])]
  omega

/-! ## 7. `tmplReemit` 段 -/

/-- `tmplReemit n = roundMove n`，`roundOut` 就是 `roundMove` 的 `mulOut` 形。 -/
theorem tmplReemit_cnt_exact (a n c : ℕ) (L : List ΓH) :
    cnt (TmplReemit.tmplReemit n) (RoundMove.roundMoveSteps (a * n + c) n)
      (HornerPoly.roundOut a n c L) = n + 1 := by
  show cnt (roundMove n) (RoundMove.roundMoveSteps (a * n + c) n)
      (cfH 9 (hz :: (List.replicate (a + n + 1) hz ++ L))
        (List.replicate (a * n + c) hw ++ [hz])) = n + 1
  exact roundMove_cnt_exact (a * n + c) n (List.replicate (a + n + 1) hz ++ L)

/-! ## 8. `Erest` 闭式 ⇒ `hrest` 假 -/

/-- `Erest` 第一段（`roundMove`）在 `roundIn` 入口上恰数 `c + 1`。 -/
theorem Erest_first (a n c : ℕ) (L : List ΓH) :
    cnt (roundMove c) (roundMoveSteps (a * n) c)
      (MulU.mulU.run (MulU.mulSteps a n) (HornerPoly.roundIn a n L)) = c + 1 := by
  rw [HornerPoly.mulPhase_run]
  have h : HornerPoly.mulOut a n L
      = cfH 9 (hz :: (List.replicate (a + n) hz ++ L)) (List.replicate (a * n) hw ++ [hz]) := by
    unfold HornerPoly.mulOut
    rw [show a + n + 1 = (a + n) + 1 from by omega, List.replicate_succ, List.cons_append]
  rw [h]
  exact roundMove_cnt_exact (a * n) c (List.replicate (a + n) hz ++ L)

/-- `addU` 段出口就是 `roundOut`（`hornerRound_full_run` 的另一读法）。 -/
theorem addU_out (a n c : ℕ) (L : List ΓH) :
    AddU.addU.run (AddU.addSteps (a * n) c) (HornerPoly.addIn a n c L)
      = HornerPoly.roundOut a n c L := by
  rw [← roundMove_mulOut a n c L, ← HornerPoly.mulPhase_run]
  exact RoundMove.hornerRound_full_run a n c L

/-- **`Erest_closed`**：`Erest` 在 `roundIn` 入口上恰为 `c + n + 2`（不是 0！）。 -/
theorem Erest_closed (a n c : ℕ) (L : List ΓH) :
    Erest a n c (HornerPoly.roundIn a n L) = c + n + 2 := by
  unfold Erest
  rw [Erest_first, HornerPoly.mulPhase_run, roundMove_mulOut a n c L]
  rw [show cnt AddU.addU (AddU.addSteps (a * n) c) (HornerPoly.addIn a n c L) = 0 from
    addU_cnt_zero (a * n) c (List.replicate (a + n + 1) hz ++ L)]
  rw [addU_out, tmplReemit_cnt_exact]
  omega

/-- **`Eiter_closed`**：一拍照的真实掉格量是 `a*n + c + n + 2`，**不是** `a*n`。 -/
theorem Eiter_closed (a n c : ℕ) (L : List ΓH) :
    Eiter a n c (HornerPoly.roundIn a n L) = a * n + c + n + 2 := by
  rw [Eiter_eq_mulU_add_rest, CntFullUncond.mulU_cnt_roundIn, Erest_closed]
  omega

/-- **`Erest_pos`**：`Erest` 在 `roundIn` 入口上恒 ≥ `c + 1`，特别地非零。 -/
theorem Erest_pos (a n c : ℕ) (L : List ΓH) :
    Erest a n c (HornerPoly.roundIn a n L) ≠ 0 := by
  unfold Erest
  rw [Erest_first]
  omega

/-- **`hrest_false`**：`CntFullUncond` 留的那条前提 **是假命题**。 -/
theorem hrest_false :
    ¬ (∀ (n : ℕ) (c a : ℕ) (L : List ΓH),
        Erest a n c (HornerPoly.roundIn a n L) = 0) := by
  intro h
  exact Erest_pos 0 0 0 [] (h 0 0 0 [])

/-! ## 9. 接口自检 -/

#check @cnt_zero_of_right_ne
#check @cnt_of_all_danger
#check @cnt_scan
#check @cnt_emit
#check @cnt_walkL_hw
#check @cnt_approach
#check @approach_run
#check @cnt_back
#check @roundMove_cnt_exact
#check @tmplReemit_cnt_exact
#check @Erest_first
#check @addU_cnt_zero
#check @Erest_closed
#check @Eiter_closed
#check @Erest_pos
#check @hrest_false
#print axioms roundMove_cnt_exact
#print axioms tmplReemit_cnt_exact
#print axioms addU_cnt_zero
#print axioms Erest_closed
#print axioms Eiter_closed
#print axioms Erest_pos
#print axioms hrest_false

end HrestProof
end PvsNP
