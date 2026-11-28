import PvsNP.MulOnTapeH
import PvsNP.MoveBlkH

/-!
# `NoHaltExtra`：`mulTape_noHalt` / `moveBlk_noHalt`（「跑满自己的步数之前不进停机态」）

两台机器的 `accept = reject = 0`，所以

* `halted c ↔ c.state = 0`（`TM.halted_iff_state_zero`）；
* 只需证「各相位段内每一步的状态都 `≠ 0`」。

通用件（本节，对任意 `M : TM ℕ ΓH`）：

* `NoHalt M c n`：`∀ j < n, ¬ M.halted (M.run j c)`；
* `NoHalt.mono` / `.add` / `.congr`；
* `nohalt_step`：单步（起点状态非零）；
* `run_state_walkR` / `run_state_walkL`：走带段里**状态一路不变**。

主体沿用 `MulOnTapeH` / `MoveBlkH` 的几何与分段（不修改那两个已绿文件）。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace PvsNP

open PvsNP.HeadTM3

/-! ## 0. 通用件 -/

theorem TM.halted_iff_state_zero {M : TM ℕ ΓH} (hacc : M.accept = 0) (hrej : M.reject = 0)
    (c : Cfg ℕ ΓH) : M.halted c ↔ c.state = 0 := by
  unfold TM.halted
  rw [hacc, hrej]
  exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

/-- 一段跑里「一步都不进停机态」。 -/
def NoHalt (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (n : ℕ) : Prop :=
  ∀ j < n, ¬ M.halted (M.run j c)

theorem NoHalt.zero (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) : NoHalt M c 0 := by
  intro j hj; omega

theorem NoHalt.mono {M : TM ℕ ΓH} {c : Cfg ℕ ΓH} {n m : ℕ} (h : NoHalt M c n)
    (hle : m ≤ n) : NoHalt M c m :=
  fun j hj => h j (by omega)

theorem NoHalt.congr {M : TM ℕ ΓH} {c c' : Cfg ℕ ΓH} {n : ℕ} (hc : c = c')
    (h : NoHalt M c n) : NoHalt M c' n := hc ▸ h

theorem NoHalt.add {M : TM ℕ ΓH} {c c' : Cfg ℕ ΓH} {n1 n2 : ℕ}
    (h1 : NoHalt M c n1) (he : M.run n1 c = c') (h2 : NoHalt M c' n2) :
    NoHalt M c (n1 + n2) := by
  intro j hj
  rcases lt_or_ge j n1 with hlt | hge
  · exact h1 j hlt
  · obtain ⟨k, rfl⟩ : ∃ k, j = n1 + k := ⟨j - n1, by omega⟩
    have hk : k < n2 := by omega
    have e : M.run (n1 + k) c = M.run k c' := by rw [TM.run_add, he]
    rw [e]
    exact h2 k hk

/-- 串一段（同时带上「跑到哪」的等式）。 -/
theorem NoHalt.chain {M : TM ℕ ΓH} {c c' c'' : Cfg ℕ ΓH} {n1 n2 : ℕ}
    (h1 : NoHalt M c n1) (e1 : M.run n1 c = c')
    (h2 : NoHalt M c' n2) (e2 : M.run n2 c' = c'') :
    NoHalt M c (n1 + n2) ∧ M.run (n1 + n2) c = c'' :=
  ⟨h1.add e1 h2, by rw [TM.run_add, e1, e2]⟩

/-- 单步：起点状态非零 ⇒ 一步内不进停机态。 -/
theorem nohalt_step {M : TM ℕ ΓH} (hacc : M.accept = 0) (hrej : M.reject = 0)
    {q : ℕ} (hq : q ≠ 0) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    NoHalt M (⟨q, L, g, R⟩ : Cfg ℕ ΓH) 1 := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  exact fun h => hq ((TM.halted_iff_state_zero hacc hrej _).mp h)

/-- 非停机时单步 = `TM.move`。 -/
theorem TM.step_eq_move {M : TM ℕ ΓH} {q q' : ℕ} {g g' : ΓH} {d : Dir} {L R : List ΓH}
    (hnh : ¬ M.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH))
    (hδ : M.δ q g = (q', g', d)) :
    M.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = TM.move (M := M) q' L g' R d := by
  unfold TM.step
  rw [if_neg hnh]
  rw [hδ]

/-- 右走段：状态一路不变（第 `j` 步状态 `= q`）。 -/
theorem run_state_walkR {M : TM ℕ ΓH} (hacc : M.accept = 0) (hrej : M.reject = 0)
    (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (g : ΓH) (post : List ΓH)
    (hall : ∀ x ∈ h :: pre, M.δ q x = (q, x, Dir.right)) :
    ∀ (L : List ΓH) (j : ℕ), j ≤ pre.length + 1 →
      (M.run j (⟨q, L, h, pre ++ g :: post⟩ : Cfg ℕ ΓH)).state = q := by
  induction pre generalizing h with
  | nil =>
    intro L j hj
    have hj1 : j ≤ 1 := by simpa using hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · have hj1' : j = 1 := by omega
      subst hj1'
      have hδ : M.δ q h = (q, h, Dir.right) := hall h (by simp)
      have hnh : ¬ M.halted (⟨q, L, h, g :: post⟩ : Cfg ℕ ΓH) := by
        rw [TM.halted_iff_state_zero hacc hrej]; exact hq
      show (M.step (⟨q, L, h, g :: post⟩ : Cfg ℕ ΓH)).state = q
      rw [TM.step_eq_move (M := M) hnh hδ]
      rfl
  | cons p ps ih =>
    intro L j hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hδ : M.δ q h = (q, h, Dir.right) := hall h (by simp)
      have hnh : ¬ M.halted (⟨q, L, h, p :: (ps ++ g :: post)⟩ : Cfg ℕ ΓH) := by
        rw [TM.halted_iff_state_zero hacc hrej]; exact hq
      have hone : M.run 1 (⟨q, L, h, (p :: ps) ++ g :: post⟩ : Cfg ℕ ΓH)
          = ⟨q, h :: L, p, ps ++ g :: post⟩ := by
        show M.step (⟨q, L, h, p :: (ps ++ g :: post)⟩ : Cfg ℕ ΓH) = _
        rw [TM.step_eq_move (M := M) hnh hδ]
        rfl
      have e : M.run (j' + 1) (⟨q, L, h, (p :: ps) ++ g :: post⟩ : Cfg ℕ ΓH)
          = M.run j' (⟨q, h :: L, p, ps ++ g :: post⟩ : Cfg ℕ ΓH) := by
        rw [show j' + 1 = 1 + j' from by omega, TM.run_add, hone]
      rw [e]
      have hps : ∀ x ∈ p :: ps, M.δ q x = (q, x, Dir.right) :=
        fun x hx => hall x (List.mem_cons_of_mem h hx)
      have hj' : j' ≤ ps.length + 1 := by
        simp only [List.length_cons] at hj; omega
      exact ih p hps (h :: L) j' hj'

/-- 右走段（写入符号可以变）：状态一路不变。 -/
theorem run_state_walkR' {M : TM ℕ ΓH} (hacc : M.accept = 0) (hrej : M.reject = 0)
    (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (g : ΓH) (post : List ΓH)
    (hall : ∀ x ∈ h :: pre, ∃ g', M.δ q x = (q, g', Dir.right)) :
    ∀ (L : List ΓH) (j : ℕ), j ≤ pre.length + 1 →
      (M.run j (⟨q, L, h, pre ++ g :: post⟩ : Cfg ℕ ΓH)).state = q := by
  induction pre generalizing h with
  | nil =>
    intro L j hj
    have hj1 : j ≤ 1 := by simpa using hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · have hj1' : j = 1 := by omega
      subst hj1'
      obtain ⟨g', hδ⟩ := hall h (by simp)
      have hnh : ¬ M.halted (⟨q, L, h, g :: post⟩ : Cfg ℕ ΓH) := by
        rw [TM.halted_iff_state_zero hacc hrej]; exact hq
      show (M.step (⟨q, L, h, g :: post⟩ : Cfg ℕ ΓH)).state = q
      rw [TM.step_eq_move (M := M) hnh hδ]
      rfl
  | cons p ps ih =>
    intro L j hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨g', hδ⟩ := hall h (by simp)
      have hnh : ¬ M.halted (⟨q, L, h, p :: (ps ++ g :: post)⟩ : Cfg ℕ ΓH) := by
        rw [TM.halted_iff_state_zero hacc hrej]; exact hq
      have hone : M.run 1 (⟨q, L, h, (p :: ps) ++ g :: post⟩ : Cfg ℕ ΓH)
          = ⟨q, g' :: L, p, ps ++ g :: post⟩ := by
        show M.step (⟨q, L, h, p :: (ps ++ g :: post)⟩ : Cfg ℕ ΓH) = _
        rw [TM.step_eq_move (M := M) hnh hδ]
        rfl
      have e : M.run (j' + 1) (⟨q, L, h, (p :: ps) ++ g :: post⟩ : Cfg ℕ ΓH)
          = M.run j' (⟨q, g' :: L, p, ps ++ g :: post⟩ : Cfg ℕ ΓH) := by
        rw [show j' + 1 = 1 + j' from by omega, TM.run_add, hone]
      rw [e]
      have hps : ∀ x ∈ p :: ps, ∃ g', M.δ q x = (q, g', Dir.right) :=
        fun x hx => hall x (List.mem_cons_of_mem h hx)
      have hj' : j' ≤ ps.length + 1 := by
        simp only [List.length_cons] at hj; omega
      exact ih p hps (g' :: L) j' hj'

/-- 左走段：状态一路不变（第 `j` 步状态 `= q`）。 -/
theorem run_state_walkL {M : TM ℕ ΓH} (hacc : M.accept = 0) (hrej : M.reject = 0)
    (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (L' : List ΓH) (f : ΓH → ΓH)
    (hall : ∀ x ∈ pre, M.δ q x = (q, f x, Dir.left)) :
    ∀ (a : ΓH) (R : List ΓH), M.δ q a = (q, f a, Dir.left) →
      ∀ j ≤ pre.length + 1, (M.run j (⟨q, pre ++ h :: L', a, R⟩ : Cfg ℕ ΓH)).state = q := by
  induction pre with
  | nil =>
    intro a R ha j hj
    have hj1 : j ≤ 1 := by simpa using hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · have hj1' : j = 1 := by omega
      subst hj1'
      have hnh : ¬ M.halted (⟨q, h :: L', a, R⟩ : Cfg ℕ ΓH) := by
        rw [TM.halted_iff_state_zero hacc hrej]; exact hq
      show (M.step (⟨q, h :: L', a, R⟩ : Cfg ℕ ΓH)).state = q
      rw [TM.step_eq_move (M := M) hnh ha]
      rfl
  | cons x xs ih =>
    intro a R ha j hj
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0; rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hxδ : M.δ q x = (q, f x, Dir.left) := hall x (by simp)
      have hnh : ¬ M.halted (⟨q, x :: (xs ++ h :: L'), a, R⟩ : Cfg ℕ ΓH) := by
        rw [TM.halted_iff_state_zero hacc hrej]; exact hq
      have hone : M.run 1 (⟨q, (x :: xs) ++ h :: L', a, R⟩ : Cfg ℕ ΓH)
          = ⟨q, xs ++ h :: L', x, f a :: R⟩ := by
        show M.step (⟨q, x :: (xs ++ h :: L'), a, R⟩ : Cfg ℕ ΓH) = _
        rw [TM.step_eq_move (M := M) hnh ha]
        rfl
      have e : M.run (j' + 1) (⟨q, (x :: xs) ++ h :: L', a, R⟩ : Cfg ℕ ΓH)
          = M.run j' (⟨q, xs ++ h :: L', x, f a :: R⟩ : Cfg ℕ ΓH) := by
        rw [show j' + 1 = 1 + j' from by omega, TM.run_add, hone]
      rw [e]
      have hxs : ∀ y ∈ xs, M.δ q y = (q, f y, Dir.left) :=
        fun y hy => hall y (List.mem_cons_of_mem x hy)
      have hj' : j' ≤ xs.length + 1 := by
        simp only [List.length_cons] at hj; omega
      exact ih hxs x (f a :: R) (hall x (by simp)) j' hj'

end PvsNP

namespace PvsNP

open PvsNP.HeadTM3
namespace MulOnTapeH

/-! ## 1. `mulTape` 的 `NoHalt` 快捷件 -/

theorem mulTape_halted_iff (c : Cfg ℕ ΓH) : mulTape.halted c ↔ c.state = 0 :=
  TM.halted_iff_state_zero rfl rfl c

/-- 单步（状态 `q ≠ 0`）。 -/
theorem nh_step {q : ℕ} (hq : q ≠ 0) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    NoHalt mulTape (⟨q, L, g, R⟩ : Cfg ℕ ΓH) 1 :=
  nohalt_step rfl rfl hq L g R

/-- 右走段（`walkR` 的停止前状态全为 `q`）。 -/
theorem nh_walkR (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (g : ΓH) (post : List ΓH)
    (hall : ∀ x ∈ h :: pre, mulδ q x = (q, x, Dir.right)) (L : List ΓH) :
    NoHalt mulTape (⟨q, L, h, pre ++ g :: post⟩ : Cfg ℕ ΓH) (pre.length + 1) := by
  intro j hj
  rw [mulTape_halted_iff]
  intro h0
  have hst := run_state_walkR (M := mulTape) rfl rfl q hq h pre g post hall L j (by omega)
  exact hq (hst.symm.trans h0)

/-- 左走段（`walkL` 的停止前状态全为 `q`）。 -/
theorem nh_walkL (q : ℕ) (hq : q ≠ 0) (h : ΓH) (pre : List ΓH) (L' : List ΓH) (f : ΓH → ΓH)
    (hall : ∀ x ∈ pre, mulδ q x = (q, f x, Dir.left)) (a : ΓH) (R : List ΓH)
    (ha : mulδ q a = (q, f a, Dir.left)) :
    NoHalt mulTape (⟨q, pre ++ h :: L', a, R⟩ : Cfg ℕ ΓH) (pre.length + 1) := by
  intro j hj
  rw [mulTape_halted_iff]
  intro h0
  have hst := run_state_walkL (M := mulTape) rfl rfl q hq h pre L' f hall a R ha j (by omega)
  exact hq (hst.symm.trans h0)

/-! ## 2. 初相：入口 → 内层起点 -/

theorem init_nh_full (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N = 2 * a + 10 ∧
      mulTape.run N (entry a b T) = inner 0 0 a (Bblk b 1 T) ∧
      NoHalt mulTape (entry a b T) N := by
  have h0 : NoHalt mulTape (entry a b T) 1 := by
    unfold entry
    exact nh_step (by decide) _ _ _
  have h1 : NoHalt mulTape ⟨2, [], hz,
      List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩ 1 :=
    nh_step (by decide) _ _ _
  have h2 : NoHalt mulTape ⟨3, [], hz,
      hx :: (List.replicate a hw ++ (ho :: (List.replicate b hw ++ (ho :: T))))⟩ (a + 2) := by
    have hall : ∀ x ∈ hz :: (hx :: List.replicate a hw), mulδ 3 x = (3, x, Dir.right) := by
      intro x hx1
      have hmem : x = hz ∨ x = hx ∨ x = hw := by
        simp only [List.mem_cons, List.mem_replicate] at hx1; tauto
      have hne : x ≠ ho := by rcases hmem with rfl | rfl | rfl <;> decide
      exact mδ3_skip x hne
    have h := nh_walkR 3 (by decide) hz (hx :: List.replicate a hw) ho
      (List.replicate b hw ++ (ho :: T)) hall []
    simp only [List.length_cons, List.length_replicate] at h
    exact (h.congr (by simp)).mono (by omega)
  have h3 : NoHalt mulTape ⟨3, List.replicate a hw ++ (hx :: (hz :: [])), ho,
      List.replicate b hw ++ (ho :: T)⟩ 1 :=
    nh_step (by decide) _ _ _
  have h4 : NoHalt mulTape ⟨4, ho :: (List.replicate a hw ++ (hx :: (hz :: []))), hw,
      List.replicate (b - 1) hw ++ (ho :: T)⟩ 1 :=
    nh_step (by decide) _ _ _
  have h5 : NoHalt mulTape ⟨5, ho :: (List.replicate a hw ++ [hx, hz]), hy,
      List.replicate (b - 1) hw ++ (ho :: T)⟩ (a + 3) := by
    have hpre : ∀ x ∈ ho :: (List.replicate a hw ++ (hx :: [])), x ≠ hz := by
      intro x hx1
      have h : x = ho ∨ x = hw ∨ x = hx := by
        simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
      rcases h with rfl | rfl | rfl <;> decide
    have hall : ∀ x ∈ ho :: (List.replicate a hw ++ (hx :: [])),
        mulδ 5 x = (5, f5 x, Dir.left) :=
      fun x hx' => mδ5_f x (hpre x hx')
    have h := nh_walkL 5 (by decide) hz (ho :: (List.replicate a hw ++ (hx :: []))) [] f5 hall
      hy (List.replicate (b - 1) hw ++ (ho :: T)) (mδ5_f hy (by decide))
    simp only [List.length_cons, List.length_append, List.length_replicate, List.nil_append] at h
    exact (h.congr (by simp)).mono (by omega)
  have h6 : NoHalt mulTape ⟨5, [], hz,
      hx :: (List.replicate a hw ++ (ho :: (hy :: (List.replicate (b - 1) hw ++ (ho :: T)))))⟩ 1 :=
    nh_step (by decide) _ _ _
  obtain ⟨s1, e1⟩ := h0.chain (init_s0 a b ha T) h1 (init_s1 a b T)
  obtain ⟨s2, e2⟩ := s1.chain e1 h2 (init_s2 a b T)
  obtain ⟨s3, e3⟩ := s2.chain e2 h3 (init_s3 a b hb T)
  obtain ⟨s4, e4⟩ := s3.chain e3 h4 (init_s4 a b hb T)
  obtain ⟨s5, e5⟩ := s4.chain e4 h5 (init_s5 a b T)
  obtain ⟨s6, e6⟩ := s5.chain e5 h6 (init_s6 a b T)
  refine ⟨_, ?_, e6, s6⟩
  omega

/-- 初相（不停机）：入口 → 内层起点。 -/
theorem init_nh (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    NoHalt mulTape (entry a b T) (2 * a + 10) := by
  obtain ⟨n, hn, _, hN⟩ := init_nh_full a b ha hb T
  exact hn ▸ hN

/-! ## 3. 内层：一次迭代 + 整段 -/

theorem inner_step_full (P j a : ℕ) (hj : j < a) (B : List ΓH) :
    NoHalt mulTape (inner P j a B) (2 * P + 2 * j + 6) ∧
      mulTape.run (2 * P + 2 * j + 6) (inner P j a B) = inner (P + 1) (j + 1) a B := by
  have h1 : List.replicate (a - j) hw = hw :: List.replicate (a - j - 1) hw := by
    have e : a - j = a - j - 1 + 1 := by omega
    conv_lhs => rw [e]
    rw [List.replicate_succ]
  have h2 : a - (j + 1) = a - j - 1 := by omega
  have hall6 : ∀ x ∈ hz :: (List.replicate P hm ++ hx :: List.replicate j hs),
      mulδ 6 x = (6, x, Dir.right) := by
    intro x hxm
    have h : x = hz ∨ x = hm ∨ x = hx ∨ x = hs := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hxm; tauto
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hall7 : ∀ x ∈ (List.replicate j hs ++ hx :: List.replicate P hm),
      mulδ 7 x = (7, x, Dir.left) := by
    intro x hxm
    have h : x = hs ∨ x = hx ∨ x = hm := by
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hxm; tauto
    rcases h with rfl | rfl | rfl <;> decide
  -- 段 1：右扫到票（状态 6）
  have s1 : NoHalt mulTape (inner P j a B)
      ((List.replicate P hm ++ hx :: List.replicate j hs).length + 1) := by
    have hwalk := nh_walkR 6 (by decide) hz
      (List.replicate P hm ++ hx :: List.replicate j hs) hw
      (List.replicate (a - j - 1) hw ++ ho :: B) hall6 []
    refine hwalk.congr ?_
    unfold inner fr
    rw [h1]
    simp
  have e1 : mulTape.run ((List.replicate P hm ++ hx :: List.replicate j hs).length + 1)
      (inner P j a B)
      = ⟨6, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
          hw, List.replicate (a - j - 1) hw ++ ho :: B⟩ := by
    have hw1 := walkR 6 (by decide) hz (List.replicate P hm ++ hx :: List.replicate j hs) hw
      (List.replicate (a - j - 1) hw ++ ho :: B) hall6 []
    simpa [inner, fr, h1, List.cons_append, List.append_assoc, List.reverse_append,
      List.reverse_replicate, List.reverse_cons] using hw1
  -- 段 2：吃票（写 `hs`，6 → 7）
  have s2 : NoHalt mulTape ⟨6, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
      hw, List.replicate (a - j - 1) hw ++ ho :: B⟩ 1 :=
    nh_step (by decide) _ _ _
  have e2 : mulTape.run 1
      ⟨6, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
        hw, List.replicate (a - j - 1) hw ++ ho :: B⟩
      = ⟨7, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
          hs, List.replicate (a - j - 1) hw ++ ho :: B⟩ := by
    simp only [TM.run]
    rw [step_S 6 7 (by decide) hw hs
      ((List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz])
      (List.replicate (a - j - 1) hw ++ ho :: B) mδ6_hw]
  -- 段 3：左走回前沿（状态 7）
  have s3 : NoHalt mulTape ⟨7, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
      hs, List.replicate (a - j - 1) hw ++ ho :: B⟩
      ((List.replicate j hs ++ hx :: List.replicate P hm).length + 1) := by
    have hwalk := nh_walkL 7 (by decide) hz
      (List.replicate j hs ++ hx :: List.replicate P hm) [] (fun x => x) hall7 hs
      (List.replicate (a - j - 1) hw ++ ho :: B) (mδ7_skip hs (by decide))
    simpa using hwalk
  have e3 : mulTape.run ((List.replicate j hs ++ hx :: List.replicate P hm).length + 1)
      ⟨7, (List.replicate j hs ++ hx :: List.replicate P hm) ++ [hz],
        hs, List.replicate (a - j - 1) hw ++ ho :: B⟩
      = ⟨7, [], hz, List.replicate P hm ++ hx :: List.replicate j hs
          ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)⟩ := by
    have hw3 := walkL 7 (by decide) hz (List.replicate j hs ++ hx :: List.replicate P hm) []
      (fun x => x) hall7 hs (List.replicate (a - j - 1) hw ++ ho :: B)
      (mδ7_skip hs (by decide))
    simpa [List.map_id, List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.append_assoc] using hw3
  -- 段 4：冲压一格 `hm`（7 → 6）
  have s4 : NoHalt mulTape ⟨7, [], hz, List.replicate P hm ++ hx :: List.replicate j hs
      ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)⟩ 1 :=
    nh_step (by decide) _ _ _
  have e4 : mulTape.run 1 ⟨7, [], hz, List.replicate P hm ++ hx :: List.replicate j hs
        ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)⟩ = inner (P + 1) (j + 1) a B := by
    simp only [TM.run]
    rw [step_L_nil 7 6 (by decide) hz hm
      (List.replicate P hm ++ hx :: List.replicate j hs
        ++ hs :: (List.replicate (a - j - 1) hw ++ ho :: B)) mδ7_hz]
    have key : (hm :: (List.replicate P hm ++ (hx :: (List.replicate j hs
          ++ (hs :: (List.replicate (a - j - 1) hw ++ (ho :: B)))))))
        = List.replicate (P + 1) hm ++ (hx :: (List.replicate (j + 1) hs
            ++ (List.replicate (a - j - 1) hw ++ (ho :: B)))) := by
      rw [rep_cons_rep j hs (List.replicate (a - j - 1) hw ++ (ho :: B)),
        rep_succ_append P hm (hx :: (List.replicate (j + 1) hs
          ++ (List.replicate (a - j - 1) hw ++ (ho :: B))))]
    rw [inner, fr, h2]
    simp only [List.append_assoc]
    exact congrArg (fun C : List ΓH => (⟨6, [], hz, C⟩ : Cfg ℕ ΓH)) key
  obtain ⟨h12, e12⟩ := s1.chain e1 s2 e2
  obtain ⟨h123, e123⟩ := h12.chain e12 s3 e3
  obtain ⟨h1234, e1234⟩ := h123.chain e123 s4 e4
  have hsum : (2 * P + 2 * j + 6)
      = ((((List.replicate P hm ++ hx :: List.replicate j hs).length + 1) + 1)
        + ((List.replicate j hs ++ hx :: List.replicate P hm).length + 1)) + 1 := by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega
  refine ⟨?_, ?_⟩
  · exact h1234.mono (by rw [hsum])
  · rw [hsum]; exact e1234

/-- 一次内层迭代（不停机）。 -/
theorem inner_step_nh (P j a : ℕ) (hj : j < a) (B : List ΓH) :
    NoHalt mulTape (inner P j a B) (2 * P + 2 * j + 6) :=
  (inner_step_full P j a hj B).1

/-- 内层整段（带步数界 + 不停机）。 -/
theorem inner_loop_le_nh (P j k a : ℕ) (ha : a = j + k) (B : List ΓH) :
    ∃ N, N ≤ k * (2 * (P + k) + 2 * (j + k) + 6) ∧
      mulTape.run N (inner P j a B) = inner (P + k) (j + k) a B ∧
      NoHalt mulTape (inner P j a B) N := by
  induction k generalizing P j with
  | zero =>
    exact ⟨0, by omega, by rw [ha]; rfl, NoHalt.zero _ _⟩
  | succ k ih =>
    have ha' : a = j + 1 + k := by omega
    obtain ⟨n2, hb2, e2, hN2⟩ := ih (P + 1) (j + 1) ha'
    have hP : P + 1 + k = P + (k + 1) := by omega
    have hj : j + 1 + k = j + (k + 1) := by omega
    obtain ⟨hN1, e1⟩ := inner_step_full P j a (by omega) B
    obtain ⟨hN, eN⟩ := hN1.chain e1 hN2 e2
    refine ⟨2 * P + 2 * j + 6 + n2, ?_, ?_, hN⟩
    · have hn1 : 2 * P + 2 * j + 6 ≤ 2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6 := by omega
      have hn2 : n2 ≤ k * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := by
        rw [← hP, ← hj]
        exact hb2
      calc 2 * P + 2 * j + 6 + n2
          ≤ (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6)
            + k * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := Nat.add_le_add hn1 hn2
        _ = (k + 1) * (2 * (P + (k + 1)) + 2 * (j + (k + 1)) + 6) := by ring
    · rw [eN]
      simp only [hP, hj]

/-! ## 4. 一轮（`round_step_nh`） -/

theorem s4_scan_nh (j : ℕ) (hj : 1 ≤ j) (L R : List ΓH) :
    NoHalt mulTape ⟨4, L, hy, List.replicate (j - 1) hy ++ (hw :: R)⟩ (j + 1) := by
  have hall : ∀ x ∈ hy :: List.replicate (j - 1) hy, mulδ 4 x = (4, x, Dir.right) := by
    intro x hx1
    have h : x = hy := by
      simp only [List.mem_cons, List.mem_replicate] at hx1; tauto
    subst h; decide
  have hwalk := nh_walkR 4 (by decide) hy (List.replicate (j - 1) hy) hw R hall L
  have hrun := walkR 4 (by decide) hy (List.replicate (j - 1) hy) hw R hall L
  have h := hwalk.add hrun (nh_step (q := 4) (by decide) _ _ _)
  simp only [List.length_replicate] at h
  exact h.mono (by omega)

/-- 状态 `5` 左走回前沿（不停机）。 -/
theorem s5_back_nh (pre : List ΓH) (R : List ΓH) (hpre : ∀ x ∈ pre, x ≠ hz) :
    NoHalt mulTape ⟨5, pre ++ [hz], hy, R⟩ (pre.length + 1) :=
  nh_walkL 5 (by decide) hz pre [] f5 (fun x hx' => mδ5_f x (hpre x hx')) hy R
    (mδ5_f hy (by decide))

theorem round_step_nh (a b P jb : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hjb : jb < b)
    (hP : P ≤ a * b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (inner P a a (Bblk b jb T)) = inner (P + a) a a (Bblk b (jb + 1) T) ∧
      NoHalt mulTape (inner P a a (Bblk b jb T)) N := by
  set X := a * b + a + b + 2 with hXdef
  have hX : 1 ≤ X := by omega
  have haX : a ≤ X := by omega
  have hPX : P ≤ X := by omega
  -- 段 1
  have hall6 : ∀ x ∈ hz :: (List.replicate P hm ++ (hx :: List.replicate a hs)),
      mulδ 6 x = (6, x, Dir.right) := by
    intro x hx1
    have h : x = hz ∨ x = hm ∨ x = hx ∨ x = hs := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hinner1 : inner P a a (Bblk b jb T)
      = ⟨6, [], hz, List.replicate P hm ++ (hx :: (List.replicate a hs ++ (ho :: Bblk b jb T)))⟩ := by
    unfold inner fr
    simp only [show a - a = 0 from by omega, List.replicate_zero, List.nil_append]
  have n1 : NoHalt mulTape (inner P a a (Bblk b jb T)) (P + a + 2) := by
    rw [hinner1]
    have hwalk := nh_walkR 6 (by decide) hz (List.replicate P hm ++ (hx :: List.replicate a hs)) ho
      (Bblk b jb T) hall6 []
    have hb : P + a + 2 ≤ (List.replicate P hm ++ (hx :: List.replicate a hs)).length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    have hc : (⟨6, [], hz, (List.replicate P hm ++ (hx :: List.replicate a hs))
        ++ ho :: Bblk b jb T⟩ : Cfg ℕ ΓH)
        = ⟨6, [], hz, List.replicate P hm ++ (hx :: (List.replicate a hs
            ++ (ho :: Bblk b jb T)))⟩ := by
      simp
    exact (hwalk.mono hb).congr hc
  have e1 : mulTape.run (P + a + 2) (inner P a a (Bblk b jb T))
      = ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])), ho, Bblk b jb T⟩ := by
    rw [hinner1]
    exact round_s1 P a (Bblk b jb T)
  rcases Nat.eq_zero_or_pos jb with hj0 | hjpos
  · subst hj0
    -- 段 2（`jb = 0`）：`round_s2a` 两步
    have n2 : NoHalt mulTape ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
        ho, Bblk b 0 T⟩ 2 := by
      have p1 := nh_step (q := 6) (by decide)
        (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))) ho (Bblk b 0 T)
      have r1 : mulTape.run 1 ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
          ho, Bblk b 0 T⟩
          = ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hw,
              List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
        rw [run1, Bblk_split b 0 (by omega) T]
        simp only [List.replicate_zero, List.nil_append]
        exact step_R 6 4 (by decide) ho ho _ hw _ mδ6_ho
      have p2 := nh_step (q := 4) (by decide)
        (ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])))) hw
        (List.replicate (b - 1) hw ++ (ho :: T))
      exact p1.add r1 p2
    have e2 : mulTape.run 2 ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
        ho, Bblk b 0 T⟩
        = ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hy,
            List.replicate (b - 1) hw ++ (ho :: T)⟩ :=
      round_s2a b hb _ T
    -- 段 3：`round_s3`
    have hpre3 : ∀ x ∈ ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)), x ≠ hz := by
      intro x hx1
      have h : x = ho ∨ x = hs ∨ x = hx ∨ x = hm := by
        simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
      rcases h with rfl | rfl | rfl | rfl <;> decide
    have n3 : NoHalt mulTape ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))),
        hy, List.replicate (b - 1) hw ++ (ho :: T)⟩ (a + P + 4) := by
      have h := (s5_back_nh (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))
        (List.replicate (b - 1) hw ++ (ho :: T)) hpre3).add
        (s5_back (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))
          (List.replicate (b - 1) hw ++ (ho :: T)) hpre3)
        (nh_step (q := 5) (by decide) _ _ _)
      have hb : a + P + 4
          ≤ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))).length + 1 + 1 := by
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
      have hc : (⟨5, (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))) ++ [hz], hy,
          List.replicate (b - 1) hw ++ (ho :: T)⟩ : Cfg ℕ ΓH)
          = ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hy,
              List.replicate (b - 1) hw ++ (ho :: T)⟩ := by
        simp
      exact (h.mono hb).congr hc
    have e3 : mulTape.run (a + P + 4)
        ⟨5, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hy,
          List.replicate (b - 1) hw ++ (ho :: T)⟩ = inner P 0 a (Bblk b 1 T) := by
      have hconv : (List.replicate 0 hy ++ (ho :: (List.replicate a hs
            ++ (hx :: List.replicate P hm)))) ++ [hz]
          = ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))) := by
        simp
      rw [← hconv]
      simpa using round_s3 a b P 0 (by omega) T
    obtain ⟨n4, hb4, r4, hN4⟩ := inner_loop_le_nh P 0 a a (by omega) (Bblk b 1 T)
    have e4 : mulTape.run n4 (inner P 0 a (Bblk b 1 T)) = inner (P + a) a a (Bblk b 1 T) := by
      simpa using r4
    obtain ⟨h12, e12⟩ := n1.chain e1 n2 e2
    obtain ⟨h123, e123⟩ := h12.chain e12 n3 e3
    obtain ⟨h1234, e1234⟩ := h123.chain e123 hN4 e4
    refine ⟨_, ?_, e1234, h1234⟩
    have hprod : a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ 10 * X * X + 10 * X + 20 := by
      have h1 : 2 * (P + a) + 2 * (0 + a) + 6 ≤ 2 * (X + X) + 2 * X + 6 := by omega
      have h2 := Nat.mul_le_mul haX h1
      calc a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ X * (2 * (X + X) + 2 * X + 6) := h2
        _ ≤ 10 * X * X + 10 * X + 20 := by nlinarith
    have hb4' : n4 ≤ 10 * X * X + 10 * X + 20 := le_trans hb4 hprod
    nlinarith [hb4', hPX, haX]
  · -- `jb ≥ 1`
    obtain ⟨jb', rfl⟩ : ∃ jb', jb = jb' + 1 := ⟨jb - 1, by omega⟩
    have n2 : NoHalt mulTape ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
        ho, Bblk b (jb' + 1) T⟩ (jb' + 1 + 2) := by
      have p1 := nh_step (q := 6) (by decide)
        (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))) ho (Bblk b (jb' + 1) T)
      have hB : Bblk b (jb' + 1) T
          = hy :: (List.replicate jb' hy
              ++ (hw :: (List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)))) := by
        rw [Bblk_split b (jb' + 1) (by omega) T]
        simp only [List.replicate_succ, List.cons_append]
      have r1 : mulTape.run 1 ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])),
          ho, Bblk b (jb' + 1) T⟩
          = ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))), hy,
              List.replicate jb' hy ++ (hw :: (List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)))⟩ := by
        rw [run1, hB]
        exact step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho
      have p2 := s4_scan_nh (jb' + 1) (by omega)
        (ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz]))))
        (List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T))
      exact (p1.add r1 (p2.congr (by simp))).mono (by omega)
    have e2 : mulTape.run (jb' + 1 + 2)
        ⟨6, List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])), ho, Bblk b (jb' + 1) T⟩
        = ⟨5, List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
            ++ (hx :: (List.replicate P hm ++ [hz])))), hy,
            List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩ :=
      round_s2b b (jb' + 1) (by omega) (by omega) _ T
    have hpre3 : ∀ x ∈ List.replicate (jb' + 1) hy
        ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))), x ≠ hz := by
      intro x hx1
      have h : x = hy ∨ x = ho ∨ x = hs ∨ x = hx ∨ x = hm := by
        simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    have n3 : NoHalt mulTape ⟨5, List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
        ++ (hx :: (List.replicate P hm ++ [hz])))), hy,
        List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩ ((jb' + 1) + a + P + 4) := by
      have h := (s5_back_nh (List.replicate (jb' + 1) hy
          ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))))
          (List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)) hpre3).add
        (s5_back (List.replicate (jb' + 1) hy
          ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm))))
          (List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)) hpre3)
        (nh_step (q := 5) (by decide) _ _ _)
      have hb : (jb' + 1) + a + P + 4
          ≤ (List.replicate (jb' + 1) hy
              ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))).length + 1 + 1 := by
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
      have hc : (⟨5, (List.replicate (jb' + 1) hy
          ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate P hm)))) ++ [hz], hy,
          List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩ : Cfg ℕ ΓH)
          = ⟨5, List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
              ++ (hx :: (List.replicate P hm ++ [hz])))), hy,
              List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩ := by
        simp
      exact (h.mono hb).congr hc
    have e3 : mulTape.run ((jb' + 1) + a + P + 4)
        ⟨5, List.replicate (jb' + 1) hy
          ++ (ho :: (List.replicate a hs ++ (hx :: (List.replicate P hm ++ [hz])))), hy,
          List.replicate (b - (jb' + 1) - 1) hw ++ (ho :: T)⟩
        = inner P 0 a (Bblk b (jb' + 1 + 1) T) := by
      have hconv : (List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
            ++ (hx :: List.replicate P hm)))) ++ [hz]
          = List.replicate (jb' + 1) hy ++ (ho :: (List.replicate a hs
            ++ (hx :: (List.replicate P hm ++ [hz])))) := by
        simp
      rw [← hconv]
      simpa using round_s3 a b P (jb' + 1) (by omega) T
    obtain ⟨n4, hb4, r4, hN4⟩ := inner_loop_le_nh P 0 a a (by omega) (Bblk b (jb' + 1 + 1) T)
    have e4 : mulTape.run n4 (inner P 0 a (Bblk b (jb' + 1 + 1) T))
        = inner (P + a) a a (Bblk b (jb' + 1 + 1) T) := by
      simpa using r4
    obtain ⟨h12, e12⟩ := n1.chain e1 n2 e2
    obtain ⟨h123, e123⟩ := h12.chain e12 n3 e3
    obtain ⟨h1234, e1234⟩ := h123.chain e123 hN4 e4
    refine ⟨_, ?_, e1234, h1234⟩
    have hprod : a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ 10 * X * X + 10 * X + 20 := by
      have h1 : 2 * (P + a) + 2 * (0 + a) + 6 ≤ 2 * (X + X) + 2 * X + 6 := by omega
      have h2 := Nat.mul_le_mul haX h1
      calc a * (2 * (P + a) + 2 * (0 + a) + 6) ≤ X * (2 * (X + X) + 2 * X + 6) := h2
        _ ≤ 10 * X * X + 10 * X + 20 := by nlinarith
    have hb4' : n4 ≤ 10 * X * X + 10 * X + 20 := le_trans hb4 hprod
    nlinarith [hb4', hPX, haX]

/-! ## 5. 外层归纳（`chain_nh`）与终相（`final_phase_nh`）、`mulTape_noHalt` -/

theorem chain_nh (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∀ k, 1 ≤ k → k ≤ b →
      ∃ N, N ≤ k * (100 * (a * b + a + b + 2) ^ 3) ∧
        mulTape.run N (inner 0 0 a (Bblk b 1 T)) = inner (k * a) a a (Bblk b k T) ∧
        NoHalt mulTape (inner 0 0 a (Bblk b 1 T)) N := by
  intro k
  induction k with
  | zero => intro h1 _; omega
  | succ k ih =>
    intro _ hkb
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      obtain ⟨n, hn, he, hN⟩ := inner_loop_le_nh 0 0 a a (by omega) (Bblk b 1 T)
      refine ⟨n, ?_, ?_, hN⟩
      · have hX : 1 ≤ a * b + a + b + 2 := by omega
        have haX : a ≤ a * b + a + b + 2 := by omega
        have hn' : n ≤ a * (2 * (0 + a) + 2 * (0 + a) + 6) := hn
        have hstep : n ≤ 10 * (a * b + a + b + 2) * (a * b + a + b + 2)
            + 10 * (a * b + a + b + 2) + 20 := by nlinarith
        simpa [Nat.one_mul] using quad_le hX hstep
      · simpa [Nat.zero_add, Nat.one_mul] using he
    · obtain ⟨n1, hb1, e1, hN1⟩ := ih hkpos (by omega)
      obtain ⟨n2, hb2, e2, hN2⟩ := round_step_nh a b (k * a) k ha hb (by omega)
        (by calc k * a ≤ b * a := Nat.mul_le_mul_right a (by omega)
            _ = a * b := Nat.mul_comm b a) T
      obtain ⟨hN, eN⟩ := hN1.chain e1 hN2 e2
      refine ⟨n1 + n2, ?_, ?_, hN⟩
      · calc n1 + n2 ≤ k * (100 * (a * b + a + b + 2) ^ 3)
              + 100 * (a * b + a + b + 2) ^ 3 := Nat.add_le_add hb1 hb2
          _ = (k + 1) * (100 * (a * b + a + b + 2) ^ 3) := by ring
      · rw [eN]
        simp only [Nat.succ_mul]

/-- 状态 `8` 左走擦除（不停机）。 -/
theorem s8_back_nh (pre : List ΓH) (hd : ΓH) (R : List ΓH) (hpre : ∀ x ∈ pre, x ≠ hz)
    (hhd : hd ≠ hz) :
    NoHalt mulTape ⟨8, pre ++ [hz], hd, R⟩ (pre.length + 1) :=
  nh_walkL 8 (by decide) hz pre [] f8 (fun x hx' => mδ8_f x (hpre x hx')) hd R
    (mδ8_f hd hhd)

theorem final_phase_nh (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, N ≤ 100 * (a * b + a + b + 2) ^ 3 ∧
      mulTape.run N (inner (a * b) a a (Bblk b b T)) = exit a b T ∧
      NoHalt mulTape (inner (a * b) a a (Bblk b b T)) N := by
  set X := a * b + a + b + 2 with hXdef
  have hX : 1 ≤ X := by omega
  -- 段 1
  have hall6 : ∀ x ∈ hz :: (List.replicate (a * b) hm ++ (hx :: List.replicate a hs)),
      mulδ 6 x = (6, x, Dir.right) := by
    intro x hx1
    have h : x = hz ∨ x = hm ∨ x = hx ∨ x = hs := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hinner1 : inner (a * b) a a (Bblk b b T)
      = ⟨6, [], hz, List.replicate (a * b) hm
          ++ (hx :: (List.replicate a hs ++ (ho :: Bblk b b T)))⟩ := by
    unfold inner fr
    simp only [show a - a = 0 from by omega, List.replicate_zero, List.nil_append]
  have n1 : NoHalt mulTape (inner (a * b) a a (Bblk b b T)) (a * b + a + 2) := by
    rw [hinner1]
    have hwalk := nh_walkR 6 (by decide) hz
      (List.replicate (a * b) hm ++ (hx :: List.replicate a hs)) ho (Bblk b b T) hall6 []
    have hb : a * b + a + 2
        ≤ (List.replicate (a * b) hm ++ (hx :: List.replicate a hs)).length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    have hc : (⟨6, [], hz, (List.replicate (a * b) hm ++ (hx :: List.replicate a hs))
        ++ ho :: Bblk b b T⟩ : Cfg ℕ ΓH)
        = ⟨6, [], hz, List.replicate (a * b) hm
            ++ (hx :: (List.replicate a hs ++ (ho :: Bblk b b T)))⟩ := by
      simp
    exact (hwalk.mono hb).congr hc
  have e1 : mulTape.run (a * b + a + 2) (inner (a * b) a a (Bblk b b T))
      = ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])), ho,
          Bblk b b T⟩ := by
    rw [hinner1]
    exact round_s1 (a * b) a (Bblk b b T)
  -- 段 2：过 `ho` 进 4、扫 `hy^b`、撞第二个 `ho` → 8
  have hall4 : ∀ x ∈ hy :: List.replicate (b - 1) hy, mulδ 4 x = (4, x, Dir.right) := by
    intro x hx1
    have h : x = hy := by
      simp only [List.mem_cons, List.mem_replicate] at hx1; tauto
    subst h; decide
  have hB2 : Bblk b b T = hy :: (List.replicate (b - 1) hy ++ (ho :: T)) := by
    unfold Bblk
    conv_lhs => rw [show b - b = 0 from by omega, List.replicate_zero, List.nil_append]
    conv_lhs => rw [show List.replicate b hy = List.replicate ((b - 1) + 1) hy from by
      congr 1; omega]
    rw [List.replicate_succ, List.cons_append]
  have n2 : NoHalt mulTape ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])),
      ho, Bblk b b T⟩ (b + 2) := by
    have p1 := nh_step (q := 6) (by decide)
      (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))) ho (Bblk b b T)
    have r1 : mulTape.run 1 ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])),
        ho, Bblk b b T⟩
        = ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))), hy,
            List.replicate (b - 1) hy ++ (ho :: T)⟩ := by
      rw [run1, hB2]
      exact step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho
    have p2 := nh_walkR 4 (by decide) hy (List.replicate (b - 1) hy) ho T hall4
      (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))))
    have r2 := walkR 4 (by decide) hy (List.replicate (b - 1) hy) ho T hall4
      (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))))
    have p3 := nh_step (q := 4) (by decide)
      ((List.replicate (b - 1) hy).reverse
        ++ hy :: (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))))) ho T
    obtain ⟨h12, e12⟩ := p1.chain r1 p2 r2
    have h123 := h12.add e12 p3
    refine h123.mono ?_
    simp only [List.length_replicate]; omega
  have e2 : mulTape.run (b + 2)
      ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])), ho, Bblk b b T⟩
      = ⟨8, List.replicate b hy ++ (ho :: (List.replicate a hs
          ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
    have s1 : mulTape.run 1
        ⟨6, List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])), ho, Bblk b b T⟩
        = ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))), hy,
            List.replicate (b - 1) hy ++ (ho :: T)⟩ := by
      rw [run1, hB2]
      exact step_R 6 4 (by decide) ho ho _ hy _ mδ6_ho
    have s2 : mulTape.run (b + 1)
        ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))), hy,
          List.replicate (b - 1) hy ++ (ho :: T)⟩
        = ⟨8, List.replicate b hy ++ (ho :: (List.replicate a hs
            ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
      have e : (List.replicate (b - 1) hy).length + 1 = b := by
        rw [List.length_replicate]; omega
      calc mulTape.run (b + 1)
            ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
              hy, List.replicate (b - 1) hy ++ (ho :: T)⟩
          = mulTape.run (((List.replicate (b - 1) hy).length + 1) + 1)
              ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
                hy, List.replicate (b - 1) hy ++ (ho :: T)⟩ := by rw [e]
        _ = mulTape.run 1 (mulTape.run ((List.replicate (b - 1) hy).length + 1)
              ⟨4, ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))),
                hy, List.replicate (b - 1) hy ++ (ho :: T)⟩) := TM.run_add mulTape _ 1 _
        _ = mulTape.run 1
              ⟨4, (List.replicate (b - 1) hy).reverse ++ hy ::
                  (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))),
                ho, T⟩ := by
            rw [walkR 4 (by decide) hy (List.replicate (b - 1) hy) ho T hall4
              (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz]))))]
        _ = ⟨8, (List.replicate (b - 1) hy).reverse ++ hy ::
                  (ho :: (List.replicate a hs ++ (hx :: (List.replicate (a * b) hm ++ [hz])))),
                ho, T⟩ := by
            rw [run1, step_S 4 8 (by decide) ho ho _ _
              (mδ4_other ho (by decide) (by decide))]
        _ = ⟨8, List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
            have hrep : List.replicate ((b - 1) + 1) hy = List.replicate b hy := by
              congr 1; omega
            simp only [List.reverse_replicate]
            rw [rep_cons_rep, hrep]
    rw [show b + 2 = 1 + (b + 1) from by omega, TM.run_add, s1, s2]
  -- 段 3：状态 8 左走擦除 → 停机
  have hpre3 : ∀ x ∈ List.replicate b hy
      ++ (ho :: (List.replicate a hs ++ (hx :: List.replicate (a * b) hm))), x ≠ hz := by
    intro x hx1
    have h : x = hy ∨ x = ho ∨ x = hs ∨ x = hx ∨ x = hm := by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx1; tauto
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have n3 : NoHalt mulTape ⟨8, List.replicate b hy ++ (ho :: (List.replicate a hs
      ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ (a * b + a + b + 3 + 1) := by
    have h := (s8_back_nh (List.replicate b hy ++ (ho :: (List.replicate a hs
        ++ (hx :: List.replicate (a * b) hm)))) ho T hpre3 (by decide)).add
      (s8_back (List.replicate b hy ++ (ho :: (List.replicate a hs
        ++ (hx :: List.replicate (a * b) hm)))) ho T hpre3 (by decide))
      (nh_step (q := 8) (by decide) _ _ _)
    have hb : a * b + a + b + 3 + 1
        ≤ (List.replicate b hy ++ (ho :: (List.replicate a hs
            ++ (hx :: List.replicate (a * b) hm)))).length + 1 + 1 := by
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    have hc : (⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
        ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩ : Cfg ℕ ΓH)
        = ⟨8, List.replicate b hy ++ (ho :: (List.replicate a hs
            ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ := by
      simp
    exact (h.mono hb).congr hc
  have e3 : mulTape.run (a * b + a + b + 3 + 1)
      ⟨8, List.replicate b hy ++ (ho :: (List.replicate a hs
        ++ (hx :: (List.replicate (a * b) hm ++ [hz])))), ho, T⟩ = exit a b T := by
    have hconv : (List.replicate b hy ++ (ho :: (List.replicate a hs
          ++ (hx :: List.replicate (a * b) hm)))) ++ [hz]
        = List.replicate b hy ++ (ho :: (List.replicate a hs
          ++ (hx :: (List.replicate (a * b) hm ++ [hz])))) := by
      simp
    have h := s8_back (List.replicate b hy ++ (ho :: (List.replicate a hs
      ++ (hx :: List.replicate (a * b) hm)))) ho T hpre3 (by decide)
    have e : (List.replicate b hy ++ (ho :: (List.replicate a hs
        ++ (hx :: List.replicate (a * b) hm)))).length + 1 = a * b + a + b + 3 := by
      simp only [List.length_append, List.length_cons, List.length_replicate]; omega
    rw [← hconv]
    calc mulTape.run (a * b + a + b + 3 + 1)
          ⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩
        = mulTape.run (((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).length + 1) + 1)
            ⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩ := by rw [e]
      _ = mulTape.run 1 (mulTape.run ((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).length + 1)
            ⟨8, (List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))) ++ [hz], ho, T⟩) := TM.run_add mulTape _ 1 _
      _ = mulTape.run 1 ⟨8, [], hz, ((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).map f8).reverse
              ++ (f8 ho :: T)⟩ := by rw [h]
      _ = ⟨0, [], hz, ((List.replicate b hy ++ (ho :: (List.replicate a hs
              ++ (hx :: List.replicate (a * b) hm)))).map f8).reverse
              ++ (f8 ho :: T)⟩ := by
            rw [run1, step_S 8 0 (by decide) hz hz _ _ mδ8_hz]
      _ = exit a b T := by
            unfold exit
            simp [List.map_append, List.map_cons, List.map_replicate, List.reverse_append,
              List.reverse_cons, List.reverse_replicate, List.singleton_append,
              List.append_assoc, List.cons_append, f8_hy, f8_hs, f8_hm, f8_hx,
              f8_ho, f8_hw]
  obtain ⟨h12, e12⟩ := n1.chain e1 n2 e2
  obtain ⟨h123, e123⟩ := h12.chain e12 n3 e3
  refine ⟨_, le_cube hX (by omega), ?_, h123⟩
  · exact e123

/-- **`mulTape_noHalt`**：入口跑满到出口，之前一步都没进停机态。 -/
theorem mulTape_noHalt (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    ∃ N, mulTape.run N (entry a b T) = exit a b T ∧
      NoHalt mulTape (entry a b T) N := by
  obtain ⟨n1, _, e1, hN1⟩ := init_nh_full a b ha hb T
  obtain ⟨n2, _, e2, hN2⟩ := chain_nh a b ha hb T b hb le_rfl
  obtain ⟨n3, _, e3, hN3⟩ := final_phase_nh a b ha hb T
  have h2 : mulTape.run n2 (inner 0 0 a (Bblk b 1 T)) = inner (a * b) a a (Bblk b b T) := by
    rw [← Nat.mul_comm b a]
    exact e2
  obtain ⟨hN12, e12⟩ := hN1.chain e1 hN2 h2
  obtain ⟨hN, eN⟩ := hN12.chain e12 hN3 e3
  exact ⟨_, eN, hN⟩

end MulOnTapeH

namespace MoveBlkH

/-! ## 6. `moveBlk` 的 `NoHalt` 件 -/

theorem moveBlk_halted_iff (c : Cfg ℕ ΓH) : moveBlk.halted c ↔ c.state = 0 :=
  TM.halted_iff_state_zero rfl rfl c

theorem nh_step {q : ℕ} (hq : q ≠ 0) (L : List ΓH) (x : ΓH) (R : List ΓH) :
    NoHalt moveBlk (⟨q, L, x, R⟩ : Cfg ℕ ΓH) 1 :=
  nohalt_step rfl rfl hq L x R

/-- `walkHW` 段（状态恒为 `s`）。 -/
theorem walkHW_nh (s : ℕ) (hs0 : s ≠ 0) (hδ : mvδ s hw = (s, hw, Dir.right))
    (j : ℕ) (L : List ΓH) (x : ΓH) (post : List ΓH) :
    NoHalt moveBlk ⟨s, L, hw, List.replicate j hw ++ x :: post⟩ (j + 1) := by
  have hall : ∀ y ∈ hw :: List.replicate j hw, mvδ s y = (s, y, Dir.right) := by
    intro y hy
    have hy' : y = hw := by
      simp only [List.mem_cons, List.mem_replicate] at hy; tauto
    subst hy'; exact hδ
  have h := run_state_walkR (M := moveBlk) rfl rfl s hs0 hw (List.replicate j hw) x post hall L
  intro k hk
  rw [moveBlk_halted_iff]
  intro h0
  have hk' : k ≤ (List.replicate j hw).length + 1 := by
    simp only [List.length_replicate]; omega
  exact hs0 ((h k hk').symm.trans h0)

/-- `markHW` 段（状态恒为 `4`）。 -/
theorem markHW_nh (j : ℕ) (L : List ΓH) (x : ΓH) (post : List ΓH) :
    NoHalt moveBlk ⟨4, L, hw, List.replicate j hw ++ x :: post⟩ (j + 1) := by
  have hall : ∀ y ∈ hw :: List.replicate j hw, ∃ g', mvδ 4 y = (4, g', Dir.right) := by
    intro y hy
    have hy' : y = hw := by
      simp only [List.mem_cons, List.mem_replicate] at hy; tauto
    subst hy'; exact ⟨hs, d4_hw⟩
  have h := run_state_walkR' (M := moveBlk) rfl rfl 4 (by decide) hw (List.replicate j hw) x post hall L
  intro k hk
  rw [moveBlk_halted_iff]
  intro h0
  have hk' : k ≤ (List.replicate j hw).length + 1 := by
    simp only [List.length_replicate]; omega
  exact (by decide : (4 : ℕ) ≠ 0) ((h k hk').symm.trans h0)

/-- `eraseHS` 段（状态 `s, s+2, …` 都非零）。 -/
theorem eraseHS_nh (s : ℕ) (h5 : 5 ≤ s) (j : ℕ) (L : List ΓH) (R : List ΓH) :
    NoHalt moveBlk ⟨s, List.replicate j hs ++ L, hs, R⟩ j := by
  cases j with
  | zero => exact NoHalt.zero _ _
  | succ k =>
    have hr : moveBlk.run 1 ⟨s, List.replicate (k + 1) hs ++ L, hs, R⟩
        = ⟨s + 2, List.replicate k hs ++ L, hs, hz :: R⟩ := by
      rw [moveBlk_run_one, List.replicate_succ]
      exact step_L s (s + 2) (by omega) hs hz hs (List.replicate k hs ++ L) R (dst_hs s h5)
    exact ((nh_step (q := s) (by omega) (List.replicate (k + 1) hs ++ L) hs R).add hr
      (eraseHS_nh (s + 2) (by omega) k L (hz :: R))).mono (by omega)

/-- `eraseMix` 段（状态恒为 `s ≥ 5`）。 -/
theorem eraseMix_nh (s : ℕ) (h5 : 5 ≤ s) (Z : List ΓH)
    (hZ : ∀ z ∈ Z, z = hw ∨ z = ho) (a : ΓH) (ha : a = hw ∨ a = ho)
    (L : List ΓH) (R : List ΓH) :
    NoHalt moveBlk ⟨s, Z ++ (hx :: L), a, R⟩ (Z.length + 1) := by
  cases Z with
  | nil => exact nh_step (q := s) (by omega) (hx :: L) a R
  | cons z Z' =>
    have hlc : (z :: Z').length = Z'.length + 1 := by simp
    rw [hlc]
    have hz_mem : z = hw ∨ z = ho := hZ z (by simp)
    have hZ' : ∀ y ∈ Z', y = hw ∨ y = ho := fun y hy => hZ y (by simp [hy])
    have hr : moveBlk.run 1 ⟨s, (z :: Z') ++ (hx :: L), a, R⟩
        = ⟨s, Z' ++ (hx :: L), z, hz :: R⟩ := by
      rw [moveBlk_run_one]
      show moveBlk.step (⟨s, z :: (Z' ++ (hx :: L)), a, R⟩ : Cfg ℕ ΓH) = _
      rcases ha with h | h
      · rw [h]; exact step_L s s (by omega) hw hz z (Z' ++ (hx :: L)) R (dst_hw s h5)
      · rw [h]; exact step_L s s (by omega) ho hz z (Z' ++ (hx :: L)) R (dst_ho s h5)
    exact ((nh_step (q := s) (by omega) ((z :: Z') ++ (hx :: L)) a R).add hr
      (eraseMix_nh s h5 Z' hZ' z hz_mem L (hz :: R))).mono (by omega)

/-- `eraseMix3` 段（右结合三段形，状态恒为 `s ≥ 5`）。 -/
theorem eraseMix3_nh (s : ℕ) (h5 : 5 ≤ s) (A B : List ΓH)
    (hA : ∀ z ∈ A, z = hw ∨ z = ho) (hB : ∀ z ∈ B, z = hw ∨ z = ho)
    (a : ΓH) (ha : a = hw ∨ a = ho) (L : List ΓH) (R : List ΓH) :
    NoHalt moveBlk ⟨s, A ++ (ho :: (B ++ (hx :: L))), a, R⟩ (A.length + B.length + 2) := by
  have hmem : ∀ z ∈ (A ++ ho :: B), z = hw ∨ z = ho := by
    intro z hz'
    rcases List.mem_append.mp hz' with h | h
    · exact hA z h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact hB z h
  have h := eraseMix_nh s h5 (A ++ ho :: B) hmem a ha L R
  have hc : (⟨s, (A ++ ho :: B) ++ (hx :: L), a, R⟩ : Cfg ℕ ΓH)
      = ⟨s, A ++ (ho :: (B ++ (hx :: L))), a, R⟩ := by
    simp
  have hlen : (A ++ ho :: B).length + 1 = A.length + B.length + 2 := by
    simp only [List.length_append, List.length_cons]; omega
  exact (h.mono (le_of_eq hlen.symm)).congr hc

/-- `writeHW` 段（状态 `s+2k, …, s` 都 `≥ 5`）。 -/
theorem writeHW_nh (s : ℕ) (h5 : 5 ≤ s) (k : ℕ) (L : List ΓH) (R : List ΓH) :
    NoHalt moveBlk ⟨s + 2 * k, L, hz, List.replicate k hz ++ R⟩ k := by
  cases k with
  | zero => exact NoHalt.zero _ _
  | succ j =>
    have hr : moveBlk.run 1 ⟨s + 2 * (j + 1), L, hz, List.replicate (j + 1) hz ++ R⟩
        = ⟨s + 2 * j, hw :: L, hz, List.replicate j hz ++ R⟩ := by
      rw [moveBlk_run_one, List.replicate_succ]
      exact step_R (s + 2 * (j + 1)) (s + 2 * (j + 1) - 2) (by omega) hz hw L hz _
        (dst_hz (s + 2 * (j + 1)) (by omega))
    exact ((nh_step (q := s + 2 * (j + 1)) (by omega) L hz _).add hr
      (writeHW_nh s h5 j (hw :: L) R)).mono (by omega)

/-- `step_L` 的 `run 1` 版（带上 `rep (j+1) hs` 的拆分）。 -/
theorem step_L_hs_run (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (j : ℕ)
    (L₀ R : List ΓH) (hδ : mvδ q x = (q', x', Dir.left)) :
    moveBlk.run 1 ⟨q, List.replicate (j + 1) hs ++ L₀, x, R⟩
      = ⟨q', List.replicate j hs ++ L₀, hs, x' :: R⟩ := by
  rw [moveBlk_run_one, List.replicate_succ, List.cons_append]
  exact step_L q q' hq x x' hs (List.replicate j hs ++ L₀) R hδ

/-- `step_L` 的 `run 1` 版（带上 `rep (j+1) hw` 的拆分，写入 `hz`）。 -/
theorem step_L_hw_run (q q' : ℕ) (hq : q ≠ 0) (x x' : ΓH) (j : ℕ)
    (L₀ R : List ΓH) (hδ : mvδ q x = (q', x', Dir.left)) :
    moveBlk.run 1 ⟨q, List.replicate (j + 1) hw ++ L₀, x, R⟩
      = ⟨q', List.replicate j hw ++ L₀, hw, x' :: R⟩ := by
  rw [moveBlk_run_one, List.replicate_succ, List.cons_append]
  exact step_L q q' hq x x' hw (List.replicate j hw ++ L₀) R hδ

/-- `step_R_hz` 的 `run 1` 版（右带上多两个 `hz`，状态降 2）。 -/
theorem step_R_hz2_run (s j : ℕ) (x x' : ΓH) (L : List ΓH) (R : List ΓH)
    (hδ : mvδ (s + 2) x = (s, x', Dir.right)) :
    moveBlk.run 1 ⟨s + 2, L, x, List.replicate j hz ++ (hz :: (hz :: R))⟩
      = ⟨s, x' :: L, hz, List.replicate (j + 1) hz ++ R⟩ := by
  rw [moveBlk_run_one, rep_cons j hz (hz :: R), rep_cons (j + 1) hz R]
  exact step_R_hz (s + 2) s (by omega) x x' L (j + 1) R hδ

/-- **`moveBlk_noHalt`**：`moveBlk` 跑满 `moveBlkSteps` 步之前一步都没进停机态。 -/
theorem moveBlk_noHalt (p q m g : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g)
    (L0 T : List ΓH) :
    ∃ N, moveBlk.run N (⟨1, L0, hw, List.replicate (p - 1) hw ++ (hx :: hw :: List.replicate (q - 1) hw ++ (ho :: hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))⟩ : Cfg ℕ ΓH)
        = (⟨0, List.replicate (p + g) hw ++ L0, hz, List.replicate (q + m + 2) hz ++ (ho :: T)⟩ : Cfg ℕ ΓH) ∧
      NoHalt moveBlk (⟨1, L0, hw, List.replicate (p - 1) hw ++ (hx :: hw :: List.replicate (q - 1) hw ++ (ho :: hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))⟩ : Cfg ℕ ΓH) N := by
  have p1 := walkHW_nh 1 (by decide) d1_hw (p - 1) L0 hx (hw :: List.replicate (q - 1) hw ++ (ho :: hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))
  have r1 := walkHW 1 (by decide) d1_hw (p - 1) L0 hx (hw :: List.replicate (q - 1) hw ++ (ho :: hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))
  have p2 := nh_step (q := 1) (by decide) (List.replicate (p - 1 + 1) hw ++ L0) hx (hw :: List.replicate (q - 1) hw ++ (ho :: hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))
  have r2 := step_R 1 2 (by decide) hx hx (List.replicate (p - 1 + 1) hw ++ L0) hw (List.replicate (q - 1) hw ++ (ho :: hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T)))) (d1_other hx (by decide))
  have p3 := walkHW_nh 2 (by decide) d2_hw (q - 1) (hx :: (List.replicate (p - 1 + 1) hw ++ L0)) ho (hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T)))
  have r3 := walkHW 2 (by decide) d2_hw (q - 1) (hx :: (List.replicate (p - 1 + 1) hw ++ L0)) ho (hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T)))
  have p4 := nh_step (q := 2) (by decide) (List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0)) ho (hw :: List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T)))
  have r4 := step_R 2 3 (by decide) ho ho (List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0)) hw (List.replicate (m - 1) hw ++ (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))) (d2_other ho (by decide))
  have p5 := walkHW_nh 3 (by decide) d3_hw (m - 1) (ho :: (List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) ho (hw :: List.replicate (g - 1) hw ++ (ho :: T))
  have r5 := walkHW 3 (by decide) d3_hw (m - 1) (ho :: (List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) ho (hw :: List.replicate (g - 1) hw ++ (ho :: T))
  have p6 := nh_step (q := 3) (by decide) (List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) ho (hw :: List.replicate (g - 1) hw ++ (ho :: T))
  have r6 := step_R 3 4 (by decide) ho ho (List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) hw (List.replicate (g - 1) hw ++ (ho :: T)) (d3_other ho (by decide))
  have p7 := markHW_nh (g - 1) (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) ho T
  have r7 := markHW (g - 1) (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) ho T
  have p8 := nh_step (q := 4) (by decide) (List.replicate (g - 1 + 1) hs ++ (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0)))) ho T
  have r8 := step_L_hs_run 4 5 (by decide) ho ho (g - 1) (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) T (d4_other ho (by decide))
  have p9 := eraseHS_nh 5 (by decide) (g - 1) (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) (ho :: T)
  have r9 := eraseHS 5 (by decide) (g - 1) (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) (ho :: T)
  have p10 := nh_step (q := 5 + 2 * (g - 1)) (by omega) (ho :: List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) hs (List.replicate (g - 1) hz ++ (ho :: T))
  have r10 := step_L (5 + 2 * (g - 1)) (5 + 2 * (g - 1) + 2) (by omega) hs hz ho (List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) (List.replicate (g - 1) hz ++ (ho :: T))
    (dst_hs (5 + 2 * (g - 1)) (by omega))
  have p11 := nh_step (q := 5 + 2 * (g - 1) + 2) (by omega) (List.replicate (m - 1 + 1) hw ++ (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0))) ho (hz :: (List.replicate (g - 1) hz ++ (ho :: T)))
  have r11 := step_L_hw_run (5 + 2 * (g - 1) + 2) (5 + 2 * (g - 1) + 2) (by omega) ho hz
    (m - 1) (ho :: List.replicate (q - 1 + 1) hw ++ (hx :: List.replicate (p - 1 + 1) hw ++ L0)) (hz :: (List.replicate (g - 1) hz ++ (ho :: T))) (dst_ho (5 + 2 * (g - 1) + 2) (by omega))
  have p12 := eraseMix3_nh (5 + 2 * (g - 1) + 2) (by omega)
    (List.replicate (m - 1) hw) (List.replicate (q - 1 + 1) hw)
    (fun z hz' => by rw [List.mem_replicate] at hz'; obtain ⟨-, rfl⟩ := hz'; exact Or.inl rfl)
    (fun z hz' => by rw [List.mem_replicate] at hz'; obtain ⟨-, rfl⟩ := hz'; exact Or.inl rfl)
    hw (Or.inl rfl) (List.replicate (p - 1 + 1) hw ++ L0) (hz :: (hz :: (List.replicate (g - 1) hz ++ (ho :: T))))
  have r12 := eraseMix3 (5 + 2 * (g - 1) + 2) (by omega)
    (List.replicate (m - 1) hw) (List.replicate (q - 1 + 1) hw)
    (fun z hz' => by rw [List.mem_replicate] at hz'; obtain ⟨-, rfl⟩ := hz'; exact Or.inl rfl)
    (fun z hz' => by rw [List.mem_replicate] at hz'; obtain ⟨-, rfl⟩ := hz'; exact Or.inl rfl)
    hw (Or.inl rfl) (List.replicate (p - 1 + 1) hw ++ L0) (hz :: (hz :: (List.replicate (g - 1) hz ++ (ho :: T))))
  have p13 := nh_step (q := 5 + 2 * (g - 1) + 2) (by omega) (List.replicate (p - 1 + 1) hw ++ L0) hx (List.replicate ((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) hz ++ (hz :: (hz :: (List.replicate (g - 1) hz ++ (ho :: T)))))
  have r13 := step_R_hz2_run (5 + 2 * (g - 1)) ((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) hx hw (List.replicate (p - 1 + 1) hw ++ L0) (List.replicate (g - 1) hz ++ (ho :: T))
    (by
      have h := dst_hx (5 + 2 * (g - 1) + 2) (by omega)
      rw [show 5 + 2 * (g - 1) + 2 - 2 = 5 + 2 * (g - 1) from by omega] at h
      exact h)
  -- ⑭ 写 `g-1` 格 `hw`（状态降到 `5`）：先把两块 `hz` 换序（同一条带子的两种写法）
  have hswap := rep_hz_comm (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) (g - 1) (ho :: T)
  -- `hswap` 是 `List` 等式，`NoHalt.congr` 要的是 `Cfg` 等式：用 `congrArg` 只换带子这一格
  have p14 := (writeHW_nh 5 (by decide) (g - 1) (hw :: (List.replicate (p - 1 + 1) hw ++ L0))
    (List.replicate (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) hz ++ (ho :: T))).congr
    (congrArg (fun rr : List ΓH =>
      (⟨5 + 2 * (g - 1), hw :: (List.replicate (p - 1 + 1) hw ++ L0), hz, rr⟩ : Cfg ℕ ΓH)) hswap.symm)
  have r14 : moveBlk.run (g - 1)
      (⟨5 + 2 * (g - 1), hw :: (List.replicate (p - 1 + 1) hw ++ L0), hz,
        List.replicate (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) hz
          ++ (List.replicate (g - 1) hz ++ (ho :: T))⟩ : Cfg ℕ ΓH)
      = (⟨5, List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0)), hz,
        List.replicate (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) hz ++ (ho :: T)⟩ : Cfg ℕ ΓH) := by
    rw [hswap]
    exact writeHW 5 (by decide) (g - 1) (hw :: (List.replicate (p - 1 + 1) hw ++ L0))
      (List.replicate (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) hz ++ (ho :: T))
  have p15 := nh_step (q := 5) (by decide) (List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0))) hz (List.replicate (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) hz ++ (ho :: T))
  have r15 := step_S 5 0 (by decide) hz hz (List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0)))
    (List.replicate (((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2) + 1) hz ++ (ho :: T)) dst_hz5
  obtain ⟨h1, e1⟩ := p1.chain r1 p2 r2
  obtain ⟨h2, e2⟩ := h1.chain e1 p3 r3
  obtain ⟨h3, e3⟩ := h2.chain e2 p4 r4
  obtain ⟨h4, e4⟩ := h3.chain e3 p5 r5
  obtain ⟨h5, e5⟩ := h4.chain e4 p6 r6
  obtain ⟨h6, e6⟩ := h5.chain e5 p7 r7
  obtain ⟨h7, e7⟩ := h6.chain e6 p8 r8
  obtain ⟨h8, e8⟩ := h7.chain e7 p9 r9
  obtain ⟨h9, e9⟩ := h8.chain e8 p10 r10
  obtain ⟨h10, e10⟩ := h9.chain e9 p11 r11
  obtain ⟨h11, e11⟩ := h10.chain e10 p12 r12
  obtain ⟨h12, e12⟩ := h11.chain e11 p13 r13
  obtain ⟨h13, e13⟩ := h12.chain e12 p14 r14
  obtain ⟨h14, e14⟩ := h13.chain e13 p15 r15
  refine ⟨_, ?_, h14⟩
  refine e14.trans ?_
  show (⟨0, List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0)), hz,
      List.replicate ((List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2 + 1) hz
        ++ (ho :: T)⟩ : Cfg ℕ ΓH)
    = (⟨0, List.replicate (p + g) hw ++ L0, hz,
      List.replicate (q + m + 2) hz ++ (ho :: T)⟩ : Cfg ℕ ΓH)
  have hx1 : List.replicate (g - 1) hw ++ (hw :: (List.replicate (p - 1 + 1) hw ++ L0))
      = List.replicate (p + g) hw ++ L0 := by
    show List.replicate (g - 1) hw
        ++ (List.replicate 1 hw ++ (List.replicate (p - 1 + 1) hw ++ L0))
      = List.replicate (p + g) hw ++ L0
    rw [← List.append_assoc, ← List.replicate_add, ← List.append_assoc, ← List.replicate_add]
    congr 1
    have h1 : g - 1 + 1 = g := Nat.sub_add_cancel hg
    have h2 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    rw [h1, h2, Nat.add_comm g p]
  have hx2 : List.replicate ((List.replicate (m - 1) hw).length
        + (List.replicate (q - 1 + 1) hw).length + 2 + 1) hz ++ (ho :: T)
      = List.replicate (q + m + 2) hz ++ (ho :: T) := by
    rw [show (List.replicate (m - 1) hw).length + (List.replicate (q - 1 + 1) hw).length + 2 + 1
        = q + m + 2 from by
      simp only [List.length_replicate]
      omega]
  rw [hx1, hx2]

end MoveBlkH

end PvsNP
