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

theorem init_nh (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : List ΓH) :
    NoHalt mulTape (entry a b T) (2 * a + 10) := by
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
  obtain ⟨s6, _⟩ := s5.chain e5 h6 (init_s6 a b T)
  exact s6.mono (by omega)

end MulOnTapeH
end PvsNP
