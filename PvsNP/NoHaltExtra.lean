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

end MulOnTapeH
end PvsNP
