import PvsNP.RearmCountLoop

/-!
# 整环一台机（`RearmLoopFull`）：`cntTrip ▸ 交棒 ▸ rearm ▸ 回边` 连跑 `q''` 圈

`cntTrip_nh`（`cntTrip_run` 的不停机伴生）、`rearmLoopFull_run`（`cntRearmTM` 连跑
`q''` 圈 + 收尾，出口 `stateIn`）。只新增，不动已绿件。零 sorry。
-/

set_option autoImplicit false

namespace PvsNP
namespace RearmLoopFull

open PvsNP.HeadTM3
open PvsNP.RearmH
open PvsNP.RearmCount
open PvsNP.RearmLoop
open PvsNP.RearmCountLoop
open PvsNP.RoundMachine
open PvsNP.PrepSeqH
open PvsNP.RoundDrv

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 0. 抬一层：`CS` / `RS` 配置进 `CS ⊕ RS` -/

/-- 往返半边的配置抬进闭环机（`Sum.inl`）。 -/
def cLift (c : Cfg CS ΓH) : Cfg (CS ⊕ RS) ΓH :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 重排半边的配置抬进闭环机（`Sum.inr`）。 -/
def rLift (c : Cfg RS ΓH) : Cfg (CS ⊕ RS) ΓH :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

theorem cntRearm_not_halted_inl (w : ΓH) (q : CS) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ (cntRearmTM w).halted ⟨Sum.inl q, L, g, R⟩ := by
  intro h
  rcases h with h | h <;> cases h

theorem cntRearm_not_halted_inr (w : ΓH) (q : RS) (L : List ΓH) (g : ΓH) (R : List ΓH)
    (hq : q ≠ RS.bad) :
    ¬ (cntRearmTM w).halted ⟨Sum.inr q, L, g, R⟩ := by
  intro h
  rcases h with h | h
  · exact hq (Sum.inr.inj h)
  · exact hq (Sum.inr.inj h)

/-- **交接那一步**（带读头逐字转手）：`Sum.inl CS.done ↦ Sum.inr RS.arm`，原地。 -/
theorem cntRearm_step_hand (w : ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (cntRearmTM w).step ⟨Sum.inl CS.done, L, g, R⟩ = ⟨Sum.inr RS.arm, L, g, R⟩ := by
  unfold TM.step
  rw [if_neg (cntRearm_not_halted_inl w _ _ _ _), cntRearm_δ_hand]
  rfl

/-- **回边那一步**：`Sum.inr RS.halt ↦ Sum.inl CS.arm`，原地（`halt ≠ bad`）。 -/
theorem cntRearm_step_back (w : ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (cntRearmTM w).step ⟨Sum.inr RS.halt, L, g, R⟩ = ⟨Sum.inl CS.arm, L, g, R⟩ := by
  unfold TM.step
  rw [if_neg (cntRearm_not_halted_inr w _ _ _ _ (by intro h; cases h)), cntRearm_δ_back]
  rfl

/-- 往返半边的单步同步（`q ≠ done`：`Sum.inl` 半边就是 `cδ` 抬一层）。 -/
theorem cLift_step (w : ΓH) (c : Cfg CS ΓH) (hne : c.state ≠ CS.done) :
    (cntRearmTM w).step (cLift c) = cLift (cntTripTM.step c) := by
  obtain ⟨s, l, g, r⟩ := c
  simp only [cLift]
  have hne' : s ≠ CS.done := hne
  have hnh : ¬ (cntRearmTM w).halted ⟨Sum.inl s, l, g, r⟩ := cntRearm_not_halted_inl w s l g r
  unfold TM.step
  rw [if_neg hnh]
  by_cases hb : s = CS.bad
  · have h2h : cntTripTM.halted ⟨s, l, g, r⟩ := Or.inr hb
    rw [if_pos h2h]
    rw [show (cntRearmTM w).δ (Sum.inl s) g = (Sum.inl CS.bad, g, Dir.stay) from by
      rw [cntRearm_δ_inl w s g hne']
      simp only [hb, cδ]]
    simp [TM.move, hb]
  · have h2h : ¬ cntTripTM.halted ⟨s, l, g, r⟩ := fun h => h.elim hne' hb
    rw [if_neg h2h]
    rw [show (cntRearmTM w).δ (Sum.inl s) g
        = (match cδ s g with | (q', a', dd) => (Sum.inl q', a', dd)) from
      cntRearm_δ_inl w s g hne']
    rw [show cntTripTM.δ s g = cδ s g from rfl]
    rcases hcd : cδ s g with ⟨q', a', dd⟩
    cases dd with
    | stay => rfl
    | left =>
      cases l with
      | nil => rfl
      | cons b l' => rfl
    | right =>
      cases r with
      | nil => rfl
      | cons b r' => rfl

/-- 重排半边的单步同步（`q ≠ halt`：`Sum.inr` 半边就是 `rδ w` 抬一层）。 -/
theorem rLift_step (w : ΓH) (c : Cfg RS ΓH) (hne : c.state ≠ RS.halt) :
    (cntRearmTM w).step (rLift c) = rLift ((rearmTM w).step c) := by
  obtain ⟨s, l, g, r⟩ := c
  simp only [rLift]
  have hne' : s ≠ RS.halt := hne
  unfold TM.step
  by_cases hb : s = RS.bad
  · have hL : (cntRearmTM w).halted ⟨Sum.inr s, l, g, r⟩ := by
      show Sum.inr s = Sum.inr RS.bad ∨ Sum.inr s = Sum.inr RS.bad
      exact Or.inl (by rw [hb])
    have hR : (rearmTM w).halted ⟨s, l, g, r⟩ := Or.inr hb
    rw [if_pos hL, if_pos hR]
  · have hL : ¬ (cntRearmTM w).halted ⟨Sum.inr s, l, g, r⟩ :=
      cntRearm_not_halted_inr w s l g r hb
    have hR : ¬ (rearmTM w).halted ⟨s, l, g, r⟩ := fun h => h.elim hne' hb
    rw [if_neg hL, if_neg hR]
    rw [show (cntRearmTM w).δ (Sum.inr s) g
        = (match rδ w s g with | (q', a', dd) => (Sum.inr q', a', dd)) from
      cntRearm_δ_inr w s g hne']
    rw [show (rearmTM w).δ s g = rδ w s g from rfl]
    rcases hcd : rδ w s g with ⟨q', a', dd⟩
    cases dd with
    | stay => rfl
    | left =>
      cases l with
      | nil => rfl
      | cons b l' => rfl
    | right =>
      cases r with
      | nil => rfl
      | cons b r' => rfl

/-- **往返段同步**：`cntTripTM` 跑 `n` 步（途中不落 `done`）⇒ 闭环机同样 `n` 步。 -/
theorem cLift_run (w : ΓH) (c : Cfg CS ΓH) :
    ∀ n, (∀ i < n, (cntTripTM.run i c).state ≠ CS.done) →
      (cntRearmTM w).run n (cLift c) = cLift (cntTripTM.run n c) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [runOne, ih (fun i hi => h i (by omega)),
      cLift_step w _ (h k (by omega)), runOne]

/-- **重排段同步**：`rearmTM w` 跑 `n` 步（途中不落 `halt`）⇒ 闭环机同样 `n` 步。 -/
theorem rLift_run (w : ΓH) (c : Cfg RS ΓH) :
    ∀ n, (∀ i < n, ((rearmTM w).run i c).state ≠ RS.halt) →
      (cntRearmTM w).run n (rLift c) = rLift ((rearmTM w).run n c) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [runOne, ih (fun i hi => h i (by omega)),
      rLift_step w _ (h k (by omega)), runOne]

/-! ## 1. 一程重排的带形版（比 `rearmerTM` 少「回臂」那一步） -/

/-- `rearmTM hw` 一程（`2j+2q'+9` 步）：`rearmTape j q' c ↦ rearmTape (j+1) q' (c-1)`，
落在 `RS.halt`（**不**回臂）。 -/
theorem rearm_pass_tape_hw (j q' c : ℕ) (hc : 1 ≤ c) (R : List ΓH) :
    (rearmTM hw).run (2*j + 2*q' + 9) ⟨RS.arm, rearmTape j q' c, hs, R⟩
      = ⟨RS.halt, rearmTape (j+1) q' (c-1), hs, R⟩ := by
  rw [rearmTape_eq j q' c,
    PvsNP.RearmH.rearmTM_run hw (Or.inl rfl) j q' (List.replicate c hz) R]
  have hl : hz :: (List.replicate j hw ++ hw :: List.replicate (q'+1) ho
      ++ List.replicate c hz) = rearmTape (j+1) q' (c-1) := by
    rw [rearmTape, show c - 1 + 1 = c from by omega]
    congr 1
    simp only [List.append_assoc, List.cons_append, List.replicate_succ]
    exact rep_cons_swap j hw _
  rw [hl]

/-- `rearmTM hz` 一程（收尾那趟）：`rearmTape j q' c ↦ stateIn c q' j`。 -/
theorem rearm_pass_tape_hz (j q' c : ℕ) (R : List ΓH) :
    (rearmTM hz).run (2*j + 2*q' + 9) ⟨RS.arm, rearmTape j q' c, hs, R⟩
      = ⟨RS.halt, stateIn c q' j, hs, R⟩ := by
  rw [rearmTape_eq j q' c,
    PvsNP.RearmH.rearmTM_run hz (Or.inr rfl) j q' (List.replicate c hz) R, stateIn_nf]
  simp only [List.append_assoc, List.cons_append]

/-! ## 2. ① `cntTrip_nh`：一趟往返沿途不停机 -/

/-- `cfC q L t` 不停机（`q` 不是 `done`/`bad`）。 -/
theorem not_halted_cfC (q : CS) (hq1 : q ≠ CS.done) (hq2 : q ≠ CS.bad)
    (L t : List ΓH) : ¬ cntTripTM.halted (cfC q L t) := by
  cases t with
  | nil =>
    show ¬ (q = CS.done ∨ q = CS.bad)
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h
  | cons a t' =>
    show ¬ (q = CS.done ∨ q = CS.bad)
    rintro (h | h)
    · exact hq1 h
    · exact hq2 h

/-- **最后一段（`back` 左行回墙）沿途不停机**：`|A|+2` 步里状态一直是 `back`
（第 `|A|+2` 步才落 `done`，那一格落在 `NoHaltG` 的范围外）。 -/
theorem backWalk_nh : ∀ (A : List ΓH), hs ∉ A → ∀ (a0 : ΓH), a0 ≠ hs →
    ∀ (L t : List ΓH),
      NoHaltG cntTripTM (cfC CS.back (A ++ hs :: L) (a0 :: t)) (A.length + 2) := by
  intro A
  induction A with
  | nil =>
    intro hA a0 ha0 L t
    have e1 : cntTripTM.run 1 (cfC CS.back ([] ++ hs :: L) (a0 :: t))
        = cfC CS.back L (hs :: a0 :: t) := by
      rw [List.nil_append]
      exact s_back_other a0 ha0 hs L t
    have n1 : NoHaltG cntTripTM (cfC CS.back ([] ++ hs :: L) (a0 :: t)) 1 :=
      noHaltG_one _ (not_halted_cfC CS.back (by decide) (by decide) _ _)
    have n2 : NoHaltG cntTripTM (cfC CS.back L (hs :: a0 :: t)) 1 :=
      noHaltG_one _ (not_halted_cfC CS.back (by decide) (by decide) _ _)
    have hsum := n1.add e1 n2
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl]
    exact hsum
  | cons b A' ih =>
    intro hA a0 ha0 L t
    have hb : b ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    have e1 : cntTripTM.run 1 (cfC CS.back ((b :: A') ++ hs :: L) (a0 :: t))
        = cfC CS.back (A' ++ hs :: L) (b :: a0 :: t) := by
      rw [List.cons_append]
      exact s_back_other a0 ha0 b (A' ++ hs :: L) t
    have n1 : NoHaltG cntTripTM (cfC CS.back ((b :: A') ++ hs :: L) (a0 :: t)) 1 :=
      noHaltG_one _ (not_halted_cfC CS.back (by decide) (by decide) _ _)
    have h2 := ih hA' b hb L (a0 :: t)
    have hsum := n1.add e1 h2
    rw [show (b :: A').length + 2 = 1 + (A'.length + 2) from by
      rw [List.length_cons]; omega]
    exact hsum

/-- **① 不停机伴生**：与 `cntTrip_run` 同一假设、同一趟（`2*(|cells|+W+g'+m)+10` 步），
逐段拼出 `NoHaltG`。

十二段就是 `cntTrip_run` 里的原样等式：前十一段的终点
（`scan / b1 / b2 / b3 / b3w / bk / back`）都不是停机态，故
`noHaltG_of_run_not_halted` 免费给出每段的 `NoHaltG`；
末段（`back` 回墙，终点 `done`）用 `backWalk_nh`。 -/
theorem cntTrip_nh (W g' m k : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1m : 1 ≤ m) :
    NoHaltG cntTripTM
      ⟨CS.arm, L, hs, cells ++ hm :: (pRegionC W g' m k d ++ hz :: rest)⟩
      (2*(cells.length + W + g' + m) + 10) := by
  rw [reg_bridge W g' m k d rest]
  have hm1 := rep_eq_succ m hj h1m
  have h1 : cntTripTM.run 1
      ⟨CS.arm, L, hs, cells ++ hm :: r1 W g' m k d rest⟩
      = cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' m k d rest) := by
    rw [show (⟨CS.arm, L, hs, cells ++ hm :: r1 W g' m k d rest⟩ : Cfg CS ΓH)
        = cfC CS.arm L (hs :: (cells ++ hm :: r1 W g' m k d rest)) from rfl]
    exact s_arm L _
  have h2 : cntTripTM.run cells.length
      (cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' m k d rest))
      = cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' m k d rest) :=
    walkScan cells hmc (hs :: L) (r1 W g' m k d rest)
  have h3 : cntTripTM.run 1
      (cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' m k d rest))
      = cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' m k d rest) :=
    s_scan_hm (cells.reverse ++ hs :: L) _
  have h4 : cntTripTM.run W
      (cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' m k d rest))
      = cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
          (ho :: r2 g' m k d rest) :=
    repHW CS.b1 (fun L' r => s_b1_hw L' r) W _ ho _ (by decide)
  have h5 : cntTripTM.run 1
      (cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
        (ho :: r2 g' m k d rest))
      = cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
          (r2 g' m k d rest) :=
    s_b1_ho (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))) _
  have h6 : cntTripTM.run g'
      (cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
        (r2 g' m k d rest))
      = cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
          (ho :: r3 m k d rest) :=
    repHW CS.b2 (fun L' r => s_b2_hw L' r) g' _ ho _ (by decide)
  have h7 : cntTripTM.run 1
      (cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
        (ho :: r3 m k d rest))
      = cfC CS.b3 (ho :: (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))))
          (r3 m k d rest) :=
    s_b2_ho (List.replicate g' hw
      ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))) _
  have h8 : cntTripTM.run 1
      (cfC CS.b3 (L7 g' W cells L) (r3 m k d rest))
      = cfC CS.b3w (hj :: L7 g' W cells L)
          (List.replicate (m-1) hj ++ (List.replicate k hw ++ (ho :: uR d rest))) := by
    simp only [r3]
    rw [hm1, List.cons_append]
    exact s_b3_hj (L7 g' W cells L) _
  have h9 : cntTripTM.run (m-1)
      (cfC CS.b3w (hj :: L7 g' W cells L)
        (List.replicate (m-1) hj ++ (List.replicate k hw ++ (ho :: uR d rest))))
      = cfC CS.b3w (List.replicate (m-1) hj ++ (hj :: L7 g' W cells L))
          (List.replicate k hw ++ (ho :: uR d rest)) := by
    rcases k with _ | k'
    · exact repHJ (m-1) (hj :: L7 g' W cells L) ho (uR d rest) (by decide)
    · rw [List.replicate_succ]
      exact repHJ (m-1) (hj :: L7 g' W cells L) hw (List.replicate k' hw ++ (ho :: uR d rest))
        (by decide)
  have h10 : cntTripTM.run 1
      (cfC CS.b3w (List.replicate (m-1) hj ++ (hj :: L7 g' W cells L))
        (List.replicate k hw ++ (ho :: uR d rest)))
      = cfC CS.bk (List.replicate (m-1) hj ++ L7 g' W cells L)
          (hj :: (List.replicate k hw ++ (ho :: uR d rest))) := by
    rcases k with _ | k'
    · rw [rep_cons_swap (m-1) hj (L7 g' W cells L)]
      exact s_b3w_ho hj (List.replicate (m-1) hj ++ L7 g' W cells L) (uR d rest)
    · rw [rep_cons_swap (m-1) hj (L7 g' W cells L), List.replicate_succ]
      exact s_b3w_hw hj (List.replicate (m-1) hj ++ L7 g' W cells L)
        (List.replicate k' hw ++ (ho :: uR d rest))
  have h11 : cntTripTM.run 1
      (cfC CS.bk (List.replicate (m-1) hj ++ L7 g' W cells L)
        (hj :: (List.replicate k hw ++ (ho :: uR d rest))))
      = cfC CS.back (List.replicate (m-1) hj ++ L7 g' W cells L)
          (hw :: (List.replicate k hw ++ (ho :: uR d rest))) :=
    s_bk_hj _ _
  have hA_sub : hs ∉ (List.replicate (m-1) hj ++ Apre g' W cells) := by
    have hs_ho : (hs : ΓH) ≠ ho := by decide
    have hs_hj : (hs : ΓH) ≠ hj := by decide
    simp [Apre, hsc, hs_ho, hs_hj, hs_ne_hm]
  have hAL : List.replicate (m-1) hj ++ L7 g' W cells L
      = (List.replicate (m-1) hj ++ Apre g' W cells) ++ (hs :: L) := by
    simp [L7, Apre, List.append_assoc]
  have hlenA : (List.replicate (m-1) hj ++ Apre g' W cells).length
      = (m-1) + 1 + g' + 1 + W + 1 + cells.length := by
    simp [Apre, List.length_append, List.length_replicate]
    omega
  -- 每段的 `NoHaltG`（终点不是停机态 ⇒ 免费）
  have n1 : NoHaltG cntTripTM
      ⟨CS.arm, L, hs, cells ++ hm :: r1 W g' m k d rest⟩ 1 :=
    noHaltG_of_run_not_halted cntTripTM h1
      (not_halted_cfC CS.scan (by decide) (by decide) _ _)
  have n2 : NoHaltG cntTripTM
      (cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' m k d rest)) cells.length :=
    noHaltG_of_run_not_halted cntTripTM h2
      (not_halted_cfC CS.scan (by decide) (by decide) _ _)
  have n3 : NoHaltG cntTripTM
      (cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' m k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM h3
      (not_halted_cfC CS.b1 (by decide) (by decide) _ _)
  have n4 : NoHaltG cntTripTM
      (cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' m k d rest)) W :=
    noHaltG_of_run_not_halted cntTripTM h4
      (not_halted_cfC CS.b1 (by decide) (by decide) _ _)
  have n5 : NoHaltG cntTripTM
      (cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
        (ho :: r2 g' m k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM h5
      (not_halted_cfC CS.b2 (by decide) (by decide) _ _)
  have n6 : NoHaltG cntTripTM
      (cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
        (r2 g' m k d rest)) g' :=
    noHaltG_of_run_not_halted cntTripTM h6
      (not_halted_cfC CS.b2 (by decide) (by decide) _ _)
  have n7 : NoHaltG cntTripTM
      (cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
        (ho :: r3 m k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM h7
      (not_halted_cfC CS.b3 (by decide) (by decide) _ _)
  have n8 : NoHaltG cntTripTM
      (cfC CS.b3 (L7 g' W cells L) (r3 m k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM h8
      (not_halted_cfC CS.b3w (by decide) (by decide) _ _)
  have n9 : NoHaltG cntTripTM
      (cfC CS.b3w (hj :: L7 g' W cells L)
        (List.replicate (m-1) hj ++ (List.replicate k hw ++ (ho :: uR d rest)))) (m-1) :=
    noHaltG_of_run_not_halted cntTripTM h9
      (not_halted_cfC CS.b3w (by decide) (by decide) _ _)
  have n10 : NoHaltG cntTripTM
      (cfC CS.b3w (List.replicate (m-1) hj ++ (hj :: L7 g' W cells L))
        (List.replicate k hw ++ (ho :: uR d rest))) 1 :=
    noHaltG_of_run_not_halted cntTripTM h10
      (not_halted_cfC CS.bk (by decide) (by decide) _ _)
  have n11 : NoHaltG cntTripTM
      (cfC CS.bk (List.replicate (m-1) hj ++ L7 g' W cells L)
        (hj :: (List.replicate k hw ++ (ho :: uR d rest)))) 1 :=
    noHaltG_of_run_not_halted cntTripTM h11
      (not_halted_cfC CS.back (by decide) (by decide) _ _)
  have n12 : NoHaltG cntTripTM
      (cfC CS.back (List.replicate (m-1) hj ++ L7 g' W cells L)
        (hw :: (List.replicate k hw ++ (ho :: uR d rest))))
      ((List.replicate (m-1) hj ++ Apre g' W cells).length + 2) := by
    rw [hAL]
    exact backWalk_nh _ hA_sub hw (by decide) L _
  have s1 := NoHaltG.chain n1 h1 n2 h2
  have s2 := NoHaltG.chain s1.1 s1.2 n3 h3
  have s3 := NoHaltG.chain s2.1 s2.2 n4 h4
  have s4 := NoHaltG.chain s3.1 s3.2 n5 h5
  have s5 := NoHaltG.chain s4.1 s4.2 n6 h6
  have s6 := NoHaltG.chain s5.1 s5.2 n7 h7
  have s7 := NoHaltG.chain s6.1 s6.2 n8 h8
  have s8 := NoHaltG.chain s7.1 s7.2 n9 h9
  have s9 := NoHaltG.chain s8.1 s8.2 n10 h10
  have s10 := NoHaltG.chain s9.1 s9.2 n11 h11
  have final := s10.1.add s10.2 n12
  refine NoHaltG.mono final ?_
  rw [hlenA]
  omega

/-! ## 3. ② 一圈：`cntTrip ▸ 交棒 ▸ rearm ▸ 回边`（`cntRearmTM hw` 里连成一条 `run`）

一圈四段：① `cntTrip_run` 那趟（在 `Sum.inl` 半边，靠 `cLift_run` 与 `cntTrip_nh`）、
交棒（`cntRearm_δ_hand`）、② `rearm_pass_tape_hw` 那程（在 `Sum.inr` 半边，靠 `rLift_run`
与 `rearmTM_nh`）、回边（`cntRearm_δ_back`）。两处「缝」各一格 δ，两段主体各一条 `run`。 -/

/-- **第 `i` 圈**（`i < q''`），在闭环机 `cntRearmTM hw` 里一口气跑完：
入口/出口都是 `CS.arm`，块少一格 `hj`、`rearmTape` 前进一格。 -/
theorem round_step (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (hc : q'' ≤ n + q) (i : ℕ) (hi : i < q'') :
    (cntRearmTM hw).run (2*(cells.length + W + g' + (q''-i)) + 10 + 1 + (2*i + 2*q' + 9) + 1)
      (cLift ⟨CS.arm, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i) i d ++ hz :: rest)⟩)
    = cLift ⟨CS.arm, rearmTape (i+1) q' (n + q - i - 1), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩ := by
  have h1m : 1 ≤ q'' - i := by omega
  have hiq : 1 ≤ n + q - i := by omega
  -- ① 往返（在 `Sum.inl` 半边）
  have ht := cntTrip_run W g' (q''-i) i d cells rest (rearmTape i q' (n + q - i))
    hmc hsc h1m
  have nhT := cntTrip_nh W g' (q''-i) i d cells rest (rearmTape i q' (n + q - i))
    hmc hsc h1m
  have e1 : (cntRearmTM hw).run (2*(cells.length + W + g' + (q''-i)) + 10)
      (cLift ⟨CS.arm, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i) i d ++ hz :: rest)⟩)
      = cLift ⟨CS.done, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩ :=
    (cLift_run hw _ _
      (fun j hj => (NoHaltG.not_acc_not_rej nhT j hj).1)).trans (congrArg cLift ht)
  -- 交棒
  have e2 : (cntRearmTM hw).run 1
      (cLift ⟨CS.done, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩)
      = rLift ⟨RS.arm, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩ :=
    cntRearm_step_hand hw _ hs _
  -- ② 重排一程（`rearmTM hw`，落 `RS.halt`）
  have nhR : NoHaltG (rearmTM hw)
      ⟨RS.arm, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩
      (2*i + 2*q' + 9) := by
    rw [rearmTape_eq]
    exact rearmTM_nh hw (Or.inl rfl) i q' (List.replicate (n + q - i) hz) _
  have ep := rearm_pass_tape_hw i q' (n + q - i) hiq
    (cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest))
  have e3 : (cntRearmTM hw).run (2*i + 2*q' + 9)
      (rLift ⟨RS.arm, rearmTape i q' (n + q - i), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩)
      = rLift ⟨RS.halt, rearmTape (i+1) q' (n + q - i - 1), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩ :=
    (rLift_run hw _ _ (fun j hj => (NoHaltG.not_acc_not_rej nhR j hj).1)).trans
      (congrArg rLift ep)
  -- 回边
  have e4 : (cntRearmTM hw).run 1
      (rLift ⟨RS.halt, rearmTape (i+1) q' (n + q - i - 1), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩)
      = cLift ⟨CS.arm, rearmTape (i+1) q' (n + q - i - 1), hs,
        cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩ :=
    cntRearm_step_back hw _ hs _
  rw [TM.run_add (m := 2*(cells.length + W + g' + (q''-i)) + 10 + 1 + (2*i + 2*q' + 9))
      (n := 1)]
  rw [TM.run_add (m := 2*(cells.length + W + g' + (q''-i)) + 10 + 1) (n := 2*i + 2*q' + 9),
    TM.run_add (m := 2*(cells.length + W + g' + (q''-i)) + 10) (n := 1),
    e1, e2, e3, e4]

/-- **② `ρ` 圈一口气**（从第 `i` 圈入口出发，`i + ρ = q''`）：每圈步数与圈号无关
（块里剩的 `hj` 数与已写回的 `hw` 数此消彼长），归纳成 `ρ * 每圈步数`、一次 `run_add` 一段。 -/
theorem rearmLoop_run_aux (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (hc : q'' ≤ n + q) :
    ∀ (ρ i : ℕ), i + ρ = q'' →
      (cntRearmTM hw).run (ρ * (2*(cells.length + W + g' + q'') + 2*q' + 21))
        (cLift ⟨CS.arm, rearmTape i q' (n + q - i), hs,
          cells ++ hm :: (pRegionC W g' (q''-i) i d ++ hz :: rest)⟩)
      = cLift ⟨CS.arm, rearmTape (i+ρ) q' (n + q - (i+ρ)), hs,
          cells ++ hm :: (pRegionC W g' (q''-(i+ρ)) (i+ρ) d ++ hz :: rest)⟩ := by
  intro ρ
  induction ρ with
  | zero =>
    intro i hi
    rw [show i + 0 = i from rfl, Nat.zero_mul]
    rfl
  | succ ρ ih =>
    intro i hi
    have hiq : i < q'' := by omega
    have hstep := round_step n q q' W g' q'' d cells rest hmc hsc hc i hiq
    have hstep' : (cntRearmTM hw).run (2*(cells.length + W + g' + q'') + 2*q' + 21)
        (cLift ⟨CS.arm, rearmTape i q' (n + q - i), hs,
          cells ++ hm :: (pRegionC W g' (q''-i) i d ++ hz :: rest)⟩)
        = cLift ⟨CS.arm, rearmTape (i+1) q' (n + q - i - 1), hs,
          cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩ := by
      rw [show 2*(cells.length + W + g' + q'') + 2*q' + 21
          = 2*(cells.length + W + g' + (q''-i)) + 10 + 1 + (2*i + 2*q' + 9) + 1 from by
        omega]
      exact hstep
    have hmul : (ρ + 1) * (2*(cells.length + W + g' + q'') + 2*q' + 21)
        = (2*(cells.length + W + g' + q'') + 2*q' + 21)
          + ρ * (2*(cells.length + W + g' + q'') + 2*q' + 21) := by
      rw [Nat.succ_mul]; omega
    rw [hmul, TM.run_add, hstep',
      show n + q - i - 1 = n + q - (i + 1) from by omega,
      show q'' - i - 1 = q'' - (i + 1) from by omega,
      ih (i + 1) (by omega),
      show i + 1 + ρ = i + (ρ + 1) from by omega]

/-- **② 主定理**：从第 `0` 圈入口，`q''` 圈一口气跑完，
出口 = 块空（`pRegionC W g' 0 q'' d`）、`rearmTape q'' q' (n+q-q'')`、状态 `arm`。 -/
theorem rearmLoop_run (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (hc : q'' ≤ n + q) :
    (cntRearmTM hw).run (q'' * (2*(cells.length + W + g' + q'') + 2*q' + 21))
      ⟨Sum.inl CS.arm, rearmTape 0 q' (n + q), hs,
        cells ++ hm :: (pRegionC W g' q'' 0 d ++ hz :: rest)⟩
    = ⟨Sum.inl CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  have h := rearmLoop_run_aux n q q' W g' q'' d cells rest hmc hsc hc q'' 0 (by omega)
  simpa [cLift, Nat.sub_zero, Nat.zero_add, Nat.sub_self] using h

/-! ## 4. 收尾：空块那趟 + 交棒 + 一程 `hz` ⇒ `stateIn`（参数区逐字复原） -/

/-- **空块那趟的伴生**（`m = 0`）：与 `cntTrip_empty_run` 同一趟、同一假设，
`2*(|cells|+W+g')+9` 步沿途不停机。前八段的终点是 `scan / b1 / b2 / b3 / back`。 -/
theorem cntTrip_empty_nh (W g' k : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1k : 1 ≤ k) :
    NoHaltG cntTripTM
      ⟨CS.arm, L, hs, cells ++ hm :: (pRegionC W g' 0 k d ++ hz :: rest)⟩
      (2*(cells.length + W + g') + 9) := by
  rw [reg_bridge W g' 0 k d rest]
  have hA_sub : hs ∉ (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: cells.reverse)))) := by
    have hs_ho : (hs : ΓH) ≠ ho := by decide
    have hs_hj : (hs : ΓH) ≠ hj := by decide
    simp [hsc, hs_ho, hs_hj, hs_ne_hm, hs_ne_hw, List.mem_reverse]
  have hAL : (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: (cells.reverse ++ (hs :: L))))))
      = (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ (hm :: cells.reverse))))
        ++ (hs :: L) := by
    simp [List.append_assoc]
  have e1 : cntTripTM.run 1
      ⟨CS.arm, L, hs, cells ++ hm :: r1 W g' 0 k d rest⟩
      = cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' 0 k d rest) := by
    rw [show (⟨CS.arm, L, hs, cells ++ hm :: r1 W g' 0 k d rest⟩ : Cfg CS ΓH)
        = cfC CS.arm L (hs :: (cells ++ hm :: r1 W g' 0 k d rest)) from rfl]
    exact s_arm L _
  have e2 : cntTripTM.run cells.length
      (cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' 0 k d rest))
      = cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' 0 k d rest) :=
    walkScan cells hmc (hs :: L) (r1 W g' 0 k d rest)
  have e3 : cntTripTM.run 1
      (cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' 0 k d rest))
      = cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' 0 k d rest) :=
    s_scan_hm (cells.reverse ++ hs :: L) _
  have e4 : cntTripTM.run W
      (cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' 0 k d rest))
      = cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
          (ho :: r2 g' 0 k d rest) :=
    repHW CS.b1 (fun L' r => s_b1_hw L' r) W _ ho _ (by decide)
  have e5 : cntTripTM.run 1
      (cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
        (ho :: r2 g' 0 k d rest))
      = cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
          (r2 g' 0 k d rest) :=
    s_b1_ho (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))) _
  have e6 : cntTripTM.run g'
      (cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
        (r2 g' 0 k d rest))
      = cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
          (ho :: r3 0 k d rest) :=
    repHW CS.b2 (fun L' r => s_b2_hw L' r) g' _ ho _ (by decide)
  have e7 : cntTripTM.run 1
      (cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
        (ho :: r3 0 k d rest))
      = cfC CS.b3 (L7 g' W cells L) (r3 0 k d rest) :=
    s_b2_ho (List.replicate g' hw
      ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))) _
  have e8 : cntTripTM.run 1 (cfC CS.b3 (L7 g' W cells L) (r3 0 k d rest))
      = cfC CS.back (List.replicate g' hw ++ (ho :: (List.replicate W hw
          ++ (hm :: (cells.reverse ++ (hs :: L))))))
          (ho :: hw :: (List.replicate (k-1) hw ++ (ho :: uR d rest))) := by
    rw [show r3 0 k d rest = List.replicate k hw ++ (ho :: uR d rest) from rfl,
      rep_eq_succ k hw h1k, List.cons_append,
      show L7 g' W cells L = ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw
        ++ (hm :: (cells.reverse ++ (hs :: L)))))) from rfl]
    exact s_b3_hw ho (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: (cells.reverse ++ (hs :: L)))))) _
  have k1 : NoHaltG cntTripTM
      ⟨CS.arm, L, hs, cells ++ hm :: r1 W g' 0 k d rest⟩ 1 :=
    noHaltG_of_run_not_halted cntTripTM e1
      (not_halted_cfC CS.scan (by decide) (by decide) _ _)
  have k2 : NoHaltG cntTripTM
      (cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' 0 k d rest)) cells.length :=
    noHaltG_of_run_not_halted cntTripTM e2
      (not_halted_cfC CS.scan (by decide) (by decide) _ _)
  have k3 : NoHaltG cntTripTM
      (cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' 0 k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM e3
      (not_halted_cfC CS.b1 (by decide) (by decide) _ _)
  have k4 : NoHaltG cntTripTM
      (cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' 0 k d rest)) W :=
    noHaltG_of_run_not_halted cntTripTM e4
      (not_halted_cfC CS.b1 (by decide) (by decide) _ _)
  have k5 : NoHaltG cntTripTM
      (cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
        (ho :: r2 g' 0 k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM e5
      (not_halted_cfC CS.b2 (by decide) (by decide) _ _)
  have k6 : NoHaltG cntTripTM
      (cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
        (r2 g' 0 k d rest)) g' :=
    noHaltG_of_run_not_halted cntTripTM e6
      (not_halted_cfC CS.b2 (by decide) (by decide) _ _)
  have k7 : NoHaltG cntTripTM
      (cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
        (ho :: r3 0 k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM e7
      (not_halted_cfC CS.b3 (by decide) (by decide) _ _)
  have k8 : NoHaltG cntTripTM
      (cfC CS.b3 (L7 g' W cells L) (r3 0 k d rest)) 1 :=
    noHaltG_of_run_not_halted cntTripTM e8
      (not_halted_cfC CS.back (by decide) (by decide) _ _)
  have k9 : NoHaltG cntTripTM
      (cfC CS.back (List.replicate g' hw ++ (ho :: (List.replicate W hw
          ++ (hm :: (cells.reverse ++ (hs :: L))))))
        (ho :: hw :: (List.replicate (k-1) hw ++ (ho :: uR d rest))))
      ((List.replicate g' hw ++ (ho :: (List.replicate W hw
          ++ (hm :: cells.reverse)))).length + 2) := by
    rw [hAL]
    exact backWalk_nh _ hA_sub ho (by decide) L _
  have s1 := NoHaltG.chain k1 e1 k2 e2
  have s2 := NoHaltG.chain s1.1 s1.2 k3 e3
  have s3 := NoHaltG.chain s2.1 s2.2 k4 e4
  have s4 := NoHaltG.chain s3.1 s3.2 k5 e5
  have s5 := NoHaltG.chain s4.1 s4.2 k6 e6
  have s6 := NoHaltG.chain s5.1 s5.2 k7 e7
  have s7 := NoHaltG.chain s6.1 s6.2 k8 e8
  have final := s7.1.add s7.2 k9
  have hlenA : (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: cells.reverse)))).length = g' + 1 + W + 1 + cells.length := by
    simp [List.length_append, List.length_replicate]
    omega
  refine NoHaltG.mono final ?_
  rw [hlenA]
  omega

/-- **收尾**（`cntRearmTM hz` 里一条 `run`）：`cntTrip_empty_run` 那趟（带子不动）+ 交棒 +
`rearm_pass_tape_hz` 一程，出口 `RS.halt`、左带 `stateIn (n+q-q'') q' q''`，
参数区经 `cntLoop_region_restored` 逐字复原成 `pRegion`。 -/
theorem rearmLoop_exit (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (hc : q'' ≤ n + q) :
    (cntRearmTM hz).run (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9))
      (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
    = rLift ⟨RS.halt, stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  have he := cntTrip_empty_run W g' q'' d cells rest (rearmTape q'' q' (n + q - q''))
    hmc hsc h1q
  have nhE := cntTrip_empty_nh W g' q'' d cells rest (rearmTape q'' q' (n + q - q''))
    hmc hsc h1q
  have e1 : (cntRearmTM hz).run (2*(cells.length + W + g') + 9)
      (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    (cLift_run hz _ _
      (fun j hj => (NoHaltG.not_acc_not_rej nhE j hj).1)).trans (congrArg cLift he)
  have e2 : (cntRearmTM hz).run 1
      (cLift ⟨CS.done, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = rLift ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    cntRearm_step_hand hz _ hs _
  have nhZ : NoHaltG (rearmTM hz)
      ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩
      (2*q'' + 2*q' + 9) := by
    rw [rearmTape_eq]
    exact rearmTM_nh hz (Or.inr rfl) q'' q' (List.replicate (n + q - q'') hz) _
  have ep := rearm_pass_tape_hz q'' q' (n + q - q'')
    (cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest))
  have e3 : (cntRearmTM hz).run (2*q'' + 2*q' + 9)
      (rLift ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
      = rLift ⟨RS.halt, stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ :=
    (rLift_run hz _ _
      (fun j hj => (NoHaltG.not_acc_not_rej nhZ j hj).1)).trans (congrArg rLift ep)
  rw [TM.run_add (m := 2*(cells.length + W + g') + 9 + 1) (n := 2*q'' + 2*q' + 9),
    TM.run_add (m := 2*(cells.length + W + g') + 9) (n := 1), e1, e2, e3]

/-- **② 全景**：`rearmLoop_run`（`cntRearmTM hw`，`q''` 圈）+ `rearmLoop_exit`
（`cntRearmTM hz`）串成一条：从 `rearmTape 0 q' (n+q)` 起步到 `stateIn (n+q-q'') q' q''`。

两台机只差 `δ` 里的符号：圈里的程写 `hw`（推进计数），收尾那程写 `hz`
（`stateIn` 的形状要求这样）。交接点带形逐字相接，两段 `run` 直接串。 -/
theorem rearmLoopFull_run (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (hc : q'' ≤ n + q) :
    (cntRearmTM hz).run (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9))
      ((cntRearmTM hw).run (q'' * (2*(cells.length + W + g' + q'') + 2*q' + 21))
        ⟨Sum.inl CS.arm, rearmTape 0 q' (n + q), hs,
          cells ++ hm :: (pRegionC W g' q'' 0 d ++ hz :: rest)⟩)
    = ⟨Sum.inr RS.halt, stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  rw [rearmLoop_run n q q' W g' q'' d cells rest hmc hsc hc]
  exact rearmLoop_exit n q q' W g' q'' d cells rest hmc hsc h1q hc

/-! ## 5. ③ 与 `roundFull3TM` 串成完整一圈（配方）

`RoundMachine.roundFull3TM` = `(patchSymFrom ▸ setStateFrom) ▸ resetTM`，`roundFull3_run`
给的是「`stateIn n q q'` 进、`stateOut n q q'` 出」那一条 `run`。本文件这台机接在它**后面**：

* `roundFull3_run` 的出口左带是 `stateOut n q q'`，而 `stateOut_eq_rearmTape` 说它就是
  `rearmTape 0 q' (n+q)` —— 正是 `rearmLoop_run` 的入口（逐字，不需转换）；
* `rearmLoop_run` 跑 `q''` 圈后左带是 `rearmTape q'' q' (n+q-q'')`，`rearmLoop_exit` 接着把
  它变成 `stateIn (n+q-q'') q' q''` —— 正是 `roundFull3TM` 的入口；
* 于是 `roundFull3_run` → `rearmLoop_run` → `rearmLoop_exit` 三段首尾相接、`TM.run_add`
  直接串成一圈：`stateIn n q q'` 走完一圈回到 `stateIn (n+q-q'') q' q''`（`q''` 由参数区
  自己的 `hj` 数决定），参数区经 `cntLoop_region_restored` 复原。

机器层面两种装法都行：把三台并进一个 `Sum` 状态空间（`cntRearmTM` 内部就是这样分
`Sum.inl` / `Sum.inr` 两条半边，缝在 `cntRearm_δ_hand` / `cntRearm_δ_back`），或者保持
三台独立、只在 `run` 层面串联（`rearmLoopFull_run` 就是这么串 `hw` 机与 `hz` 机的）。
两种装法给出的「一圈」`run` 一样，带形一样。 -/

end RearmLoopFull
end PvsNP
