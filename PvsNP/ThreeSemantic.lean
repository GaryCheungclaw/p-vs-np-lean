import PvsNP.FourNoHalt

/-!
# T24 · 三段机在裸输入上的整趟语义

`FourNoHalt.lean` 的 `three_run` 是**结构**层面的串接：它从 `encL (encL c₁)` 起步，
并假设每段的 no-halt / 落点。本文件把 `prefixTM`、`zoneTM2`、`loopTM` 的**真输入**语义
拼进来：

1. `prefix_run_pred`：`prefixTM` 在停机前一步（`2|x|` 步）的内容（`back` 态 + 全 `true` 带）；
2. `prefix_noHalt`：→ `three_run` 的第一段 no-halt 前提；
3. `bwd_run_pred` / `round_run_pred0` / `all_run_pred`：`zoneTM2` 整趟的**倒数第一步**内容
   （`b 1` 态），于是 `zone_noHalt` 用 `TM.not_halted_run_le` 倒推；
4. `three_run_from_init`：`init x`（裸输入）→ 三段串 → `encR d₃`，步数
   `n₁ + n₂ + n₃ + 2`（`n₁ = 2|x|+1`、`n₂ = 2(t+1)(|x|+t+2)`）；
5. `three_halted`：第三段到 `accept` ⇒ 整机停机。

判据：零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace DevThree

open TM
open PvsNP.CandZone (WS nx)

variable {Q : Type} [DecidableEq Q]

/-! ## 1. `prefixTM`：停机前一步的内容 + 沿途不停机 -/

/-- **停机前一步**（`x = b0 :: bs`，`2|x|` 步）：`back` 态、左文空、头空、右文全 `some true`。 -/
theorem prefix_run_pred (q : Q) (b0 : Bool) (bs : List Bool) :
    (PvsNP.DevPrefix.prefixTM q).run (2 * (b0 :: bs).length)
        ((PvsNP.DevPrefix.prefixTM q).init (b0 :: bs))
      = ⟨Sum.inr PvsNP.DevPrefix.PS.back, [], none,
          List.replicate (b0 :: bs).length (some true)⟩ := by
  cases bs with
  | nil =>
    show (PvsNP.DevPrefix.prefixTM q).run (2 * 1)
      (⟨Sum.inr PvsNP.DevPrefix.PS.p1, [], some b0, []⟩ :
        Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool)) = _
    rw [show 2 * 1 = 1 + 1 from rfl, TM.run_add]
    simp only [PvsNP.DevPrefix.run_one, PvsNP.DevPrefix.p1_step_end,
      PvsNP.DevPrefix.w_finish_cons]
    simp
  | cons b1 rest =>
    have harith : 2 * (b0 :: b1 :: rest).length
        = 1 + ((rest.length + 1) + (1 + (rest.length + 1))) := by
      simp only [List.length_cons]; ring
    have hstep1 : (PvsNP.DevPrefix.prefixTM q).step
          ((PvsNP.DevPrefix.prefixTM q).init (b0 :: b1 :: rest))
        = (⟨Sum.inr PvsNP.DevPrefix.PS.w, [none], some b1, PvsNP.Count.pack rest⟩ :
            Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool)) := by
      show (PvsNP.DevPrefix.prefixTM q).step
        (⟨Sum.inr PvsNP.DevPrefix.PS.p1, [], some b0, some b1 :: PvsNP.Count.pack rest⟩ :
          Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool)) = _
      exact PvsNP.DevPrefix.p1_step_cons q [] b0 b1 (PvsNP.Count.pack rest)
    have hw := PvsNP.DevPrefix.w_run q [none] b1 rest
    have hstep3 : (PvsNP.DevPrefix.prefixTM q).step
          (⟨Sum.inr PvsNP.DevPrefix.PS.w,
            List.replicate (rest.length + 1) (some true) ++ [none], none, []⟩ :
            Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool))
        = (⟨Sum.inr PvsNP.DevPrefix.PS.back,
            List.replicate rest.length (some true) ++ [none], some true, some true :: []⟩ :
            Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool)) := by
      rw [List.replicate_succ]
      exact PvsNP.DevPrefix.w_finish_cons q (some true)
        (List.replicate rest.length (some true) ++ [none])
    have hne : ∀ v ∈ List.replicate rest.length (some true), v ≠ none := by
      intro v hv
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv
      simp
    have hbk : (PvsNP.DevPrefix.prefixTM q).run (rest.length + 1)
          (⟨Sum.inr PvsNP.DevPrefix.PS.back,
            List.replicate rest.length (some true) ++ [none], some true, some true :: []⟩ :
            Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool))
        = (⟨Sum.inr PvsNP.DevPrefix.PS.back, [], none,
            (List.replicate rest.length (some true)).reverse ++ some true :: [some true]⟩ :
            Cfg (Q ⊕ PvsNP.DevPrefix.PS) (Option Bool)) := by
      simpa [List.length_replicate] using
        PvsNP.DevPrefix.back_run q (List.replicate rest.length (some true)) true [some true] hne
    have hright :
        (List.replicate rest.length (some true)).reverse ++ some true :: [some true]
          = List.replicate (rest.length + 2) (some true) := by
      rw [List.reverse_replicate]
      show List.replicate rest.length (some true) ++ List.replicate 2 (some true)
          = List.replicate (rest.length + 2) (some true)
      rw [List.replicate_append_replicate]
    rw [harith, TM.run_add, TM.run_add, TM.run_add]
    simp only [PvsNP.DevPrefix.run_one]
    simp only [hstep1, hw, hstep3, hbk]
    rw [hright]
    simp only [List.length_cons]

/-- `prefixTM` 在 `Sum.inr s`（`s ≠ rej`）态的格局不停机。 -/
theorem prefix_notHalted_inr (q : Q) (s : PvsNP.DevPrefix.PS)
    (hs : s ≠ PvsNP.DevPrefix.PS.rej) (P : List (Option Bool)) (a : Option Bool)
    (R : List (Option Bool)) :
    ¬ (PvsNP.DevPrefix.prefixTM q).halted ⟨Sum.inr s, P, a, R⟩ := by
  simp only [TM.halted, PvsNP.DevPrefix.prefixTM]
  rintro (h1 | h2)
  · exact Sum.inr_ne_inl h1
  · exact hs (Sum.inr.inj h2)

/-- **`prefixTM` 沿途不停机**：`2|x|+1` 步（`x = []` 时 1 步）之内，除最后一步外都不停机。 -/
theorem prefix_noHalt (q : Q) (x : List Bool) :
    ∀ j < (if x = [] then 1 else 2 * x.length + 1),
      ¬ (PvsNP.DevPrefix.prefixTM q).halted
        ((PvsNP.DevPrefix.prefixTM q).run j ((PvsNP.DevPrefix.prefixTM q).init x)) := by
  intro j hj
  cases x with
  | nil =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact prefix_notHalted_inr q PvsNP.DevPrefix.PS.p1 (by simp) [] none []
  | cons b0 bs =>
    have hN : (if (b0 :: bs) = [] then 1 else 2 * (b0 :: bs).length + 1)
        = 2 * (b0 :: bs).length + 1 := by simp
    rw [hN] at hj
    have hk : ¬ (PvsNP.DevPrefix.prefixTM q).halted
        ((PvsNP.DevPrefix.prefixTM q).run (2 * (b0 :: bs).length)
          ((PvsNP.DevPrefix.prefixTM q).init (b0 :: bs))) := by
      rw [prefix_run_pred]
      exact prefix_notHalted_inr q PvsNP.DevPrefix.PS.back (by simp) [] none _
    exact TM.not_halted_run_le _ (by omega) hk

end DevThree
end PvsNP

namespace PvsNP
namespace DevThree2

open TM
open PvsNP.CandZone (WS nx)

variable {Q : Type} [DecidableEq Q]

/-! ## 2. `zoneTM2`：整趟的倒数第一步 + 沿途不停机 -/

/-- 回程相位**差最后一步**：`k+1` 步后左文恰好剩底 `P₀`、头在空白，状态仍是 `b (j+1)`。 -/
theorem bwd_run_pred (t : ℕ) {q : Q} (j k : ℕ) (a : Bool) (P₀ : List (Option Bool))
    (hP₀ : P₀ = [] ∨ P₀ = [none]) (r : List (Option Bool)) :
    (PvsNP.ZoneCtl2.zoneTM2 t q).run (k + 1)
        ⟨Sum.inr (.b (j + 1)), List.replicate k (some true) ++ P₀, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), [], none, List.replicate (k + 1) (some false) ++ r⟩ := by
  induction k generalizing r a with
  | zero =>
    rw [show (0 + 1 : ℕ) = 1 from rfl, PvsNP.ZoneCtl2.run_one, List.replicate_zero,
      List.nil_append]
    rcases hP₀ with h | h
    · rw [h, PvsNP.ZoneCtl2.b_step_empty]
      simp
    · rw [h, PvsNP.ZoneCtl2.b_step_none]
      simp
  | succ k ih =>
    conv_lhs => rw [show k + 1 + 1 = 1 + (k + 1) from by omega]
    rw [TM.run_add, PvsNP.ZoneCtl2.run_one, List.replicate_succ, List.cons_append,
      PvsNP.ZoneCtl2.b_step_cons]
    rw [ih (r := some false :: r) (a := true)]
    rw [PvsNP.ZoneCtl2.rep_cons_swap]
    simp only [List.replicate_succ, List.cons_append]

/-- 最后一轮（`j = 0`）**差最后一步**：`2|cs|+5` 步后落 `b 1` 态。 -/
theorem round_run_pred0 (t : ℕ) {q : Q} (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    (PvsNP.ZoneCtl2.zoneTM2 t q).run (2 * cs.length + 5)
        ⟨Sum.inr (.g 1), P₀, some b, PvsNP.Count.pack cs⟩
      = ⟨Sum.inr (.b 1), [], none, List.replicate (cs.length + 3) (some false)⟩ := by
  rw [show 2 * cs.length + 5
      = (cs.length + 1) + (1 + (1 + ((cs.length + 1) + 1))) from by omega,
    TM.run_add, TM.run_add, TM.run_add]
  rw [PvsNP.ZoneCtl2.fwd_run]
  simp only [PvsNP.ZoneCtl2.run_one, PvsNP.ZoneCtl2.m_blank_step, PvsNP.ZoneCtl2.w_step]
  rw [bwd_run_pred (t := t) (q := q) (j := 0) (k := cs.length + 1) (a := false)
    (P₀ := P₀) hP₀ (r := [some false])]
  rw [PvsNP.DevPrefix.replicate_append_self]

/-- **整趟差最后一步**（`j ≥ 1`）：跑 `2j(|cs|+1)+2j²+2j-1` 步后落 `b 1` 态。 -/
theorem all_run_pred (t : ℕ) (j : ℕ) (hj : 1 ≤ j) {q : Q} (b : Bool) (cs : List Bool)
    (P₀ : List (Option Bool)) (hP₀ : P₀ = [] ∨ P₀ = [none]) :
    (PvsNP.ZoneCtl2.zoneTM2 t q).run (2 * j * (cs.length + 1) + 2 * j * j + 2 * j - 1)
        ⟨Sum.inr (.g j), P₀, some b, PvsNP.Count.pack cs⟩
      = ⟨Sum.inr (.b 1), [], none,
          List.replicate (cs.length + 2 * j + 1) (some false)⟩ := by
  cases j with
  | zero => exfalso; omega
  | succ k =>
    induction k generalizing b cs P₀ with
    | zero =>
      have hmain := round_run_pred0 (t := t) (q := q) b cs P₀ hP₀
      have hc : 2 * (0 + 1) * (cs.length + 1) + 2 * (0 + 1) * (0 + 1) + 2 * (0 + 1) - 1
          = 2 * cs.length + 5 := by omega
      rw [hc]
      exact hmain
    | succ m ih =>
      have harith : 2 * (m + 2) * (cs.length + 1) + 2 * (m + 2) * (m + 2) + 2 * (m + 2) - 1
          = (2 * cs.length + 6)
            + (2 * (m + 1) * (cs.length + 2 + 1) + 2 * (m + 1) * (m + 1) + 2 * (m + 1) - 1) := by
        have h1 : 2 * (m + 2) * (cs.length + 1) + 2 * (m + 2) * (m + 2) + 2 * (m + 2)
            = (2 * cs.length + 6)
              + (2 * (m + 1) * (cs.length + 2 + 1) + 2 * (m + 1) * (m + 1) + 2 * (m + 1)) := by
          nlinarith
        omega
      rw [harith, TM.run_add, PvsNP.ZoneCtl2.round_run t (m + 1) q b cs P₀ hP₀]
      rw [show List.replicate (cs.length + 3) false
            = false :: List.replicate (cs.length + 2) false from by
          rw [show cs.length + 3 = (cs.length + 2) + 1 from by omega,
            List.replicate_succ]]
      rw [PvsNP.EnumLoop.homeAt_cons]
      rw [show nx q (m + 1) = Sum.inr (.g (m + 1)) from rfl]
      rw [PvsNP.Count.pack_replicate]
      have hstep := ih (b := false) (cs := List.replicate (cs.length + 2) false)
        (P₀ := [none]) (Or.inr rfl) (by omega)
      rw [PvsNP.Count.pack_replicate] at hstep
      rw [List.length_replicate] at hstep
      rw [hstep]
      rw [show cs.length + 2 + 2 * (m + 1) + 1 = cs.length + 2 * (m + 2) + 1 from by omega]

end DevThree2
end PvsNP

namespace PvsNP
namespace DevThree3

open TM
open PvsNP.CandZone (WS nx)

variable {Q : Type} [DecidableEq Q]

/-- 空输入的接缝入口跑 4 步（左底是 `[none]`）⇒ `homeAt (nx q t) [false,false]`。 -/
theorem zone_seam_step4 (t : ℕ) (q : Q) :
    (PvsNP.ZoneCtl2.zoneTM2 t q).run 4
        (⟨Sum.inr (.g (t + 1)), [none], none, []⟩ : Cfg (Q ⊕ WS) (Option Bool))
      = PvsNP.EnumLoop.homeAt (nx q t) [false, false] := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add, show (3 : ℕ) = 2 + 1 from rfl,
    TM.run_add, show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  simp only [PvsNP.ZoneCtl2.run_one, PvsNP.ZoneCtl2.g_blank_start,
    PvsNP.ZoneCtl2.w_step, PvsNP.ZoneCtl2.b_step_cons, PvsNP.ZoneCtl2.b_end_step,
    PvsNP.EnumLoop.homeAt, PvsNP.EnumLoop.homeT, PvsNP.Count.pack, List.map]

/-- **候选区整趟（从接缝入口）**：`2(t+1)n + 2(t+1)² + 2(t+1)` 步，宽度 `n → n+2(t+1)`。 -/
theorem zone_run_seam (t n : ℕ) (q : Q) :
    (PvsNP.ZoneCtl2.zoneTM2 t q).run (2 * (t + 1) * n + 2 * (t + 1) * (t + 1) + 2 * (t + 1))
        (PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
          (PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate n true)))
      = PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate (n + 2 * (t + 1)) false) := by
  cases n with
  | zero =>
    have hentry : PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
        (PvsNP.EnumLoop.homeAt (Q := Q ⊕ WS) (Sum.inl q) (List.replicate 0 true))
        = (⟨Sum.inr (.g (t + 1)), [none], none, []⟩ : Cfg (Q ⊕ WS) (Option Bool)) := rfl
    rw [hentry]
    rw [show 2 * (t + 1) * 0 + 2 * (t + 1) * (t + 1) + 2 * (t + 1)
        = 4 + (2 * t * 2 + 2 * t * t + 2 * t) from by ring, TM.run_add, zone_seam_step4]
    cases t with
    | zero =>
      rw [show nx q 0 = Sum.inl q from rfl]
      rfl
    | succ k =>
      rw [show nx q (k + 1) = Sum.inr (.g (k + 1)) from rfl]
      have hexp : PvsNP.EnumLoop.homeAt (Sum.inr (.g (k + 1))) [false, false]
          = (⟨Sum.inr (.g (k + 1)), [none], some false,
              PvsNP.Count.pack [false]⟩ : Cfg (Q ⊕ WS) (Option Bool)) := rfl
      rw [hexp]
      have hmain := PvsNP.ZoneCtl2.all_run (k + 1) (k + 1) (by omega) q false [false] [none]
        (Or.inr rfl)
      rw [List.length_cons, List.length_nil] at hmain
      conv_lhs => rw [show 2 * (k + 1) * 2 = 2 * (k + 1) * (0 + 1 + 1) from by ring]
      rw [hmain]
      congr 1
      ring
  | succ k =>
    have hentry : PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
        (PvsNP.EnumLoop.homeAt (Q := Q ⊕ WS) (Sum.inl q) (List.replicate (k + 1) true))
        = (⟨Sum.inr (.g (t + 1)), [none], some true,
            PvsNP.Count.pack (List.replicate k true)⟩ : Cfg (Q ⊕ WS) (Option Bool)) := by
      rw [List.replicate_succ]
      rfl
    rw [hentry]
    have hmain := PvsNP.ZoneCtl2.all_run t (t + 1) (by omega) q true
      (List.replicate k true) [none] (Or.inr rfl)
    rw [List.length_replicate] at hmain
    rw [show 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1)
        = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1) from rfl, hmain]

/-- `b 1` 态的格局不停机。 -/
theorem zone_notHalted_b1 (t : ℕ) (q : Q) (P : List (Option Bool)) (a : Option Bool)
    (R : List (Option Bool)) :
    ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted ⟨Sum.inr (.b 1), P, a, R⟩ := by
  simp [TM.halted, PvsNP.ZoneCtl2.zoneTM2]

/-- **`zoneTM2` 整趟沿途不停机**（从接缝入口，`N = 2(t+1)n+2(t+1)²+2(t+1)` 步内）。
用「倒数第一步落 `b 1` 态」+ `TM.not_halted_run_le` 倒推，不逐个相位归纳。 -/
theorem zone_noHalt_seam (t n : ℕ) (q : Q) :
    ∀ j < 2 * (t + 1) * n + 2 * (t + 1) * (t + 1) + 2 * (t + 1),
      ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted
        ((PvsNP.ZoneCtl2.zoneTM2 t q).run j
          (PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
            (PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate n true)))) := by
  intro j hj
  set N := 2 * (t + 1) * n + 2 * (t + 1) * (t + 1) + 2 * (t + 1) with hN
  have hNpos : 1 ≤ N := by omega
  have key : ∃ R : List (Option Bool), (PvsNP.ZoneCtl2.zoneTM2 t q).run (N - 1)
      (PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
        (PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate n true)))
      = (⟨Sum.inr (.b 1), [], none, R⟩ : Cfg (Q ⊕ WS) (Option Bool)) := by
    cases n with
    | zero =>
      have hentry : PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
          (PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate 0 true))
          = (⟨Sum.inr (.g (t + 1)), [none], none, []⟩ : Cfg (Q ⊕ WS) (Option Bool)) := rfl
      rw [hentry]
      cases t with
      | zero =>
        rw [show N - 1 = 3 from by simp [hN]]
        rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add, show (2 : ℕ) = 1 + 1 from rfl,
          TM.run_add]
        simp only [PvsNP.ZoneCtl2.run_one, PvsNP.ZoneCtl2.g_blank_start,
          PvsNP.ZoneCtl2.w_step, PvsNP.ZoneCtl2.b_step_cons]
        exact ⟨_, by rw [show (0 + 1 : ℕ) = 1 from rfl]⟩
      | succ k =>
        have h1 : N = 4 + (2 * (k + 1) * 2 + 2 * (k + 1) * (k + 1) + 2 * (k + 1)) := by
          simp [hN]; ring
        rw [show N - 1 = 4 + (2 * (k + 1) * 2 + 2 * (k + 1) * (k + 1)
            + 2 * (k + 1) - 1) from by omega]
        rw [TM.run_add, zone_seam_step4 (k + 1) q,
          show nx q (k + 1) = Sum.inr (.g (k + 1)) from rfl]
        rw [show PvsNP.EnumLoop.homeAt (Sum.inr (.g (k + 1))) [false, false]
            = (⟨Sum.inr (.g (k + 1)), [none], some false,
                PvsNP.Count.pack [false]⟩ : Cfg (Q ⊕ WS) (Option Bool)) from rfl]
        have hmain := PvsNP.DevThree2.all_run_pred (k + 1) (k + 1) (by omega) (q := q) false
          [false] [none] (Or.inr rfl)
        rw [List.length_cons, List.length_nil] at hmain
        rw [hmain]
        exact ⟨_, rfl⟩
    | succ k =>
      have hentry : PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
          (PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate (k + 1) true))
          = (⟨Sum.inr (.g (t + 1)), [none], some true,
              PvsNP.Count.pack (List.replicate k true)⟩ : Cfg (Q ⊕ WS) (Option Bool)) := by
        rw [List.replicate_succ]; rfl
      rw [hentry]
      have h1 : N = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1) := by
        simp [hN]
      rw [show N - 1 = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1)
          + 2 * (t + 1) - 1 from by omega]
      have hmain := PvsNP.DevThree2.all_run_pred t (t + 1) (by omega) (q := q) true
        (List.replicate k true) [none] (Or.inr rfl)
      rw [List.length_replicate] at hmain
      rw [hmain]
      exact ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := key
  have hpred : ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted
      ((PvsNP.ZoneCtl2.zoneTM2 t q).run (N - 1)
        (PvsNP.DevFour.nextCfg (PvsNP.ZoneCtl2.zoneTM2 t q).start
          (PvsNP.EnumLoop.homeAt (Sum.inl q : Q ⊕ WS) (List.replicate n true)))) := by
    rw [hR]
    exact zone_notHalted_b1 t q [] none R
  exact TM.not_halted_run_le _ (by omega) hpred

end DevThree3
end PvsNP
