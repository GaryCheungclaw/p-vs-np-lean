/-
# D38：`rmR`（`0` 上输出 `1` 的子机）+ `rm_exit_avoid` + 全趟

D37（`NOTES_D37_S3.md`）把相二卡在两件事上：

1. `run_shift2_lt_cfH` 的 `hδ` 在块首 `q = 0`（全局 `31`）上要求
   `singleδ3 (31+0) g = (31 + (子机δ 0 g).1, …)`，而 `singleδ3 31 = (32, …)`
   ⇒ 只要**子机在 `0` 上输出 `1`**，这一条就白给。这就是 `rmR`。
2. 要把 `rmR` 的 run 换成 `roundMove` 的 run（`roundMove_run` 的逐字出口），
   需要「`roundMove` 在跑完之前不落到出口态 `0`」= `rm_exit_avoid`。

本文件：
* §1 `rmRδ` / `rmR`（`accept = 999`、`reject = 998`，故意避开一切子机状态）；
* §2 `rmR` 的两条基本等式（`0` 上输出 `1`；`q ≠ 0` 时等于 `rmδ`）；
* §3 `rm_exit_avoid`：`roundMove` 对 `j < roundMoveSteps an c` 的状态 `≠ 0`
  —— 按 `j` 落在四相的哪一段 `by_cases`，各段用该相的 `run_add` 拆开，段内状态 `≥ 9`。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/
import PvsNP.SingleFull2

namespace PvsNP
namespace SingleFull3

open PvsNP.HeadTM3
open PvsNP.SingleFix
open PvsNP.SingleChain
open PvsNP.SingleFull
open PvsNP.SingleFull2
open PvsNP.MulUHsafe
open PvsNP.AddUHsafe

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. 子机 `rmR`：`rmδ`，但在 `0` 上输出 `1` -/

/-- `rmR` 的转移函数：只在 `q = 0` 上与 `rmδ` 不同（输出 `1`，即 rm1 的 accept）。 -/
def rmRδ (c : ℕ) (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if q = 0 then (1, g, Dir.stay) else PvsNP.RoundMove.rmδ c q g

/-- 子机 `rmR`：`roundMove c`，但 `accept = 1000+c`、`reject = 1001+c`（子机永不「提前停机」）。

⚠️ 与 `NOTES_D37_S3.md` §3.1 的 `999/998` 不同：`rmδ` 的输出可以到 `11+c`，
常数 `999` 在 `c ≥ 988` 时**会撞上**（`11+c = 999`），那时 `hsafe` 就不白了。
改成 `1000+c` 后 `11+c < 1000+c` 对**所有** `c` 成立，同样的效果、无条件。 -/
def rmR (c : ℕ) : TM ℕ ΓH :=
  { PvsNP.RoundMove.roundMove c with δ := rmRδ c, accept := 1000 + c, reject := 1001 + c }

/-- `rmR` 在 `0` 上输出 `1`（这正是让 `hδ` 的 `q = 0` 分支成立的那一条）。 -/
theorem rmR_zero (c : ℕ) (g : ΓH) : (rmR c).δ 0 g = (1, g, Dir.stay) := by
  show rmRδ c 0 g = _
  unfold rmRδ
  rw [if_pos rfl]

/-- `q ≠ 0` 时 `rmR` 与 `roundMove` 的 `δ` 逐条相同。 -/
theorem rmR_eq (c q : ℕ) (hq : q ≠ 0) (g : ΓH) :
    (rmR c).δ q g = (PvsNP.RoundMove.roundMove c).δ q g := by
  show rmRδ c q g = PvsNP.RoundMove.rmδ c q g
  unfold rmRδ
  rw [if_neg hq]

/-- `rmR` 的状态界：输出仍 `≤ 11 + c`（`0 → 1` 也在范围内）。 -/
theorem rmRδ_lt (c q : ℕ) (g : ΓH) : (rmRδ c q g).1 ≤ 11 + c := by
  unfold rmRδ
  by_cases h : q = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; exact PvsNP.SingleFix.rmδ_lt c q g

/-- `rmR` 一步不抬状态（`δ` 输出界）。 -/
theorem rmR_step_le (c : ℕ) (x : Cfg ℕ ΓH) (h : x.state ≤ 11 + c) :
    ((rmR c).step x).state ≤ 11 + c := by
  obtain ⟨s, l, a, r⟩ := x
  by_cases hh : (rmR c).halted ⟨s, l, a, r⟩
  · rw [TM.step, if_pos hh]; exact h
  · rw [TM.step, if_neg hh]
    rw [PvsNP.SingleFull.move_state]
    exact rmRδ_lt c s a

/-- `rmR` 的状态全程 `≤ 11 + c`。 -/
theorem rmR_run_le (c j : ℕ) :∀ (x : Cfg ℕ ΓH), x.state ≤ 11 + c →
    ((rmR c).run j x).state ≤ 11 + c
  | x, h => by
    induction j generalizing x with
    | zero => exact h
    | succ i ih =>
      rw [show i + 1 = 1 + i from by omega, TM.run_add (m := 1)]
      exact ih ((rmR c).run 1 x) (rmR_step_le c x h)

/-- `rmR` 全程不进 accept / reject（`11+c < 1000+c`）。 -/
theorem rmR_ne_acc (c : ℕ) (q : ℕ) (hq : q ≤ 11 + c) (L R : List ΓH) (j : ℕ) :
    ((rmR c).run j (cfH q L R)).state ≠ (rmR c).accept
      ∧ ((rmR c).run j (cfH q L R)).state ≠ (rmR c).reject := by
  have hq' : (cfH q L R).state = q := PvsNP.RoundMove.cfH_state q L R
  have h := rmR_run_le c j (cfH q L R) (by rw [hq']; exact hq)
  have ha : (rmR c).accept = 1000 + c := rfl
  have hb : (rmR c).reject = 1001 + c := rfl
  omega


/-! ## 3. 四相的「部分 run」（只推状态，供 `rm_exit_avoid` 用） -/

/-- 相 A 的一部分：走 `k ≤ an` 步还在状态 `9`。 -/
theorem scan_part (c an k : ℕ) (hk : k ≤ an) (P' : List ΓH) :
    ((PvsNP.RoundMove.roundMove c).run k
      (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).state = 9 := by
  have e : List.replicate an hw
      = List.replicate k hw ++ List.replicate (an - k) hw := by
    rw [← List.replicate_add, show k + (an - k) = an from by omega]
  rw [show List.replicate an hw ++ [hz]
        = List.replicate k hw ++ (List.replicate (an - k) hw ++ [hz]) from by
      rw [e, List.append_assoc]]
  rw [PvsNP.RoundMove.walkR_rep c 9 (by omega) (by omega) hw (PvsNP.RoundMove.d9_hw c)
        k (hz :: P') (List.replicate (an - k) hw ++ [hz])]
  rw [PvsNP.RoundMove.cfH_state]

/-- 相 B（吐 `c` 格）的部分 run：`k ≤ c` 步后状态 `10 + k`。 -/
theorem emit_part (c k : ℕ) (hk : k ≤ c) (L : List ΓH) :
    (PvsNP.RoundMove.roundMove c).run k (cfH 10 L [])
      = cfH (10 + k) (List.replicate k hw ++ L) [] := by
  induction k with
  | zero => simp [TM.run]
  | succ k ih =>
    have hk' : k ≤ c := by omega
    have hlt : 10 + k < 10 + c := by omega
    rw [TM.run_add (m := k), ih hk', PvsNP.RoundMove.run_one]
    rw [show cfH (10 + k) (List.replicate k hw ++ L) [] = cfH (10 + k) (List.replicate k hw ++ L) [hz]
          from rfl]
    rw [PvsNP.RoundMove.step_right c (10 + k) (10 + k + 1) hz hw (by omega) (by omega)
          (PvsNP.RoundMove.d_emit c (10 + k) (by omega) hlt) (List.replicate k hw ++ L) []]
    rw [show 10 + k + 1 = 10 + (k + 1) from by omega,
        show List.replicate (k + 1) hw ++ L = hw :: (List.replicate k hw ++ L) from by
          rw [List.replicate_succ, List.cons_append]]

/-- 相 C（左行回 `hx`）的部分 run：`1 ≤ k ≤ c+1` 步后状态 `11 + c`。 -/
theorem approach_part (c an : ℕ) (P' : List ΓH) :
    ∀ k, 1 ≤ k → k ≤ c + 1 →
      ((PvsNP.RoundMove.roundMove c).run k
        (cfH (10 + c) (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [])).state
        = 11 + c := by
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · subst hc0
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    simp only [List.replicate_zero, List.nil_append]
    rw [PvsNP.RoundMove.approach_zero an P', PvsNP.RoundMove.cfH_state]
  · obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    intro k hk1 hk2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show m + 1 = 1 + m from by omega, TM.run_add (m := 1), PvsNP.RoundMove.run_one]
    rw [show List.replicate (c' + 1) hw ++ (hx :: (List.replicate an hw ++ hz :: P'))
          = hw :: (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) from by
        rw [List.replicate_succ, List.cons_append]]
    rw [PvsNP.RoundMove.step_left_hz_nil (c' + 1) (10 + (c' + 1)) (11 + (c' + 1))
          (by omega) (by omega) (PvsNP.RoundMove.d_fin (c' + 1)) hw
          (List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P')))]
    by_cases hm : m ≤ c'
    · have e : List.replicate c' hw
          = List.replicate m hw ++ List.replicate (c' - m) hw := by
        rw [← List.replicate_add, show m + (c' - m) = c' from by omega]
      rw [show List.replicate c' hw ++ (hx :: (List.replicate an hw ++ hz :: P'))
            = List.replicate m hw
              ++ (List.replicate (c' - m) hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) from by
          rw [e, List.append_assoc]]
      rw [PvsNP.RoundMove.walkL_hw (c' + 1)
            (List.replicate (c' - m) hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) m [hz]]
      rw [PvsNP.RoundMove.cfH_state]
    · have hm' : m = c' + 1 := by omega
      subst hm'
      rw [TM.run_add (m := c'),
        PvsNP.RoundMove.walkL_hw (c' + 1) (hx :: (List.replicate an hw ++ hz :: P')) c' [hz]]
      rw [MulU.rep_cons_eq, List.replicate_succ, List.cons_append]
      rw [PvsNP.RoundMove.run_one]
      rw [PvsNP.RoundMove.step_left (c' + 1) (11 + (c' + 1)) (11 + (c' + 1)) hw hw
            (by omega) (by omega) (PvsNP.RoundMove.d_walk_hw (c' + 1))
            hx (List.replicate an hw ++ hz :: P') (List.replicate c' hw ++ [hz])]
      rw [PvsNP.RoundMove.cfH_state]

/-- 相 E（左行跨过 `hw^an`）的部分 run：`k ≤ an+1` 步内状态一直是 `11 + c`。 -/
theorem back_part (c : ℕ) (an : ℕ) (P' : List ΓH) :
    ∀ (a : ΓH) (R : List ΓH) (k : ℕ), (a = hw ∨ a = hx) → k ≤ an + 1 →
      ((PvsNP.RoundMove.roundMove c).run k
        (cfH (11 + c) (List.replicate an hw ++ hz :: P') (a :: R))).state = 11 + c := by
  induction an with
  | zero =>
    intro a R k ha hk
    match k with
    | 0 => rfl
    | 1 =>
      rcases ha with rfl | rfl
      · rw [PvsNP.RoundMove.run_one,
            show List.replicate 0 hw ++ hz :: P' = hz :: P' from by simp,
            PvsNP.RoundMove.step_left c (11 + c) (11 + c) hw hw (by omega) (by omega)
              (PvsNP.RoundMove.d_walk_hw c) hz P' R,
            PvsNP.RoundMove.cfH_state]
      · rw [PvsNP.RoundMove.run_one,
            show List.replicate 0 hw ++ hz :: P' = hz :: P' from by simp,
            PvsNP.RoundMove.step_left c (11 + c) (11 + c) hx hx (by omega) (by omega)
              (PvsNP.RoundMove.d_walk_hx c) hz P' R,
            PvsNP.RoundMove.cfH_state]
    | k + 2 => omega
  | succ n ih =>
    intro a R k ha hk
    match k with
    | 0 => rfl
    | m + 1 =>
      rw [show m + 1 = 1 + m from by omega, TM.run_add (m := 1), PvsNP.RoundMove.run_one]
      have hd : (PvsNP.RoundMove.roundMove c).δ (11 + c) a = (11 + c, a, Dir.left) := by
        rcases ha with rfl | rfl
        · exact PvsNP.RoundMove.d_walk_hw c
        · exact PvsNP.RoundMove.d_walk_hx c
      simp only [List.replicate_succ, List.cons_append]
      rw [PvsNP.RoundMove.step_left c (11 + c) (11 + c) a a (by omega) (by omega) hd
            hw (List.replicate n hw ++ hz :: P') R]
      exact ih hw (a :: R) m (Or.inl rfl) (by omega)

/-- **`rm_exit_avoid`**：`roundMove` 在跑完 `roundMoveSteps an c` 步之前**不落到**出口态 `0`。 -/
theorem rm_exit_avoid (c an : ℕ) (P' : List ΓH) :
    ∀ j, j < PvsNP.RoundMove.roundMoveSteps an c →
      ((PvsNP.RoundMove.roundMove c).run j
        (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).state ≠ 0 := by
  intro j hj
  have hj' : j < 2 * (an + c) + 4 := by
    simpa [PvsNP.RoundMove.roundMoveSteps] using hj
  by_cases h1 : j ≤ an + 1
  · rcases Nat.lt_or_ge j (an + 1) with hlt | hge
    · have h := scan_part c an j (by omega) P'
      omega
    · have hj1 : j = an + 1 := by omega
      subst hj1
      rw [PvsNP.RoundMove.scan_phase c an P', PvsNP.RoundMove.cfH_state]
      omega
  · by_cases h2 : j ≤ an + 1 + c
    · have hk1 : 1 ≤ j - (an + 1) := by omega
      have hk2 : j - (an + 1) ≤ c := by omega
      rw [show j = (an + 1) + (j - (an + 1)) from by omega, TM.run_add (m := an + 1),
        PvsNP.RoundMove.scan_phase c an P',
        emit_part c (j - (an + 1)) hk2 (hx :: (List.replicate an hw ++ hz :: P')),
        PvsNP.RoundMove.cfH_state]
      omega
    · by_cases h3 : j ≤ an + 1 + c + (c + 1)
      · have hk1 : 1 ≤ j - (an + 1 + c) := by omega
        have hk2 : j - (an + 1 + c) ≤ c + 1 := by omega
        have hconf : (PvsNP.RoundMove.roundMove c).run (an + 1 + c)
            (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
            = cfH (10 + c)
                (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [] := by
          rw [show an + 1 + c = (an + 1) + c from by omega, TM.run_add (m := an + 1),
            PvsNP.RoundMove.scan_phase c an P',
            PvsNP.RoundMove.emit_run c (hx :: (List.replicate an hw ++ hz :: P'))]
        rw [show j = (an + 1 + c) + (j - (an + 1 + c)) from by omega,
          TM.run_add (m := an + 1 + c), hconf,
          approach_part c an P' (j - (an + 1 + c)) hk1 hk2]
        omega
      · have hk1 : 1 ≤ j - (an + 1 + c + (c + 1)) := by omega
        have hk2 : j - (an + 1 + c + (c + 1)) ≤ an + 1 := by omega
        -- `j3` 之后的入口形（`c = 0` 走 `approach_zero`，`c ≥ 1` 走 `approach_pos`）
        have hconf4 : (PvsNP.RoundMove.roundMove c).run (an + 1 + c + (c + 1))
            (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
            = cfH (11 + c) (List.replicate an hw ++ hz :: P')
                (hx :: (List.replicate c hw ++ [hz])) := by
          rcases Nat.eq_zero_or_pos c with hc0 | hc
          · subst hc0
            rw [show an + 1 + 0 + (0 + 1) = (an + 1) + 1 from by omega,
              TM.run_add (m := an + 1), PvsNP.RoundMove.scan_phase 0 an P',
              PvsNP.RoundMove.approach_zero an P']
            simp [List.replicate_zero]
          · have hconf : (PvsNP.RoundMove.roundMove c).run (an + 1 + c)
                (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
                = cfH (10 + c)
                    (List.replicate c hw ++ (hx :: (List.replicate an hw ++ hz :: P'))) [] := by
              rw [show an + 1 + c = (an + 1) + c from by omega, TM.run_add (m := an + 1),
                PvsNP.RoundMove.scan_phase c an P',
                PvsNP.RoundMove.emit_run c (hx :: (List.replicate an hw ++ hz :: P'))]
            rw [show an + 1 + c + (c + 1) = (an + 1 + c) + (c + 1) from by omega,
              TM.run_add (m := an + 1 + c), hconf,
              PvsNP.RoundMove.approach_pos c hc an P']
        rw [show j = (an + 1 + c + (c + 1)) + (j - (an + 1 + c + (c + 1))) from by omega,
          TM.run_add (m := an + 1 + c + (c + 1)), hconf4,
          back_part c an P' hx (List.replicate c hw ++ [hz])
            (j - (an + 1 + c + (c + 1))) (Or.inr rfl) hk2]
        omega


/-! ## 4. `rmR` 与 `roundMove` 的 run 对齐（相二/相四都要） -/

/-- 相内状态从 `≥ 9` 出发，`rmδ` 的输出要么是 `0`，要么 `≥ 9`。 -/
theorem rmδ_ge_or_zero (c q : ℕ) (g : ΓH) (hq : 9 ≤ q) :
    (PvsNP.RoundMove.rmδ c q g).1 = 0 ∨ 9 ≤ (PvsNP.RoundMove.rmδ c q g).1 := by
  unfold PvsNP.RoundMove.rmδ
  by_cases h9 : q = 9
  · simp only [h9, if_true]
    split <;> (try split) <;> simp_all <;> omega
  · simp only [h9, if_false]
    by_cases h10 : q < 10
    · simp only [h10, if_true]; simp
    · simp only [h10, if_false]
      by_cases hc : q < 10 + c
      · simp only [hc, if_true]; split <;> simp_all <;> omega
      · simp only [hc, if_false]
        by_cases hf : q = 10 + c
        · simp only [hf, if_true]; split <;> simp_all <;> omega
        · simp only [hf, if_false]
          by_cases hwq : q = 11 + c
          · simp only [hwq, if_true]
            split <;> (try split) <;> (try split) <;> simp_all <;> omega
          · simp only [hwq, if_false]; simp

/-- `roundMove` 从状态 `9` 出发，任意步都不会落到 accept `1` / reject `2`。 -/
theorem rm_run_ne12 (c : ℕ) (X : Cfg ℕ ΓH) (hX : X.state = 9) (j : ℕ) :
    ((PvsNP.RoundMove.roundMove c).run j X).state ≠ 1
      ∧ ((PvsNP.RoundMove.roundMove c).run j X).state ≠ 2 := by
  induction j with
  | zero =>
    rw [show (PvsNP.RoundMove.roundMove c).run 0 X = X from rfl]
    omega
  | succ j ih =>
    rw [TM.run_add (m := j)]
    show ((PvsNP.RoundMove.roundMove c).step ((PvsNP.RoundMove.roundMove c).run j X)).state ≠ 1
      ∧ ((PvsNP.RoundMove.roundMove c).step ((PvsNP.RoundMove.roundMove c).run j X)).state ≠ 2
    have hacc : (PvsNP.RoundMove.roundMove c).accept = 1 := rfl
    have hrej : (PvsNP.RoundMove.roundMove c).reject = 2 := rfl
    have hnh : ¬ (PvsNP.RoundMove.roundMove c).halted
        ((PvsNP.RoundMove.roundMove c).run j X) := by
      rw [TM.halted]
      rintro (h | h)
      · exact ih.1 h
      · exact ih.2 h
    rw [step_state (PvsNP.RoundMove.roundMove c) _ hnh]
    exact ⟨PvsNP.SingleFull.rm_snd_ne_accept c _ _, PvsNP.SingleFull.rm_snd_ne_reject c _ _⟩

/-- `rmR` 与 `roundMove` 的 `move` 逐字相同（同一张带、同一个 `blank`）。 -/
theorem move_eq_rmR (c : ℕ) (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (rmR c).move s l a r d = (PvsNP.RoundMove.roundMove c).move s l a r d := by
  cases d <;> (try cases l) <;> (try cases r) <;> rfl

/-- `rmR` 与 `roundMove` 在「状态既不是 `0`、`1`、`2`，也 `< 12+c`」时一步相同。 -/
theorem rmR_step_mk (c q : ℕ) (L : List ΓH) (a : ΓH) (R : List ΓH)
    (h0 : q ≠ 0) (h1 : q ≠ 1) (h2 : q ≠ 2) (hlt : q < 12 + c) :
    (rmR c).step ⟨q, L, a, R⟩ = (PvsNP.RoundMove.roundMove c).step ⟨q, L, a, R⟩ := by
  have ha : (rmR c).accept = 1000 + c := rfl
  have hb : (rmR c).reject = 1001 + c := rfl
  have ha2 : (PvsNP.RoundMove.roundMove c).accept = 1 := rfl
  have hb2 : (PvsNP.RoundMove.roundMove c).reject = 2 := rfl
  have hh1 : ¬ (rmR c).halted ⟨q, L, a, R⟩ := by
    simp only [TM.halted, ha, hb]; omega
  have hh2 : ¬ (PvsNP.RoundMove.roundMove c).halted ⟨q, L, a, R⟩ := by
    simp only [TM.halted, ha2, hb2]; omega
  rw [TM.step, if_neg hh1, TM.step, if_neg hh2]
  rw [show (rmR c).δ q a = (PvsNP.RoundMove.roundMove c).δ q a from rmR_eq c q h0 a]
  cases hd : (PvsNP.RoundMove.roundMove c).δ q a with
  | mk s bd =>
    obtain ⟨b, d⟩ := bd
    exact move_eq_rmR c s L b R d

/-- **`rmR` 的 run = `roundMove` 的 run**（直到出口；`rm_exit_avoid` 就是为此）。 -/
theorem rmR_run_eq (c an : ℕ) (P' : List ΓH) :
    ∀ j, j ≤ PvsNP.RoundMove.roundMoveSteps an c →
      (rmR c).run j (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
        = (PvsNP.RoundMove.roundMove c).run j (cfH 9 (hz :: P') (List.replicate an hw ++ [hz])) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    set X := cfH 9 (hz :: P') (List.replicate an hw ++ [hz]) with hX
    have hX9 : X.state = 9 := PvsNP.RoundMove.cfH_state 9 (hz :: P') _
    rw [TM.run_add (m := j), TM.run_add (m := j), ih (by omega)]
    have hlt : ((PvsNP.RoundMove.roundMove c).run j X).state < 12 + c :=
      run_state_lt (PvsNP.RoundMove.roundMove c) (12 + c)
        (fun q g _ => by
          have h := PvsNP.SingleFix.rmδ_lt c q g
          show (PvsNP.RoundMove.rmδ c q g).1 < 12 + c
          omega)
        j X (by rw [hX9]; omega)
    cases hXY : (PvsNP.RoundMove.roundMove c).run j X with
    | mk q L a R =>
      have e0 : q ≠ 0 := by
        intro hh
        exact rm_exit_avoid c an P' j (by omega) (by rw [hXY]; exact hh)
      have e1 : q ≠ 1 := by
        intro hh
        exact (rm_run_ne12 c X hX9 j).1 (by rw [hXY]; exact hh)
      have e2 : q ≠ 2 := by
        intro hh
        exact (rm_run_ne12 c X hX9 j).2 (by rw [hXY]; exact hh)
      have elt : q < 12 + c := by
        rw [hXY] at hlt
        exact hlt
      exact rmR_step_mk c q L a R e0 e1 e2 elt

/-- `singleTM3` 在全局 `31` 上一步到 `32`（过路换相的正体）。 -/
theorem singleTM3_step_31 (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM3 n c).step ⟨31, l, a, r⟩ = ⟨32, l, a, r⟩ := by
  have ha : (singleTM3 n c).accept = 70 + c + n := rfl
  have hb : (singleTM3 n c).reject = 70 + c + n := rfl
  have hh : ¬ (singleTM3 n c).halted ⟨31, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    have hs : (⟨31, l, a, r⟩ : Cfg ℕ ΓH).state = 31 := rfl
    rw [hs] at h
    omega
  simp only [TM.step, hh, if_false]
  show (singleTM3 n c).move (singleδ3 n c 31 a).1 l (singleδ3 n c 31 a).2.1 r
    (singleδ3 n c 31 a).2.2 = ⟨32, l, a, r⟩
  rw [switch_31_3 n c a]
  rfl


/-! ## 5. 相二（`rm1`）移植到 `singleTM3` -/

/-- 相二的移位式（任意 `j ≤ roundMoveSteps`）：`singleTM2` 的 `j` 步 = `31 +` 子机 `j` 步。 -/
theorem phase2_shift (n c a b j : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : List ΓH)
    (hj : j ≤ PvsNP.RoundMove.roundMoveSteps (a * b) c) :
    (singleTM2 n c).run j
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz]))
      = ⟨31 + ((PvsNP.RoundMove.roundMove c).run j
            (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
              (List.replicate (a*b) hw ++ [hz]))).state,
         ((PvsNP.RoundMove.roundMove c).run j
            (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
              (List.replicate (a*b) hw ++ [hz]))).left,
         ((PvsNP.RoundMove.roundMove c).run j
            (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
              (List.replicate (a*b) hw ++ [hz]))).head,
         ((PvsNP.RoundMove.roundMove c).run j
            (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
              (List.replicate (a*b) hw ++ [hz]))).right⟩ := by
  have h := run_shift2_lt_cfH (PvsNP.RoundMove.roundMove c) rfl n c 31 (43 + c) (by omega)
    (fun q g hb' hr h1 h2 => PvsNP.SingleFix.step_rm1_2 n c q (by omega) h1 h2 g (by omega))
    (fun q g hb' h1 h2 => by
      have := PvsNP.SingleFix.rmδ_lt c q g
      show 31 + (PvsNP.RoundMove.rmδ c q g).1 < 43 + c
      omega)
    j 9 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz])
    (by
      have h0 := PvsNP.RoundMove.cfH_state (31 + 9) (hz :: (List.replicate (a+b) hz ++ L))
        (List.replicate (a*b) hw ++ [hz])
      omega)
    (fun i hi => by
      have hnh := PvsNP.SingleFull.rm_noHalt_cfH c i 9 (hz :: (List.replicate (a+b) hz ++ L))
        (List.replicate (a*b) hw ++ [hz]) (by decide) (by decide)
      obtain ⟨h1, h2⟩ := not_halted_ne (PvsNP.RoundMove.roundMove c) _ hnh
      have hlt : ((PvsNP.RoundMove.roundMove c).run i
          (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
            (List.replicate (a*b) hw ++ [hz]))).state < 12 + c :=
        run_state_lt (PvsNP.RoundMove.roundMove c) (12 + c)
          (fun q g _ => by
            have h1 := PvsNP.SingleFix.rmδ_lt c q g
            show (PvsNP.RoundMove.rmδ c q g).1 < 12 + c
            omega)
          i (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
            (List.replicate (a*b) hw ++ [hz]))
          (by
            have h0 := PvsNP.RoundMove.cfH_state 9 (hz :: (List.replicate (a+b) hz ++ L))
              (List.replicate (a*b) hw ++ [hz])
            omega)
      exact ⟨by omega, h1, h2⟩)
  rw [h]

/-- `roundMove` 的 `j` 步状态 `≤ 11 + c`（相二/相四用）。 -/
theorem rm_state_le11 (c an : ℕ) (P' : List ΓH) (j : ℕ) :
    ((PvsNP.RoundMove.roundMove c).run j
      (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))).state ≤ 11 + c := by
  have hlt := run_state_lt (PvsNP.RoundMove.roundMove c) (12 + c)
    (fun q g _ => by
      have h := PvsNP.SingleFix.rmδ_lt c q g
      show (PvsNP.RoundMove.rmδ c q g).1 < 12 + c
      omega)
    j (cfH 9 (hz :: P') (List.replicate an hw ++ [hz]))
    (by
      have h0 := PvsNP.RoundMove.cfH_state 9 (hz :: P') (List.replicate an hw ++ [hz])
      omega)
  omega

/-- **相二（D38 版）**：`singleTM3` 跑 `roundMoveSteps + 1` 步离开 `rm1`，进 `addU` 块首 `43+c`。 -/
theorem phase2_run3 (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L : List ΓH) :
    (singleTM3 n c).run (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz]))
      = cfH 32 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ hx :: (List.replicate c hw ++ [hz])) := by
  have hab : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
  have hagree : (singleTM3 n c).run (PvsNP.RoundMove.roundMoveSteps (a*b) c)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz]))
      = (singleTM2 n c).run (PvsNP.RoundMove.roundMoveSteps (a*b) c)
        (cfH 40 (hz :: (List.replicate (a+b) hz ++ L)) (List.replicate (a*b) hw ++ [hz])) := by
    apply run_agree n c (PvsNP.RoundMove.roundMoveSteps (a*b) c) _
    · intro i hi
      rw [phase2_shift n c a b i ha hb L (by omega)]
      show 31 + ((PvsNP.RoundMove.roundMove c).run i
        (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]))).state ≠ 31
      have h1 := rm_exit_avoid c (a*b) (List.replicate (a+b) hz ++ L) i hi
      omega
    · intro i hi
      rw [phase2_shift n c a b i ha hb L (by omega)]
      show 31 + ((PvsNP.RoundMove.roundMove c).run i
        (cfH 9 (hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b) hw ++ [hz]))).state ≠ 53 + c
      have h1 := rm_state_le11 c (a*b) (List.replicate (a+b) hz ++ L) i
      omega
  rw [TM.run_add (m := PvsNP.RoundMove.roundMoveSteps (a*b) c), hagree,
    PvsNP.SingleFull.phase2_run n c a b ha hb L]
  rw [show (singleTM3 n c).run 1
        (⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ : Cfg ℕ ΓH)
      = (singleTM3 n c).step
        ⟨31, hz :: (List.replicate (a+b) hz ++ L), hw,
          List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ from rfl,
    singleTM3_step_31]
  rw [show (⟨32, hz :: (List.replicate (a+b) hz ++ L), hw,
        List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz])⟩ : Cfg ℕ ΓH)
      = cfH 32 (hz :: (List.replicate (a+b) hz ++ L))
          (hw :: (List.replicate (a*b - 1) hw ++ hx :: (List.replicate c hw ++ [hz]))) from rfl,
    PvsNP.SingleFull.rep_succ' (a*b) hab, List.cons_append]


/-! ## 6. 相接（`32 → 43+c`）与相三（`addU`） -/

/-- `singleTM2` 在 `32` 上一步到 `43+c`（带子不动）。 -/
theorem step_switch32 (n c : ℕ) (L R : List ΓH) :
    (singleTM2 n c).step (cfH 32 L R) = cfH (43 + c) L R := by
  have ha : (singleTM2 n c).accept = 70 + c + n := rfl
  have hb : (singleTM2 n c).reject = 70 + c + n := rfl
  have hh : ¬ (singleTM2 n c).halted (cfH 32 L R) := by
    simp only [TM.halted, ha, hb, PvsNP.RoundMove.cfH_state]
    omega
  cases R with
  | nil =>
    rw [TM.step, if_neg hh]
    show (singleTM2 n c).move (singleδ2 n c 32 hz).1 L (singleδ2 n c 32 hz).2.1 []
        (singleδ2 n c 32 hz).2.2 = cfH (43 + c) L []
    rw [PvsNP.SingleFix.switch_rm1_2 n c hz]
    rfl
  | cons b R' =>
    rw [TM.step, if_neg hh]
    show (singleTM2 n c).move (singleδ2 n c 32 b).1 L (singleδ2 n c 32 b).2.1 R'
        (singleδ2 n c 32 b).2.2 = cfH (43 + c) L (b :: R')
    rw [PvsNP.SingleFix.switch_rm1_2 n c b]
    rfl

/-- 相接一步（D38 版）：`32 → 43+c`。 -/
theorem switch32_3 (n c : ℕ) (L R : List ΓH) :
    (singleTM3 n c).run 1 (cfH 32 L R) = cfH (43 + c) L R := by
  have h1 : (cfH 32 L R).state ≠ 31 := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  have h2 : (cfH 32 L R).state ≠ 53 + c := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  have hstep : (singleTM3 n c).step (cfH 32 L R) = cfH (43 + c) L R := by
    rw [step_agree n c (cfH 32 L R) h1 h2, step_switch32]
  exact hstep

/-- 相三的移位式（任意 `j ≤ addSteps`）：`singleTM2` 的 `j` 步 = `43+c +` 子机 `j` 步。 -/
theorem phase3_shift (n c p q j : ℕ) (hj : j ≤ AddU.addSteps p q) (L : List ΓH) :
    (singleTM2 n c).run j
        (cfH (43 + c) L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = ⟨43 + c + (AddU.addU.run j
            (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).state,
         (AddU.addU.run j
            (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).left,
         (AddU.addU.run j
            (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).head,
         (AddU.addU.run j
            (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).right⟩ := by
  have h := run_shift2_lt_cfH AddU.addU rfl n c (43 + c) (53 + c) (by omega)
    (fun q' g hb' hr h1 h2 => PvsNP.SingleFix.step_addU2 n c q' (by omega) h1 g (by omega))
    (fun q' g hb' h1 h2 => by
      have := PvsNP.SingleFix.addUδ_lt q' g (by omega)
      show 43 + c + (AddU.addU.δ q' g).1 < 53 + c
      omega)
    j 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
    (by
      have h0 := PvsNP.RoundMove.cfH_state (43 + c + 0) L
        (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
      omega)
    (fun i hi => by
      have hnh := addU_hsafe p q L i (by omega)
      obtain ⟨h1, h2⟩ := PvsNP.SingleFull.not_halted_ne AddU.addU _ hnh
      have hlt : (AddU.addU.run i
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).state < 10 :=
        run_state_lt AddU.addU 10 (fun q' g hq => PvsNP.SingleFix.addUδ_lt q' g hq) i
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
          (by
            have h0 := PvsNP.RoundMove.cfH_state 0 L
              (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
            omega)
      exact ⟨by omega, h1, h2⟩)
  rw [show (43 : ℕ) + c + 0 = 43 + c from by omega] at h
  rw [h]

/-- **相三（`singleTM2` 逐字）**：`addU` 段跑完 = `cfH (52+c) (hz :: L) (hw^{p+q} ++ [hz])`。 -/
theorem phase3_exit2 (n c p q : ℕ) (L : List ΓH) :
    (singleTM2 n c).run (AddU.addSteps p q)
        (cfH (43 + c) L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH (52 + c) (hz :: L) (List.replicate (p+q) hw ++ [hz]) := by
  rw [phase3_shift n c p q (AddU.addSteps p q) (by omega) L, AddU.addU_run]
  cases List.replicate (p+q) hw ++ [hz] with
  | nil =>
    rw [PvsNP.RoundMove.cfH_state, PvsNP.SingleFull.cfH_left,
      show 43 + c + 9 = 52 + c from by omega]
    rfl
  | cons x R' =>
    rw [PvsNP.RoundMove.cfH_state, PvsNP.SingleFull.cfH_left,
      show 43 + c + 9 = 52 + c from by omega]
    rfl

/-- **相三（D38 版）**：`singleTM3` 跑 `addU` 段（块内状态 `[43+c, 53+c)`，两机同步）。 -/
theorem phase3_run3 (n c p q : ℕ) (L : List ΓH) :
    (singleTM3 n c).run (AddU.addSteps p q)
        (cfH (43 + c) L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH (52 + c) (hz :: L) (List.replicate (p+q) hw ++ [hz]) := by
  refine (run_agree n c (AddU.addSteps p q) _ ?_ ?_).trans (phase3_exit2 n c p q L)
  · intro i hi
    rw [phase3_shift n c p q i (by omega) L]
    show 43 + c + (AddU.addU.run i _).state ≠ 31
    have := run_state_lt AddU.addU 10 (fun q' g hq => PvsNP.SingleFix.addUδ_lt q' g hq) i
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      (by
        have h0 := PvsNP.RoundMove.cfH_state 0 L
          (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
        omega)
    omega
  · intro i hi
    rw [phase3_shift n c p q i (by omega) L]
    show 43 + c + (AddU.addU.run i _).state ≠ 53 + c
    have := run_state_lt AddU.addU 10 (fun q' g hq => PvsNP.SingleFix.addUδ_lt q' g hq) i
      (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      (by
        have h0 := PvsNP.RoundMove.cfH_state 0 L
          (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))
        omega)
    omega


/-! ## 7. 相四（`rm2`，模板重发）移植 + 走到相五块首 `65+c+n` -/

/-- 相四的移位式（任意 `j ≤ roundMoveSteps`）：`singleTM2` 的 `j` 步 = `53+c +` 子机 `j` 步。 -/
theorem phase4_shift (n c p j : ℕ) (hj : j ≤ PvsNP.RoundMove.roundMoveSteps p n)
    (P'' : List ΓH) :
    (singleTM2 n c).run j (cfH (53 + c + 9) (hz :: P'') (List.replicate p hw ++ [hz]))
      = ⟨53 + c + ((PvsNP.RoundMove.roundMove n).run j
            (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state,
         ((PvsNP.RoundMove.roundMove n).run j
            (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).left,
         ((PvsNP.RoundMove.roundMove n).run j
            (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).head,
         ((PvsNP.RoundMove.roundMove n).run j
            (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).right⟩ := by
  have h := run_shift2_lt_cfH (PvsNP.RoundMove.roundMove n) rfl n c (53 + c) (65 + c + n) (by omega)
    (fun q' g hb' hr h1 h2 => PvsNP.SingleFix.step_rm2_2 n c q' (by omega) h1 h2 g (by omega))
    (fun q' g hb' h1 h2 => by
      have := PvsNP.SingleFix.rmδ_lt n q' g
      show 53 + c + (PvsNP.RoundMove.rmδ n q' g).1 < 65 + c + n
      omega)
    j 9 (hz :: P'') (List.replicate p hw ++ [hz])
    (by
      have h0 := PvsNP.RoundMove.cfH_state (53 + c + 9) (hz :: P'')
        (List.replicate p hw ++ [hz])
      omega)
    (fun i hi => by
      have hnh := PvsNP.SingleFull.rm_noHalt_cfH n i 9 (hz :: P'') (List.replicate p hw ++ [hz])
        (by decide) (by decide)
      obtain ⟨h1, h2⟩ := PvsNP.SingleFull.not_halted_ne (PvsNP.RoundMove.roundMove n) _ hnh
      have hlt : ((PvsNP.RoundMove.roundMove n).run i
          (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state < 12 + n :=
        run_state_lt (PvsNP.RoundMove.roundMove n) (12 + n)
          (fun q' g _ => by
            have h1 := PvsNP.SingleFix.rmδ_lt n q' g
            show (PvsNP.RoundMove.rmδ n q' g).1 < 12 + n
            omega)
          i (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))
          (by
            have h0 := PvsNP.RoundMove.cfH_state 9 (hz :: P'') (List.replicate p hw ++ [hz])
            omega)
      exact ⟨by omega, h1, h2⟩)
  rw [show (53 : ℕ) + c + 9 = 53 + c + 9 from rfl] at h
  rw [h]

/-- **相四（`singleTM2` 逐字）**：`rm2` 段跑完 = 全局 `53+c` + `roundMove n` 的出口带。 -/
theorem phase4_exit2 (n c p : ℕ) (P'' : List ΓH) :
    (singleTM2 n c).run (PvsNP.RoundMove.roundMoveSteps p n)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz]))
      = cfH (53 + c) (hz :: P'')
          (List.replicate p hw ++ (hx :: (List.replicate n hw ++ [hz]))) := by
  rw [show (62 : ℕ) + c = 53 + c + 9 from by omega,
    phase4_shift n c p (PvsNP.RoundMove.roundMoveSteps p n) (by omega) P'',
    PvsNP.RoundMove.roundMove_run, PvsNP.RoundMove.cfH_state,
    show 53 + c + 0 = 53 + c from by omega]
  cases List.replicate p hw ++ (hx :: (List.replicate n hw ++ [hz])) with
  | nil => rfl
  | cons x R' => rfl

/-- `singleTM3` 在 `53+c` 上一步到 `54+c`（过路换相，带子不动）。 -/
theorem step53_3 (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM3 n c).step ⟨53 + c, l, a, r⟩ = ⟨54 + c, l, a, r⟩ := by
  have ha : (singleTM3 n c).accept = 70 + c + n := rfl
  have hb : (singleTM3 n c).reject = 70 + c + n := rfl
  have hh : ¬ (singleTM3 n c).halted ⟨53 + c, l, a, r⟩ := by
    simp only [TM.halted, ha, hb]
    omega
  simp only [TM.step, hh, if_false]
  show (singleTM3 n c).move (singleδ3 n c (53 + c) a).1 l (singleδ3 n c (53 + c) a).2.1 r
    (singleδ3 n c (53 + c) a).2.2 = ⟨54 + c, l, a, r⟩
  rw [switch_53_3 n c a]
  rfl

/-- 相接（D38 版）：`53+c → 54+c`。 -/
theorem switch53_3 (n c : ℕ) (L R : List ΓH) :
    (singleTM3 n c).run 1 (cfH (53 + c) L R) = cfH (54 + c) L R := by
  cases R with
  | nil => exact step53_3 n c L hz []
  | cons b R' => exact step53_3 n c L b R'

/-- `singleTM3` 在 `54+c` 上一步到相五块首 `65+c+n`。 -/
theorem step54_mk (n c : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (singleTM3 n c).step ⟨54 + c, l, a, r⟩ = ⟨65 + c + n, l, a, r⟩ := by
  have ha : (singleTM3 n c).accept = 70 + c + n := rfl
  have hb : (singleTM3 n c).reject = 70 + c + n := rfl
  have hh : ¬ (singleTM3 n c).halted ⟨54 + c, l, a, r⟩ := by
    simp only [TM.halted, ha, hb]
    omega
  simp only [TM.step, hh, if_false]
  show (singleTM3 n c).move (singleδ3 n c (54 + c) a).1 l (singleδ3 n c (54 + c) a).2.1 r
    (singleδ3 n c (54 + c) a).2.2 = ⟨65 + c + n, l, a, r⟩
  rw [singleδ3_eq n c (54 + c) a (by omega) (by omega),
    PvsNP.SingleFix.switch_rm2_2 n c hc hn a]
  rfl

/-- 相接（D38 版）：`54+c → 65+c+n`（rm2 的 accept 交给 cross 块首）。 -/
theorem step54_3 (n c : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (L R : List ΓH) :
    (singleTM3 n c).run 1 (cfH (54 + c) L R) = cfH (65 + c + n) L R := by
  cases R with
  | nil => exact step54_mk n c hc hn L hz []
  | cons b R' => exact step54_mk n c hc hn L b R'

/-- **相四 + 相接（D38 版）**：`singleTM3` 从 `62+c` 出发 `roundMoveSteps + 2` 步到相五块首 `65+c+n`。 -/
theorem phase4_run3 (n c p : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (P'' : List ΓH) :
    (singleTM3 n c).run (PvsNP.RoundMove.roundMoveSteps p n + 2)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz]))
      = cfH (65 + c + n) (hz :: P'')
          (List.replicate p hw ++ (hx :: (List.replicate n hw ++ [hz]))) := by
  rw [TM.run_add (m := PvsNP.RoundMove.roundMoveSteps p n)]
  have hagree : (singleTM3 n c).run (PvsNP.RoundMove.roundMoveSteps p n)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz]))
      = (singleTM2 n c).run (PvsNP.RoundMove.roundMoveSteps p n)
        (cfH (62 + c) (hz :: P'') (List.replicate p hw ++ [hz])) := by
    refine run_agree n c (PvsNP.RoundMove.roundMoveSteps p n) _ ?_ ?_
    · intro i hi
      rw [show (62 : ℕ) + c = 53 + c + 9 from by omega,
        phase4_shift n c p i (by omega) P'']
      show 53 + c + ((PvsNP.RoundMove.roundMove n).run i
        (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state ≠ 31
      have h1 := PvsNP.SingleFull.rm_noHalt_cfH n i 9 (hz :: P'')
        (List.replicate p hw ++ [hz]) (by decide) (by decide)
      have hlt : ((PvsNP.RoundMove.roundMove n).run i
          (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state < 12 + n :=
        run_state_lt (PvsNP.RoundMove.roundMove n) (12 + n)
          (fun q' g _ => by
            have h := PvsNP.SingleFix.rmδ_lt n q' g
            show (PvsNP.RoundMove.rmδ n q' g).1 < 12 + n
            omega)
          i (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))
          (by
            have h0 := PvsNP.RoundMove.cfH_state 9 (hz :: P'')
              (List.replicate p hw ++ [hz])
            omega)
      omega
    · intro i hi
      rw [show (62 : ℕ) + c = 53 + c + 9 from by omega,
        phase4_shift n c p i (by omega) P'']
      show 53 + c + ((PvsNP.RoundMove.roundMove n).run i
        (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state ≠ 53 + c
      have hlt : ((PvsNP.RoundMove.roundMove n).run i
          (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))).state < 12 + n :=
        run_state_lt (PvsNP.RoundMove.roundMove n) (12 + n)
          (fun q' g _ => by
            have h := PvsNP.SingleFix.rmδ_lt n q' g
            show (PvsNP.RoundMove.rmδ n q' g).1 < 12 + n
            omega)
          i (cfH 9 (hz :: P'') (List.replicate p hw ++ [hz]))
          (by
            have h0 := PvsNP.RoundMove.cfH_state 9 (hz :: P'')
              (List.replicate p hw ++ [hz])
            omega)
      have h1 := rm_state_le11 n p P'' i
      have h0 := rm_exit_avoid n p P'' i hi
      omega
  rw [hagree, phase4_exit2 n c p P'']
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1),
    switch53_3, step54_3 n c hc hn]


/-! ## 8. 相接 `52+c → 62+c` 与整趟拼装（到相五块首 `65+c+n`） -/

/-- `singleTM2` 在 `52+c`（addU 的 accept）上一步到 `62+c`（rm2 起点）。 -/
theorem step52_2 (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨52 + c, l, a, r⟩ = ⟨62 + c, l, a, r⟩ := by
  have ha : (singleTM2 n c).accept = 70 + c + n := rfl
  have hb : (singleTM2 n c).reject = 70 + c + n := rfl
  have hh : ¬ (singleTM2 n c).halted ⟨52 + c, l, a, r⟩ := by
    simp only [TM.halted, ha, hb]
    omega
  simp only [TM.step, hh, if_false]
  show (singleTM2 n c).move (singleδ2 n c (52 + c) a).1 l (singleδ2 n c (52 + c) a).2.1 r
    (singleδ2 n c (52 + c) a).2.2 = ⟨62 + c, l, a, r⟩
  rw [PvsNP.SingleFix.switch_addU2 n c a]
  rfl

/-- 相接一步（D38 版）：`52+c → 62+c`。 -/
theorem switch52_3 (n c : ℕ) (L R : List ΓH) :
    (singleTM3 n c).run 1 (cfH (52 + c) L R) = cfH (62 + c) L R := by
  have h1 : (cfH (52 + c) L R).state ≠ 31 := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  have h2 : (cfH (52 + c) L R).state ≠ 53 + c := by
    rw [PvsNP.RoundMove.cfH_state]; omega
  rw [show (singleTM3 n c).run 1 (cfH (52 + c) L R)
      = (singleTM3 n c).step (cfH (52 + c) L R) from rfl,
    step_agree n c (cfH (52 + c) L R) h1 h2]
  cases R with
  | nil => exact step52_2 n c L hz []
  | cons b R' => exact step52_2 n c L b R'

/-- **整趟（D38 版）**：`mulU → rm1 → addU → rm2`，从 `entry a b L` 跑到相五块首 `65+c+n`。
步数 = `(mulSteps a b + 1) + (roundMoveSteps (a*b) c + 1) + 1 + addSteps (a*b) c + 1
      + (roundMoveSteps (a*b+c) n + 2)`。 -/
theorem singleTM3_upto_65 (n c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hn : 1 ≤ n) (L : List ΓH) :
    (singleTM3 n c).run
        (MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
          + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2))
        (entry a b L)
      = cfH (65 + c + n) (hz :: hz :: (List.replicate (a+b) hz ++ L))
          (List.replicate (a*b + c) hw ++ hx :: (List.replicate n hw ++ [hz])) := by
  rw [show MulU.mulSteps a b + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b) c + 1) + 1
        + AddU.addSteps (a*b) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2)
      = (MulU.mulSteps a b + 1)
        + ((PvsNP.RoundMove.roundMoveSteps (a*b) c + 1)
          + (1 + (AddU.addSteps (a*b) c
            + (1 + (PvsNP.RoundMove.roundMoveSteps (a*b + c) n + 2))))) from by omega]
  rw [TM.run_add (m := MulU.mulSteps a b + 1), PvsNP.SingleFull2.singleTM3_upto_40]
  rw [TM.run_add (m := PvsNP.RoundMove.roundMoveSteps (a*b) c + 1),
    phase2_run3 n c a b ha hb L]
  rw [TM.run_add (m := 1), switch32_3]
  rw [TM.run_add (m := AddU.addSteps (a*b) c),
    phase3_run3 n c (a*b) c (hz :: (List.replicate (a+b) hz ++ L))]
  rw [TM.run_add (m := 1), switch52_3]
  rw [phase4_run3 n c (a*b + c) hc hn (hz :: (List.replicate (a+b) hz ++ L))]

end SingleFull3
end PvsNP
