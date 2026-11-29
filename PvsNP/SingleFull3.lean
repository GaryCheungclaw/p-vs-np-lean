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

end SingleFull3
end PvsNP
