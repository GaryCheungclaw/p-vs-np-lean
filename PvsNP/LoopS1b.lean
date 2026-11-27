import PvsNP.RoundCtx
import PvsNP.DecCtr

/-!
# S1b 总装：循环外壳 `shellTM` + 计数器 `decCtr` + `q` 回合总装

`unit := roundTM2.seq decCtr`：一回合 = 复制一回合（写 `ctxB` 分隔） + 消费一个计数器格。
`loopTM := shellTM unit`：`unit` 接受（回合完成） → 重开；`unit` 拒绝（计数器空） → 整机接受。

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace LoopS1b

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy DecCtr

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 外壳 -/

/-- **循环外壳**：内层机接受 → 重开；内层机拒绝 → 整机接受。 -/
def shellTM {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) : TM (Qu ⊕ Fin 4) ΓH where
  start := Sum.inl U.start
  accept := Sum.inr 0
  reject := Sum.inr 3
  blank := U.blank
  inp := fun _ => hw
  δ := fun q g =>
    match q with
    | Sum.inl qu =>
        if qu = U.accept then (Sum.inr 1, g, Dir.stay)
        else if qu = U.reject then (Sum.inr 0, g, Dir.stay)
        else
          let t := U.δ qu g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr qc =>
        if qc = 1 then (Sum.inl U.start, g, Dir.stay)
        else (Sum.inr qc, g, Dir.stay)

theorem shell_start {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) : (shellTM U).start = Sum.inl U.start := rfl
theorem shell_accept {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) :
    (shellTM U).accept = (Sum.inr 0 : Qu ⊕ Fin 4) := rfl
theorem shell_reject {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) :
    (shellTM U).reject = (Sum.inr 3 : Qu ⊕ Fin 4) := rfl
theorem shell_blank {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) : (shellTM U).blank = U.blank := rfl

/-- 外壳的走一步与内层机一致（空白相同）。 -/
theorem shell_move {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (s : Qu) (l : List ΓH)
    (a : ΓH) (r : List ΓH) (d : Dir) :
    (shellTM U).move (Sum.inl s) l a r d
      = ⟨Sum.inl (U.move s l a r d).state, (U.move s l a r d).left,
          (U.move s l a r d).head, (U.move s l a r d).right⟩ := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 非停机状态上的一步：外壳照抄内层机的一步。 -/
theorem shell_step_inl {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (c : Cfg Qu ΓH)
    (hacc : c.state ≠ U.accept) (hrej : c.state ≠ U.reject) :
    (shellTM U).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inl (U.step c).state, (U.step c).left, (U.step c).head, (U.step c).right⟩ := by
  rcases hδ : U.δ c.state c.head with ⟨s, a, d⟩
  have hU : U.step c = U.move s c.left a c.right d := by
    simp [TM.step, TM.halted, hacc, hrej, hδ]
  have hS : (shellTM U).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = (shellTM U).move (Sum.inl s) c.left a c.right d := by
    simp [TM.step, TM.halted, shellTM, hacc, hrej, hδ]
  rw [hU, hS, shell_move]

/-- 整段搬运（沿途不停机）。 -/
theorem shell_run_inl {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (c : Cfg Qu ΓH) :
    ∀ (t : ℕ), (∀ i < t, (U.run i c).state ≠ U.accept ∧ (U.run i c).state ≠ U.reject) →
      (shellTM U).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (U.run t c).state, (U.run t c).left, (U.run t c).head, (U.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev := shell_run_inl U c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := shellTM U) t, hprev, shell_step_inl U _ ht.1 ht.2]
    rw [TM.run_succ (M := U) t]

/-- 整段搬运（终点给定）：内层机 `t` 步到 `c'`、沿途不停机 ⟹ 外壳照搬。 -/
theorem shell_run_from_unit {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (c c' : Cfg Qu ΓH)
    (t : ℕ) (hrun : U.run t c = c')
    (hsafe : ∀ i < t, (U.run i c).state ≠ U.accept ∧ (U.run i c).state ≠ U.reject) :
    (shellTM U).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl c'.state, c'.left, c'.head, c'.right⟩ := by
  rw [← hrun]
  exact shell_run_inl U c t hsafe

/-- 内层机接受：外壳一步进重启态 `1`（非停机）。 -/
theorem shell_step_restart {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM U).step ⟨Sum.inl U.accept, l, a, r⟩ = ⟨Sum.inr 1, l, a, r⟩ := by
  simp [TM.step, TM.halted, shellTM, TM.move]

/-- 重启态 `1` → 内层机起点（一步）。 -/
theorem shell_step_restart_back {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (l : List ΓH)
    (a : ΓH) (r : List ΓH) :
    (shellTM U).step ⟨Sum.inr 1, l, a, r⟩ = ⟨Sum.inl U.start, l, a, r⟩ := by
  simp [TM.step, TM.halted, shellTM, TM.move]

/-- 内层机拒绝：外壳一步接受（停机）。 -/
theorem shell_step_accept {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH)
    (hne : U.accept ≠ U.reject) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM U).step ⟨Sum.inl U.reject, l, a, r⟩ = ⟨Sum.inr 0, l, a, r⟩ := by
  simp [TM.step, TM.halted, shellTM, TM.move, hne, Ne.symm hne]

/-! ## 2. 一回合机 `unit` 与计数器消费 -/

/-- 一回合 = 复制一回合 + 消费一个计数器格。 -/
def unit : TM ((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ΓH := roundTM2.seq decCtr

theorem unit_blank : unit.blank = hz := rfl
theorem unit_accept : unit.accept = (Sum.inr 0 : (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) := rfl
theorem unit_reject : unit.reject = (Sum.inr 1 : (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) := rfl
theorem unit_start : unit.start = Sum.inl (Sum.inl (3 : Fin 6)) := rfl
theorem unit_accept_ne_reject : unit.accept ≠ unit.reject := by
  rw [unit_accept, unit_reject]; simp

/-- 整机。 -/
def loopTM : TM (((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4) ΓH := shellTM unit

theorem loopTM_start : loopTM.start = Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))) := rfl
theorem loopTM_accept :
    loopTM.accept = (Sum.inr 0 : ((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4) := rfl

/-! ## 3. 成本与循环不变式 -/

/-- 副本区累计：每回合追加 `hw^n ctxB`。 -/
def regOf (n : ℕ) : ℕ → List ΓH
  | 0 => []
  | i + 1 => regOf n i ++ (List.replicate n hw ++ [ctxB])

theorem regOf_length (n i : ℕ) : (regOf n i).length = i * (n + 1) := by
  induction i with
  | zero => simp [regOf]
  | succ i ih => simp [regOf, ih, List.length_append, List.length_replicate]; ring

/-- 一回合（复制 + 写分隔 + 回墙 + 消费 + 外壳重开）的成本。 -/
def pCost (n i : ℕ) : ℕ :=
  ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * (i * (n + 1))) + 1
      + (1 + 1 + ((i * (n + 1) + n) + 2)))
    + 1 + (2 * i + 2 * n + 8) + 2

/-- 最后一回合（消费后拒绝 → 外壳接受）的成本。 -/
def pLast (n i : ℕ) : ℕ :=
  ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * (i * (n + 1))) + 1
      + (1 + 1 + ((i * (n + 1) + n) + 2)))
    + 1 + (2 * i + 2 * n + 8) + 1

/-- 剩余 `r` 回合、已消费 `i` 格时的总步数。 -/
def T (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, i => pLast n i
  | r + 2, i => pCost n i + T n (r + 1) (i + 1)

/-- 循环不变式：状态在回合机起点，头在第二道墙 `hs`，副本区 `regOf n i`。 -/
def Inv (n Q i : ℕ) : Cfg (((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4) ΓH :=
  ⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
    List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)),
    hs, regOf n i⟩


/-! ## 4. 副本区可穿越 + 继续回合 -/

/-- 副本区全是可穿越符号。 -/
theorem regOf_pass (n i : ℕ) : ∀ x ∈ regOf n i, PassThru x := by
  induction i with
  | zero => intro x hx; simp [regOf] at hx
  | succ i ih =>
    intro x hx
    simp only [regOf, List.mem_append] at hx
    rcases hx with h | h | h
    · exact ih x h
    · rw [List.eq_of_mem_replicate h]; exact pass_hw
    · simp only [List.mem_singleton] at h
      rw [h]; exact pass_ctxB

/-- 内层机拒绝：外壳一步接受（`run 1` 版）。 -/
theorem shell_accept_run1 {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH)
    (hne : U.accept ≠ U.reject) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM U).run 1 ⟨Sum.inl U.reject, l, a, r⟩ = ⟨Sum.inr 0, l, a, r⟩ := by
  show (shellTM U).step ⟨Sum.inl U.reject, l, a, r⟩ = ⟨Sum.inr 0, l, a, r⟩
  exact shell_step_accept U hne l a r

/-- 两步骤重启：`unit` 接受态 → 外壳重开回 `unit` 起点。 -/
theorem shell_restart2 {Qu : Type} [DecidableEq Qu] (U : TM Qu ΓH) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM U).run 2 ⟨Sum.inl U.accept, l, a, r⟩ = ⟨Sum.inl U.start, l, a, r⟩ := by
  simp only [TM.run]
  rw [shell_step_restart, shell_step_restart_back]

/-- **继续回合**：`Inv n Q i → Inv n Q (i+1)`，`pCost n i` 步。 -/
theorem iter_run (n Q i : ℕ) (hn : 1 ≤ n) (hi : i + 1 < Q) :
    loopTM.run (pCost n i) (Inv n Q i) = Inv n Q (i + 1) := by
  have hreg := regOf_pass n i
  obtain ⟨hrun, hsafe⟩ :=
    round_run_gen (List.replicate (Q - i) hw ++ List.replicate i ctxA) n hn (regOf n i) hreg
  have hleft : ((List.replicate (Q - i) hw ++ List.replicate i ctxA) ++ hs :: List.replicate n hw).reverse
      = List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)) := by
    simp [List.reverse_append, repl_rev, List.append_assoc]
  have hL : (regOf n i).length = i * (n + 1) := regOf_length n i
  rw [hleft, hL] at hrun hsafe
  have hregS : regOf n i ++ List.replicate n hw ++ [ctxB] = regOf n (i + 1) := by
    simp [regOf, List.append_assoc]
  rw [hregS] at hrun
  have hdec := decCtr_spec n Q i hn hi (regOf n (i + 1))
  have hdecs := decCtr_spec_safe n Q i hn hi (regOf n (i + 1))
  have h := seq_round_gen roundTM2 decCtr (rfl : roundTM2.blank = decCtr.blank)
    ⟨Sum.inl (3 : Fin 6),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      regOf n i⟩
    _ ⟨Sum.inr (Sum.inr (0 : Fin 3)),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      regOf n (i + 1)⟩ hrun hsafe rfl
    (2 * i + 2 * n + 8)
    ⟨(0 : Fin 10),
      List.replicate n hw ++
        (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (Q - i - 1) hw)), hs,
      regOf n (i + 1)⟩ hdec hdecs
  obtain ⟨hunit, hunitsafe⟩ := h
  have hshell := shell_run_from_unit unit
    ⟨Sum.inl (Sum.inl (3 : Fin 6)),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      regOf n i⟩
    ⟨Sum.inr (0 : Fin 10),
      List.replicate n hw ++
        (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (Q - i - 1) hw)), hs,
      regOf n (i + 1)⟩ _ hunit hunitsafe
  have hcInv : (⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      regOf n i⟩ : Cfg (((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4) ΓH) = Inv n Q i := rfl
  have hpC : pCost n i = ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * (i * (n + 1))) + 1
      + (1 + 1 + ((i * (n + 1) + n) + 2))) + 1 + (2 * i + 2 * n + 8) + 2 := rfl
  rw [hpC]
  simp only [loopTM]
  rw [TM.run_add, ← hcInv, hshell]
  exact shell_restart2 unit _ hs (regOf n (i + 1))


/-! ## 5. 最后一回合与循环归纳 -/

/-- 终点：计数器全部消费（`ctxA^Q`），副本区 `regOf n Q`，状态为外壳接受。 -/
def End (n Q : ℕ) : Cfg (((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4) ΓH :=
  ⟨Sum.inr 0, List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs, regOf n Q⟩

/-- **最后一回合**：`Inv n Q (Q-1)` → `End n Q`。 -/
theorem last_run (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) :
    loopTM.run (pLast n (Q - 1)) (Inv n Q (Q - 1)) = End n Q := by
  have hQ0 : Q - (Q - 1) = 1 := by omega
  have hI : Inv n Q (Q - 1)
      = ⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
          List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
          regOf n (Q - 1)⟩ := by
    simp [Inv, hQ0]
  rw [hI]
  have hreg := regOf_pass n (Q - 1)
  obtain ⟨hrun, hsafe⟩ :=
    round_run_gen (List.replicate 1 hw ++ List.replicate (Q - 1) ctxA) n hn (regOf n (Q - 1)) hreg
  have hleft : ((List.replicate 1 hw ++ List.replicate (Q - 1) ctxA) ++
        hs :: List.replicate n hw).reverse
      = List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])) := by
    simp [List.reverse_append, repl_rev, List.append_assoc]
  have hL : (regOf n (Q - 1)).length = (Q - 1) * (n + 1) := regOf_length n (Q - 1)
  rw [hleft, hL] at hrun hsafe
  have hregS : regOf n (Q - 1) ++ List.replicate n hw ++ [ctxB] = regOf n (Q - 1 + 1) := by
    simp [regOf, List.append_assoc]
  rw [hregS] at hrun
  have hdec := decCtr_last n Q hn hQ (regOf n (Q - 1 + 1))
  have hdecs := decCtr_last_safe n Q hn hQ (regOf n (Q - 1 + 1))
  have h := seq_round_gen roundTM2 decCtr (rfl : roundTM2.blank = decCtr.blank)
    ⟨Sum.inl (3 : Fin 6),
      List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
      regOf n (Q - 1)⟩
    _ ⟨Sum.inr (Sum.inr (0 : Fin 3)),
      List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
      regOf n (Q - 1 + 1)⟩ hrun hsafe rfl
    (2 * (Q - 1) + 2 * n + 8)
    ⟨(1 : Fin 10),
      List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
      regOf n (Q - 1 + 1)⟩ hdec hdecs
  obtain ⟨hunit, hunitsafe⟩ := h
  have hshell := shell_run_from_unit unit
    ⟨Sum.inl (Sum.inl (3 : Fin 6)),
      List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
      regOf n (Q - 1)⟩
    ⟨Sum.inr (1 : Fin 10),
      List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
      regOf n (Q - 1 + 1)⟩ _ hunit hunitsafe
  have hpL : pLast n (Q - 1)
      = ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ((Q - 1) * (n + 1))) + 1
          + (1 + 1 + (((Q - 1) * (n + 1) + n) + 2))) + 1 + (2 * (Q - 1) + 2 * n + 8) + 1 := by
    simp [pLast]
  have hmain : loopTM.run (((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * ((Q - 1) * (n + 1))) + 1
      + (1 + 1 + (((Q - 1) * (n + 1) + n) + 2))) + 1 + (2 * (Q - 1) + 2 * n + 8))
      ⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
        List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
        regOf n (Q - 1)⟩
      = ⟨Sum.inl (Sum.inr (1 : Fin 10)),
        List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
        regOf n (Q - 1 + 1)⟩ := by
    simp only [loopTM]
    exact hshell
  rw [hpL, TM.run_add, hmain]
  simp only [loopTM]
  rw [show Q - 1 + 1 = Q from by omega]
  exact shell_accept_run1 unit unit_accept_ne_reject
    (List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz]))) hs (regOf n Q)

/-- **循环 `r` 回合**：从 `Inv n Q i`（`i + r = Q`）跑到 `End n Q`。 -/
theorem loop_run (n Q : ℕ) (hn : 1 ≤ n) :
    ∀ r i, i + r = Q → 1 ≤ r → loopTM.run (T n r i) (Inv n Q i) = End n Q
  | 1, i, hi, _ => by
    have hiQ : i = Q - 1 := by omega
    subst hiQ
    exact last_run n Q hn (by omega)
  | r + 2, i, hi, _ => by
    have hir : i + 1 < Q := by omega
    rw [show T n (r + 2) i = pCost n i + T n (r + 1) (i + 1) from rfl, TM.run_add,
      iter_run n Q i hn hir]
    exact loop_run n Q hn (r + 1) (i + 1) (by omega) (by omega)

/-- **总装**：`q` 回合把 `hw^q` 计数器打平成 `ctxA^q`，并产出 `q` 份 `hw^n ctxB`。 -/
theorem s1b_spec (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) :
    loopTM.run (T n Q 0)
        ⟨loopTM.start, (List.replicate Q hw ++ hs :: List.replicate n hw).reverse, hs, []⟩
      = End n Q := by
  have hcInv : (⟨loopTM.start,
      (List.replicate Q hw ++ hs :: List.replicate n hw).reverse, hs, ([] : List ΓH)⟩
      : Cfg (((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4) ΓH) = Inv n Q 0 := by
    simp [Inv, loopTM_start, regOf, List.reverse_append, List.append_assoc]
  rw [hcInv]
  exact loop_run n Q hn Q 0 (by omega) hQ

end LoopS1b
end PvsNP
