import PvsNP.StepLoopH

/-!
# P30 第十二棒 B：类型稳定的重启件 `RestartTM`

`StepLoopH.gRounds_run` 是**配置级**归纳：`TM.seq` 每叠一圈状态类型就多一层 `Sum`
（`(Q⊕Q)⊕Q` …），到不了「一台机跑 `g` 圈」。本文件造一台**闭环 TM**：状态类型固定
`Q ⊕ Q`，左半边是圈机 `R`、右半边是钟 `T`；δ 里显式给两条回边——圈机的接受态 ↦ 钟的
入口（`Sum.inr T.start`），钟落回圈机入口态（`R.start`）↦ 圈机入口（`Sum.inl R.start`）。
这样一圈接一圈不用重贴类型。

主定理（入口/出口带形见各定理陈述）：

* `LoopSystem.step_inl / step_inr / step_accept / step_back`：δ 的逐条形状；
* `LoopSystem.run_inl / run_inr / run_clock`：两个阶段的整段搬运；
* `LoopSystem.loopTM_delta_round`：一台机跑一圈，出口带形逐字 = `entry (k+1)`；
* `LoopSystem.loopTM_iterate`：对 `k` 归纳，一台机跑 `k` 圈，出口 = `entry k`；
* `LoopSystem.loopTM_iterate_noHalt`：沿途不停机（把配置级 `gRounds_run` 升成机器级）。

与 `RoundSystem` 相比多的真前提只有一条：钟在跑的时候不许路过圈机入口态
（clock_mid）——回边占用的正是那一个状态；再加钟的接受/拒绝态不是圈机入口态
（clock_noacc / clock_norej）。这一条要按具体交接机逐条兑现。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace PvsNP
namespace RestartTM

open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.StepLoopH

variable {Q : Type} [DecidableEq Q]

/-! ## 1. 闭环机框架：`LoopSystem` 与 `loopTM` -/

/-- 在 `RoundSystem` 之上补三条「回边可用」的前提：
钟的跑动不路过圈机入口态，且钟的接受/拒绝态都不是圈机入口态。 -/
structure LoopSystem (Q : Type) [DecidableEq Q] extends RoundSystem Q where
  /-- 钟跑动中不路过圈机入口态（回边占用这个状态） -/
  clock_mid : ∀ k j, j < hsteps → (T.run j (handoff T (exit k))).state ≠ R.start
  /-- 钟的接受态不是圈机入口态 -/
  clock_noacc : R.start ≠ T.accept
  /-- 钟的拒绝态不是圈机入口态 -/
  clock_norej : R.start ≠ T.reject

/-- 把 `Q` 侧格局抬进闭环机的 `inl`（圈机那半边）。 -/
def inlCfg (c : Cfg Q ΓH) : Cfg (Q ⊕ Q) ΓH :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 把 `Q` 侧格局抬进闭环机的 `inr`（钟那半边）。 -/
def inrCfg (c : Cfg Q ΓH) : Cfg (Q ⊕ Q) ΓH :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

/-- **闭环 TM**：状态类型固定 `Q ⊕ Q`。左 = 圈机 `R`，右 = 钟 `T`；
两条回边：`inl R.accept ↦ inr T.start`（交钟）、`inr R.start ↦ inl R.start`（交圈机）。 -/
def loopTM (S : LoopSystem Q) : TM (Q ⊕ Q) ΓH where
  start := Sum.inl S.R.start
  accept := Sum.inr S.T.accept
  reject := Sum.inr S.T.reject
  blank := S.R.blank
  inp := S.R.inp
  δ := fun q g =>
    match q with
    | Sum.inl q₁ =>
      if q₁ = S.R.accept then (Sum.inr S.T.start, g, Dir.stay)
      else
        let t := S.R.δ q₁ g
        (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr q₂ =>
      if q₂ = S.R.start then (Sum.inl S.R.start, g, Dir.stay)
      else
        let t := S.T.δ q₂ g
        (Sum.inr t.1, t.2.1, t.2.2)

namespace LoopSystem

variable (S : LoopSystem Q)

/-! ## 2. 单步形状 -/

/-- 闭环机在左半边永远不会「停机」（停机态都在右半边）。 -/
theorem not_halted_inl (q₁ : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ (loopTM S).halted ⟨Sum.inl q₁, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

/-- 闭环机在右半边停机 ⟺ 钟停机。 -/
theorem not_halted_inr (c : Cfg Q ΓH) (hacc : c.state ≠ S.T.accept)
    (hrej : c.state ≠ S.T.reject) : ¬ (loopTM S).halted (inrCfg c) := by
  rintro (h | h)
  · exact hacc (Sum.inr.inj h)
  · exact hrej (Sum.inr.inj h)

/-- 圈机没停时的单步：带子与 `R` 完全一致，状态包 `inl`。 -/
theorem step_inl (q₁ : Q) (hacc : q₁ ≠ S.R.accept) (hrej : q₁ ≠ S.R.reject)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (loopTM S).step ⟨Sum.inl q₁, l, a, r⟩ =
      ⟨Sum.inl (S.R.step ⟨q₁, l, a, r⟩).state, (S.R.step ⟨q₁, l, a, r⟩).left,
        (S.R.step ⟨q₁, l, a, r⟩).head, (S.R.step ⟨q₁, l, a, r⟩).right⟩ := by
  have hnh : ¬ S.R.halted ⟨q₁, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (not_halted_inl S q₁ l a r), TM.step, if_neg hnh]
  rcases hδ : S.R.δ q₁ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, loopTM, hacc, hδ]

/-- 圈机停在接受态：下一步交钟（回边一）。 -/
theorem step_accept (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (loopTM S).step ⟨Sum.inl S.R.accept, l, a, r⟩ = ⟨Sum.inr S.T.start, l, a, r⟩ := by
  rw [TM.step, if_neg (not_halted_inl S S.R.accept l a r)]
  simp [TM.move, loopTM]

/-- 钟没停（也没回边）时的单步：带子与 `T` 完全一致，状态包 `inr`。 -/
theorem step_inr (q₂ : Q) (hst : q₂ ≠ S.R.start) (hacc : q₂ ≠ S.T.accept)
    (hrej : q₂ ≠ S.T.reject) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (loopTM S).step ⟨Sum.inr q₂, l, a, r⟩ =
      ⟨Sum.inr (S.T.step ⟨q₂, l, a, r⟩).state, (S.T.step ⟨q₂, l, a, r⟩).left,
        (S.T.step ⟨q₂, l, a, r⟩).head, (S.T.step ⟨q₂, l, a, r⟩).right⟩ := by
  have hnh : ¬ S.T.halted ⟨q₂, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnh' : ¬ (loopTM S).halted ⟨Sum.inr q₂, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc (Sum.inr.inj h)
    · exact hrej (Sum.inr.inj h)
  rw [TM.step, if_neg hnh', TM.step, if_neg hnh]
  rcases hδ : S.T.δ q₂ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;>
    simp [TM.move, loopTM, hst, hδ, S.blank_eq]

/-- 钟落回圈机入口态：下一步交圈机（回边二）。 -/
theorem step_back (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (loopTM S).step ⟨Sum.inr S.R.start, l, a, r⟩ = ⟨Sum.inl S.R.start, l, a, r⟩ := by
  rw [TM.step, if_neg (by
    rintro (h | h)
    · exact S.clock_noacc (Sum.inr.inj h)
    · exact S.clock_norej (Sum.inr.inj h))]
  simp [TM.move, loopTM]

/-- 一圈的出口（`inl R.accept`）交给钟的那一步，写成带形。 -/
theorem step_accept_exit (k : ℕ) :
    (loopTM S).step (inlCfg (S.exit k)) = inrCfg (handoff S.T (S.exit k)) := by
  have hst : (S.exit k).state = S.R.accept := S.round_accept k
  rw [show inlCfg (S.exit k)
      = ⟨Sum.inl S.R.accept, (S.exit k).left, (S.exit k).head, (S.exit k).right⟩ by
    simp [inlCfg, hst]]
  rw [step_accept]
  rfl

/-- 钟回到圈机入口后交圈机那一步，写成带形。 -/
theorem step_back_entry (k : ℕ) :
    (loopTM S).step (inrCfg (S.entry k)) = inlCfg (S.entry k) := by
  have hst : (S.entry k).state = S.R.start := S.entry_start k
  rw [show inrCfg (S.entry k)
      = ⟨Sum.inr S.R.start, (S.entry k).left, (S.entry k).head, (S.entry k).right⟩ by
    simp [inrCfg, hst]]
  rw [step_back]
  simp [inlCfg, hst]

/-! ## 3. 两个阶段的整段搬运 -/

/-- 圈机阶段：`j ≤ steps` 步就是 `R` 自己跑 `j` 步，状态包 `inl`。 -/
theorem run_inl (k : ℕ) : ∀ j, j ≤ S.steps →
    (loopTM S).run j (inlCfg (S.entry k)) = inlCfg (S.R.run j (S.entry k)) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hjlt : j < S.steps := by omega
    rw [TM.run_succ, ih (by omega), TM.run_succ (M := S.R) j (S.entry k)]
    have hnh := S.round_noHalt k j hjlt
    exact step_inl S _ (fun h => hnh (Or.inl h)) (fun h => hnh (Or.inr h)) _ _ _

/-- 钟阶段：`t ≤ hsteps` 步就是 `T` 自己从交接落点跑 `t` 步，状态包 `inr`。 -/
theorem run_inr (k : ℕ) : ∀ t, t ≤ S.hsteps →
    (loopTM S).run t (inrCfg (handoff S.T (S.exit k))) =
      inrCfg (S.T.run t (handoff S.T (S.exit k))) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htlt : t < S.hsteps := by omega
    rw [TM.run_succ, ih (by omega), TM.run_succ (M := S.T) t (handoff S.T (S.exit k))]
    have hnh := S.hand_noHalt k t htlt
    exact step_inr S _ (S.clock_mid k t htlt) (fun h => hnh (Or.inl h))
      (fun h => hnh (Or.inr h)) _ _ _

/-- 一圈 + 交钟：`steps + 1 + t` 步跑到钟的第 `t` 步格局（`t ≤ hsteps`）。 -/
theorem run_clock (k t : ℕ) (ht : t ≤ S.hsteps) :
    (loopTM S).run (S.steps + 1 + t) (inlCfg (S.entry k)) =
      inrCfg (S.T.run t (handoff S.T (S.exit k))) := by
  have e : S.steps + 1 + t = S.steps + (1 + t) := by omega
  rw [e, TM.run_add, run_inl S k S.steps le_rfl, S.round_run k, TM.run_add]
  rw [show (loopTM S).run 1 (inlCfg (S.exit k)) = (loopTM S).step (inlCfg (S.exit k))
      from rfl, step_accept_exit]
  exact run_inr S k t ht

/-! ## 4. 一圈（`loopTM_delta_round`） -/

/-- **一圈**：闭环机跑 `steps + 1 + hsteps + 1` 步，从第 `k` 圈入口回到**同一类型**的
第 `k+1` 圈入口，带形逐字 = `entry (k+1)`。这一步不需要重贴类型。 -/
theorem loopTM_delta_round (k : ℕ) :
    (loopTM S).run (S.steps + 1 + S.hsteps + 1) (inlCfg (S.entry k))
      = inlCfg (S.entry (k + 1)) := by
  have hc := run_clock S k S.hsteps le_rfl
  rw [S.hand_run k] at hc
  have e : S.steps + 1 + S.hsteps + 1 = (S.steps + 1 + S.hsteps) + 1 := by omega
  rw [e, TM.run_add, hc]
  rw [show (loopTM S).run 1 (inrCfg (S.entry (k + 1)))
      = (loopTM S).step (inrCfg (S.entry (k + 1))) from rfl, step_back_entry]

/-! ## 5. `k` 圈（`loopTM_iterate`）与沿途不停机 -/

/-- 一圈的长度（`steps + 1 + hsteps + 1`）。 -/
def loopLen (S : LoopSystem Q) : ℕ := S.steps + 1 + S.hsteps + 1

/-- **一台机跑 `k` 圈**：`k * loopLen` 步后停在第 `k` 圈入口，带形逐字 = `entry k`。 -/
theorem loopTM_iterate : ∀ k,
    (loopTM S).run (k * loopLen S) (inlCfg (S.entry 0)) = inlCfg (S.entry k)
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by
    have h : (k + 1) * loopLen S = k * loopLen S + loopLen S := by ring
    rw [h, TM.run_add, loopTM_iterate k]
    exact loopTM_delta_round S k

/-- 圈中某一格（`o < loopLen`）从第 `b` 圈入口出发不会停机（`loopTM_iterate_noHalt` 的核）。 -/
theorem not_halted_block (b o : ℕ) (ho : o < S.steps + 1 + S.hsteps + 1) :
    ¬ (loopTM S).halted ((loopTM S).run o (inlCfg (S.entry b))) := by
  rcases Nat.lt_or_ge o S.steps with hlt | hge
  · rw [run_inl S b o (by omega)]
    exact not_halted_inl S _ _ _ _
  · rcases Nat.lt_or_ge o (S.steps + 1) with hlt2 | hge2
    · have ho_eq : o = S.steps := by omega
      rw [ho_eq, run_inl S b S.steps le_rfl, S.round_run b]
      exact not_halted_inl S _ _ _ _
    · rcases Nat.lt_or_ge o (S.steps + 1 + S.hsteps) with hlt3 | hge3
      · have ho_eq : o = S.steps + 1 + (o - (S.steps + 1)) := by omega
        rw [ho_eq, run_clock S b (o - (S.steps + 1)) (by omega)]
        have hnh := S.hand_noHalt b (o - (S.steps + 1)) (by omega)
        exact not_halted_inr S _ (fun h => hnh (Or.inl h)) (fun h => hnh (Or.inr h))
      · have ho_eq : o = S.steps + 1 + S.hsteps := by omega
        rw [ho_eq, run_clock S b S.hsteps le_rfl, S.hand_run b]
        exact not_halted_inr S _ (by rw [S.entry_start]; exact S.clock_noacc)
          (by rw [S.entry_start]; exact S.clock_norej)

/-- **沿途不停机**：一台机跑 `k` 圈，任一前 `k * loopLen` 步都还没停机
（把配置级 `gRounds_run` 升成机器级）。 -/
theorem loopTM_iterate_noHalt (k : ℕ) : ∀ j, j < k * loopLen S →
    ¬ (loopTM S).halted ((loopTM S).run j (inlCfg (S.entry 0))) := by
  intro j hj
  have hLpos : 0 < loopLen S := by simp [loopLen]
  have hbk : j / loopLen S < k := by
    by_contra h
    have h1 : k ≤ j / loopLen S := by omega
    have h2 : k * loopLen S ≤ (j / loopLen S) * loopLen S := Nat.mul_le_mul_right _ h1
    have h3 : (j / loopLen S) * loopLen S ≤ j := Nat.div_mul_le_self j (loopLen S)
    omega
  have hdec : (j / loopLen S) * loopLen S + j % loopLen S = j := by
    simpa [Nat.mul_comm] using Nat.div_add_mod j (loopLen S)
  have hmod : j % loopLen S < loopLen S := Nat.mod_lt _ hLpos
  have key : (loopTM S).run j (inlCfg (S.entry 0))
      = (loopTM S).run (j % loopLen S) (inlCfg (S.entry (j / loopLen S))) := by
    nth_rewrite 1 [← hdec]
    rw [TM.run_add, loopTM_iterate S (j / loopLen S)]
  rw [key]
  exact not_halted_block S (j / loopLen S) (j % loopLen S) (by simpa [loopLen] using hmod)

end LoopSystem

/-! ## 6. 小实例：非空（三状态闭环机跑两圈） -/

/-- 圈机：`0`（入口）一步跳到 `1`（接受）。 -/
def demoR : TM (Fin 3) ΓH where
  start := 0
  accept := 1
  reject := 1
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q a => if q = 0 then (1, a, Dir.stay) else (q, a, Dir.stay)

/-- 钟：`1`（入口）一步跳回 `0`（圈机入口）。 -/
def demoT : TM (Fin 3) ΓH where
  start := 1
  accept := 2
  reject := 2
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q a => if q = 1 then (0, a, Dir.stay) else (q, a, Dir.stay)

/-- 实例：一圈 = 4 步（圈 1 步 + 交钟 1 步 + 钟 1 步 + 交圈机 1 步）。 -/
def demoSystem : LoopSystem (Fin 3) where
  R := demoR
  T := demoT
  steps := 1
  hsteps := 1
  entry := fun _ => ⟨0, [], hz, []⟩
  exit := fun _ => ⟨1, [], hz, []⟩
  blank_eq := rfl
  entry_start := fun _ => rfl
  round_run := fun _ => by decide
  round_accept := fun _ => rfl
  round_noHalt := fun _ j hj => by
    have h0 : j = 0 := by omega
    rw [h0]; decide
  hand_run := fun _ => by decide
  hand_noHalt := fun _ j hj => by
    have h0 : j = 0 := by omega
    rw [h0]; decide
  clock_mid := fun k j hj => by
    have h0 : j = 0 := by omega
    rw [h0]; decide
  clock_noacc := by decide
  clock_norej := by decide

/-- 跑三圈中的前一步：`3` 步后落在钟那半边的第 1 圈入口。 -/
example : (loopTM demoSystem).run 3 (inlCfg (demoSystem.entry 0))
    = inrCfg (demoSystem.entry 1) := by decide

/-- 整整一圈：`4` 步后回到同类型的下一圈入口。 -/
example : (loopTM demoSystem).run 4 (inlCfg (demoSystem.entry 0))
    = inlCfg (demoSystem.entry 1) := by decide

/-- 两圈：`8` 步。 -/
example : (loopTM demoSystem).run 8 (inlCfg (demoSystem.entry 0))
    = inlCfg (demoSystem.entry 2) := by decide

/-! ## 7. 公理审计 -/

#print axioms PvsNP.RestartTM.LoopSystem.step_inl
#print axioms PvsNP.RestartTM.LoopSystem.step_inr
#print axioms PvsNP.RestartTM.LoopSystem.step_accept
#print axioms PvsNP.RestartTM.LoopSystem.step_back
#print axioms PvsNP.RestartTM.LoopSystem.run_inl
#print axioms PvsNP.RestartTM.LoopSystem.run_inr
#print axioms PvsNP.RestartTM.LoopSystem.run_clock
#print axioms PvsNP.RestartTM.LoopSystem.loopTM_delta_round
#print axioms PvsNP.RestartTM.LoopSystem.loopTM_iterate
#print axioms PvsNP.RestartTM.LoopSystem.loopTM_iterate_noHalt

end RestartTM
end PvsNP
