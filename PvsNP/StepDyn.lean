import PvsNP.RoundDyn
import PvsNP.RoundDynRun

/-!
# D4a 带停机闸门的回合机 `stepDynTM`

`roundDynTM`（`PvsNP/RoundDyn.lean`）的 `δ (.entry q v)` 无条件开始新一轮，所以它永远
自循环。真单步仿真需要：被仿真机 `M` 一旦停机（`q = M.accept` 或 `q = M.reject`），
整机就停在 `.halt`。

`StR` 里 `.halt` 本来就是三个终态（`start = accept = reject = .halt`），`M.run` 到
`.halt` 就停 —— 所以只需改 `.entry` 这一条边：

```
stepδ M dflt W (.entry q v) γ =
  if q = M.accept ∨ q = M.reject then (.halt, γ, stay) else rdδ M dflt W (.entry q v) γ
```

其余七种状态一律照抄 `rdδ`。于是**两台机器只在「halting-entry」这一个状态族上不同**，
别的状态上 `stepδ = rdδ` 是 `rfl` 级别的事实。

## 搬运策略

`roundDynTM` 的五段证明（`PvsNP/RoundDynRun.lean`）不用重抄：
1. `step_eq_of_P`：状态不是 halting-entry ⇒ 两机的一步相同（`halted` 与 `move` 都只依赖
   `accept/reject/blank`，三者两台机器逐字相同）；
2. `run_transfer`：若 `roundDynTM` 前 `j` 步的状态都不是 halting-entry，则 `j` 步完全相同。

于是 `roundDyn_run*` 一整套主规格可以原样搬过来（只需补一条「这一轮里不会中途落到
halting-entry」的不变式，见 `PvsNP/StepDynRun.lean`）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepDyn

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

variable {k K : ℕ}

/-! ## 1. 转移表与机器 -/

/-- 带停机闸门的转移表：`.entry` 上先看被仿真机是否已停机，其余状态照抄 `rdδ`。 -/
def stepδ (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) :
    StR k K → ΓH → StR k K × ΓH × Dir
  | .entry q v, γ =>
      if q = M.accept ∨ q = M.reject then (.halt, γ, Dir.stay)
      else rdδ M dflt W (.entry q v) γ
  | .halt, γ => rdδ M dflt W .halt γ
  | .sg p s, γ => rdδ M dflt W (.sg p s) γ
  | .wR p s, γ => rdδ M dflt W (.wR p s) γ
  | .ap p s, γ => rdδ M dflt W (.ap p s) γ
  | .wL p s, γ => rdδ M dflt W (.wL p s) γ
  | .dc p s, γ => rdδ M dflt W (.dc p s) γ

/-- **回合机（带闸门）**：只把 `roundDynTM` 的 `δ` 换成 `stepδ`。 -/
def stepDynTM (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W _n' : ℕ) : TM (StR k K) ΓH :=
  { roundDynTM M dflt W _n' with δ := stepδ M dflt W }

theorem stepDynTM_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    (stepDynTM M dflt W n').blank = hz := rfl

/-- 「不是 halting-entry」：两台机器唯一可能不同的地方。 -/
def NotHaltEntry {k K : ℕ} (M : TM (Fin k) (Fin K)) (s : StR k K) : Prop :=
  ∀ q v, s = StR.entry q v → q ≠ M.accept ∧ q ≠ M.reject

/-! ## 2. 逐条转移表引理 -/

/-- 非 entry 态：闸门不开，`stepδ` 就是 `rdδ`（逐条 `rfl`）。 -/
theorem stepδ_agree (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (s : StR k K) (γ : ΓH)
    (h : ∀ q v, s = StR.entry q v → q ≠ M.accept ∧ q ≠ M.reject) :
    stepδ M dflt W s γ = rdδ M dflt W s γ := by
  cases s with
  | entry q v =>
      have h1 := (h q v rfl).1
      have h2 := (h q v rfl).2
      simp only [stepδ]
      rw [if_neg (fun hh => hh.elim h1 h2)]
  | halt => rfl
  | sg p s => rfl
  | wR p s => rfl
  | ap p s => rfl
  | wL p s => rfl
  | dc p s => rfl

/-- **闸门开**：被仿真机已停机 ⇒ 一步到 `.halt`，带子不动。 -/
theorem stepδ_entry_halt (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) (h : q = M.accept ∨ q = M.reject) :
    stepδ M dflt W (StR.entry q v) γ = (StR.halt, γ, Dir.stay) := by
  simp only [stepδ]
  rw [if_pos h]

/-- **闸门不开**：`q` 不是停机态 ⇒ 照 `rdδ` 开始新一轮。 -/
theorem stepδ_entry_go (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) :
    stepδ M dflt W (StR.entry q v) γ = rdδ M dflt W (StR.entry q v) γ := by
  simp only [stepδ]
  rw [if_neg (fun hh => hh.elim h1 h2)]

/-- 闸门不开时 `dEntry` 的显式形式（可直接喂给 `RoundDyn` 的各段证明）。 -/
theorem dEntryH_go (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) :
    stepδ M dflt W (StR.entry q v) γ
      = (.sg ⟨(M.δ q v).1, (M.δ q v).2.1.val, (M.δ q v).2.2⟩
          (PvsNP.SetSeg.StSeg.s0 (M.δ q v).1.val), γ, Dir.stay) := by
  rw [stepδ_entry_go M dflt W q v γ h1 h2]
  exact dEntry M dflt W n' q v γ

/-- 闸门开时的显式形式（主规格 `stepDyn_run_halt` 用它）。 -/
theorem dEntryH_halt (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) (h : q = M.accept ∨ q = M.reject) :
    (stepDynTM M dflt W n').δ (StR.entry q v) γ = (StR.halt, γ, Dir.stay) :=
  stepδ_entry_halt M dflt W q v γ h

/-- `.halt` 是自环（`δ` 层面）。 -/
theorem stepDyn_halt_self (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) (γ : ΓH) :
    (stepDynTM M dflt W n').δ StR.halt γ = (StR.halt, γ, Dir.stay) := rfl

/-! ## 3. 一步对齐：非 halting-entry 态上两机同步 -/

/-- `move` 只依赖 `blank`，两台机器的 `blank` 都是 `hz`。 -/
theorem move_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (s : StR k K) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (stepDynTM M dflt W n').move s l a r d = (roundDynTM M dflt W n').move s l a r d := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 一步展开（`stepDyn`，非停机时）。 -/
theorem stepDynTM_step_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (StR k K) ΓH) (h : ¬ (stepDynTM M dflt W n').halted c) :
    (stepDynTM M dflt W n').step c
      = (stepDynTM M dflt W n').move (stepδ M dflt W c.state c.head).1 c.left
          (stepδ M dflt W c.state c.head).2.1 c.right (stepδ M dflt W c.state c.head).2.2 := by
  have hb : (stepDynTM M dflt W n').δ = stepδ M dflt W := rfl
  unfold TM.step
  rw [hb, if_neg h]

/-- 一步展开（`roundDyn`，非停机时）。 -/
theorem roundDynTM_step_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (StR k K) ΓH) (h : ¬ (roundDynTM M dflt W n').halted c) :
    (roundDynTM M dflt W n').step c
      = (roundDynTM M dflt W n').move (rdδ M dflt W c.state c.head).1 c.left
          (rdδ M dflt W c.state c.head).2.1 c.right (rdδ M dflt W c.state c.head).2.2 := by
  have hb : (roundDynTM M dflt W n').δ = rdδ M dflt W := rfl
  unfold TM.step
  rw [hb, if_neg h]

/-- **单步对齐**：状态不是 halting-entry ⇒ 两机的一步相同。 -/
theorem step_eq_of_P (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (StR k K) ΓH)
    (h : ∀ q v, c.state = StR.entry q v → q ≠ M.accept ∧ q ≠ M.reject) :
    (stepDynTM M dflt W n').step c = (roundDynTM M dflt W n').step c := by
  have hh : (stepDynTM M dflt W n').halted c
      ↔ (roundDynTM M dflt W n').halted c := Iff.rfl
  by_cases hlt : (roundDynTM M dflt W n').halted c
  · rw [TM.step_of_halted _ hlt, TM.step_of_halted _ (hh.mpr hlt)]
  · have hlt' : ¬ (stepDynTM M dflt W n').halted c := fun hx => hlt (hh.mp hx)
    rw [stepDynTM_step_eq M dflt W n' c hlt', roundDynTM_step_eq M dflt W n' c hlt,
      stepδ_agree M dflt W c.state c.head h]
    exact move_eq M dflt W n' _ c.left _ c.right _

/-! ## 4. 运行搬运 -/

/-- **运行搬运**：`roundDynTM` 前 `j` 步都不在 halting-entry ⇒ 两机 `j` 步完全相同。

这是本块的核心：`RoundDynRun.lean` 里所有 `roundDyn_run*` 段落原样可用，只要补一条
「这一段里不会中途落在 halting-entry」的不变式。 -/
theorem run_transfer (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (P : StR k K → Prop)
    (hP : ∀ s, P s → ∀ q v, s = StR.entry q v → q ≠ M.accept ∧ q ≠ M.reject) :
    ∀ (j : ℕ) (c : Cfg (StR k K) ΓH),
      (∀ i < j, P ((roundDynTM M dflt W n').run i c).state) →
      (stepDynTM M dflt W n').run j c = (roundDynTM M dflt W n').run j c
  | 0, c, _ => rfl
  | j + 1, c, h => by
      rw [TM.run_succ (M := stepDynTM M dflt W n') j,
        TM.run_succ (M := roundDynTM M dflt W n') j,
        run_transfer M dflt W n' P hP j c (fun i hi => h i (by omega))]
      exact step_eq_of_P M dflt W n' _ (hP _ (h j (by omega)))

/-- 不变式直接写 `NotHaltEntry` 的版本。 -/
theorem run_transfer' (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    ∀ (j : ℕ) (c : Cfg (StR k K) ΓH),
      (∀ i < j, NotHaltEntry M ((roundDynTM M dflt W n').run i c).state) →
      (stepDynTM M dflt W n').run j c = (roundDynTM M dflt W n').run j c :=
  run_transfer M dflt W n' (NotHaltEntry M) (fun s h => h)

end StepDyn
end PvsNP

#print axioms PvsNP.StepDyn.stepδ_agree
#print axioms PvsNP.StepDyn.step_eq_of_P
#print axioms PvsNP.StepDyn.run_transfer
