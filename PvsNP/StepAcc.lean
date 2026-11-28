import PvsNP.StepDynRun

/-!
# E1 带接受/拒绝两个出口的回合机 `stepAccTM`

`stepDynTM`（`PvsNP/StepDyn.lean`）把停机闸门放在 `.halt` 上（`accept = reject = .halt`），
所以它只能证明「会停」，说不出停在接受还是拒绝。本文件造一台语义等价的机器：

* 状态集 `StA k K = StR k K ⊕ Fin 2`：`Sum.inl s` 镜像旧状态，`Sum.inr 0` 是接受态、
  `Sum.inr 1` 是拒绝态（两者都是吸收态）；
* 转移表 `stepAccδ` 只在被仿真机已停机的那一步不同：
  `q = M.accept` ⇒ `Sum.inr 0`，`q = M.reject` ⇒ `Sum.inr 1`；其余状态一律照 `rdδ`；
* 入口 `start` 取 `Sum.inl (.entry M.start M.blank)`（不用旧机的 `start = .halt`）。

## 搬运

和 `StepDyn.lean` 同一套路：给 `roundDynTM` 的每个状态 `s` 配上嵌入 `Sum.inl s`，
在「不是 halting-entry」的地方两机一步相同（`stepAcc_step_eq`），于是
`run_transfer_round` 把 `roundDynTM` 的前 `j` 步整体搬过来；再叠
`StepDyn.run_transfer'` 换成 `stepDynTM`（`run_transfer_acc`）。
五段不变式（`StepDynRun.inv1`–`inv5`）原样可用，不需要重抄。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepAcc

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

variable {k K : ℕ}

/-! ## 1. 状态、转移表、机器 -/

/-- 新机状态：`Sum.inl` 镜像旧机，`Sum.inr 0` = 接受、`Sum.inr 1` = 拒绝。 -/
abbrev StA (k K : ℕ) : Type := StR k K ⊕ Fin 2

/-- 接受态。 -/
def stAcc {k K : ℕ} : StA k K := Sum.inr 0

/-- 拒绝态。 -/
def stRej {k K : ℕ} : StA k K := Sum.inr 1

/-- 把旧机的一步结果包进 `Sum.inl`。 -/
def wrapSt {k K : ℕ} (t : StR k K × ΓH × Dir) : StA k K × ΓH × Dir :=
  (Sum.inl t.1, t.2.1, t.2.2)

/-- `Sum.inl` 那一支的转移：只有 halting-entry 拆成两个出口，其余照 `rdδ`。 -/
def stepAccInl (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) :
    StR k K → ΓH → StA k K × ΓH × Dir
  | .entry q v, γ =>
      if q = M.accept then (Sum.inr 0, γ, Dir.stay)
      else if q = M.reject then (Sum.inr 1, γ, Dir.stay)
      else wrapSt (rdδ M dflt W (.entry q v) γ)
  | .halt, γ => wrapSt (rdδ M dflt W .halt γ)
  | .sg p s, γ => wrapSt (rdδ M dflt W (.sg p s) γ)
  | .wR p s, γ => wrapSt (rdδ M dflt W (.wR p s) γ)
  | .ap p s, γ => wrapSt (rdδ M dflt W (.ap p s) γ)
  | .wL p s, γ => wrapSt (rdδ M dflt W (.wL p s) γ)
  | .dc p s, γ => wrapSt (rdδ M dflt W (.dc p s) γ)

/-- 转移表：`Sum.inl` 走 `stepAccInl`，`Sum.inr` 是吸收态。 -/
def stepAccδ (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) :
    StA k K → ΓH → StA k K × ΓH × Dir
  | Sum.inl s, γ => stepAccInl M dflt W s γ
  | Sum.inr i, γ => (Sum.inr i, γ, Dir.stay)

/-- **带接受/拒绝两出口的回合机**。 -/
def stepAccTM (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W _n' : ℕ) : TM (StA k K) ΓH where
  start := Sum.inl (StR.entry M.start M.blank)
  accept := Sum.inr 0
  reject := Sum.inr 1
  blank := hz
  inp := inpB
  δ := stepAccδ M dflt W

theorem stepAccTM_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    (stepAccTM M dflt W n').blank = hz := rfl

/-- `n'` 不进转移表 ⇒ 同一台机器。 -/
theorem stepAccTM_run_nirrel (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W a b : ℕ)
    (t : ℕ) (cfg : Cfg (StA k K) ΓH) :
    (stepAccTM M dflt W a).run t cfg = (stepAccTM M dflt W b).run t cfg := rfl

/-! ## 2. 转移表引理 -/

/-- **闸门不开**：`q` 既非接受也非拒绝 ⇒ 照 `rdδ`。 -/
theorem stepAccδ_entry_go (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) :
    stepAccδ M dflt W (Sum.inl (StR.entry q v)) γ
      = wrapSt (rdδ M dflt W (StR.entry q v) γ) := by
  show stepAccInl M dflt W (StR.entry q v) γ = wrapSt (rdδ M dflt W (StR.entry q v) γ)
  simp only [stepAccInl]
  rw [if_neg h1, if_neg h2]

/-- **接受出口**：`q = M.accept` ⇒ 一步进 `Sum.inr 0`，带子不动。 -/
theorem stepAccδ_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (v : Fin K) (γ : ΓH) :
    stepAccδ M dflt W (Sum.inl (StR.entry M.accept v)) γ = (Sum.inr 0, γ, Dir.stay) := by
  show stepAccInl M dflt W (StR.entry M.accept v) γ = (Sum.inr 0, γ, Dir.stay)
  simp only [stepAccInl]
  rfl

/-- **拒绝出口**：`q = M.reject`（且不是接受态）⇒ 一步进 `Sum.inr 1`，带子不动。 -/
theorem stepAccδ_rej (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) (h1 : q ≠ M.accept) (h2 : q = M.reject) :
    stepAccδ M dflt W (Sum.inl (StR.entry q v)) γ = (Sum.inr 1, γ, Dir.stay) := by
  show stepAccInl M dflt W (StR.entry q v) γ = (Sum.inr 1, γ, Dir.stay)
  simp only [stepAccInl]
  rw [if_neg h1, if_pos h2]

/-- 吸收态自环（`δ` 层面）。 -/
theorem stepAccδ_inr (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) (i : Fin 2) (γ : ΓH) :
    stepAccδ M dflt W (Sum.inr i) γ = (Sum.inr i, γ, Dir.stay) := rfl

/-- **一步对齐（转移表）**：非 halting-entry ⇒ `stepAccδ` 就是 `stepδ` 包 `Sum.inl`。 -/
theorem stepAccδ_agree (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (s : StR k K) (γ : ΓH)
    (h : ∀ q v, s = StR.entry q v → q ≠ M.accept ∧ q ≠ M.reject) :
    stepAccδ M dflt W (Sum.inl s) γ
      = (Sum.inl (stepδ M dflt W s γ).1, (stepδ M dflt W s γ).2.1,
          (stepδ M dflt W s γ).2.2) := by
  cases s with
  | entry q v =>
      obtain ⟨h1, h2⟩ := h q v rfl
      rw [stepAccδ_entry_go M dflt W q v γ h1 h2,
        StepDyn.stepδ_entry_go M dflt W q v γ h1 h2]
      rfl
  | halt => rfl
  | sg p s => rfl
  | wR p s => rfl
  | ap p s => rfl
  | wL p s => rfl
  | dc p s => rfl

/-! ## 3. 一步对齐：整机 -/

/-- 一步展开（`stepAccTM`，非停机时）。 -/
theorem stepAccTM_step_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (StA k K) ΓH) (h : ¬ (stepAccTM M dflt W n').halted c) :
    (stepAccTM M dflt W n').step c
      = (stepAccTM M dflt W n').move (stepAccδ M dflt W c.state c.head).1 c.left
          (stepAccδ M dflt W c.state c.head).2.1 c.right
          (stepAccδ M dflt W c.state c.head).2.2 := by
  have hb : (stepAccTM M dflt W n').δ = stepAccδ M dflt W := rfl
  unfold TM.step
  rw [hb, if_neg h]

/-- `move` 与嵌入可交换。 -/
theorem move_embed (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (s : StR k K) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (stepAccTM M dflt W n').move (Sum.inl s) l a r d
      = (⟨Sum.inl ((roundDynTM M dflt W n').move s l a r d).state,
          ((roundDynTM M dflt W n').move s l a r d).left,
          ((roundDynTM M dflt W n').move s l a r d).head,
          ((roundDynTM M dflt W n').move s l a r d).right⟩ : Cfg (StA k K) ΓH) := by
  cases d <;> cases l <;> cases r <;> rfl

/-- **单步对齐**：状态不是 halting-entry ⇒ 两机（`stepAccTM` 与 `roundDynTM`）一步相同。 -/
theorem stepAcc_step_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (c : Cfg (StR k K) ΓH) (h : NotHaltEntry M c.state) :
    (stepAccTM M dflt W n').step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl ((roundDynTM M dflt W n').step c).state,
          ((roundDynTM M dflt W n').step c).left,
          ((roundDynTM M dflt W n').step c).head,
          ((roundDynTM M dflt W n').step c).right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  by_cases hlt : (roundDynTM M dflt W n').halted ⟨s, l, a, r⟩
  · have hs : s = StR.halt := by
      unfold TM.halted at hlt
      rcases hlt with hh | hh
      · exact hh
      · exact hh
    subst hs
    have hnot : ¬ (stepAccTM M dflt W n').halted
        (⟨Sum.inl StR.halt, l, a, r⟩ : Cfg (StA k K) ΓH) := by
      unfold TM.halted
      rintro (hx | hx)
      · exact Sum.inl_ne_inr hx
      · exact Sum.inl_ne_inr hx
    rw [stepAccTM_step_eq M dflt W n' _ hnot,
      TM.step_of_halted (roundDynTM M dflt W n') (Or.inl rfl)]
    rfl
  · have hnot : ¬ (stepAccTM M dflt W n').halted
        (⟨Sum.inl s, l, a, r⟩ : Cfg (StA k K) ΓH) := by
      unfold TM.halted
      rintro (hx | hx)
      · exact Sum.inl_ne_inr hx
      · exact Sum.inl_ne_inr hx
    rw [stepAccTM_step_eq M dflt W n' _ hnot,
      StepDyn.roundDynTM_step_eq M dflt W n' ⟨s, l, a, r⟩ hlt,
      stepAccδ_agree M dflt W s a h,
      StepDyn.stepδ_agree M dflt W s a h,
      move_embed M dflt W n']

/-! ## 4. 运行搬运 -/

/-- **运行搬运（对 `roundDynTM`）**：前 `j` 步都不在 halting-entry ⇒ 嵌入的 `j` 步相同。 -/
theorem run_transfer_round (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    ∀ (j : ℕ) (c : Cfg (StR k K) ΓH),
      (∀ i < j, NotHaltEntry M ((roundDynTM M dflt W n').run i c).state) →
      (stepAccTM M dflt W n').run j ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl ((roundDynTM M dflt W n').run j c).state,
            ((roundDynTM M dflt W n').run j c).left,
            ((roundDynTM M dflt W n').run j c).head,
            ((roundDynTM M dflt W n').run j c).right⟩
  | 0, c, _ => rfl
  | j + 1, c, h => by
      rw [TM.run_succ (M := stepAccTM M dflt W n') j,
        TM.run_succ (M := roundDynTM M dflt W n') j,
        run_transfer_round M dflt W n' j c (fun i hi => h i (by omega))]
      exact stepAcc_step_eq M dflt W n' _ (h j (by omega))

/-- **运行搬运**：同前提 ⇒ `stepAccTM` 的 `j` 步 = `stepDynTM` 的 `j` 步（`Sum.inl` 嵌入）。 -/
theorem run_transfer_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    ∀ (j : ℕ) (c : Cfg (StR k K) ΓH),
      (∀ i < j, NotHaltEntry M ((roundDynTM M dflt W n').run i c).state) →
      (stepAccTM M dflt W n').run j ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl ((stepDynTM M dflt W n').run j c).state,
            ((stepDynTM M dflt W n').run j c).left,
            ((stepDynTM M dflt W n').run j c).head,
            ((stepDynTM M dflt W n').run j c).right⟩ := by
  intro j c h
  rw [run_transfer_round M dflt W n' j c h, StepDyn.run_transfer' M dflt W n' j c h]

end StepAcc
end PvsNP

#print axioms PvsNP.StepAcc.stepAccδ_agree
#print axioms PvsNP.StepAcc.stepAcc_step_eq
#print axioms PvsNP.StepAcc.run_transfer_round
#print axioms PvsNP.StepAcc.run_transfer_acc
