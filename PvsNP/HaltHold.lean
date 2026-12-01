import PvsNP.RowIO
import PvsNP.StepsEval

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-!
# S2-N33 · 停机保持层（消掉 `hno` 假设）

真机 `TM.step` 在停机配置上是**恒等**（`TM.step_of_halted`），所以「T 层电路 = 真机跑 T 步」
本来就不需要「跑到之前没停」这种假设 —— 只要**层电路自己也是停机即保持**。

做法：一层 = 每位 `mux haltBit (var i) (步进位)`：

* 停机 → 原样输出这一行（头不动）；
* 没停 → 走 `dagStepRow` 的那一位。

于是 `LayerStep.eval_dagStepRow` 的 `¬ M.halted c` 前提被 `mux` 吃掉了，
T 层定理 `eval_stepsH` / `eval_stepsH_center` **不带** `¬halted`。

结构：
* §1 `haltBit`：状态段落在接受态或拒绝态时真（`bigOr`，照 `RowIO.acceptBit` 的写法）。
* §2 `dagStepRowH`：每位 `mux`；`WF_dagStepRowH`。
* §3 `eval_dagStepRowH`：**无前提**（含停机情形）的一层语义（核心）。
* §4 `eval_stepsH` / `eval_stepsH_center`：**不带 `¬halted`** 的 T 层定理。
* §5 `StepsSimulatesH`：保持层版的总装谓词 + 从 `eval_stepsH_center` 推出的实例。

停机时的方向取 `stepDirH M c = .stay`（`dirsOfH` 是它在真机轨迹上的序列），
于是 `headGuard_all` 仍然够用：**它只依赖 `headTraj` 的界，不依赖 `¬halted`**。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace HaltHold

open PvsNP.Natural
open PvsNP.DagModel
open PvsNP.DagLayer
open PvsNP.DagLayer2
open PvsNP.CircuitOneHot
open PvsNP.CircuitLayer
open PvsNP.CircuitSim
open PvsNP.CfgRowMove
open PvsNP.HeadBitEval
open PvsNP.TapeWindow

/-! ## §1 停机信号 -/

/-- **停机位**：状态段里「`q = M.accept` 或 `q = M.reject`」那些位的大 `or`。
在 one-hot 行上，这就是「这一行的状态是停机态」。 -/
noncomputable def haltBit {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) :
    Circuit (RowW T k m) :=
  bigOr (List.ofFn (fun q : Fin k =>
    if q = M.accept ∨ q = M.reject then (.var (stateAt T k m q) : Circuit (RowW T k m))
    else .const false))

/-- `haltBit` 的展开：求值为真 ⟺ 状态段里有某个停机态是 1。 -/
theorem haltBit_eval_iff {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) :
    (haltBit T M).eval x = true ↔
      ∃ q : Fin k, (q = M.accept ∨ q = M.reject) ∧ x (stateAt T k m q) = true := by
  simp only [haltBit, eval_bigOr_ofFn_eq_true]
  constructor
  · rintro ⟨q, hq⟩
    by_cases h : q = M.accept ∨ q = M.reject
    · refine ⟨q, h, ?_⟩
      simp only [h, ↓reduceIte] at hq
      simpa [Circuit.eval] using hq
    · simp only [h, ↓reduceIte] at hq
      simp [Circuit.eval] at hq
  · rintro ⟨q, h, hq⟩
    refine ⟨q, ?_⟩
    simp only [h, ↓reduceIte]
    simpa [Circuit.eval] using hq

/-- **语义对齐**：one-hot 行上，`haltBit` 为真 ⟺ 状态段的接受位或拒绝位是 1。 -/
theorem haltBit_eval {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x) :
    (haltBit T M).eval x = true ↔
      x (stateAt T k m M.accept) = true ∨ x (stateAt T k m M.reject) = true := by
  constructor
  · intro h
    obtain ⟨q, hq, hxq⟩ := (haltBit_eval_iff T M x).mp h
    rcases hq with rfl | rfl
    · exact Or.inl hxq
    · exact Or.inr hxq
  · rintro (h | h)
    · exact (haltBit_eval_iff T M x).mpr ⟨M.accept, Or.inl rfl, h⟩
    · exact (haltBit_eval_iff T M x).mpr ⟨M.reject, Or.inr rfl, h⟩

/-- **出口接到真机**：编码行上，`haltBit` 为真 ⟺ `M.halted c`。 -/
theorem haltBit_eval_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    (haltBit T M).eval (toRowB T M h c) = true ↔ M.halted c := by
  rw [haltBit_eval T M _ (toRowB_isOneHot T M h c)]
  rw [toRowB_stateAt_eq_true, toRowB_stateAt_eq_true]
  unfold TM.halted
  constructor
  · rintro (h1 | h1)
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  · rintro (h1 | h1)
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm

/-- 未停机时 `haltBit` 在编码行上求值为 `false`。 -/
theorem haltBit_eval_toRowB_false {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) :
    (haltBit T M).eval (toRowB T M h c) = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  exact hc ((haltBit_eval_toRowB T M h c).mp htrue)

/-- **规模界**：`haltBit` 的规模 `≤ 10(k+1)`（`k` 个「要么 `var`、要么 `const false`」的项）。 -/
theorem haltBit_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) :
    (haltBit T M).size ≤ 10 * (k + 1) := by
  simp only [haltBit]
  have hbit : ∀ q : Fin k,
      (if q = M.accept ∨ q = M.reject then (.var (stateAt T k m q) : Circuit (RowW T k m))
        else .const false).size ≤ 1 := by
    intro q
    split_ifs <;> simp [Circuit.size]
  have hmain := size_bigOr_ofFn
    (fun q : Fin k =>
      if q = M.accept ∨ q = M.reject then (.var (stateAt T k m q) : Circuit (RowW T k m))
      else .const false) 1 (by omega) hbit
  omega

/-! ## §2 保持层：每位 `mux` -/

/-- **保持层**：`haltBit` 为真 → 原样输出这一位；否则走 `dagStepRow` 的那一位。 -/
noncomputable def dagStepRowH (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    DagFamily (RowW T k m) where
  bits i := PvsNP.DagBridge.ofCircuit
    (mux (haltBit T M) (.var i) ((stepRowCirc T k m M).bitCirc i))

/-- **`WF_dagStepRowH`**：保持层良构（每位是 `ofCircuit`，门表合法）。 -/
theorem WF_dagStepRowH (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    WF (dagStepRowH T k m M) := by
  intro i
  refine ⟨?_, StepsEval.gateListOK_ofCircuit (le_refl (RowW T k m)) (StepsEval.rowW_pos T k m) _⟩
  show 0 < (PvsNP.DagBridge.ofCircuit _).size
  rw [PvsNP.DagBridge.size_ofCircuit]
  exact Circuit.size_pos _

/-! ## §3 一层的语义（无前提，含停机情形） -/

/-- 这一行对应的**方向**：停机时取 `.stay`（真机停机后头不动），否则取 `δ` 的第三个分量。 -/
noncomputable def stepDirH {k m : ℕ} (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) : Dir :=
  if M.halted c then Dir.stay else (M.δ c.state c.head).2.2

theorem stepDirH_of_halted {k m : ℕ} (M : TM (Fin k) (Fin m)) {c : Cfg (Fin k) (Fin m)}
    (h : M.halted c) : stepDirH M c = Dir.stay := by
  simp [stepDirH, h]

theorem stepDirH_of_not_halted {k m : ℕ} (M : TM (Fin k) (Fin m)) {c : Cfg (Fin k) (Fin m)}
    (h : ¬ M.halted c) : stepDirH M c = (M.δ c.state c.head).2.2 := by
  simp [stepDirH, h]

/-- `mux` 在选择位为真时的求值。 -/
theorem mux_eval_of_true {N : ℕ} {q a b : Circuit N} {x : Fin N → Bool}
    (h : q.eval x = true) : (mux q a b).eval x = a.eval x := by
  rw [eval_mux, h]
  rfl

/-- `mux` 在选择位为假时的求值。 -/
theorem mux_eval_of_false {N : ℕ} {q a b : Circuit N} {x : Fin N → Bool}
    (h : q.eval x = false) : (mux q a b).eval x = b.eval x := by
  rw [eval_mux, h]
  rfl

/-- **逐位版（无前提）**：保持层这一位的求值 = 真机一步之后新行的这一位。 -/
theorem eval_dagStepRowH_bit (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (hg : headGuard (2 * T + 1) h (stepDirH M c)) (i : Fin (RowW T k m)) :
    ((dagStepRowH T k m M).bits i).evalFin (toRowB T M h c)
      = some (toRowB T M (stepHead (2 * T + 1) h (stepDirH M c)) (M.step c) i) := by
  show (PvsNP.DagBridge.ofCircuit
      (mux (haltBit T M) (.var i) ((stepRowCirc T k m M).bitCirc i))).evalFin
      (toRowB T M h c) = _
  rw [PvsNP.DagBridge.eval_ofCircuit]
  by_cases hb : M.halted c
  · -- 停机：`haltBit = true`，原样输出这一位；`M.step c = c`，头取 `.stay` 不动
    rw [mux_eval_of_true ((haltBit_eval_toRowB T M h c).mpr hb)]
    rw [TM.step_of_halted M hb, stepDirH_of_halted M hb, LayerStep.stepHead_stay]
    rfl
  · -- 没停：`haltBit = false`，落到 `dagStepRow` 的那一位
    rw [mux_eval_of_false (haltBit_eval_toRowB_false T M h c hb)]
    obtain ⟨s, a, d, hd⟩ : ∃ (s : Fin k) (a : Fin m) (d : Dir), M.δ c.state c.head = (s, a, d) := by
      obtain ⟨s, a, d⟩ := M.δ c.state c.head
      exact ⟨s, a, d, rfl⟩
    have hdst : stepDirH M c = d := by
      rw [stepDirH_of_not_halted M hb, hd]
    rw [hdst]
    have hbit := LayerStep.eval_dagStepRow_bit T k m M c hb h s a d hd (hdst ▸ hg) i
    have hL : ((DagLayer.dagStepRow T k m M).bits i).evalFin (toRowB T M h c)
        = some (((stepRowCirc T k m M).bitCirc i).eval (toRowB T M h c)) := by
      show (PvsNP.DagBridge.ofCircuit ((stepRowCirc T k m M).bitCirc i)).evalFin _ = _
      rw [PvsNP.DagBridge.eval_ofCircuit]
    rw [hL] at hbit
    exact hbit

/-- **一层的语义（无前提，核心）**：任意配置（含停机）都成立。 -/
theorem eval_dagStepRowH (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (hg : headGuard (2 * T + 1) h (stepDirH M c)) :
    (dagStepRowH T k m M).eval (toRowB T M h c)
      = some (toRowB T M (stepHead (2 * T + 1) h (stepDirH M c)) (M.step c)) :=
  LayerStep.dagFamily_eval_of_bits (dagStepRowH T k m M) (toRowB T M h c)
    (toRowB T M (stepHead (2 * T + 1) h (stepDirH M c)) (M.step c))
    (fun i => eval_dagStepRowH_bit T k m M c h hg i)

/-! ## §4 T 层（**不带 `¬halted`**） -/

/-- 真机轨迹上的方向序列（停机处是 `.stay`）。 -/
noncomputable def dirsOfH {k m : ℕ} (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) : ℕ → Dir :=
  fun t => stepDirH M (M.run t c)

/-- **主定理（一般方向序列版，无停机假设）**：`TB` 层保持层 = 真机跑 `TB` 步。 -/
theorem eval_stepsH_gen (T k m TB : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h₀ : Fin (2 * T + 1))
    (hlo : TB ≤ h₀.val) (hhi : h₀.val + TB ≤ 2 * T) :
    (iterateS (dagStepRowH T k m M) TB).eval (toRowB T M h₀ c)
      = some (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) h₀ TB) (M.run TB c)) := by
  induction TB generalizing c h₀ with
  | zero =>
      show (iterateS (dagStepRowH T k m M) 0).eval (toRowB T M h₀ c)
        = some (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) h₀ 0) (M.run 0 c))
      rw [show iterateS (dagStepRowH T k m M) 0 = idFam2 (RowW T k m) from rfl, eval_idFam2]
      rfl
  | succ n ih =>
      have hF : WF (dagStepRowH T k m M) := WF_dagStepRowH T k m M
      have hn : 0 < n + 1 := Nat.succ_pos n
      have gw : headGuard (2 * T + 1) h₀ (stepDirH M c) :=
        StepsEval.headGuard_all T (n + 1) (dirsOfH M c) h₀ hlo hhi 0 hn
      have hstep := eval_dagStepRowH T k m M c h₀ gw
      have hcomp := eval_compS (F₂ := iterateS (dagStepRowH T k m M) n)
        (F₁ := dagStepRowH T k m M) (WF_iterateS _ hF n) hF (toRowB T M h₀ c)
      rw [show iterateS (dagStepRowH T k m M) (n + 1)
          = compS (iterateS (dagStepRowH T k m M) n) (dagStepRowH T k m M) from rfl,
        hcomp, hstep, opt_some_bind]
      have hlo' : n ≤ (stepHead (2 * T + 1) h₀ (stepDirH M c)).val := by
        have := TapeWindow.stepHead_le (2 * T + 1) h₀ (stepDirH M c)
        omega
      have hhi' : (stepHead (2 * T + 1) h₀ (stepDirH M c)).val + n ≤ 2 * T := by
        have := TapeWindow.stepHead_le (2 * T + 1) h₀ (stepDirH M c)
        omega
      rw [StepsEval.headTraj_succ_eq T (dirsOfH M c) h₀ n]
      exact ih (M.step c) _ hlo' hhi'

/-- **T 层电路 = 真机跑 T 步**（方向序列取 `dirsOfH`，**不需要 `¬halted`**）。 -/
theorem eval_stepsH (T k m TB : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h₀ : Fin (2 * T + 1))
    (hlo : TB ≤ h₀.val) (hhi : h₀.val + TB ≤ 2 * T) :
    (iterateS (dagStepRowH T k m M) TB).eval (toRowB T M h₀ c)
      = some (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) h₀ TB) (M.run TB c)) :=
  eval_stepsH_gen T k m TB M c h₀ hlo hhi

/-- **窗中心版**：起点在窗中心 `T`、只跑 `≤ T` 步。 -/
theorem eval_stepsH_center (T k m TB : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hTB : TB ≤ T) :
    (iterateS (dagStepRowH T k m M) TB).eval (toRowB T M ⟨T, by omega⟩ c)
      = some (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ TB)
          (M.run TB c)) := by
  have h1 : TB ≤ (⟨T, by omega⟩ : Fin (2 * T + 1)).val := by simpa using hTB
  have h2 : (⟨T, by omega⟩ : Fin (2 * T + 1)).val + TB ≤ 2 * T := by
    simpa using (show T + TB ≤ 2 * T by omega)
  exact eval_stepsH T k m TB M c ⟨T, by omega⟩ h1 h2

/-! ## §5 接回总装 -/

/-- **T 层模拟（保持层版）**：迭代 `TB` 层 `dagStepRowH` = 真机跑 `TB` 步。
**没有**「跑到之前没停」这种前提 —— 停机之后层电路自己保持。 -/
def StepsSimulatesH (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) : Prop :=
  ∀ (TB : ℕ) (c : Cfg (Fin k) (Fin m)),
    TB ≤ T →
    (iterateS (dagStepRowH T k m M) TB).eval (toRowB T M ⟨T, by omega⟩ c)
      = some (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ TB)
          (M.run TB c))

/-- **实例**：`StepsSimulatesH` 对任何 `M`、任何 `T` 都成立（直接由 `eval_stepsH_center`）。 -/
theorem stepsSimulatesH_holds (k m T : ℕ) (M : TM (Fin k) (Fin m)) :
    StepsSimulatesH k m M T := by
  intro TB c hle
  exact eval_stepsH_center T k m TB M c hle

/-! ## 公理审计 -/

#print axioms PvsNP.HaltHold.haltBit_eval_iff
#print axioms PvsNP.HaltHold.haltBit_eval
#print axioms PvsNP.HaltHold.haltBit_eval_toRowB
#print axioms PvsNP.HaltHold.haltBit_eval_toRowB_false
#print axioms PvsNP.HaltHold.haltBit_size_le
#print axioms PvsNP.HaltHold.WF_dagStepRowH
#print axioms PvsNP.HaltHold.mux_eval_of_true
#print axioms PvsNP.HaltHold.mux_eval_of_false
#print axioms PvsNP.HaltHold.eval_dagStepRowH_bit
#print axioms PvsNP.HaltHold.eval_dagStepRowH
#print axioms PvsNP.HaltHold.eval_stepsH_gen
#print axioms PvsNP.HaltHold.eval_stepsH
#print axioms PvsNP.HaltHold.eval_stepsH_center
#print axioms PvsNP.HaltHold.stepsSimulatesH_holds

end HaltHold
end PvsNP
