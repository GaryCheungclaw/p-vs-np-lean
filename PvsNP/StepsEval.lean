import PvsNP.LayerStep
import PvsNP.DagLayer2
import PvsNP.TapeWindow

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-!
# S2-N30 · T 层电路 = 真机跑 T 步

* §1 `WF_ofCircuit` / `WF_dagStepRow`：`ofCircuit` 是后序编码 ⇒ 一层良构。
* §2 `stepRow_eval_some`：一层的 `Option` 单步语义（`LayerStep.eval_dagStepRow` 的转写）。
* §3 `headGuard_all`：头不贴边界（从 `stepHead_le` 的通用界推，**不当假设塞**）。
* §4 `eval_steps`：`T` 层迭代求值 = 真机跑 `T` 步的行编码。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepsEval

open PvsNP.DagModel
open PvsNP.DagLayer
open PvsNP.DagLayer2
open PvsNP.CircuitOneHot
open PvsNP.CircuitLayer
open PvsNP.CircuitSim
open PvsNP.CfgRowMove
open PvsNP.HeadBitEval
open PvsNP.Natural

/-! ## §1 一层良构（`ofCircuit` 门表是后序）

`Dag.and/or` 的门表 = 左段 ++ 右段（后移）++ 一个引用「左段末门 / 右段末门」的门，
`Dag.not` 追加一个引用「当前末门」的门。所有 `.gate` 下标都严格小于当前门的位置，
且变量下标在输入位宽内 —— 正是 `GateListOK`。 -/

/-- 门表尾部追加一个门：位置账。 -/
theorem gateListOK_snoc {n p : ℕ} :
    ∀ {gs : List DGate} {g : DGate}, GateListOK n p gs →
      GateOK n (p + gs.length) g → GateListOK n p (gs ++ [g])
  | [], g, _, hg => by
      refine ⟨?_, trivial⟩
      simpa using hg
  | g :: gs, g', h, hg => by
      refine ⟨h.1, ?_⟩
      have he : p + 1 + gs.length = p + (g :: gs).length := by
        simp
        omega
      exact gateListOK_snoc h.2 (by rwa [← he] at hg)

/-- `Dag.push` 的门表合法（末门引用合法即可）。 -/
theorem gateListOK_push {n p : ℕ} {D : Dag} {g : DGate}
    (hD : GateListOK n p D.gates) (hg : GateOK n (p + D.gates.length) g) :
    GateListOK n p (D.push g).gates :=
  gateListOK_snoc hD hg

/-- `Dag.not` 保持门表合法。 -/
theorem gateListOK_not {n : ℕ} {D : Dag} (hD : GateListOK n 0 D.gates)
    (hpos : 0 < D.size) (hN : 0 < n) : GateListOK n 0 (Dag.not D).gates := by
  refine gateListOK_push hD ?_
  have hpos' : 0 < D.gates.length := hpos
  have hpos'' : 0 < D.size := hpos
  have he : 0 + D.gates.length = D.size := by simp [Dag.size]
  rw [he]
  refine ⟨?_, hN⟩
  show D.size - 1 < D.size
  omega

/-- 两段门表拼接（右段后移）。 -/
theorem gateListOK_binAux {n : ℕ} {D₁ D₂ : Dag}
    (h₁ : GateListOK n 0 D₁.gates) (h₂ : GateListOK n 0 D₂.gates)
    (hp₁ : 0 < D₁.size) (hp₂ : 0 < D₂.size) :
    GateListOK n 0 (⟨D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)⟩ : Dag).gates := by
  rw [gateListOK_append]
  refine ⟨h₁, ?_⟩
  have hs := gateListOK_shift n D₁.size 0 h₂
  simpa [Dag.size] using hs

/-- 二进制门（`and` / `or`）：两段拼接后再追加一个门。 -/
theorem gateListOK_binPush {n : ℕ} {D₁ D₂ : Dag} (kind : GKind)
    (h₁ : GateListOK n 0 D₁.gates) (h₂ : GateListOK n 0 D₂.gates)
    (hp₁ : 0 < D₁.size) (hp₂ : 0 < D₂.size) :
    GateListOK n 0 ((⟨D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)⟩ : Dag).push
      { kind := kind, l := Src.gate (D₁.size - 1),
        r := Src.gate (D₁.size + D₂.size - 1) }).gates := by
  refine gateListOK_push (gateListOK_binAux h₁ h₂ hp₁ hp₂) ?_
  have hlen : (D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)).length = D₁.size + D₂.size := by
    simp [Dag.size]
  rw [hlen]
  refine ⟨?_, ?_⟩
  · show D₁.size - 1 < 0 + (D₁.size + D₂.size)
    omega
  · show D₁.size + D₂.size - 1 < 0 + (D₁.size + D₂.size)
    omega

theorem gateListOK_and {n : ℕ} {D₁ D₂ : Dag} (h₁ : GateListOK n 0 D₁.gates)
    (h₂ : GateListOK n 0 D₂.gates) (hp₁ : 0 < D₁.size) (hp₂ : 0 < D₂.size) :
    GateListOK n 0 (Dag.and D₁ D₂).gates :=
  gateListOK_binPush .and h₁ h₂ hp₁ hp₂

theorem gateListOK_or {n : ℕ} {D₁ D₂ : Dag} (h₁ : GateListOK n 0 D₁.gates)
    (h₂ : GateListOK n 0 D₂.gates) (hp₁ : 0 < D₁.size) (hp₂ : 0 < D₂.size) :
    GateListOK n 0 (Dag.or D₁ D₂).gates :=
  gateListOK_binPush .or h₁ h₂ hp₁ hp₂

/-- `ofCircuit` 的门表合法（变量在 `n ≤ N` 以内）。 -/
theorem gateListOK_ofCircuit {n N : ℕ} (hNle : n ≤ N) (hN : 0 < N) :
    ∀ (c : Circuit n), GateListOK N 0 (PvsNP.DagBridge.ofCircuit c).gates := by
  intro c
  induction c with
  | var i =>
      show GateListOK N 0 (Dag.var i.val).gates
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · show i.val < N
        omega
      · show i.val < N
        omega
  | const b =>
      show GateListOK N 0 (Dag.const b).gates
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · show 0 < N
        exact hN
      · show 0 < N
        exact hN
  | «not» c ih =>
      show GateListOK N 0 (Dag.not (PvsNP.DagBridge.ofCircuit c)).gates
      refine gateListOK_not ih ?_ hN
      rw [PvsNP.DagBridge.size_ofCircuit]
      exact Circuit.size_pos c
  | «and» c d ihc ihd =>
      show GateListOK N 0 (Dag.and (PvsNP.DagBridge.ofCircuit c)
        (PvsNP.DagBridge.ofCircuit d)).gates
      refine gateListOK_and ihc ihd ?_ ?_
      · rw [PvsNP.DagBridge.size_ofCircuit]; exact Circuit.size_pos c
      · rw [PvsNP.DagBridge.size_ofCircuit]; exact Circuit.size_pos d
  | «or» c d ihc ihd =>
      show GateListOK N 0 (Dag.or (PvsNP.DagBridge.ofCircuit c)
        (PvsNP.DagBridge.ofCircuit d)).gates
      refine gateListOK_or ihc ihd ?_ ?_
      · rw [PvsNP.DagBridge.size_ofCircuit]; exact Circuit.size_pos c
      · rw [PvsNP.DagBridge.size_ofCircuit]; exact Circuit.size_pos d

/-- **`WF_ofCircuit`**：一族公式逐位 `ofCircuit` 嵌入后是本位良构的层。 -/
theorem WF_ofCircuit {N n : ℕ} (hNle : n ≤ N) (hN : 0 < N) (C : Fin N → Circuit n) :
    WF { bits := fun i => PvsNP.DagBridge.ofCircuit (C i) } := by
  intro i
  exact ⟨by rw [PvsNP.DagBridge.size_ofCircuit]; exact Circuit.size_pos (C i),
    gateListOK_ofCircuit hNle hN (C i)⟩

/-- 位宽 `RowW` 是正的。 -/
theorem rowW_pos (T k m : ℕ) : 0 < RowW T k m := by
  have hA : 0 < 2 * T + 1 := by omega
  have h : 2 * T + 1 ≤ (2 * T + 1) * (m + 1) + k + (2 * T + 1) :=
    Nat.le_add_left _ _
  exact lt_of_lt_of_le hA h

/-- **`WF_dagStepRow`**：单层 `dagStepRow` 良构。 -/
theorem WF_dagStepRow (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    WF (DagLayer.dagStepRow T k m M) := by
  intro i
  exact ⟨by
      show 0 < (PvsNP.DagBridge.ofCircuit ((stepRowCirc T k m M).bitCirc i)).size
      rw [PvsNP.DagBridge.size_ofCircuit]; exact Circuit.size_pos _,
    gateListOK_ofCircuit (le_refl (RowW T k m)) (rowW_pos T k m) _⟩

/-! ## §2 单步的 Kleisli 形式 -/

/-- **一层的 `Option` 语义**：直接由 `LayerStep.eval_dagStepRow` 转写。 -/
theorem stepRow_eval_some (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (h : Fin (2 * T + 1))
    (s : Fin k) (a : Fin m) (d : Dir) (hd : M.δ c.state c.head = (s, a, d))
    (hg : headGuard (2 * T + 1) h d) :
    (DagLayer.dagStepRow T k m M).eval (toRowB T M h c)
      = some (toRowB T M (stepHead (2 * T + 1) h d) (M.step c)) :=
  PvsNP.LayerStep.eval_dagStepRow T k m M c hc h s a d hd hg

/-! ## §3 头永远不贴边界

`headTraj` 的起点是参数，所以先给**任意起点**的两侧界（`stepHead_le` 归纳），
再在「起点离左墙 ≥ `TB` 步、离右墙也 ≥ `TB` 步」的条件下推出 `headGuard` 全成立。 -/

/-- 任意起点的头轨迹界：`t` 步内头在 `[h₀ - t, h₀ + t]`。 -/
theorem headTraj_gen_bounds (T : ℕ) (dirs : ℕ → Dir) (h₀ : Fin (2 * T + 1)) (t : ℕ) :
    (TapeWindow.headTraj (2 * T + 1) dirs h₀ t).val ≤ h₀.val + t ∧
    h₀.val ≤ (TapeWindow.headTraj (2 * T + 1) dirs h₀ t).val + t := by
  induction t with
  | zero => simp [TapeWindow.headTraj]
  | succ n ih =>
      show (stepHead (2 * T + 1) (TapeWindow.headTraj (2 * T + 1) dirs h₀ n) (dirs n)).val
          ≤ h₀.val + (n + 1) ∧
        h₀.val ≤
          (stepHead (2 * T + 1) (TapeWindow.headTraj (2 * T + 1) dirs h₀ n) (dirs n)).val
            + (n + 1)
      have h := TapeWindow.stepHead_le (2 * T + 1)
        (TapeWindow.headTraj (2 * T + 1) dirs h₀ n) (dirs n)
      omega

/-- **头永远不贴边界**：起点离两墙都至少 `TB` 步 ⇒ `TB` 步内每一步的 `headGuard` 都成立。 -/
theorem headGuard_all (T TB : ℕ) (dirs : ℕ → Dir) (h₀ : Fin (2 * T + 1))
    (hlo : TB ≤ h₀.val) (hhi : h₀.val + TB ≤ 2 * T) :
    ∀ t < TB, headGuard (2 * T + 1) (TapeWindow.headTraj (2 * T + 1) dirs h₀ t) (dirs t) := by
  intro t ht
  have hb := headTraj_gen_bounds T dirs h₀ t
  cases hd : dirs t with
  | left =>
      show (TapeWindow.headTraj (2 * T + 1) dirs h₀ t).val ≠ 0
      omega
  | right =>
      show (TapeWindow.headTraj (2 * T + 1) dirs h₀ t).val + 1 < 2 * T + 1
      omega
  | stay => trivial

/-! ## §4 主定理：迭代 `TB` 层 = 真机跑 `TB` 步 -/

/-- `M.run t (M.step c) = M.run (t+1) c`（`TM.run` 是「先跑再包一层」的写法）。 -/
theorem run_step_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    M.run t (M.step c) = M.run (t + 1) c := by
  conv_rhs => rw [Nat.add_comm t 1]
  rw [TM.run_add M 1 t c]
  rfl

/-- `M.run 0 c = c`。 -/
theorem run_zero {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 0 c = c := rfl

/-- 头轨迹一步平移：多走一步 = 从「走一步之后的位置」再走。 -/
theorem headTraj_succ_eq (T : ℕ) (dirs : ℕ → Dir) (h₀ : Fin (2 * T + 1)) (n : ℕ) :
    TapeWindow.headTraj (2 * T + 1) dirs h₀ (n + 1)
      = TapeWindow.headTraj (2 * T + 1) (fun s => dirs (s + 1))
          (stepHead (2 * T + 1) h₀ (dirs 0)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show stepHead (2 * T + 1) (TapeWindow.headTraj (2 * T + 1) dirs h₀ (k + 1)) (dirs (k + 1))
        = stepHead (2 * T + 1)
            (TapeWindow.headTraj (2 * T + 1) (fun s => dirs (s + 1))
              (stepHead (2 * T + 1) h₀ (dirs 0)) k) ((fun s => dirs (s + 1)) k)
      rw [ih]

/-- 方向序列（由真机 `M` 在 `M.run t c` 上读出）。 -/
noncomputable def dirsOf {k m : ℕ} (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) : ℕ → Dir :=
  fun t => (M.δ (M.run t c).state (M.run t c).head).2.2

/-- **主定理（一般方向序列版）**：`TB` 层迭代 = 真机跑 `TB` 步。
前提只有：每步不停机、方向序列与真机一致、起点离两墙各 `≥ TB` 步（§3 推出 `headGuard`）。 -/
theorem eval_steps_gen (T k m TB : ℕ) (M : TM (Fin k) (Fin m)) (dirs : ℕ → Dir)
    (c : Cfg (Fin k) (Fin m)) (h₀ : Fin (2 * T + 1))
    (hhalt : ∀ t < TB, ¬ M.halted (M.run t c))
    (hdir : ∀ t < TB, dirs t = (M.δ (M.run t c).state (M.run t c).head).2.2)
    (hlo : TB ≤ h₀.val) (hhi : h₀.val + TB ≤ 2 * T) :
    (iterateS (DagLayer.dagStepRow T k m M) TB).eval (toRowB T M h₀ c)
      = some (toRowB T M (TapeWindow.headTraj (2 * T + 1) dirs h₀ TB) (M.run TB c)) := by
  induction TB generalizing dirs c h₀ with
  | zero =>
      show (iterateS (DagLayer.dagStepRow T k m M) 0).eval (toRowB T M h₀ c)
        = some (toRowB T M (TapeWindow.headTraj (2 * T + 1) dirs h₀ 0) (M.run 0 c))
      rw [show iterateS (DagLayer.dagStepRow T k m M) 0 = idFam2 (RowW T k m) from rfl,
        eval_idFam2]
      rfl
  | succ n ih =>
      have hF : WF (DagLayer.dagStepRow T k m M) := WF_dagStepRow T k m M
      have hn : 0 < n + 1 := Nat.succ_pos n
      have hc0 : ¬ M.halted c := by simpa [run_zero] using hhalt 0 hn
      have hd0 : dirs 0 = (M.δ c.state c.head).2.2 := by
        simpa [run_zero] using hdir 0 hn
      have gw : headGuard (2 * T + 1) h₀ (dirs 0) :=
        headGuard_all T (n + 1) dirs h₀ hlo hhi 0 hn
      obtain ⟨s, a, hdda⟩ : ∃ s a, M.δ c.state c.head = (s, a, dirs 0) :=
        ⟨(M.δ c.state c.head).1, (M.δ c.state c.head).2.1, by rw [hd0]⟩
      have hstep := stepRow_eval_some T k m M c hc0 h₀ s a (dirs 0) hdda gw
      have hcomp := eval_compS (F₂ := iterateS (DagLayer.dagStepRow T k m M) n)
        (F₁ := DagLayer.dagStepRow T k m M) (WF_iterateS _ hF n) hF (toRowB T M h₀ c)
      rw [show iterateS (DagLayer.dagStepRow T k m M) (n + 1)
          = compS (iterateS (DagLayer.dagStepRow T k m M) n) (DagLayer.dagStepRow T k m M)
          from rfl, hcomp, hstep, opt_some_bind]
      -- 归纳前提
      have hhalt' : ∀ t < n, ¬ M.halted (M.run t (M.step c)) := by
        intro t ht
        rw [run_step_eq]
        exact hhalt (t + 1) (by omega)
      have hdir' : ∀ t < n, (fun s => dirs (s + 1)) t
          = (M.δ (M.run t (M.step c)).state (M.run t (M.step c)).head).2.2 := by
        intro t ht
        rw [run_step_eq]
        exact hdir (t + 1) (by omega)
      have hlo' : n ≤ (stepHead (2 * T + 1) h₀ (dirs 0)).val := by
        have := TapeWindow.stepHead_le (2 * T + 1) h₀ (dirs 0)
        omega
      have hhi' : (stepHead (2 * T + 1) h₀ (dirs 0)).val + n ≤ 2 * T := by
        have := TapeWindow.stepHead_le (2 * T + 1) h₀ (dirs 0)
        omega
      rw [← run_step_eq, headTraj_succ_eq T dirs h₀ n]
      exact ih (fun s => dirs (s + 1)) (M.step c) _ hhalt' hdir' hlo' hhi'

/-- **T 层电路 = 真机跑 T 步**（方向序列取真机的 `δ`）。 -/
theorem eval_steps (T k m TB : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h₀ : Fin (2 * T + 1))
    (hhalt : ∀ t < TB, ¬ M.halted (M.run t c))
    (hlo : TB ≤ h₀.val) (hhi : h₀.val + TB ≤ 2 * T) :
    (iterateS (DagLayer.dagStepRow T k m M) TB).eval (toRowB T M h₀ c)
      = some (toRowB T M (TapeWindow.headTraj (2 * T + 1) (dirsOf M c) h₀ TB) (M.run TB c)) :=
  eval_steps_gen T k m TB M (dirsOf M c) c h₀ hhalt (fun _ _ => rfl) hlo hhi

/-- **窗中心版**：起点在窗中心 `T`、只跑 `≤ T` 步 ⇒ 结论直接成立。 -/
theorem eval_steps_center (T k m TB : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m))
    (hhalt : ∀ t < TB, ¬ M.halted (M.run t c)) (hTB : TB ≤ T) :
    (iterateS (DagLayer.dagStepRow T k m M) TB).eval (toRowB T M ⟨T, by omega⟩ c)
      = some (toRowB T M (TapeWindow.headTraj (2 * T + 1) (dirsOf M c) ⟨T, by omega⟩ TB)
          (M.run TB c)) := by
  have h1 : TB ≤ (⟨T, by omega⟩ : Fin (2 * T + 1)).val := by simpa using hTB
  have h2 : (⟨T, by omega⟩ : Fin (2 * T + 1)).val + TB ≤ 2 * T := by
    simpa using (show T + TB ≤ 2 * T by omega)
  exact eval_steps T k m TB M c ⟨T, by omega⟩ hhalt h1 h2

/-! ## 公理审计 -/

#print axioms PvsNP.StepsEval.gateListOK_snoc
#print axioms PvsNP.StepsEval.gateListOK_ofCircuit
#print axioms PvsNP.StepsEval.WF_ofCircuit
#print axioms PvsNP.StepsEval.WF_dagStepRow
#print axioms PvsNP.StepsEval.stepRow_eval_some
#print axioms PvsNP.StepsEval.headGuard_all
#print axioms PvsNP.StepsEval.eval_steps_gen
#print axioms PvsNP.StepsEval.eval_steps
#print axioms PvsNP.StepsEval.eval_steps_center

end StepsEval
end PvsNP
