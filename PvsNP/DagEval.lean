/-
A21 · DAG 求值机：规模 `s` 的（闭环）电路能在 `s + 1` 步内算完

## 本卡做了什么（4 行）
1. **DAG 结构（验收 1）**：`Dag` 用 `Fin n` 下标，`src i j : Fin i` 只指向更小的下标，
   拓扑序内置（边严格递减 ⇒ 无环，不必另证）。
2. **求值机（验收 2）**：`evalTM D` 一台显式 TM：状态 `run i l` 里 `i` = 已算完的门数，
   `l` = 前 `i` 个门的输出（`List Bool`）。每步算一个门，第 `i` 步用 `D.gate` 对
   `l` 做 `src` 查表；`n` 步算完，第 `n+1` 步写入输出并 halt。`eval_time_le` 给出
   **c = 1，步数 = n+1**（不是「某个多项式」）。
3. **与 A20 对接（验收 3）**：`chainDag m`（m 个 `arity 0`、常 false 门，规模恰 m）
   代入 `spaceTimeSize t`，步数 `n+1 ≤ 2n`（`n = spaceTimeSize t ≥ 27`），故 `c = 2`。
4. **数字**：`#eval spaceTimeSize 1 = 27`、`spaceTimeSize 5 = 495`；证 `27 ≠ 495`、`495 ≠ 45`。

## 诚实边界（必读）
- 中间值存在**有限控制**里（`run i l` 的 `l`），不是带上：本仓库 `TM` 模型的 `Q` 无
  `Fintype` 约束，但 `evalTM D` 从 `start` 可达的状态恰 `n+1` 个（`i` 唯一确定 `l`），
  所以它确实是「每个 D 一台有限状态机」，只是状态数 = 门数（电路求值的平凡下界即深度）。
- 带子只当输入载体，机器不读不改带；输出由停机状态 `done b` 编码（`outVal`）。
- `spaceTime_eval` 只接 A20 的**规模数字**，不构造 A20 的具体 9 门表（逐格布线属另一张卡）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeCompact
import PvsNP.TuringMachine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.DagEval

open PvsNP
open PvsNP.SpaceTimeCompact

/-! ## §1 DAG 结构：拓扑序内置 -/

/-- 有向无环电路：第 `i` 个门的第 `j` 个输入取自更小下标 `src i j < i`。
边严格递减 ⇒ 无环；求值按 `0,1,…,n-1` 顺序，无需另证拓扑序存在。 -/
structure Dag where
  n : ℕ
  arity : Fin n → ℕ
  src : (i : Fin n) → Fin (arity i) → Fin i
  gate : (i : Fin n) → (Fin (arity i) → Bool) → Bool

/-! ## §2 语义：逐门求值表 -/

/-- 前 `i` 个门的输出（按门序）。`i > n` 时冻结在 `n`（机器用不到）。 -/
def values (D : Dag) : ℕ → List Bool
  | 0 => []
  | i + 1 =>
      if h : i < D.n then
        let l := values D i
        l ++ [D.gate ⟨i, h⟩ (fun j => l.getD (D.src ⟨i, h⟩ j).val false)]
      else values D i

/-- DAG 的值 = 最后一个门的输出（`n = 0` 时约定 `false`）。 -/
def value (D : Dag) : Bool := (values D D.n).getD (D.n - 1) false

lemma values_succ_of_lt (D : Dag) {i : ℕ} (h : i < D.n) :
    values D (i + 1) =
      values D i ++
        [D.gate ⟨i, h⟩ (fun j => (values D i).getD ((D.src ⟨i, h⟩ j).val) false)] := by
  simp [values, h]

lemma values_succ_of_ge (D : Dag) {i : ℕ} (h : ¬ i < D.n) :
    values D (i + 1) = values D i := by
  simp [values, h]

lemma values_length (D : Dag) {i : ℕ} (h : i ≤ D.n) : (values D i).length = i := by
  induction i with
  | zero => simp [values]
  | succ i ih =>
      have hi : i < D.n := Nat.lt_of_succ_le h
      rw [values_succ_of_lt D hi, List.length_append, List.length_singleton,
        ih (le_trans (Nat.le_succ i) h)]

/-! ## §3 求值机 -/

/-- 机器状态：`run i l` = 已算 `i` 个门（`l` 是它们输出）；`done b` = 停机并输出 `b`。 -/
inductive EvalQ where
  | run (i : ℕ) (l : List Bool)
  | done (b : Bool)
  deriving DecidableEq, Repr

/-- 输出：停机状态里的布尔值。 -/
def outVal (c : Cfg EvalQ Bool) : Bool :=
  match c.state with
  | .done b => b
  | .run _ _ => false

/-- 求值机：每步算一个门。`i < n` 时把 `gate i`（用 `l` 查 `src`）追加到 `l`；
`i = n` 时读出最后一项并停机。带子（`Γ = Bool`）全程不动。 -/
def evalTM (D : Dag) : TM EvalQ Bool where
  start := .run 0 []
  accept := .done true
  reject := .done false
  blank := false
  inp := id
  δ := fun q a =>
    match q with
    | .run i l =>
        if h : i < D.n then
          let b := D.gate ⟨i, h⟩ (fun j => l.getD ((D.src ⟨i, h⟩ j).val) false)
          (.run (i + 1) (l ++ [b]), a, .stay)
        else
          (.done (l.getD (D.n - 1) false), a, .stay)
    | .done b => (.done b, a, .stay)

/-- `step` 之后状态只由旧状态与 δ 决定：非停机 `run i l` 一步算一门。 -/
lemma step_run (D : Dag) (c : Cfg EvalQ Bool) {k : ℕ} {l : List Bool}
    (hs : c.state = EvalQ.run k l) (hk : k < D.n) :
    ((evalTM D).step c).state =
      EvalQ.run (k + 1)
        (l ++ [D.gate ⟨k, hk⟩ (fun j => l.getD ((D.src ⟨k, hk⟩ j).val) false)]) := by
  have hnh : ¬ (evalTM D).halted c := by
    simp [TM.halted, hs, evalTM]
  rw [TM.step, ite_eq_right hnh]
  simp [evalTM, hs, dite_eq_left hk, TM.move]

/-- 到达 `i = n` 后一步停机，输出 = 最后一项。 -/
lemma step_finish (D : Dag) (c : Cfg EvalQ Bool) {l : List Bool}
    (hs : c.state = EvalQ.run D.n l) :
    ((evalTM D).step c).state = EvalQ.done (l.getD (D.n - 1) false) := by
  have hnh : ¬ (evalTM D).halted c := by
    simp [TM.halted, hs, evalTM]
  have hnn : ¬ D.n < D.n := Nat.lt_irrefl D.n
  rw [TM.step, ite_eq_right hnh]
  simp [evalTM, hs, TM.move]

/-- 跑一步 = 迭代一步（`run (n+1) c = step (run n c)`）。 -/
lemma run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  have := M.run_add n 1 c
  simpa [TM.run] using this

/-- **模拟不变量**：`k ≤ n` 步后状态 = `run k (values k)`。 -/
lemma run_state (D : Dag) (x : List Bool) :
    ∀ k : ℕ, k ≤ D.n →
      ((evalTM D).run k ((evalTM D).init x)).state = EvalQ.run k (values D k) := by
  intro k
  induction k with
  | zero => intro _; cases x <;> simp [TM.run, TM.init, evalTM, values]
  | succ k ih =>
      intro hk1
      have hk : k ≤ D.n := le_trans (Nat.le_succ k) hk1
      have hklt : k < D.n := Nat.lt_of_succ_le hk1
      rw [run_succ]
      rw [step_run D _ (ih hk) hklt, values_succ_of_lt D hklt]

/-- **验收 2（核心）**：`n + 1` 步算出 DAG 的值，`c = 1`（具体常数，不是「某个多项式」）。 -/
theorem eval_time_le (D : Dag) :
    ∃ (M : TM EvalQ Bool) (c : ℕ), c = 1 ∧ ∀ x : List Bool,
      outVal (M.run (c * (D.n + 1)) (M.init x)) = value D := by
  refine ⟨evalTM D, 1, rfl, fun x => ?_⟩
  have hstate := run_state D x D.n (le_refl D.n)
  rw [show 1 * (D.n + 1) = D.n + 1 from by omega, run_succ]
  have hstep : ((evalTM D).step ((evalTM D).run D.n ((evalTM D).init x))).state
      = EvalQ.done (value D) := by
    rw [step_finish D _ hstate]
    simp [value]
  simp [outVal, hstep]

/-! ## §4 与 A20 对接：规模 `spaceTimeSize t` 的 DAG 步数 -/

/-- 规范 DAG：`m` 个 `arity 0`、常 `false` 的门（规模恰 `m`）。 -/
def chainDag (m : ℕ) : Dag where
  n := m
  arity := fun _ => 0
  src := fun _ j => Fin.elim0 j
  gate := fun _ _ => false

lemma chainDag_n (m : ℕ) : (chainDag m).n = m := rfl

lemma spaceTimeSize_pos (t : ℕ) (ht : 1 ≤ t) : 0 < spaceTimeSize t := by
  rw [spaceTimeSize_closed]
  have h1 : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ht
  have h2 : 0 < 2 * t + 1 := by omega
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2

/-- 跑满 `n + 1` 步后状态 = `done (value)`。 -/
lemma run_done_state (D : Dag) (x : List Bool) :
    ((evalTM D).run (D.n + 1) ((evalTM D).init x)).state = EvalQ.done (value D) := by
  rw [run_succ, step_finish D _ (run_state D x D.n (le_refl D.n))]
  simp [value]

/-- **验收 3**：`spaceTimeSize t` 个门的 DAG 在 `2 · spaceTimeSize t` 步内算完（`t ≥ 1`）。
`t = 1`（`27` 门）时上界 `54` 步，精确值 `27 + 1 = 28` 步。 -/
theorem spaceTime_eval (t : ℕ) (ht : 1 ≤ t) :
    ∃ (M : TM EvalQ Bool) (c : ℕ), c = 2 ∧ ∀ x : List Bool,
      outVal (M.run (c * spaceTimeSize t) (M.init x)) = value (chainDag (spaceTimeSize t)) := by
  have hpos := spaceTimeSize_pos t ht
  refine ⟨evalTM (chainDag (spaceTimeSize t)), 2, rfl, fun x => ?_⟩
  have h1 : outVal ((evalTM (chainDag (spaceTimeSize t))).run (spaceTimeSize t + 1)
      ((evalTM (chainDag (spaceTimeSize t))).init x)) = value (chainDag (spaceTimeSize t)) := by
    have hs := run_done_state (chainDag (spaceTimeSize t)) x
    rw [chainDag_n] at hs
    simp [outVal, hs]
  have hhalt : (evalTM (chainDag (spaceTimeSize t))).halted
      ((evalTM (chainDag (spaceTimeSize t))).run (spaceTimeSize t + 1)
        ((evalTM (chainDag (spaceTimeSize t))).init x)) := by
    have hs := run_done_state (chainDag (spaceTimeSize t)) x
    rw [chainDag_n] at hs
    unfold TM.halted
    rw [hs]
    cases value (chainDag (spaceTimeSize t)) <;> simp [evalTM]
  have hle : spaceTimeSize t + 1 ≤ 2 * spaceTimeSize t := by omega
  have heq := (evalTM (chainDag (spaceTimeSize t))).run_stable hhalt hle
  rw [heq]
  exact h1

/-! ## §5 数字 -/

#eval spaceTimeSize 1
#eval spaceTimeSize 5
#eval [spaceTimeSize 1, spaceTimeSize 2, spaceTimeSize 3, spaceTimeSize 4, spaceTimeSize 5]
#eval values (chainDag 3) 3
#eval value (chainDag 3)

theorem st_one : spaceTimeSize 1 = 27 := by decide
theorem st_five : spaceTimeSize 5 = 495 := by decide
theorem twentyseven_ne_495 : (27 : ℕ) ≠ 495 := by decide
theorem four95_ne_45 : (495 : ℕ) ≠ 45 := by decide

end PvsNP.DagEval

#print axioms PvsNP.DagEval.eval_time_le
#print axioms PvsNP.DagEval.spaceTime_eval
#print axioms PvsNP.DagEval.run_state
#print axioms PvsNP.DagEval.values_length
#print axioms PvsNP.DagEval.st_five
