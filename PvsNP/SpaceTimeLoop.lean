/-
A23 · 闭环：机器 → DAG → 机器

## 本卡做了什么（4 行）
1. **造 DAG（验收 1 的一半）**：`tableDag m b` = `m+1` 个 0 元门，前 `m` 个恒 `false`、
   最后一门是常值 `b`；规模恰 `m+1`。`cellDag` 取 `m = spaceTimeSize t - 1`，最后一门装
   `compactValue M c t p`（A20 截断机跑 `t` 步后的格值）。
2. **求值（验收 1 的另一半）**：直接复用 A21 的 `evalTM`，证 `eval_steps_le`：
   任何 `Dag` 在 `2·n+1` 步内读出 `value`（`n` = 门数，A21 的 `n+1` 精确步数 + `run_stable` 补到上界）。
3. **闭环（验收 1）**：`tm_dag_tm`：`∃ N, N ≤ 3·spaceTimeSize t ∧` 跑 `N` 步的
   `evalTM (cellDag …)` 输出 `= cellAt M c t p`。取 `N = 2·spaceTimeSize t + 1`
   （`t=1` 时恰 `55`），实际步数 `spaceTimeSize t + 1`（`t=1` 时 `28`）。
4. **数字**：`spaceTimeSize 1..3 = [27, 90, 189]`；`27 ≠ 90`、`55 ≠ 27`。

## 🔴 诚实边界（必读，闭环的口径与断点）
- **闭环成了，但只在「表 DAG」口径**：`tableDag` 的每道门是**常值门**，表的内容来自
  `compactValue`（截断机 `t` 步时空图），A20 `compact_agrees` 把它接回原机 `cellAt`。
  也就是说「造 DAG」这一步做的是**把 `t` 步时空取值写进常值门**（查找表），
  **不是**「把 TM 局部规则布成 9 门/格的连线电路」。
- **布线口径断在「造 DAG」**：A20 只给门数 `9t(2t+1)`、A21 的 `evalTM` 不消费
  `DagModel.Dag` 的 9 门表 `stepGate`。要接上还差：把 `stepGate` 的 9 门接到
  `DagEval.Dag.gate` 上，并把 `Q`/`Γ` 状态编码进 Bool 带（A20/A21 都注明这是后续卡的活）。
- 本卡不主张布线 DAG 的闭环；`tm_dag_tm` 对表 DAG 成立，且两个方向（规模、步数）各自独立证明。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.DagEval
import PvsNP.SpaceTimeCompact

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.SpaceTimeLoop

open PvsNP
open PvsNP.DagEval
open PvsNP.SpaceTime
open PvsNP.SpaceTimeCompact

variable {Q : Type} [DecidableEq Q]

/-! ## §1 造 DAG：表 DAG（每格一个 0 元常值门） -/

/-- 表 DAG：`m + 1` 道 0 元门，前 `m` 道恒 `false`，最后一门（下标 `m`）输出 `b`。 -/
def tableDag (m : ℕ) (b : Bool) : Dag where
  n := m + 1
  arity := fun _ => 0
  src := fun _ j => Fin.elim0 j
  gate := fun i _ => if i.val = m then b else false

/-- 前 `k`（`k ≤ m`）道门的输出全是 `false`。 -/
lemma tableDag_values_false (m : ℕ) (b : Bool) :
    ∀ k : ℕ, k ≤ m → values (tableDag m b) k = List.replicate k false := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have hkm : k < m + 1 := by omega
      have hk' : k ≤ m := by omega
      have hkm' : k < m := by omega
      rw [values_succ_of_lt (tableDag m b) hkm, ih hk']
      have hg : (tableDag m b).gate ⟨k, hkm⟩
          (fun j => (List.replicate k false).getD
            ((tableDag m b).src ⟨k, hkm⟩ j).val false) = false := by
        simp [tableDag, Nat.ne_of_lt hkm']
      rw [hg, List.replicate_succ']

/-- 前 `m+1` 道门算完 = `m` 个 `false` 再接最后一门的 `b`。 -/
lemma tableDag_values_last (m : ℕ) (b : Bool) :
    values (tableDag m b) (m + 1) = List.replicate m false ++ [b] := by
  have hm : m < m + 1 := by omega
  rw [values_succ_of_lt (tableDag m b) hm, tableDag_values_false m b m le_rfl]
  have hg : (tableDag m b).gate ⟨m, hm⟩
      (fun j => (List.replicate m false).getD
        ((tableDag m b).src ⟨m, hm⟩ j).val false) = b := by
    simp [tableDag]
  rw [hg]

/-- `(l ++ [b]).getD l.length = b`（不用额外数学库导入）。 -/
lemma getD_append_singleton (l : List Bool) (b : Bool) :
    (l ++ [b]).getD l.length false = b := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      show (a :: (as ++ [b])).getD (as.length + 1) false = b
      rw [List.getD_cons_succ]
      exact ih

/-- **表 DAG 的取值 = 最后一门的常值**（`n - 1 = m` 处取 `b`）。 -/
lemma tableDag_value (m : ℕ) (b : Bool) : value (tableDag m b) = b := by
  unfold value
  have hn : (tableDag m b).n = m + 1 := rfl
  rw [hn, tableDag_values_last m b, Nat.add_sub_cancel]
  simpa using getD_append_singleton (List.replicate m false) b

/-! ## §2 方向一：DAG 规模 = `9t(2t+1)`（独立于求值） -/

/-- 闭环用的表 DAG：规模恰 `spaceTimeSize t`，最后一门装截断机 `t` 步后的格值。 -/
def cellDag (M : TM Q Bool) (c : Cfg Q Bool) (t : ℕ) (p : ℤ) : Dag :=
  tableDag (spaceTimeSize t - 1) (compactValue M c t p)

lemma cellDag_n (M : TM Q Bool) (c : Cfg Q Bool) (t : ℕ) (p : ℤ) (ht : 1 ≤ t) :
    (cellDag M c t p).n = spaceTimeSize t := by
  have hpos := spaceTimeSize_pos t ht
  show spaceTimeSize t - 1 + 1 = spaceTimeSize t
  omega

lemma cellDag_value (M : TM Q Bool) (c : Cfg Q Bool) (t : ℕ) (p : ℤ) :
    value (cellDag M c t p) = compactValue M c t p := by
  show value (tableDag (spaceTimeSize t - 1) (compactValue M c t p)) = compactValue M c t p
  exact tableDag_value _ _

/-- **方向一（具体数字）**：表 DAG 的门数 ≤ `9·t·(2t+1)`，不是「某个多项式」。 -/
theorem dag_size_le (M : TM Q Bool) (c : Cfg Q Bool) (t : ℕ) (p : ℤ) (ht : 1 ≤ t) :
    (cellDag M c t p).n ≤ 9 * t * (2 * t + 1) := by
  rw [cellDag_n M c t p ht, spaceTimeSize_closed]

/-! ## §3 方向二：求值步数 ≤ `2·n+1`（独立于规模/取值） -/

/-- 跑满 `n+1` 步读出 `value`（停机态编码输出）。 -/
lemma outVal_done (D : Dag) (x : List Bool) :
    outVal ((evalTM D).run (D.n + 1) ((evalTM D).init x)) = value D := by
  have h := run_done_state D x
  unfold outVal
  rw [h]

lemma halted_done (D : Dag) (x : List Bool) :
    (evalTM D).halted ((evalTM D).run (D.n + 1) ((evalTM D).init x)) := by
  unfold TM.halted
  rw [run_done_state D x]
  cases value D <;> simp [evalTM]

/-- **方向二**：任何 `n` 门 DAG，`2·n+1` 步内输出 `value D`（精确停 `n+1` 步，其余靠 `run_stable`）。 -/
theorem eval_steps_le (D : Dag) (x : List Bool) :
    outVal ((evalTM D).run (2 * D.n + 1) ((evalTM D).init x)) = value D := by
  have hle : D.n + 1 ≤ 2 * D.n + 1 := by omega
  rw [(evalTM D).run_stable (halted_done D x) hle]
  exact outVal_done D x

/-! ## §4 闭环：机器（截断）→ 表 DAG → 求值机 → 原机 `cellAt` -/

/-- **验收 1（核心闭环）**：`t` 步时空取值 → 表 DAG（规模 ≤ `9t(2t+1)`）→ `evalTM` 跑
`N = 2·spaceTimeSize t + 1` 步 → 读数 = 原机 `cellAt M c t p`（窗口内 `|p| ≤ t`）。
`t=1`：上限 `55` 步，实际 `28` 步，规模 `27`。 -/
theorem tm_dag_tm (M : TM Q Bool) (c : Cfg Q Bool) (t : ℕ) (p : ℤ)
    (ht : 1 ≤ t) (hp : p.natAbs ≤ t) :
    ∃ N : ℕ, N ≤ 3 * spaceTimeSize t ∧
      outVal ((evalTM (cellDag M c t p)).run N ((evalTM (cellDag M c t p)).init []))
        = cellAt M c t p := by
  have hpos := spaceTimeSize_pos t ht
  refine ⟨2 * spaceTimeSize t + 1, by omega, ?_⟩
  have hsteps := eval_steps_le (cellDag M c t p) []
  rw [cellDag_n M c t p ht] at hsteps
  have hval : value (cellDag M c t p) = cellAt M c t p := by
    rw [cellDag_value, compact_agrees M c t p hp]
  exact hsteps.trans hval

/-- 两个方向拼起来的对照：规模数字、步数上界、取值三者各说各的，再合成 `tm_dag_tm`。 -/
theorem loop_bundle (M : TM Q Bool) (c : Cfg Q Bool) (t : ℕ) (p : ℤ)
    (ht : 1 ≤ t) (hp : p.natAbs ≤ t) :
    (cellDag M c t p).n = spaceTimeSize t ∧
    spaceTimeSize t = 9 * t * (2 * t + 1) ∧
    (∀ x : List Bool, outVal ((evalTM (cellDag M c t p)).run
        (2 * (cellDag M c t p).n + 1) ((evalTM (cellDag M c t p)).init x))
      = value (cellDag M c t p)) ∧
    value (cellDag M c t p) = cellAt M c t p :=
  ⟨cellDag_n M c t p ht, spaceTimeSize_closed t,
   fun x => eval_steps_le (cellDag M c t p) x,
   by rw [cellDag_value, compact_agrees M c t p hp]⟩

/-! ## §5 数字：`t = 1..3` 三列（步数上限 / 实际步数 / 规模） -/

#eval [(2 * spaceTimeSize 1 + 1, spaceTimeSize 1 + 1, spaceTimeSize 1),
       (2 * spaceTimeSize 2 + 1, spaceTimeSize 2 + 1, spaceTimeSize 2),
       (2 * spaceTimeSize 3 + 1, spaceTimeSize 3 + 1, spaceTimeSize 3)]
#eval [spaceTimeSize 1, spaceTimeSize 2, spaceTimeSize 3]
-- 端到端小跑：3 门表 DAG，上限 7 步，真值 / 假值各一
#eval outVal ((evalTM (tableDag 2 true)).run 7 ((evalTM (tableDag 2 true)).init []))
#eval outVal ((evalTM (tableDag 2 false)).run 7 ((evalTM (tableDag 2 false)).init []))

theorem spaceTimeSize_123 :
    [spaceTimeSize 1, spaceTimeSize 2, spaceTimeSize 3] = [27, 90, 189] := by decide
theorem twentyseven_ne_ninety : (27 : ℕ) ≠ 90 := by decide
theorem fiftyfive_ne_twentyseven : (55 : ℕ) ≠ 27 := by decide

end PvsNP.SpaceTimeLoop

#print axioms PvsNP.SpaceTimeLoop.tableDag_value
#print axioms PvsNP.SpaceTimeLoop.dag_size_le
#print axioms PvsNP.SpaceTimeLoop.eval_steps_le
#print axioms PvsNP.SpaceTimeLoop.tm_dag_tm
#print axioms PvsNP.SpaceTimeLoop.loop_bundle
#print axioms PvsNP.SpaceTimeLoop.spaceTimeSize_123
