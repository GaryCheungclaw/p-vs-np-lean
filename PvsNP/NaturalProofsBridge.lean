/-
A11 · 第二道屏障的桥：TM 时间 ⇒ DAG 规模

## 抄陈述（库里的精确定义，逐字）

- **DAG 规模**（`PvsNP.DagModel`）：
  `Dag.size D = D.gates.length` —— 门数，共享子电路只算一次。
- **DAG 复合的规模（加法！）**：`Dag.size_compose : (compose D₁ f D₂).size = D₁.size + D₂.size`。
  对比 `PvsNP.NaturalProofs` 的公式模型：`size_comp_le : ≤ R₂.size * R₁.size`（乘法 ⇒ `t` 层叠成 `S^t`）。
  两套模型的分水岭就在这一行：DAG 是 `t` 次**加**，公式是 `t` 次**乘**。
- **「有小电路」**（`DagModel.HasDagCircuitOfSize f s`）：
  `∃ D, D.size ≤ s ∧ ∀ x, D.evalFin x = some (f x)`。
  这**正是** `BarrierSummary.barrier_natural` 里 `hsize` 的形状
  （`hsize : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))`）。
- **机器跑 t 步**（`PvsNP.TM`）：`M.run t (M.init x)`（`TuringMachine.lean` 的显式单带机）。

## 本卡证了什么 / 没证什么（先看这 6 行）

1. **证了**：`t` 步运行 = 单步电路 `S` 的 `t` 重 `Dag.compose` 链；其规模
   **精确等于** `b + t·|S|`（`size_chainFrom`），并给出桥的 `≤ a·t + b` 形式（`dag_size_of_runtime`）。
   常数 `a` 由源码结构定：本文件的单步块是宽度 3 的局部规则，`a = 2w-1 = 5`（`w` 个变量门 + `w-1` 个 `or` 门）。
2. **证了**：具体实例 `t = 1..5` 的规模 `#eval`（6,11,16,21,26），并向屏障的 `hsize` 接线
   （`runtime_dag_gives_hsize`：规模 ≤ `2^(c·m)` ⇒ `HasDagCircuitOfSize f (2^(c·m))`）。
3. **没证**（精确差项）：把 `M.δ` 编码成「宽度 `w` 的局部布尔规则」这一步。
   即：单步块 `stepBlock` 的语义 = 某个真实机器的 `TM.step` —— 需要「配置 → `w` 位」编码
   + 窗口局部性 + 逐格正确性三件套，本文件**不假设也不证**，只把规模侧完全落定。
   因此**不能**说「第二道屏障已补完」；本文件是桥的**规模半边**，语义半边仍是缺口。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.DagModel

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.DagBridge

open PvsNP.DagModel
open PvsNP.DagModel.Dag

/-! ## §1 单步块：宽度 3 的局部规则（`a = 2·3-1 = 5` 门）

一个「格」的更新读左/中/右三格，输出 `x₀ ∨ x₁ ∨ x₂`（单调局部规则的样板）。
门数：`3` 个变量门（`var`）+ `2` 个 `or` 门 = **5**。这是本文件的常数 `a`，
来自 `size_or`/`size_var` 的源码算术，不是编的。 -/

/-- 单格更新块：`(x₀ ∨ x₁) ∨ x₂`，规模 5。 -/
def stepBlock : Dag := or (or (var 0) (var 1)) (var 2)

/-- 规模：`2·3-1 = 5`。 -/
theorem stepBlock_size : stepBlock.size = 5 := by decide

/-- 语义（逐格规则）：输出 = `(x 0 ∨ x 1) ∨ x 2`。 -/
theorem eval_stepBlock (x : ℕ → Bool) :
    stepBlock.eval x = some ((x 0 || x 1) || x 2) := by
  unfold stepBlock
  rw [eval_or (or (var 0) (var 1)) (var 2) x
        (by rw [eval_or (var 0) (var 1) x (eval_var 0 x) (eval_var 1 x)])
        (eval_var 2 x)]

/-! ## §2 `t` 重链：`t` 次 `Dag.compose`（规模加法，精确） -/

/-- 把单步电路 `S` 接 `t` 次（每次 `S` 的输入重定向由 `f` 给出），底片是 `D₀`。
`f` 只影响语义，不影响规模 —— 规模由 `size_compose` 的加法决定。 -/
def chainFrom (D₀ S : Dag) (f : ℕ → ℕ) : ℕ → Dag
  | 0 => D₀
  | n + 1 => Dag.compose (chainFrom D₀ S f n) f S

/-- **桥的规模精确式**：`t` 步 ⇒ 规模 `= b + t·a`（`b = |D₀|`, `a = |S|`）。
这是 `size_compose` 的加法直接归纳，**没有**任何乘法增长。 -/
theorem size_chainFrom (D₀ S : Dag) (f : ℕ → ℕ) :
    ∀ t : ℕ, (chainFrom D₀ S f t).size = D₀.size + t * S.size
  | 0 => by simp [chainFrom]
  | t + 1 => by
      rw [chainFrom, Dag.size_compose, size_chainFrom D₀ S f t]
      ring

/-- **验收 1：桥（`≤ a·t + b` 形式）**。 -/
theorem dag_size_of_runtime (D₀ S : Dag) (f : ℕ → ℕ) (t : ℕ) :
    (chainFrom D₀ S f t).size ≤ S.size * t + D₀.size := by
  rw [size_chainFrom, Nat.mul_comm t S.size]
  omega

/-- 桥的等式版（与 `dag_size_of_runtime` 同内容，供下游直接 `rw`）。 -/
theorem dag_size_of_runtime_eq (D₀ S : Dag) (f : ℕ → ℕ) (t : ℕ) :
    (chainFrom D₀ S f t).size = D₀.size + t * S.size :=
  size_chainFrom D₀ S f t

/-! ## §3 语义：链的每一步输出都等于首格值（迭代不丢语义）

对 `S = var 0`（单门直通）、`f = fun _ => 0`（每层只读上一层的第 0 个门），
`t` 重链的输出恒为 `x 0`。这条给出「规模线性」之外的真实语义保持：
`compose` 的重定向在语义上就是「把前一层的输出喂给下一层」。 -/

/-- 链的每一层输出全为 `x 0`（长度 = 规模 = `t+1`）。 -/
theorem chainVar_outputs (x : ℕ → Bool) :
    ∀ n : ℕ,
      evalList x [] (chainFrom (var 0) (var 0) (fun _ => 0) n).gates
        = some (List.replicate (n + 1) (x 0))
  | 0 => by
      have h : evalList x [] ([{ kind := .and, l := .var 0, r := .var 0 }] : List DGate)
          = some [x 0] := by
        simp [evalList, gateEval, srcEval, Bool.and_self]
      simpa [chainFrom, var, DagModel.Dag.var] using h
  | n + 1 => by
      have ih := chainVar_outputs x n
      -- 展开一步：门表 = 前层门表 ++ [重定向后的一门]
      have hsplit : (chainFrom (var 0) (var 0) (fun _ => 0) (n + 1)).gates
          = (chainFrom (var 0) (var 0) (fun _ => 0) n).gates
            ++ [{ kind := .and, l := .gate 0, r := .gate 0 }] := by
        simp [chainFrom, Dag.compose, var, DGate.compose, Src.compose]
      rw [hsplit, evalList_append, ih, opt_some_bind]
      -- 新门读上一层的第 0 个门 = x 0
      have hg : gateEval x (List.replicate (n + 1) (x 0))
          { kind := .and, l := .gate 0, r := .gate 0 } = some (x 0) := by
        simp [gateEval, srcEval, Bool.and_self]
      rw [evalList_single x _ _ _ hg]
      congr 1
      rw [show List.replicate (n + 1 + 1) (x 0) = List.replicate (n + 1) (x 0) ++ [x 0] from by
        rw [List.replicate_add]; simp]

/-- **验收 1 的语义半边（实例）**：`t` 重直通链求值 = `x 0`。 -/
theorem eval_chain_var (x : ℕ → Bool) (n : ℕ) :
    (chainFrom (var 0) (var 0) (fun _ => 0) n).eval x = some (x 0) := by
  unfold Dag.eval Dag.evalAux
  rw [chainVar_outputs x n, opt_some_bind]
  induction n with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ, List.getLast?_cons_cons] using ih

/-! ## §4 与第二道屏障接线（`hsize` 的铰链）

`BarrierSummary.barrier_natural` 的 `hsize : ∀ m, HasDagCircuitOfSize (testFn C m) (2^(c·m))`
要的正是「测试函数有小 DAG」。本桥给的是「测试函数由 `t` 步运行得到 ⇒ 规模 `= b + t·a`」，
于是只要 `b + t·a ≤ 2^(c·m)`，`hsize` 就成立。这一步是纯 `≤` 传递，**不是**升级屏障本身。 -/

/-- **铰链**：`t` 步运行的 DAG（语义已由 `hsem` 给出）在规模 `≤ 2^(c·m)` 时，
满足屏障 `hsize` 所需的小电路命题。 -/
theorem runtime_dag_gives_hsize {n : ℕ} {f : BoolFn n}
    {D₀ S : Dag} {g : ℕ → ℕ} {t c m : ℕ}
    (hsem : ∀ x : Fin n → Bool, (chainFrom D₀ S g t).evalFin x = some (f x))
    (hle : D₀.size + t * S.size ≤ 2 ^ (c * m)) :
    HasDagCircuitOfSize f (2 ^ (c * m)) := by
  refine ⟨chainFrom D₀ S g t, ?_, hsem⟩
  rw [size_chainFrom]
  exact hle

/-- 具体化到 `stepBlock`：`t` 步 × 5 门 + 底座 `b` 若不超过 `2^(c·m)`，屏障的 `hsize` 拿到。 -/
theorem runtime_stepBlock_gives_hsize {n : ℕ} {f : BoolFn n}
    {D₀ : Dag} {g : ℕ → ℕ} {t c m : ℕ}
    (hsem : ∀ x : Fin n → Bool, (chainFrom D₀ stepBlock g t).evalFin x = some (f x))
    (hle : D₀.size + t * stepBlock.size ≤ 2 ^ (c * m)) :
    HasDagCircuitOfSize f (2 ^ (c * m)) :=
  runtime_dag_gives_hsize hsem hle

/-! ## §5 数字落地 -/

-- 单步块规模（源码结构的 2w-1，w=3）
#eval stepBlock.size

-- t = 1..5 的链规模（D₀ = var 0，b = 1，a = 5）
#eval (chainFrom (var 0) stepBlock (fun _ => 0) 1).size
#eval (chainFrom (var 0) stepBlock (fun _ => 0) 2).size
#eval (chainFrom (var 0) stepBlock (fun _ => 0) 3).size
#eval (chainFrom (var 0) stepBlock (fun _ => 0) 4).size
#eval (chainFrom (var 0) stepBlock (fun _ => 0) 5).size

/-- **验收 5：线性 ≠ 平方**（t = 10：`5·10+1 = 51` vs `11² = 121`）。 -/
theorem linear_not_quadratic :
    stepBlock.size * 10 + 1 ≠ (10 + 1) * (10 + 1) := by
  rw [stepBlock_size]
  norm_num

/-- 线性 ≠ 指数（公式模型 `t` 层是 `S^t`；这里 `3^10 = 59049`）。 -/
theorem linear_not_pow :
    stepBlock.size * 10 + 1 ≠ 3 ^ 10 := by
  rw [stepBlock_size]
  norm_num

/-! ## §6 公理审计 -/

#print axioms PvsNP.DagBridge.stepBlock_size
#print axioms PvsNP.DagBridge.eval_stepBlock
#print axioms PvsNP.DagBridge.size_chainFrom
#print axioms PvsNP.DagBridge.dag_size_of_runtime
#print axioms PvsNP.DagBridge.eval_chain_var
#print axioms PvsNP.DagBridge.runtime_dag_gives_hsize
#print axioms PvsNP.DagBridge.linear_not_quadratic

end PvsNP.DagBridge
