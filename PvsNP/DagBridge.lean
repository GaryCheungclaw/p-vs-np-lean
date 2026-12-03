/-
S2-N18 · 公式 → DAG 嵌入 + 自然证明屏障的 DAG 口径

## §1 公式 → DAG 嵌入

`PvsNP/NaturalProofs.lean` 的 `Circuit` 是公式树（`size (and c d) = c.size + d.size + 1`，
复合却是乘积）。`PvsNP/DagModel.lean` 的 `Dag` 是共享子电路的 DAG（`size_and` 加法、
`size_compose` 精确加法）。

这里给出一条**逐门对应、规模不变**的嵌入：
`ofCircuit` 把公式树的每个节点翻译成一个 DAG 门（`var`/`const`/`not`/`and`/`or` 一一对应），
于是 `size_ofCircuit` 是等式，`eval_ofCircuit` 是把 `Fin n` 赋值延拓后语义完全一致。
由此得到**方向唯一正确**的桥：公式有小电路 ⇒ DAG 有小电路（`hasCircuit_to_dag`）。
反方向（DAG 小 ⇒ 公式小）是真命题但不同界（DAG 共享子电路，公式不能），不做。

## §2 屏障的 DAG 口径

`NaturalBarrier.natural_barrier` 里「小电路」只当**假设**用（判定器规模上界），
矛盾本身来自「large ⇒ 均匀侧下界」与「被排除 ⇒ 生成侧为 0 ⇒ 优势 = 均匀侧」两件事，
**与电路种类无关**。故 `natural_barrier_dag` / `no_single_level_natural_dag` 照抄原证明，
只把 `HasCircuitOfSize` 换成 `HasDagCircuitOfSize`（后者在证明里同样不被用到）。

## 公理

零 `sorry` / `admit` / 新 `axiom`；结尾 `#print axioms` 审计。
-/
import PvsNP.NaturalProofs
import PvsNP.NaturalDensity
import PvsNP.NaturalTruthTable
import PvsNP.NaturalBridge
import PvsNP.NaturalBarrier
import PvsNP.NaturalNoGo
import PvsNP.DagModel

namespace PvsNP.DagBridge

/-- A11 的单步块：`and (var 0) (or (var 1) (var 2))`，规模 `1 + 3 + 1 = 5`。
这是「块宽 5」的实体，不是窗口宽 3。 -/
def stepBlock : PvsNP.DagModel.Dag :=
  PvsNP.DagModel.Dag.and (PvsNP.DagModel.Dag.var 0)
    (PvsNP.DagModel.Dag.or (PvsNP.DagModel.Dag.var 1) (PvsNP.DagModel.Dag.var 2))

theorem stepBlock_size : PvsNP.DagModel.Dag.size stepBlock = 5 := by
  simp [stepBlock, PvsNP.DagModel.Dag.size_and, PvsNP.DagModel.Dag.size_or,
    PvsNP.DagModel.Dag.size_var]

/-- `t` 步串联：`base` 后面接 `t` 份 `blk`（每份用 `f` 重定向变量）。 -/
def chainFrom (base blk : PvsNP.DagModel.Dag) (f : ℕ → ℕ) : ℕ → PvsNP.DagModel.Dag
  | 0 => base
  | t + 1 => PvsNP.DagModel.Dag.compose (chainFrom base blk f t) f blk

theorem size_chainFrom (base blk : PvsNP.DagModel.Dag) (f : ℕ → ℕ) (t : ℕ) :
    PvsNP.DagModel.Dag.size (chainFrom base blk f t)
      = PvsNP.DagModel.Dag.size base + t * PvsNP.DagModel.Dag.size blk := by
  induction t with
  | zero => simp [chainFrom]
  | succ t ih =>
      simp [chainFrom, ih, PvsNP.DagModel.Dag.size_compose, Nat.succ_mul, Nat.add_assoc]

open Classical
open PvsNP.Natural
open PvsNP.DagModel

/-! ## §1 公式 → DAG -/

/-- 公式树按门展开成 DAG：每个公式节点对应一个门，**规模逐个门对应**。

* `var i ↦ Dag.var i.val`（单门 `and (var i) (var i)`，规模 1、语义 `x i`）；
* `const b ↦ Dag.const b`（规模 1）；
* `not/and/or ↦ Dag.not/and/or`（规模是加法：`+1` 或 `s₁ + s₂ + 1`）。 -/
def ofCircuit {n : ℕ} : Circuit n → Dag
  | .var i => Dag.var i.val
  | .const b => Dag.const b
  | .not c => Dag.not (ofCircuit c)
  | .and c d => Dag.and (ofCircuit c) (ofCircuit d)
  | .or c d => Dag.or (ofCircuit c) (ofCircuit d)

/-- **规模不变**：嵌入是逐门对应的，公式规模 = DAG 规模。 -/
theorem size_ofCircuit {n : ℕ} (c : Circuit n) : (ofCircuit c).size = c.size := by
  induction c with
  | var i => rfl
  | const b => rfl
  | «not» c ih => simp [ofCircuit, Circuit.size, Dag.size_not, ih]
  | «and» c d ihc ihd => simp [ofCircuit, Circuit.size, Dag.size_and, ihc, ihd]
  | «or» c d ihc ihd => simp [ofCircuit, Circuit.size, Dag.size_or, ihc, ihd]

/-- **语义不变**：任何 `Fin n` 赋值上，DAG 求值成功且等于公式求值。 -/
theorem eval_ofCircuit {n : ℕ} (c : Circuit n) (x : Fin n → Bool) :
    (ofCircuit c).evalFin x = some (c.eval x) := by
  induction c with
  | var i =>
      simpa [ofCircuit, Dag.evalFin, Circuit.eval] using eval_var_extend i x
  | const b =>
      simpa [ofCircuit, Dag.evalFin, Circuit.eval] using eval_const_extend b x
  | «not» c ih =>
      simpa [ofCircuit, Dag.evalFin, Circuit.eval] using
        Dag.eval_not (ofCircuit c) (Dag.extend x) ih
  | «and» c d ihc ihd =>
      simpa [ofCircuit, Dag.evalFin, Circuit.eval] using
        Dag.eval_and (ofCircuit c) (ofCircuit d) (Dag.extend x) ihc ihd
  | «or» c d ihc ihd =>
      simpa [ofCircuit, Dag.evalFin, Circuit.eval] using
        Dag.eval_or (ofCircuit c) (ofCircuit d) (Dag.extend x) ihc ihd

/-- **公式小 ⇒ DAG 小**（方向唯一正确的那条）。 -/
theorem hasCircuit_to_dag {n : ℕ} {f : Natural.BoolFn n} {s : ℕ}
    (H : HasCircuitOfSize f s) : HasDagCircuitOfSize f s := by
  obtain ⟨c, hc, he⟩ := H
  refine ⟨ofCircuit c, ?_, ?_⟩
  · rw [size_ofCircuit]
    exact hc
  · intro x
    rw [eval_ofCircuit, he]

/-! ## §2 屏障的 DAG 口径

`hsizeD` 与原定理的 `hsize` 一样只是假设（论文里用来把判定器规模与优势绑定）；
真正的矛盾只来自 large + 「被排除 ⇒ 优势 = 均匀侧」。所以两条证明与原文件逐字同构。 -/

/-- **DAG 口径的自然证明屏障（全层版）**：同一层上 large + 小 **DAG** 判定器 +
有被排除的函数 + 与均匀不可区分，不可能。 -/
theorem natural_barrier_dag (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsizeD : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    {m : ℕ} (hm : n₀ ≤ m) (h : Natural.BoolFn m) (havoid : h ∉ C m)
    (hsec : |PrU C m - PrPoint h (C m)| ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  -- `hsizeD` 是论文口径的假设（判定器规模上界），矛盾本身不需要它
  have _ := hsizeD
  -- ① largeness ⇒ 均匀侧接受概率下界
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := prU_lower_of_large C hL m hm
  -- ② 具体函数落在 `C` 外 ⇒ 生成侧为 0
  have hz : PrPoint h (C m) = 0 := PrPoint_zero_of_not_mem havoid
  -- ③ 优势恰好等于均匀侧概率
  have hadv : |PrU C m - PrPoint h (C m)| = PrU C m := by
    rw [hz, sub_zero, abs_of_nonneg (PrU_nonneg C m)]
  -- ④ 与「不可区分」冲突
  rw [hadv] at hsec
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-- **DAG 口径的单层否证**：一层上 large + 小 DAG 判定器 + 有被排除的函数 +
与均匀不可区分，不可能。 -/
theorem no_single_level_natural_dag (C : Property) (c m : ℕ)
    (hlarge : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m))
    (hsizeD : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hwit : ∃ h : Natural.BoolFn m, h ∉ C m)
    (hind : ∀ h : Natural.BoolFn m, h ∉ C m → advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  have _ := hsizeD
  obtain ⟨h, hw⟩ := hwit
  exact no_single_level_natural_pointwise C hlarge h hw (hind h hw)

/-! ## §3 公理审计 -/

#print axioms PvsNP.DagBridge.size_ofCircuit
#print axioms PvsNP.DagBridge.eval_ofCircuit
#print axioms PvsNP.DagBridge.hasCircuit_to_dag
#print axioms PvsNP.DagBridge.natural_barrier_dag
#print axioms PvsNP.DagBridge.no_single_level_natural_dag

end PvsNP.DagBridge
