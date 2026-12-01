/-
# S2-N129 · `evalDbl` 与 `dblB` 逐点一致（第三个双胞胎收口）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 一句话

仓里有两台**可执行的布尔判定器**在判同一件事（「第 k 层 `DblBdd`」）：

| 来源 | 定义 | 已证 |
|---|---|---|
| `DblLoop.dblB` | k=0 `decide (u=v) || decide (v∈adj u)`；k+1 `any` | `dblB_true_iff` |
| `DblEval.evalDbl` | k=0 `decide (u=v ∨ v∈adj u)`；k+1 `any` | `evalDbl_true_iff_DblBdd` |

N126 §11.3 登记了「两者未在同文件内对接」。本文件补上：**逐点恒等**
`evalDbl adj n k u v = dblB adj n k u v`（不是 `↔`，是 `Bool` 相等）。

## 1. `k = 0` 逐字比对（交接卡 §4 要求）

- `dblB adj n 0 u v`  = `decide (u = v) || decide (v ∈ adj u)`
- `evalDbl adj n 0 u v` = `decide (u = v ∨ v ∈ adj u)`

**实质一致**：两边都有「`u = v` 空游走」这一支，也都有「`v` 是邻居」这一支。
差别只在包装方式——`Bool.or` 两个 `decide` 合成一个 `decide (∨)`。
由 `Bool.or_eq_true` + `decide_eq_true_iff` 逐支可证（§2 的 `k = 0` 分支）。
**没有 bug**，也没有少支。

`k + 1` 两边结构完全一样：同一个 `List.range n`、同一个 `&&`，
递归调用换成 `IH` 即闭合。因此主定理直接对 `k` 归纳。

## 2. 与已落盘文件的关系（只 import，不改）

- `PvsNP/DblEval.lean`（N126）：`evalDbl`、`evalDbl_zero`、`evalDbl_succ`、
  `evalDbl_true_iff_DblBdd`、`evalDbl_correct`。
- `PvsNP/DblLoop.lean`（N122）：`dblB`、`dblB_true_iff`、`dblT_iff_dblBdd`、
  `decidableDblT`。
- `PvsNP/SavitchCore.lean`：`DblBdd`、`DblT`（经上面两个文件转手）。
-/

import PvsNP.DblEval
import PvsNP.DblLoop
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 两边的展开式

`evalDbl` 的两条已在 `DblEval` 里以 `@[simp]` 给出；这里补 `dblB` 同形状的两条。 -/

/-- `dblB` 在 `k = 0` 的展开式（走方程引理 `dblB.eq_1`；`dblB` 由
`Nat.brecOn` 编译，`rfl` 不闭合，必须显式展开）。 -/
theorem dblB_zero (adj : ℕ → List ℕ) (n u v : ℕ) :
    dblB adj n 0 u v = (decide (u = v) || decide (v ∈ adj u)) :=
  dblB.eq_1 adj n u v

/-- `dblB` 在 `k + 1` 的展开式（方程引理 `dblB.eq_2`）。 -/
theorem dblB_succ (adj : ℕ → List ℕ) (n k u v : ℕ) :
    dblB adj n (k + 1) u v =
      (List.range n).any (fun w => dblB adj n k u w && dblB adj n k w v) :=
  dblB.eq_2 adj n u v k

/-- **`decide` 分配 `∨`**：`decide (p ∨ q) = (decide p || decide q)`。
这就是两个判定器 `k = 0` 分支唯一的包装差别。 -/
theorem decide_or_eq (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! ## §2 主定理：逐点 `Bool` 相等

对 `k` 归纳。`k + 1` 用 `List.any_congr` 把两个 `any` 的谓词逐点用 `IH` 对齐。 -/

/-- **逐点一致**：两个判定器是同一个 `Bool` 函数。 -/
theorem evalDbl_eq_dblB (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u v : ℕ), evalDbl adj n k u v = dblB adj n k u v
  | 0, u, v => by
      rw [evalDbl_zero, dblB_zero, decide_or_eq]
  | k + 1, u, v => by
      rw [evalDbl_succ, dblB_succ]
      exact List.any_congr rfl (fun w => by
        rw [evalDbl_eq_dblB adj n k u w, evalDbl_eq_dblB adj n k w v])

/-- 对称形式（习惯写法）。 -/
theorem dblB_eq_evalDbl (adj : ℕ → List ℕ) (n k u v : ℕ) :
    dblB adj n k u v = evalDbl adj n k u v :=
  (evalDbl_eq_dblB adj n k u v).symm

/-! ## §3 接回 `DblBdd`（两条 `true_iff` 现在自动是同一句）

`evalDbl = true ↔ DblBdd` 与 `dblB = true ↔ DblBdd` 原先各证一遍，
有了 §2 只需一条推另一条。 -/

/-- **`evalDbl` 的真值刻画**（走桥从 `dblB_true_iff` 得，而非重证）。 -/
theorem evalDbl_iff_dblBdd (adj : ℕ → List ℕ) (n k u v : ℕ) :
    evalDbl adj n k u v = true ↔ DblBdd adj n k u v := by
  rw [evalDbl_eq_dblB]
  exact dblB_true_iff adj n k u v

/-- **两者同真同假**（`true` 层面的等价，一行）。 -/
theorem evalDbl_eq_true_iff_dblB_eq_true (adj : ℕ → List ℕ) (n k u v : ℕ) :
    evalDbl adj n k u v = true ↔ dblB adj n k u v = true := by
  rw [evalDbl_eq_dblB]

/-! ## §4 带顶点界时接回 `DblT`（两个方向都走桥）

`hbound` + `hu : u < n` 是 N126 §5 说清的真前提（`n = 0` 或 `u ≥ n` 时装不下中点）。 -/

/-- **`dblB` 判 `DblT`**：桥 + `dblT_iff_dblBdd`。 -/
theorem dblB_iff_dblT_of_bound (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n) (v : ℕ) :
    dblB adj n k u v = true ↔ DblT adj k u v := by
  rw [← evalDbl_eq_dblB]
  exact evalDbl_correct adj hbound k hu v

/-- **`evalDbl` 判 `DblT`**（`evalDbl_correct` 的原样转述，命名对齐）。 -/
theorem evalDbl_iff_dblT_of_bound (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n) (v : ℕ) :
    evalDbl adj n k u v = true ↔ DblT adj k u v :=
  evalDbl_correct adj hbound k hu v

/-- **接回 `DblT` 的可判定版**：`evalDbl` 的输出就是
`@decide (DblT …) (decidableDblT …)` 的 `true` 判定（两边同真）。 -/
theorem evalDbl_eq_true_iff_decide_dblT (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) (k : ℕ) {u : ℕ} (hu : u < n) (v : ℕ) :
    evalDbl adj n k u v = true ↔
      @decide (DblT adj k u v) (decidableDblT adj hbound k hu v) = true := by
  constructor
  · intro h1
    exact @decide_eq_true (DblT adj k u v) (decidableDblT adj hbound k hu v)
      ((evalDbl_correct adj hbound k hu v).1 h1)
  · intro h2
    exact (evalDbl_correct adj hbound k hu v).2
      (@of_decide_eq_true (DblT adj k u v) (decidableDblT adj hbound k hu v) h2)

/-! ## §5 边界自检（钉住 `k = 0` 那一支与空图） -/

private def adjEmpty : ℕ → List ℕ := fun _ => []

-- `k = 0`：空游走。两边都真（这条正是交接卡 §4 担心的「少支」检查）。
example (adj : ℕ → List ℕ) (n u : ℕ) :
    evalDbl adj n 0 u u = dblB adj n 0 u u :=
  evalDbl_eq_dblB adj n 0 u u

example (adj : ℕ → List ℕ) (n u : ℕ) : dblB adj n 0 u u = true := by
  rw [dblB_zero]; simp

-- `k = 0`：不相邻且非空游走，两边都假（有限版没有中点）。
example : evalDbl adjEmpty 3 0 1 2 = dblB adjEmpty 3 0 1 2 := by
  rw [evalDbl_eq_dblB]

-- `n = 0`、`k ≥ 1`：两边都 `false`（没有候选中点）。
example : evalDbl adjEmpty 0 1 0 0 = dblB adjEmpty 0 1 0 0 :=
  evalDbl_eq_dblB adjEmpty 0 1 0 0

-- 具体小图：`0 → 1 → 2` 在第 1 层，两边逐点相同（`decide` 可直接跑）。
example : evalDbl (fun a => if a = 0 then [1] else if a = 1 then [2] else [])
      3 1 0 2 = dblB (fun a => if a = 0 then [1] else if a = 1 then [2] else [])
      3 1 0 2 :=
  evalDbl_eq_dblB _ 3 1 0 2

-- 桥的用法：`dblB` 的真值直接从 `evalDbl` 的结论搬过来。
example : dblB (fun a => if a = 0 then [1] else if a = 1 then [2] else [])
    3 1 0 2 = true := by
  rw [← evalDbl_eq_dblB]
  decide

/-! ## §6 公理自检 -/

#print axioms dblB_zero
#print axioms dblB_succ
#print axioms decide_or_eq
#print axioms evalDbl_eq_dblB
#print axioms dblB_eq_evalDbl
#print axioms evalDbl_iff_dblBdd
#print axioms evalDbl_eq_true_iff_dblB_eq_true
#print axioms dblB_iff_dblT_of_bound
#print axioms evalDbl_iff_dblT_of_bound
#print axioms evalDbl_eq_true_iff_decide_dblT

end PvsNP
