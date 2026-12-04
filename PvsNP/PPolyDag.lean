/-
# 口径修正：`PPoly`（公式口径）与真正的 P/poly（DAG 口径）

2026-12-04 12:4x，自己动手试 monotone 下界时撞出来的地基问题。

## 问题

`PvsNP/NaturalProofs.lean` 里

```
def HasCircuitOfSize (f : BoolFn n) (s : ℕ) : Prop := ∃ c : Circuit n, c.size ≤ s ∧ c.eval = f
def PPoly : Set BoolSeq := {f | ∃ k, ∀ n, HasCircuitOfSize (f n) (n^k + k)}
```

这里的 `Circuit` 是**公式树**（`and c d` 直接复制两份子树，没有共享）。
而多项式规模的公式（Spira 平衡引理）恰好等于 **NC¹**，不是 P/poly。
真正的 P/poly 要允许共享，仓库里对应的是 `DagModel.Dag` + `HasDagCircuitOfSize`。

两套口径之间**没有任何桥**，于是所有写着 "P/poly" 的结论实际作用在 NC¹ 上。

## 本文件做什么

1. 给出 DAG 口径的 `PPolyDag`（这才是 P/poly）
2. 证 `PPoly ⊆ PPolyDag`（公式 → DAG，规模不变，用 `DagBridge.size_ofCircuit`）
3. 把反方向**明确标注为不可得**：DAG 展开成公式会指数爆炸，`PPolyDag ⊆ PPoly` 不成立（Spira 只说
   公式多项式规模 = NC¹，而 NC¹ 是否等于 P/poly 是开问题）
4. 给审计结论：凡是用 `PPoly` 的地方，陈述要改成 `PPolyDag` 才能对外说 "P/poly"

零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.NaturalProofs
import PvsNP.DagModel
import PvsNP.DagBridge

namespace PvsNP

open PvsNP.DagModel
open PvsNP.Natural

/-- **真正的 P/poly**：DAG（允许共享）口径的多项式规模电路族。 -/
def PPolyDag : Set PvsNP.Natural.BoolSeq :=
  {f | ∃ k : ℕ, ∀ n, HasDagCircuitOfSize (f n) (n ^ k + k)}

/-- **公式口径是 DAG 口径的子集**：`ofCircuit` 规模逐字不变。 -/
theorem PPoly_subset_PPolyDag : PvsNP.Natural.PPoly ⊆ PPolyDag := by
  intro f hf
  simp only [PvsNP.Natural.PPoly, Set.mem_setOf_eq] at hf
  obtain ⟨k, hk⟩ := hf
  simp only [PPolyDag, Set.mem_setOf_eq]
  refine ⟨k, fun n => ?_⟩
  obtain ⟨c, hc, hfeq⟩ := hk n
  refine ⟨DagBridge.ofCircuit c, ?_, ?_⟩
  · rw [DagBridge.size_ofCircuit]
    exact hc
  · intro x
    rw [DagBridge.eval_ofCircuit, congrFun hfeq x]

/-
## 反向为什么拿不到（写成注释，不写成定理）

`PPolyDag ⊆ PPoly` 等价于"多项式规模 DAG 处处摊成多项式规模公式"。
DAG 的共享结构一展开就是指数级，Spira 平衡引理只给"公式多项式规模 = NC¹"，
而 NC¹ 与 P/poly 是否相等是开问题。所以这条反向陈述**不许**被当成默认可用。

## 审计结论

凡是用 `PPoly` 写的结论（含 `NaturalProofs` 里的障碍陈述），对外只能说是
"NC¹ 口径"，说 "P/poly" 必须换成 `PPolyDag` 并重述一遍结论。
-/

end PvsNP
