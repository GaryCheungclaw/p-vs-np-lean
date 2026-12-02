/-
# P2d · `RelativizationBarrier.lean` 审计：相对化「元定理」到底有没有形式化

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`。

## 审计结论（对着代码逐条核过）

**没有形式化的相对化元定理。** `PvsNP/RelativizationBarrier.lean`（247 行）里
**零次**出现 `Relativizing` / `Relativizes` / `RelativizingProof` 这类名字；它的全部
定理是：4 条 `testLang` 结构事实 + `P^A = NP^A ⟺ OracleNPSlice A ⊆ P^A` +
「`SliceGapFor A` + `PSPACE ⊆ P^A` ⇒ 坍缩」及其逆否。也就是说它是
**BGS 两半的分解 + 缺口定位**，不是元定理。

四问逐条：

1. **有没有形式化的「相对化证明」概念？** 没有。库里唯一沾边的是
   `AlgStatement.lean:47` 的 `Relativizing (S : OracleStatement) : Prop := ∀ A, S A`
   —— 这是**命题族**的性质（「对所有 oracle 都成立」），不是**证明**的性质。
   没有证明对象、没有 `Relativizes : Derivation → Prop`。
2. **有没有「若存在相对化证明则对所有 oracle 成立」这条全称定理？** 没有。
   需要证明语法的桥（「相对化证明 ⇒ 命题相对化」），库里不存在，也不可能有：
   本库不形式化证明演算。
3. **有没有「所以不存在相对化证明」的逆否结论？** 没有。`RelativizationBarrier.lean`
   里唯一的逆否是 `not_sliceGapFor_codeOracle2_of_no_collapse`，对象是
   `SliceGapFor`（一条具体的机器存在性假设），不是证明手段。
4. **是不是只是重述 `bgs_separation`？** 基本是。`BarrierSummary.barrier_relativization`
   的证明体就是 `bgs_separation`；`RelativizationBarrier.lean` 补的是
   「另一半（`∃A, P^A = NP^A`）只差 `SliceGapFor codeOracle2`」的定位，仍是同一层次
   的存在性陈述，不含任何关于「证明能证什么」的量化。

## 库里真实存在、且只到命题层的东西

* `Relativizing S := ∀ A, S A`（`AlgStatement.lean:47`）
* `not_relativizing_collapseStatement : ¬ Relativizing (fun A => P^A = NP^A)`
  （`AlgBarrierConditional.lean:274`）—— 三行，直接由 `bgs_separation` 得。
  这条是 `bgs_separation` 的**改写**：`¬∀A` 就是 `∃A, ¬`。

下面把这件事钉成显式等价，并给出「命题层能说的最强结论」。
**注意强度**：这是 `bgs_separation` 的逻辑改写，不是新数学，也不是元定理。
-/

import PvsNP.AlgStatement
import PvsNP.Verifier

namespace PvsNP

/-- 坍缩命题族：`P^A = NP^A` 作为一个 `OracleStatement`。 -/
def collapseFamily : OracleStatement := fun A => OracleP A = OracleNP A

/-- `Relativizing` 的定义即应用：相对化的命题在每个世界都成立。 -/
theorem relativizing_apply {S : OracleStatement} (h : Relativizing S)
    (A : List Bool → Bool) : S A :=
  h A

/-- 通用拆解（纯逻辑，无数学内容）：不相对化 ⟺ 存在反例世界。 -/
theorem not_relativizing_iff_exists_counterexample (S : OracleStatement) :
    ¬ Relativizing S ↔ ∃ A : List Bool → Bool, ¬ S A := by
  constructor
  · intro h
    by_contra hc
    apply h
    intro A
    by_contra hSA
    exact hc ⟨A, hSA⟩
  · rintro ⟨A, hA⟩ h
    exact hA (h A)

/-- **屏障的显式形式**：`¬ Relativizing collapseFamily ⟺ ∃ B, P^B ≠ NP^B`。
左→右是纯逻辑；右→左就是 `bgs_separation`。⇒ 所谓「相对化屏障」在库里
**恰好等于** `bgs_separation`，没有多出任何关于证明的内容。 -/
theorem collapseFamily_not_relativizing_iff :
    ¬ Relativizing collapseFamily ↔ ∃ B : List Bool → Bool, OracleP B ≠ OracleNP B := by
  classical
  simp [Relativizing, collapseFamily]

/-- 同一件事的肯定形式（= `AlgBarrierConditional.not_relativizing_collapseStatement`，
此处用本地 `collapseFamily` 再写一遍，只为让本文件自洽；**不是新内容**）。 -/
theorem collapseFamily_not_relativizing : ¬ Relativizing collapseFamily :=
  collapseFamily_not_relativizing_iff.2 bgs_separation

/-- **命题层能说的最强「无相对化证明」**：任何相对化的命题族都不可能
就是坍缩命题族。这是 `bgs_separation` 的逆否读法，只在命题层成立——
它**不**说「相对化的证明推不出坍缩」，因为「相对化的证明」在库里没有定义。 -/
theorem relativizing_ne_collapseFamily {S : OracleStatement} (hS : Relativizing S) :
    S ≠ collapseFamily := by
  intro h
  exact collapseFamily_not_relativizing (h ▸ hS)

/-! ## 要真的证元定理，还缺什么（诚实清单）

1. 一个**证明/推导对象**的类型（语法层），本库没有；
2. 一个谓词 `Relativizes : Derivation → Prop`（「把 oracle 当黑盒」），没有；
3. 桥引理 `Relativizes d → Relativizing (conclusion d)`，没有，且它本身
   是关于证明变换的元定理，需要证明演算才可能形式化。

⇒ 缺的是 1–3，不是「再补几条引理」。在现有库的语义层（类 + oracle 世界）里，
第 3 条不可能被陈述，更不可能被证明。
-/

#print axioms PvsNP.relativizing_apply
#print axioms PvsNP.not_relativizing_iff_exists_counterexample
#print axioms PvsNP.collapseFamily_not_relativizing_iff
#print axioms PvsNP.collapseFamily_not_relativizing
#print axioms PvsNP.relativizing_ne_collapseFamily

end PvsNP
