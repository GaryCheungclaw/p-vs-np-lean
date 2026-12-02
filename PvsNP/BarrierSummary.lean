/-
PvsNP/BarrierSummary.lean

**三道屏障总账**（P2c，2026-12-02）

把 P vs NP 的三条经典屏障在库里的**真实状态**收在一处：每条一个具名定理，
docstring 写清「证了什么 / 没证什么」，末尾附公理审计。

| 屏障 | 本文件定理 | 状态 |
|---|---|---|
| 相对化（BGS 1975） | `barrier_relativization` | **完整**：无条件 `∃ B, P^B ≠ NP^B` |
| 自然证明（RR 1997） | `barrier_natural` | **部分（定量版）**：不是「不可证明」元定理，而是「该层密度夹在 `[2^(-c·m), 1]`、补集 ≤ ε」；旧的 `False` 头条是空定理，已在 `SecureDagUnsat.lean` 证否 |
| 代数化（AW 2009） | `barrier_algebrization` | **条件式（部分）**：给定一个**代数**坍缩世界 ⇒ `P ≠ NP` 不可代数化证明；「任意坍缩世界」的无条件版是未证缺口（`alg_collapse_world_exists`，本文件不假设也不证明） |

纪律：不引新 `axiom`、无 `sorry` / `admit` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（见 §4 审计）。
-/

import PvsNP.Verifier
import PvsNP.NaturalFix
import PvsNP.AlgBarrierConditional

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Classical
open PvsNP.Natural PvsNP.DagModel

/-! ## §1 第一道：相对化（Baker–Gill–Solovay 1975）

**证完了，无条件。** 库里 `Verifier.bgs_separation`（对角化：`bgsOracle` +
测试语言 `testLang`，核心 `QueryDiag.exists_oracle_diag`）直接给出
「存在一个 oracle 世界，`P` 与 `NP` 在那里分开」。

这条的用法是取逆否：任何**相对化**的证明手段在 `bgsOracle` 下也成立，
但那里结论为假，所以这类手段推不出 `P ≠ NP`。

诚实的边界：本定理只是一个存在性分离（**一个**世界），
「相对化论证不足以解决 P vs NP」这句元语句的展开在
`RelativizationBarrier.lean`，不在本定理内。 -/

/-- **相对化屏障 · 完整形式化（无条件）**：`∃ B, P^B ≠ NP^B`。 -/
theorem barrier_relativization : ∃ B, OracleP B ≠ OracleNP B :=
  bgs_separation

/-! ## §2 第二道：自然证明（Razborov–Rudich 1997）

**只有定量版，且它本身不是「屏障」的元定理。** 库里旧口径的 26 条头条
（`NaturalBarrier.lean` / `NaturalNoGo.lean`）在 `SecureDagUnsat.lean` 里被
机检证否（`SecureAgainstSmallDag` 与见证不可共存），也就是旧结论是空定理。
`NaturalFix.lean`（commit `cdc6b17`）换成分布化口径 (S) `IndistSmallDag` 后，
把同形状前提下的结论从 `False` 改成**有模型的定量界**：

    该层密度 ∈ [2^(-c·m), 1]，且补集 ≤ (1/2)·2^(-c·m)。

`hsize` 是真被消费的（`testFn C m` 规模 ≤ `2^(c·m)` 的 DAG 测试喂进 (S)）。
`not_vacuous`（`repair_satisfiable`）给出该前提集可满足。

**没证什么**：没有证明「自然证明手段不能证明 `P ≠ NP`」这个 RR 元定理；
它证的是一个具体模型里的密度/补集界。docstring 标题不夸大。 -/

/-- **自然证明屏障 · 定量版（部分）**：在旧头条同形状的前提
（`hL` 大层 + `hsize` 小 DAG 测试 + (S) `hI` + 非空层）下，
该层密度夹在 `[2^(-c·m), 1]`、补集 ≤ `(1/2)·2^(-c·m)`。
不是 `False`，也不再是空定理。 -/
theorem barrier_natural {C : Property} {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hI : IndistSmallDag C c n₀)
    {m : ℕ} (hm : n₀ ≤ m)
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    (1 / 2 ^ (c * m) : ℚ) ≤ PrU C m ∧
      1 - PrU C m ≤ (1 / 2) * (1 / 2 ^ (c * m)) :=
  headline_dedevacuated hL hsize hI hm hne

/-- 定量版的补集形式（等价内容的另一种读法）：`C m` 的补集至多
`ε · 2^(2^m)` 个函数，`ε = (1/2)·2^(-c·m)`。 -/
theorem barrier_natural_codensity {C : Property} {c n₀ : ℕ}
    (hsize : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hI : IndistSmallDag C c n₀)
    {m : ℕ} (hm : n₀ ≤ m)
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    ((2 : ℚ) ^ (2 ^ m)) - ((Finset.univ.filter (· ∈ C m)).card : ℚ)
      ≤ (1 / 2) * (1 / 2 ^ (c * m)) * ((2 : ℚ) ^ (2 ^ m)) :=
  headline_codensity hsize hI hm hne

/-- 前提集**不空**：存在 `C, c, n₀` 使 (S) 成立（`C ≡ univ` 是模型）。
这条的用途是防「又造了一批空定理」。 -/
theorem barrier_natural_not_vacuous :
    ∃ (C : Property) (c n₀ : ℕ), IndistSmallDag C c n₀ :=
  not_vacuous

/-! ## §3 第三道：代数化（Aaronson–Wigderson 2009）

**只有条件式。** 库里能无条件拿到的是「坍缩命题本身不相对化」
（`not_relativizing_collapseStatement`，直接由 `bgs_separation` 推出），
以及下面这条主链条：

    一个**代数** oracle 世界坍缩
      ──逆否（`Algebrizing S` 的定义）──▶ 所有世界都坍缩
      ──与 `bgs_separation` 矛盾──▶ `¬ Algebrizing sepStatement`

缺口的诚实登记（`AlgBarrierConditional.lean` §8）：`Algebrizing` 的定义只把
陈述从任意世界搬到 `algOracleBit` 的**像**里，所以逆否只能作用于代数见证。
「存在坍缩世界」（`bgs_collapse`，随 `UpspaceSliceGap`）**不**足以触发屏障——
还差「该见证落在像里」这一步，即 `alg_collapse_world_exists`，**未证**。
本文件既不假设它，也不把它写成定理。 -/

/-- **代数化屏障 · 条件式（部分）**：若存在一个代数坍缩世界
（`A` 是 `algOracleBit …` 且 `P^A = NP^A`），则 `P ≠ NP` 不可代数化证明。 -/
theorem barrier_algebrization
    (hW : ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A) :
    ¬ Algebrizing sepStatement :=
  algebrization_barrier_of_alg_collapse_world hW

/-- 对偶的诚实形式：若 `P ≠ NP` 可代数化证明，则**每个**代数 oracle 处都分离
（即排除一切代数坍缩世界）。 -/
theorem barrier_algebrization_dual (hAlg : Algebrizing sepStatement) :
    ¬ ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A :=
  no_alg_collapse_of_algebrizing hAlg

/-- 账本：坍缩命题本身**不**相对化（`bgs_separation` 的见证处 `P ≠ NP`）。
这解释了为什么第三道屏障必须谈代数化而不是相对化。 -/
theorem barrier_collapse_not_relativizing :
    ¬ Relativizing (fun A : List Bool → Bool => OracleP A = OracleNP A) :=
  not_relativizing_collapseStatement

/- **缺口登记（不是定理）**：无条件的「任意坍缩世界 ⇒ 不可代数化证明」
在本库里只能作为 `Prop` 记着，未证。
`AlgBarrierConditional.lean` §8 的 `unrestricted_collapse_barrier` 就是这个形状；
此处只用注释复述，既不 `axiom` 也不 `def`，以免污染公理表或假装它是成果。 -/

/-! ## §4 公理审计

实测输出（2026-12-02，`lake env lean PvsNP/BarrierSummary.lean`，本文件全部定理）：

```
'PvsNP.barrier_relativization'           depends on axioms: [propext, choice, Quot.sound]
'PvsNP.barrier_natural'                 depends on axioms: [propext, choice, Quot.sound]
'PvsNP.barrier_natural_codensity'       depends on axioms: [propext, choice, Quot.sound]
'PvsNP.barrier_natural_not_vacuous'     depends on axioms: [propext, choice, Quot.sound]
'PvsNP.barrier_algebrization'           depends on axioms: [propext, choice, Quot.sound]
'PvsNP.barrier_algebrization_dual'      depends on axioms: [propext, choice, Quot.sound]
'PvsNP.barrier_collapse_not_relativizing' depends on axioms: [propext, choice, Quot.sound]
```

（`choice` 即 `Classical.choice`。）无 `sorryAx`，无新公理。 -/

end PvsNP
