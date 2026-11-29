import PvsNP.FinalStatement

/-!
# T30 · `InitToHomeAtBridge` 的判决：它不是「未证的桥」，它是**假命题**

## 0. 一句话

`InitToHomeAtBridge j := ComplementDeciderInit j → ResidualMachine j`。
前件 `ComplementDeciderInit j` 对**每个** `j` 都有定理（`complementDeciderInit_all`），
后件在 `jWalk` 上已被 T26 证否（`residualMachine_jWalk_false`）。于是

```
¬ InitToHomeAtBridge PvsNP.PrefixGap.jWalk
```

**这是定理，不是猜想。** 桥的否定可证，桥本身不可能被证（否则矛盾）。

## 1. 为什么（而不是「难证」）

| 事实 | 出处 |
|---|---|
| `ComplementDeciderInit j` 对 `∀ j` 成立 | `UniversalSim.complementDeciderInit_all` |
| `FlipAccept B j` ⇒ `OtmAccept j` 非空前缀封闭 | `SyncLemma.flipAccept_otmAccept_prefix_closed` |
| `jWalk` 的 `OtmAccept` 有前缀缺口（`[true]` ⊂ `[true,true]`）| `PrefixGap.OtmAccept_not_prefix_closed_ne` |
| ⇒ 任何 `B` 都不满足 `FlipAccept B jWalk` | `PrefixGap.flipAccept_needs_prefix_gap` |
| ⇒ `¬ ResidualMachine jWalk` | `FinalStatement.residualMachine_jWalk_false` |

把最后一行与第一行接起来，桥即倒。

## 2. 放宽出口没有换来任何东西（逐点等价）

因为前件恒真，`InitToHomeAtBridge j` 与 `ResidualMachine j` **同真假**：

* `bridge_iff_residual`：`InitToHomeAtBridge j ↔ ResidualMachine j`。

所以 T27 的「把出口从 `homeAt` 放宽到 `init` 形状」这条路**不产生新义务也不减轻旧义务**：
`init` 形状那一条是免费的定理，它并不能被「升级」成 `homeAt` 形状 —— 两者的差别是
**语义的严格强弱**（`FlipAccept` 强加前缀封闭，`init` 形状不强加），不是表示层技巧。

## 3. 一般判决：前缀缺口 ⇒ 桥假

`bridge_false_of_prefix_gap`：只要 `OtmAccept j` 在某个非空前缀处有缺口，桥在 `j` 上就假。

## 4. 不是空话：桥在另一端为真

`bridge_jReject`：`jReject`（`OtmAccept` 恒假）上桥为真。故「桥假」不是全域现象，
而是**恰好**被前缀缺口刻画（至少：缺口 ⇒ 假，恒假目标 ⇒ 真）。

判据：零 sorry/admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace InitToHome

open TM
open PvsNP.FinalStatement
open PvsNP.SelfRefSem (OtmAccept)
open PvsNP.HFlipReal (FlipAccept)

/-! ## 5. 核心：桥 ≡ 剩余义务（前件恒真） -/

/-- **`bridge_iff_residual`**：`InitToHomeAtBridge j` 与 `ResidualMachine j` 逐点等价。
「⇐」是定义展开（前件被丢弃）；「⇒」把前件实例化到 `complementDeciderInit_all j`。
含义：**放宽出口这件事本身不构成任何缺口，也不提供任何帮助**。 -/
theorem bridge_iff_residual (j : ℕ) :
    InitToHomeAtBridge j ↔ ResidualMachine j := by
  constructor
  · intro h
    exact h (PvsNP.UniversalSim.complementDeciderInit_all j)
  · intro h _
    exact h

/-- **判决（本棒主结论）**：桥在 `jWalk` 上**假**。
证明只用两件已证事实：前件在该点真、后件在该点假。 -/
theorem bridge_jWalk_false : ¬ InitToHomeAtBridge PvsNP.PrefixGap.jWalk := by
  intro h
  exact PvsNP.FinalStatement.residualMachine_jWalk_false ((bridge_iff_residual _).1 h)

/-- 存在性写法：桥**可反驳** —— 它不可能成为一条定理。 -/
theorem bridge_refutable : ∃ j : ℕ, ¬ InitToHomeAtBridge j :=
  ⟨PvsNP.PrefixGap.jWalk, bridge_jWalk_false⟩

/-! ## 6. 一般形式：前缀缺口 ⇒ 桥假 -/

/-- **`bridge_false_of_prefix_gap`**：目标 `OtmAccept j` 在非空前缀处有缺口 ⇒ 桥假。
（`FlipAccept` 强加前缀封闭，缺口处不可能有解；前件又恒真，桥必倒。） -/
theorem bridge_false_of_prefix_gap {j : ℕ}
    (hgap : ∃ (s extra : List Bool), s ≠ [] ∧ OtmAccept j (s ++ extra) ∧ ¬ OtmAccept j s) :
    ¬ InitToHomeAtBridge j := by
  intro h
  exact PvsNP.FinalStatement.residual_unsat_of_gap hgap ((bridge_iff_residual j).1 h)

/-- 精确点名的版本：`jWalk`（T26 的显式缺口语料）。 -/
theorem bridge_false_of_gap_jWalk :
    ¬ InitToHomeAtBridge PvsNP.PrefixGap.jWalk :=
  bridge_false_of_prefix_gap
    ⟨[true], [true], by simp, by simpa using PvsNP.PrefixGap.otmAccept_double,
      PvsNP.PrefixGap.not_otmAccept_single⟩

/-! ## 7. 严格性强弱：同一目标上 `init` 形状有解、`homeAt` 形状无解 -/

/-- **`strictness_jWalk`**：`jWalk` 上
(a) 存在 `init` 形状的补判定器（`∀ j` 的免费定理）；
(b) 但**任何**机器 `B` 都不满足 `homeAt` 形状的 `FlipAccept`。
这就是「桥假」的机械层根据：不是找不到机器，而是 `homeAt` 形状在该目标上是空规格。 -/
theorem strictness_jWalk :
    PvsNP.UniversalSim.ComplementDeciderInit PvsNP.PrefixGap.jWalk ∧
      (∀ (Qb : Type) (_ : DecidableEq Qb) (B : TM Qb (Option Bool)),
        ¬ FlipAccept B PvsNP.PrefixGap.jWalk) :=
  ⟨PvsNP.UniversalSim.complementDeciderInit_all _,
   fun Qb inst B => @PvsNP.PrefixGap.flipAccept_needs_prefix_gap Qb inst B⟩

/-! ## 8. 非空话：桥在另一端为真 -/

/-- **`bridge_jReject`**：`jReject`（`OtmAccept` 恒假）上桥成立（恒接受机）。
所以「桥假」不覆盖全部 `j`，判决不是平凡的全局否定。 -/
theorem bridge_jReject : InitToHomeAtBridge PvsNP.FlipAcceptSat.jReject :=
  (bridge_iff_residual _).2
    (PvsNP.FinalStatement.residualMachine_of_no_otm
      (j := PvsNP.FlipAcceptSat.jReject) PvsNP.FlipAcceptSat.not_otmAccept_jReject)

/-- 合成：桥**既不恒真也不恒假**，其真假完全等同于 `ResidualMachine`。 -/
theorem bridge_nontrivial :
    (∃ j : ℕ, InitToHomeAtBridge j) ∧ (∃ j : ℕ, ¬ InitToHomeAtBridge j) :=
  ⟨⟨PvsNP.FlipAcceptSat.jReject, bridge_jReject⟩,
    ⟨PvsNP.PrefixGap.jWalk, bridge_jWalk_false⟩⟩

end InitToHome
end PvsNP

/-! ## 9. 公理审计 -/

#print axioms PvsNP.InitToHome.bridge_iff_residual
#print axioms PvsNP.InitToHome.bridge_jWalk_false
#print axioms PvsNP.InitToHome.bridge_refutable
#print axioms PvsNP.InitToHome.bridge_false_of_prefix_gap
#print axioms PvsNP.InitToHome.bridge_false_of_gap_jWalk
#print axioms PvsNP.InitToHome.strictness_jWalk
#print axioms PvsNP.InitToHome.bridge_jReject
#print axioms PvsNP.InitToHome.bridge_nontrivial
