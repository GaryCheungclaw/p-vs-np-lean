/-
  PvsNP/AlgAskedVsSoft.lean

  问题（S2-N62）：`AlgebrizingOnAlgAsked M t c S → Algebrizing S` 成立吗？
  已知反方向：`Algebrizing → AlgebrizingOnAlgAsked`
  （`AlgAW.algebrizing_implies_algebrizingOnAlgAsked`）。

  本文件给出 **结果 A（反例）**：反方向**不成立**。所以强版
  `AlgebrizingOnAlgAsked` 严格弱于软版 `Algebrizing`；
  再配上 `AlgAW` 已证的「与 Sharp 互不蕴含」，它确实是一个
  落在 Sharp 与软版之间的独立概念。

  反例：`S := (· = topOracle)`（`topOracle` 恒 `true`），机器取 `t = 0`
  （`asked = []`）：
  * `AlgebrizingOnAlgAsked M 0 c S` 成立：前提 `S (alg f)` 恒假
    （`algOracleBit_ne_top`：代数 oracle 在空串上答 `false`，不可能是 `⊤`），
    前提空，结论随便；
  * `Algebrizing S` 不成立：`S topOracle` 真，但任何代数 oracle 都不是 `⊤`，
    软版却要求「任一处真 ⇒ 所有代数 oracle 处真」。

  这是 `AlgAW` 关系 1 同一族的反例。`t = 0` 已足够，不需要 `t = 1`：
  `t = 0` 时 `asked = []`，Asked 的量化退化成「只准在两份代数 oracle 之间看」
  （`algebrizingOnAlgAsked_zero_iff`：它等价于「`S` 在代数 oracle 上恒常」）。
  于是失败软版的 `S` 必然真在某个非代数 `A` 上、假在所有代数 oracle 上——
  这就是 `t = 0` 下反例的**唯一形状**（本文件把它证成了一条 `iff`）。
  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgAW

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-- 反例用的命题族：只有恒 `true` 的 oracle 使 `S` 成立。 -/
def topEqStatement : OracleStatement := fun O => O = topOracle

/-- `t = 0` 时 `asked = []`，Asked 的「点一致」前提全空，
    于是它**等价于**「`S` 在代数 oracle 上恒常」。这条把反例的机制讲透，
    也说明 `t = 0` 下失败软版的 `S` 只能是「真在非代数点、假在所有代数 oracle 上」。 -/
theorem algebrizingOnAlgAsked_zero_iff {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (c : OCfg Q Γ) (S : OracleStatement) :
    AlgebrizingOnAlgAsked M 0 c S ↔
      ∀ (p nbits m : ℕ) [Fact p.Prime], 0 < nbits →
        ∀ f g : (Fin m → Bool) → Bool,
          S (algOracleBit p nbits m f) → S (algOracleBit p nbits m g) := by
  constructor
  · intro h p nbits m hp hnb f g hS
    exact h p nbits m hnb f g
      (fun w hw => absurd hw (by simp [asked_unfold_zero M c])) hS
  · intro h p nbits m hp hnb f g _ hS
    exact h p nbits m hnb f g hS

/-- `topEqStatement` 满足强版（`t = 0`）。`asked = []`，前提 `S (alg f)` 恒假。 -/
theorem topEqStatement_algebrizingOnAlgAsked {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (c : OCfg Q Γ) :
    AlgebrizingOnAlgAsked M 0 c topEqStatement := by
  intro p nbits m _ hnb f g _ hS
  exact absurd hS (algOracleBit_ne_top p nbits m hnb f)

/-- `topEqStatement` 不满足软版：`⊤` 处真，代数 oracle 处假。 -/
theorem topEqStatement_not_algebrizing : ¬ Algebrizing topEqStatement := by
  intro h
  have hS : topEqStatement topOracle := rfl
  have hconcl : topEqStatement (algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => true)) :=
    h topOracle 2 1 0 (fun _ : Fin 0 → Bool => true) hS
  exact algOracleBit_ne_top 2 1 0 (by norm_num) _ hconcl

/-- **结果 A**：强版不蕴含软版。 -/
theorem asked_not_imply_algebrizing {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (c : OCfg Q Γ) :
    ∃ S : OracleStatement, AlgebrizingOnAlgAsked M 0 c S ∧ ¬ Algebrizing S :=
  ⟨topEqStatement, topEqStatement_algebrizingOnAlgAsked M c, topEqStatement_not_algebrizing⟩

/-- 合起来：强版**严格**弱于软版（另一半来自 `AlgAW`）。 -/
theorem asked_strictly_weaker_than_algebrizing {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (c : OCfg Q Γ) :
    (∀ S, Algebrizing S → AlgebrizingOnAlgAsked M 0 c S) ∧
      ∃ S, AlgebrizingOnAlgAsked M 0 c S ∧ ¬ Algebrizing S :=
  ⟨fun _ h => algebrizing_implies_algebrizingOnAlgAsked h M 0 c,
    asked_not_imply_algebrizing M c⟩

#print axioms asked_not_imply_algebrizing
#print axioms asked_strictly_weaker_than_algebrizing

end PvsNP
