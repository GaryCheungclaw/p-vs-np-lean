/-
  PvsNP/Regression.lean —— 签名护栏（S2-N58）

  ## 用途

  这个文件**不是证明**，也不产生任何新数学内容。它是一道机器护栏：
  把 12 条对外头条定理的**完整签名**用 `example` 原样重述一遍，
  右侧直接引用真定理。任何人改了头条的显式参数、假设形状或结论，
  这里的 `example` 就编不过 —— 不依赖人读代码发现回归。

  本文件硬规则：
  * 只有 `example`，没有 `theorem` / `def` / `axiom`。
  * 零 `sorry`、零 `admit`。
  * 类型照抄上游 `#check`（`pp.fullNames`）的输出；显式参数与结论一个字不改，
    隐式参数可留 `_`（目前 12 条都不需要弱化）。

  ## 更新规则（重要）

  以后任何人改了下列任一条头条的签名，**必须同步改本文件对应的 `example`**，
  并在 commit message 里写明「为什么改签名」（哪条、从什么改成什么、下游谁受影响）。
  只改上游不改这里 = CI/本地 gate 编不过，这是故意的。

  钉住的 12 条（`[强]` = 整条签名完整钉住；`[弱]` = 只钉结论/部分）：
   1. PvsNP.BridgeClosed.polyTimeBridge_closed                    [强]
   2. PvsNP.BridgeClosed.polyTimeBridge_closed_exists             [强]
   3. PvsNP.BridgeClosed.no_natural_property_dag_closed           [强]
   4. PvsNP.Natural.no_natural_property_dag_closed_ge1            [强]
   5. PvsNP.BarrierFinal.no_natural_property_dag_closed_final     [强]
   6. PvsNP.BarrierFinal.natural_barrier_secure_dag_layer_weak    [强]
   7. PvsNP.BridgeOpen.weakDecidesInTime_of_decidesInTime         [强]
   8. PvsNP.algOracle_congruent_clean                             [强]
   9. PvsNP.otm_congruent                                         [强]
  10. PvsNP.P_subset_AlgP                                         [强]
  11. PvsNP.sharp_not_imply_weak                                  [强]
  12. PvsNP.mulExt_unique                                         [强]
-/
import PvsNP.BridgeClosed
import PvsNP.NaturalNoPatch
import PvsNP.BarrierFinal
import PvsNP.BarrierInf
import PvsNP.BarrierMenu
import PvsNP.BarrierBoth
import PvsNP.AlgClean
import PvsNP.AlgContainsP
import PvsNP.AlgSharpCounter
import PvsNP.AlgAskedVsSoft
import PvsNP.AlgMachineSep2
import PvsNP.RelativizationBarrier
import PvsNP.AlgModel
import PvsNP.OracleMono

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.Regression

/-! ## 1–2 桥（BridgeClosed） -/

example : ∀ (C : PvsNP.Natural.Property) (L : PvsNP.Language) (k m : ℕ)
    (M : PvsNP.TM (Fin k) (Fin m)) (p : Polynomial ℕ)
    (hdec : PvsNP.DecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), PvsNP.Natural.truthTable f ∈ L ↔ f ∈ C n)
    (K : ℕ)
    (hK : ∀ n, 20000 * (((p.eval (2 ^ n) + 1) * (k + 1) * (m + 1)) ^ 5)
        * (p.eval (2 ^ n) + 1) ≤ (2 ^ n) ^ K + K),
    PvsNP.Natural.PolyTimeBridge C K :=
  PvsNP.BridgeClosed.polyTimeBridge_closed

example : ∀ (C : PvsNP.Natural.Property) (L : PvsNP.Language) (k m : ℕ)
    (M : PvsNP.TM (Fin k) (Fin m)) (p : Polynomial ℕ)
    (hdec : PvsNP.DecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), PvsNP.Natural.truthTable f ∈ L ↔ f ∈ C n),
    ∃ K : ℕ, PvsNP.Natural.PolyTimeBridge C K :=
  PvsNP.BridgeClosed.polyTimeBridge_closed_exists

/-! ## 3–6 屏障四条（BridgeClosed / NaturalNoPatch / BarrierFinal） -/

example : ∀ (C : PvsNP.Natural.Property) (hNat : PvsNP.Natural.NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, PvsNP.Natural.SecureAgainstSmallDag C c 0)
    (F : PvsNP.Natural.BoolSeq) (hF : F ∈ PvsNP.Natural.PPoly), False :=
  PvsNP.BridgeClosed.no_natural_property_dag_closed

example : ∀ (C : PvsNP.Natural.Property) (hNat : PvsNP.Natural.NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, PvsNP.Natural.SecureAgainstSmallDag C c 1)
    (F : PvsNP.Natural.BoolSeq) (hF : F ∈ PvsNP.Natural.PPoly), False :=
  PvsNP.Natural.no_natural_property_dag_closed_ge1

example : ∀ (C : PvsNP.Natural.Property) (hNat : PvsNP.BridgeOpen.NaturalAgainstPPolyWeak C)
    (hsec : ∀ c : ℕ, PvsNP.Natural.SecureAgainstSmallDag C c 1)
    (F : PvsNP.Natural.BoolSeq) (hF : F ∈ PvsNP.Natural.PPoly), False :=
  PvsNP.BarrierFinal.no_natural_property_dag_closed_final

example : ∀ (C : PvsNP.Natural.Property) (K : ℕ)
    (hL : PvsNP.Natural.Large C) (hU : PvsNP.Natural.UsefulAgainstPPoly C)
    (hbridge : PvsNP.Natural.PolyTimeBridge C K)
    (hsec : ∀ c : ℕ, PvsNP.Natural.SecureAgainstSmallDag C c 1)
    (F : PvsNP.Natural.BoolSeq) (hF : F ∈ PvsNP.Natural.PPoly), False :=
  PvsNP.BarrierFinal.natural_barrier_secure_dag_layer_weak

/-! ## 7 弱判定 ⇒ 强判定（BridgeWeak 里的 `BridgeOpen` 命名空间） -/

example : ∀ {Q Γ : Type} [DecidableEq Q] (M : PvsNP.TM Q Γ) (L : PvsNP.Language)
    (T : ℕ → ℕ), PvsNP.DecidesInTime M L T →
    PvsNP.BridgeOpen.WeakDecidesInTime M L T :=
  PvsNP.BridgeOpen.weakDecidesInTime_of_decidesInTime

/-! ## 8–9 代数 oracle 一致性（AlgClean / OracleMono） -/

example : ∀ {m : ℕ} (p nbits : ℕ) [Fact p.Prime]
    (f g : (Fin m → Bool) → Bool) {Q Γ : Type} [DecidableEq Q]
    (M : PvsNP.OTM Q Γ) (t : ℕ) (c : PvsNP.OCfg Q Γ),
    (∀ w ∈ (M.unfold t c).asked (PvsNP.algOracleBit p nbits m f),
        PvsNP.algOracleBit p nbits m f w = PvsNP.algOracleBit p nbits m g w) →
    M.orun (PvsNP.algOracleBit p nbits m f) t c
      = M.orun (PvsNP.algOracleBit p nbits m g) t c :=
  PvsNP.algOracle_congruent_clean

example : ∀ {Q Γ : Type} [DecidableEq Q] (M : PvsNP.OTM Q Γ) (A B : List Bool → Bool)
    (t : ℕ) (c : PvsNP.OCfg Q Γ),
    (∀ y ∈ (M.unfold t c).asked A, A y = B y) → M.orun A t c = M.orun B t c :=
  PvsNP.otm_congruent

/-! ## 10–11 代数化世界（AlgContainsP / AlgSharpCounter） -/

example : ∀ (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool),
    PvsNP.P ⊆ PvsNP.AlgP p nbits m f :=
  PvsNP.P_subset_AlgP

example : ∃ S : PvsNP.OracleStatement,
    PvsNP.AlgebrizingSharp S ∧ ¬ PvsNP.Algebrizing S :=
  PvsNP.sharp_not_imply_weak

/-! ## 12 多线性扩展唯一性（AlgModel） -/

example : ∀ {R : Type*} [CommRing R] {m : ℕ} {p : MvPolynomial (Fin m) R}
    {f : (Fin m → Bool) → R}, PvsNP.Multilinear p →
    (∀ x : Fin m → Bool, MvPolynomial.eval (PvsNP.cubePt (R := R) x) p = f x) →
    p = PvsNP.mulExt f :=
  PvsNP.mulExt_unique

/-! ## 13 相对化：`SliceGapFor codeOracle2` ⇒ 存在坍缩 oracle -/

example : PvsNP.SliceGapFor PvsNP.codeOracle2 →
    ∃ A : List Bool → Bool, PvsNP.OracleP A = PvsNP.OracleNP A :=
  PvsNP.exists_collapse_of_sliceGap

/-! ## 14 非真空分离：机器命题满足 Asked（前提真）但不满足 Sharp -/

example : ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : PvsNP.OTM Q Γ) (t : ℕ)
    (c : PvsNP.OCfg Q Γ),
    PvsNP.AlgebrizingOnAlgAsked M t c (PvsNP.machineStatement M t c) ∧
    (∃ (p nbits m : ℕ) (_ : Fact p.Prime) (f : (Fin m → Bool) → Bool),
      PvsNP.machineStatement M t c (PvsNP.algOracleBit p nbits m f)) ∧
    ¬ PvsNP.AlgebrizingSharp (PvsNP.machineStatement M t c) :=
  PvsNP.machineStatement_not_sharp_nonvacuous

/-! ## 15 强版严格弱于软版 -/

example : ∀ {Q Γ : Type} [DecidableEq Q] (M : PvsNP.OTM Q Γ) (c : PvsNP.OCfg Q Γ),
    (∀ S, PvsNP.Algebrizing S → PvsNP.AlgebrizingOnAlgAsked M 0 c S) ∧
      ∃ S, PvsNP.AlgebrizingOnAlgAsked M 0 c S ∧ ¬ PvsNP.Algebrizing S :=
  fun M c => PvsNP.asked_strictly_weaker_than_algebrizing M c

/-! ## 16 `Large` 只要求无穷多层 + 同一层又大又逃出 -/

example : ∀ (C : PvsNP.Natural.Property),
    PvsNP.BridgeOpen.ConstructiveWeak C → PvsNP.BarrierBoth.LargeInfUseful C →
    (∀ c : ℕ, PvsNP.Natural.SecureAgainstSmallDag C c 1) →
    ∀ (F : PvsNP.Natural.BoolSeq), F ∈ PvsNP.Natural.PPoly → False :=
  fun C => PvsNP.BarrierBoth.natural_barrier_both C

end PvsNP.Regression
