/-
  PvsNP/SliceFamilyV4.lean

  **L100 · 装配 v4**：把 V3 前提里**能删的槽删掉**，给出「可直接写进论文」的最终形态。

  本文件只做两件机械的事（零 sorry / 零假定理 / 不改任何已存在 `.lean`）：

  1. **删掉 `hCT` 槽**：`CT` 不再作为自由参数，取 L89 的真机
     `ctTM (tabOf l) (tabOf_pos l hl)`（状态数 `Fin (2*|tabOf l| + 11)`）。
     `hCT` 由 `SliceFamilyCT.ctStation` 逐 `W` 自动供给，不再进签名。
  2. **去掉 `hH` / `hsteps` 的伪 `W`-依赖**：Horner 站与 `B` 无关，
     收成**单一前提**（不再写成 `∀ W ∈ OracleP A`）。

  其余前提**一条不减、一条不藏**：`hblank`/`hne`/`hsA`/`hsR`/`hbrW`/`hclean`/
  `hspace`/`hchain0`/`hnotRejB` 全部保留（其中 `hbrW` 是**接口槽**，L95 已证不能由
  `ODecidesInTime` 推出；`hspace` 是**待造机器**槽，见 `NOTES_L100_V4.md` 的精确清单）。

  判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

import PvsNP.SliceFamilySelW
import PvsNP.SliceFamilyCTWired

namespace PvsNP
namespace SliceFamilyV4

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §1 `CT` 真机（`hCT` 槽的填充物） -/

/-- `CT` 站真机，`l ≠ []` 时状态数 `Fin (2*|tabOf l| + 11)`。 -/
noncomputable def ctTMOf (l : List ℕ) (hl : l ≠ []) :
    TM (Fin (2 * (PvsNP.SliceFamilyCT.tabOf l).length + 11)) (Option Bool) :=
  PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l)
    (PvsNP.SliceFamilyCTWired.tabOf_pos l hl)

/-- `hCT` 逐 `W` 自动供给：`CT` 站由 L89 `ctStation` 给出，不吃任何额外前提。 -/
theorem hCT_auto {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (hl : l ≠ []) :
    SliceFamilyFront.Station (ctTMOf l hl) (fun m => SliceFamilyFront.oneEntry m)
      (fun m => EnumChainFull.entryTape B l m)
      (fun m => PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length m) :=
  PvsNP.SliceFamilyCT.ctStation B l (PvsNP.SliceFamilyCTWired.tabOf_pos l hl)

/-! ## §2 装配 v4（`hCT` 已删，`hH`/`hsteps` 单前提） -/

/-- **装配 v4**（`hCT` 已删；`hH`/`hsteps` 单前提）。

⚠️ **诚实性阻断（见 `NOTES_L100_V4.md` §4）**：前提包（尤其 `hbrW` 与 `hnotRejB`）在
`W = Set.univ` 处互相矛盾（`Set.univ ∈ OracleP A`，而 `hbrW` 力推 `RejB (Bof ⊤) []` 为真、
`hnotRejB` 要求其为假）。故本定理只能当「把 `SliceFamilyCorrect` **归约**到逐 `W` 槽」的
机检骨架引用，**不得**当作非真空结论；非真空需先把量化域收到「空切片安全」子族，或把
`hbrW` 限制到 `m ≥ 1`。 -/
theorem sliceFamilyCorrect_v4
    {Qb QH : Type} [DecidableEq Qb] [Fintype Qb] [DecidableEq QH] [Fintype QH]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (Hof : List ℕ → TM QH (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    (hsteps : List ℕ → ℕ)
    (hH : ∀ coeffs : List ℕ,
      SliceFamilyFront.Station (Hof coeffs) (fun n => SliceFamilyFront.oneEntry n)
        (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hblank : ∀ W : Language, W ∈ OracleP A → (Bof W).blank = none)
    (hne : ∀ W : Language, W ∈ OracleP A → (Bof W).reject ≠ (Bof W).accept)
    (hsA : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).accept)
    (hsR : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).reject)
    (hbrW : ∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W))
    (b : ℕ → ℕ)
    (hclean : ∀ W : Language, W ∈ OracleP A → ∀ m : ℕ,
      PvsNP.EnumLoop.CleanHaltsPTB (Bof W) m (b m) 1)
    (hspace : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      1 ≤ q.eval x.length →
      ∀ t ≤ (SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof (ctTMOf l hl) d q).T x.length,
        (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) (ctTMOf l hl)).seq
              (PvsNP.EnumChain.chainTM (Bof W) l.length)).run t
            (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) (ctTMOf l hl)).seq
              (PvsNP.EnumChain.chainTM (Bof W) l.length)).init x)).space
          ≤ (SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof (ctTMOf l hl) d q).S x.length)
    (hchain0 : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      q.eval x.length = 0 →
      ¬ ∃ T0, (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) (ctTMOf l hl)).seq
            (PvsNP.EnumChain.chainTM (Bof W) l.length)).run T0
          (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) (ctTMOf l hl)).seq
            (PvsNP.EnumChain.chainTM (Bof W) l.length)).init x)).state
            = ((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) (ctTMOf l hl)).seq
                (PvsNP.EnumChain.chainTM (Bof W) l.length)).accept)
    (hnotRejB : ∀ W : Language, W ∈ OracleP A → ¬ SliceFamilyLang.RejB (Bof W) []) :
    SliceFamilyCorrect A
      (SliceFamilySelW.selW Bof l Hof (ctTMOf l hl) d) := by
  refine PvsNP.SliceFamilySelW.sliceFamilyCorrect_selW
    Bof l Hof (ctTMOf l hl) d A
    (hsteps := fun _ coeffs => hsteps coeffs)
    (ctsteps := fun _ m => PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length m)
    (fun _ _ coeffs => hH coeffs)
    (fun W _ => hCT_auto (Bof W) l hl)
    hblank hne hsA hsR hl hbrW b hclean hspace hchain0 hnotRejB

/-! ## §3 公理审计 -/

#print axioms PvsNP.SliceFamilyV4.ctTMOf
#print axioms PvsNP.SliceFamilyV4.hCT_auto
#print axioms PvsNP.SliceFamilyV4.sliceFamilyCorrect_v4

end SliceFamilyV4
end PvsNP
