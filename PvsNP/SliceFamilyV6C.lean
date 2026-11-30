/-
# L139 · 切片线定稿：`hp_v6b` 装进 `sliceFamilyCorrectOn_v6b` → `sliceFamilyCorrectOn_v6c`

`SliceFamilyV6B.sliceFamilyCorrectOn_v6b` 的唯一数值前提是 `hp`
（钉死前端在空输入上的步数装进 `dV6`）。`SliceFamilyFrontSteps.hp_v6b` 已把它证成定理。

本文件把 `hp_v6b` **填进去**，得到 `sliceFamilyCorrectOn_v6c`：
**零数值前提 / 零机器槽**，剩下的全是数据前提与接口前提（见 `NOTES_L139_V6C.md`）。

判据：零 sorry / 零假定理；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyV6B
import PvsNP.SliceFamilyFrontSteps

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyV6C

open PvsNP.SliceFamilyCoeffs (coeffsOf)
open PvsNP.SliceFamilyPinFront (HofPin)
open PvsNP.SliceFamilyZeroMNum (dV6b)
open PvsNP.SliceFamilyV6 (dV6)
open PvsNP.SliceFamilyFront (oneEntry frontSteps)
open PvsNP.SliceFamilyH (hHSteps)
open PvsNP.SliceFamilyLang (RejB)
open PvsNP.EnumLoop (CleanHaltsPTB)
open Polynomial

/-- **切片线定稿定理**：`sliceFamilyCorrectOn_v6b` 去掉 `hp` 槽。

`hp` 由 `SliceFamilyFrontSteps.hp_v6b` 供给（纯闭式，只依赖 `coeffsOf q = [0, c1]`），
于是结论中的 `sliceFamilyCorrectOn` 不再需要任何数值前提。 -/
theorem sliceFamilyCorrectOn_v6c
    {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (A : List Bool → Bool) {c1 csp ksp : ℕ}
    (hCTsp : ∀ (m j : ℕ),
      j ≤ PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length m →
      (((SliceFamilyV4.ctTMOf l hl).run j
        (PvsNP.EnumChainFull.ofTap (SliceFamilyV4.ctTMOf l hl).start
          (oneEntry m))).space) ≤ csp * m + ksp)
    (a : Bool) (as : List Bool)
    (htab : l.flatMap PvsNP.CodeBits.unary = a :: as)
    (hblank : ∀ W : Language, W ∈ OracleP A → (Bof W).blank = none)
    (hne : ∀ W : Language, W ∈ OracleP A → (Bof W).reject ≠ (Bof W).accept)
    (hsA : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).accept)
    (hsR : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).reject)
    (hbrW : ∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
      (RejB (Bof W) y ↔ y ∈ W))
    (b : ℕ → ℕ)
    (hclean : ∀ W : Language, W ∈ OracleP A → ∀ m : ℕ,
      CleanHaltsPTB (Bof W) m (b m) 1)
    (hb : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → 1 ≤ q.eval x.length → ∃ (C E0 : ℕ),
        b (q.eval x.length) + 2 * q.eval x.length + 7
          ≤ C * (q.eval x.length) ^ E0)
    (hWit : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → 1 ≤ q.eval x.length →
      PvsNP.SliceFamilyBC2.Witness (Bof W) (b (q.eval x.length)) (q.eval x.length)) :
    PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A {q : ℕ[X] | coeffsOf q = [0, c1]}
      (PvsNP.SliceFamilySelW.selW Bof l (HofPin 0 c1)
        (SliceFamilyV4.ctTMOf l hl)
        (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) (b 0))) :=
  PvsNP.SliceFamilyV6B.sliceFamilyCorrectOn_v6b (Qb := Qb) (QCT := QCT) Bof l hl A hCTsp a as htab
    hblank hne hsA hsR hbrW b hclean hb hWit
    (fun W _hW q hq => PvsNP.SliceFamilyFrontSteps.hp_v6b l q hq)

#print axioms sliceFamilyCorrectOn_v6c

end SliceFamilyV6C
end PvsNP
