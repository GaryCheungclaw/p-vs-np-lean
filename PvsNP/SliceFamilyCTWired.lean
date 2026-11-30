/-
# L91 · 把 `CT` 站接进切片前端：填掉 `hCT` 槽

`SliceFamilyFront.sliceChainFront` 吃两段契约 `hH`（Horner）与 `hCT`
（`1^m ↦ entryTape B l m`）。L89（`SliceFamilyCT.ctStation`）已把 `hCT` 的真机
证出来；本文件把它实例化，产出**不吃 `hCT` 前提**的切片定理。

## 交付

| 名字 | 内容 |
|---|---|
| `tabOf_pos` | `l ≠ []` ⟹ `0 < (tabOf l).length` |
| **`sliceChainFront_CT_free`** | `ChainFront` 实例，`CT := ctTM (tabOf l) …`，无 `hCT` |
| **`sliceChainFront_accepts_iff_CT_free`** | 判定面同上，无 `hCT` |

## 关于 `SliceFamilyChainSpace.frontChain_space_le_handoff`

核对过：它的前提是 `hfront : ChainFront B l mOf dom P p` + `hideal` + `hPsp`，
**本来就不吃 `hCT`** —— 没有要填的槽。要用 `CT_free` 的结果接它，直接把本文件的
定理喂 `hfront` 即可。

## 签名对账

- `ctStation (B) (l) (hL : 0 < (tabOf l).length)` 的出口/步数正是
  `sliceChainFront` 要的形状（`entryTape B l m`、`ctSteps (tabOf l).length m`），
  **无 `mapCfg`/`gammaEquiv` 错层**（`ctStation` 内部已用 `ctTM_run_map` 抹平）。
- `ctTM (tabOf l) hL` 的状态类型是 `Fin (2 * (tabOf l).length + 11)`，
  `DecidableEq` 自动成立。
-/

import PvsNP.SliceFamilyCT
import PvsNP.SliceFamilyFront

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyCTWired

open PvsNP.EnumChainFull (ChainFront)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM frontSteps)

/-- 非空码表的表段非空。 -/
theorem tabOf_pos (l : List ℕ) (hl : l ≠ []) : 0 < (PvsNP.SliceFamilyCT.tabOf l).length :=
  List.length_pos_iff.mpr (PvsNP.EnumLoop.flatMap_unary_ne_nil l hl)

/-- **切片前端 `ChainFront` 实例（`hCT` 已填）**：`CT` 取 L89 的真机
`ctTM (tabOf l) …`，前提里只剩 `hH`。 -/
theorem sliceChainFront_CT_free {Qb QH : Type} [DecidableEq Qb] [DecidableEq QH]
    (B : TM Qb (Option Bool)) (l : List ℕ) (coeffs : List ℕ)
    (H : TM QH (Option Bool)) {hsteps : ℕ → ℕ}
    (hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) hsteps)
    (hl : l ≠ []) :
    ChainFront B l (fun x => polyEval coeffs x.length) (fun _ => True)
      (frontTM H (PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l) (tabOf_pos l hl)))
      (frontSteps coeffs hsteps
        (fun m => PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length m)) :=
  PvsNP.SliceFamilyFront.sliceChainFront B l coeffs H
    (PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l) (tabOf_pos l hl))
    hH (PvsNP.SliceFamilyCT.ctStation B l (tabOf_pos l hl))

/-- **判定面（`hCT` 已填）**：接受 ⟺ `x ∈ rejectedCandLang B (q.eval |x|)`。 -/
theorem sliceChainFront_accepts_iff_CT_free {Qb QH : Type}
    [DecidableEq Qb] [Fintype Qb] [DecidableEq QH]
    (B : TM Qb (Option Bool)) (l : List ℕ) (coeffs : List ℕ)
    (H : TM QH (Option Bool)) {hsteps : ℕ → ℕ}
    (hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) hsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (q : Polynomial ℕ) (hq : ∀ n : ℕ, q.eval n = polyEval coeffs n)
    (x : List Bool) {b : ℕ}
    (hclean : PvsNP.EnumLoop.CleanHaltsPTB B (polyEval coeffs x.length) b 1)
    (hm : 1 ≤ polyEval coeffs x.length) :
    (∃ T, (((frontTM H (PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l)
          (tabOf_pos l hl))).seq (EnumChain.chainTM B l.length)).run T
        (((frontTM H (PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l)
          (tabOf_pos l hl))).seq (EnumChain.chainTM B l.length)).init x)).state
      = ((frontTM H (PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l)
          (tabOf_pos l hl))).seq (EnumChain.chainTM B l.length)).accept)
      ↔ x ∈ rejectedCandLang B (q.eval x.length) :=
  PvsNP.SliceFamilyFront.sliceChainFront_accepts_iff B l coeffs H
    (PvsNP.SliceFamilyCT.ctTM (PvsNP.SliceFamilyCT.tabOf l) (tabOf_pos l hl))
    hH (PvsNP.SliceFamilyCT.ctStation B l (tabOf_pos l hl))
    hblank hne hsA hsR hl q hq x hclean hm

#print axioms PvsNP.SliceFamilyCTWired.tabOf_pos
#print axioms PvsNP.SliceFamilyCTWired.sliceChainFront_CT_free
#print axioms PvsNP.SliceFamilyCTWired.sliceChainFront_accepts_iff_CT_free

end SliceFamilyCTWired
end PvsNP
