/-
# L118 · 钉死前端：`hspace` 的 `hPsp` 槽在 `unaryTM ▸ (HTM c0 c1 ▸ CT)` 下被填掉

## 背景（L116 的判定）

`SliceFamilyCspHalt.hspace_normE_filled` 的 `hPsp` 槽是**泛 `q`** 的前端空间假设：

```
((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x) ...).space
  ≤ x.length ^ e + e
```

L116（`SliceFamilyHPsp.lean`）机检表明：**光有 `Station` 推不出它**（`H := trivTM` 反例，
`not_hPsp_e_one`）。但 L66（`SliceFamilyPsp.lean`）已经对**钉死的前端**
`HTM c0 c1`（即系数就是 `[c0, c1]` 的那台 `H`）机检出了逐字的 `hPsp`：

```
hPsp (c0 c1 csp ksp) (CT) (hCTblank : CT.blank = none)
     (hCTsp : ∀ m j, j ≤ ctsteps m → (CT.run j (ofTap CT.start (oneEntry m))).space ≤ csp*m+ksp) (x) :
  ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x) ...).space
    ≤ x.length ^ PspE c0 c1 csp ksp + PspE c0 c1 csp ksp
```

**它的前提只有三条，全部与 `q` 无关**：

| 前提 | 内容 | 来源 |
|---|---|---|
| `hCTblank` | `CT.blank = none` | 数据假设（`hspace_normE_filled` 本来就有 `hblank : B.blank = none`，但这是 `B` 的；`CT` 的这条要另给） |
| `hCTsp` | `∀ m j ≤ ctsteps m, space(CT 从 oneEntry m 跑 j 步) ≤ csp*m + ksp` | 数据假设（同一句就是 `hspace_normE_filled` 的 `hCTsp`） |
| `x` | 输入 | — |

所以「能不能由 `q` 的系数是 `[c0,c1]` 直接给」的答案是 **能，且只差一步形状对齐**：
把 `Hof` 钉成常量 `fun _ => HTM c0 c1`、`hsteps` 钉成 `hHSteps c0 c1`，再用
`coeffsOf q = [c0, c1]` 把 `polyEval (coeffsOf q)` 与 `polyEval [c0, c1]` 对齐即可。

## 本文件的产出

| 名字 | 内容 |
|---|---|
| `HofPin` | 钉死前端 `fun _ => HTM c0 c1` |
| `coeffsOf_eq_pair_of` | 形状引理：`natDegree q = 1` + 两个系数 ⇒ `coeffsOf q = [c0, c1]` |
| `station_pin` | `coeffsOf q = [c0, c1]` ⇒ 钉死前端的 `Station`（由 `HStation` 搬） |
| `hspace_normE_closed` | **`hspace` 零槽版**：`hPsp` 槽被 L66 的 `hPsp` 填掉，`e := PspE c0 c1 csp ksp` |

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyCspHalt
import PvsNP.SliceFamilyPsp

namespace PvsNP
namespace SliceFamilyPinFront

open PvsNP.SliceFamilyFront (Station oneEntry frontTM frontSteps)
open PvsNP.SliceFamilyH (HTM HStation hHSteps MQ MA)
open PvsNP.SliceFamilyCoeffs (coeffsOf)
open PvsNP.SliceFamilyPsp (PspE PspC PspC' hPsp)
open PvsNP.SliceFamilyBC2 (Witness)
open PvsNP.SliceFamilyNorm (normE)
open PvsNP.EnumChainFull (ChainFront PaddedTape entryTape ofTap)
open PvsNP.EvalPolyTM (polyEval)
open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

local instance instDE_MQMA (c0 c1 : ℕ) : DecidableEq (MQ c1 ⊕ MA c0) := inferInstance

local instance instDE_Hstate (c0 c1 : ℕ) :
    DecidableEq ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) := inferInstance

/-! ## 1. 钉死前端 -/

/-- **钉死前端**：`H` 不由 `q` 的系数决定，而是常量 `HTM c0 c1`。
配合 `coeffsOf q = [c0, c1]`，它与「`Hof (coeffsOf q)`」逐字相同。 -/
def HofPin (c0 c1 : ℕ) : List ℕ → TM ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) (Option Bool) :=
  fun _ => HTM c0 c1

/-! ## 2. 形状引理：`q` 是一次多项式 ⇒ `coeffsOf q = [c0, c1]` -/

/-- `coeffsOf` 取值在 `range (natDegree+1)` 上。`natDegree q = 1` 时就是 `[q.coeff 0, q.coeff 1]`。 -/
theorem coeffsOf_eq_pair_of (q : ℕ[X]) {c0 c1 : ℕ}
    (hdeg : q.natDegree = 1) (h0 : q.coeff 0 = c0) (h1 : q.coeff 1 = c1) :
    coeffsOf q = [c0, c1] := by
  have hrange : List.range (1 + 1) = [0, 1] := by decide
  simp only [coeffsOf, hdeg, hrange, List.map_cons, List.map_nil, h0, h1]

/-! ## 3. `Station` 槽：钉死前端吃 `HStation`，只差 `polyEval` 的形状对齐 -/

/-- **钉死前端的 `Station`**：`coeffsOf q = [c0, c1]` 时，
`Station (HTM c0 c1) oneEntry (oneEntry ∘ polyEval (coeffsOf q)) hHSteps`
（就是 `HStation` 搬过去）。 -/
theorem station_pin (c0 c1 : ℕ) (q : ℕ[X]) (hcoeffs : coeffsOf q = [c0, c1]) :
    Station (HofPin c0 c1 (coeffsOf q)) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval (coeffsOf q) n)) (fun n => hHSteps c0 c1 n) :=
  hcoeffs ▸ (HStation c0 c1)

/-! ## 4. `hspace` 零槽版：`hPsp` 槽由 L66 `hPsp` 填 -/

/-- **`hspace` 在钉死前端下零槽**：与 `hspace_normE_filled` 同一结论，
但 `hPsp`、`hH`、`he` 三槽全部消失（`e := PspE c0 c1 csp ksp`）。

剩下的前提全是**数据条件**（`CT` 的空白/空间预算、`B` 的停机/空白、`Witness`、数值）
和一条**系数形状** `coeffsOf q = [c0, c1]`，没有机器语义槽。 -/
theorem hspace_normE_closed {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (CT : TM QCT (Option Bool))
    (q : ℕ[X]) (x : List Bool) {c0 c1 csp ksp : ℕ}
    (hcoeffs : coeffsOf q = [c0, c1])
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    (a : Bool) (as : List Bool) (htab : l.flatMap CodeBits.unary = a :: as) (hl : l ≠ [])
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    {b C E0 : ℕ}
    (hb : b + 2 * q.eval x.length + 7 ≤ C * (q.eval x.length) ^ E0)
    (W : Witness B b (q.eval x.length))
    (hm : 1 ≤ q.eval x.length) (hn : 1 ≤ x.length)
    (T : ℕ) :
    ∀ t ≤ T,
      ((PvsNP.SliceFamilyPerQ.fullTM B l (HofPin c0 c1) CT q).run t
        ((PvsNP.SliceFamilyPerQ.fullTM B l (HofPin c0 c1) CT q).init x)).space
        ≤ x.length ^ (normE (coeffsOf q) (l.flatMap CodeBits.unary)
            + PspE c0 c1 csp ksp + 1)
          + (normE (coeffsOf q) (l.flatMap CodeBits.unary) + PspE c0 c1 csp ksp + 1) := by
  -- `e = PspE c0 c1 csp ksp ≥ 1`（`PspC c1 csp ≥ 4`）
  have he : 1 ≤ PspE c0 c1 csp ksp := by
    unfold PspE PspC PspC'
    omega
  -- `hPsp` 槽：L66 的 `hPsp`（钉死前端），用 `hcoeffs` 把 `coeffsOf q` 搬成 `[c0, c1]`
  have hPsp' : ((frontTM (HofPin c0 c1 (coeffsOf q)) CT).run
      (frontSteps (coeffsOf q) (fun n => hHSteps c0 c1 n) ctsteps x)
      ((frontTM (HofPin c0 c1 (coeffsOf q)) CT).init x)).space
      ≤ x.length ^ PspE c0 c1 csp ksp + PspE c0 c1 csp ksp := by
    have h := hPsp c0 c1 csp ksp CT hCTblank hCTsp x
    rw [hcoeffs]
    simpa [HofPin] using h
  exact PvsNP.SliceFamilyCspHalt.hspace_normE_filled B l (HofPin c0 c1) CT q x
    (station_pin c0 c1 q hcoeffs) hCT a as htab hl hblank hne hb W hm hn he hPsp' T

/-! ## 5. 公理审计 -/

#print axioms PvsNP.SliceFamilyPinFront.coeffsOf_eq_pair_of
#print axioms PvsNP.SliceFamilyPinFront.station_pin
#print axioms PvsNP.SliceFamilyPinFront.hspace_normE_closed

end SliceFamilyPinFront
end PvsNP
