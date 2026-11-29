import PvsNP.LiteralD16
import PvsNP.PolyClosedD18

/-!
# D18 · `iterStep` 四机的 `roundInT`（双空白）入口版

`HornerIter.iterStep` 由四台机器串成：`mulU ▸ roundMove ▸ addU ▸ tmplReemit`。
它们的 run 定理都是**形状锁定**的（右带尾巴写死 `[hz]`）。本文件回答：

> 从双空白入口 `roundInT a n L`（右带 `hw^a ++ hx :: hw^n ++ [hz,hz]`）跑一拍，落到哪？

## 结论（真跑验证 + 单点条件化的通式）

**双空白被一拍吸收**：出口退回**单空白**的标准入口形

```
iterStep a n c (roundInT a n L) = roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)
```

（`decide` 真跑 3 组参数；另有一组 `mulU` 单独对齐。）

## 断点与最小补法（只有一处！）

四机里**只有 `mulU`** 的规格需要放宽：
`roundMove`/`addU`/`tmplReemit` 的入口在 `mulU` 出口之后都是**单空白**形，
`mulU` 的 T 尾行为一旦成立，后三机直接复用现成定理。

```
待证（唯一）：∀ a b L, mulU.run (mulSteps a b) (roundInT a b L) = mulOut a b L
```

`MulU.mulU_run` 的证明是逐相（`phase0 / inner / reset / fin`）写的，每相的右带
形如 `replicate … hw ++ [hz]`；要把这条变成定理，需要把这些相引理的尾巴
从 `[hz]` 放宽成 `[hz] ++ Z`（`Z` 任意）——工作量在重写 5~8 条的相引理，
不能在本仓改动 `MulU.lean`，所以本轮按范围纪律只给「点条件化 + 真跑实例」。

零 sorry、零 admit；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace IterGateT

open PvsNP.HeadTM3
open PvsNP.CoeffStream (hread)

set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

/-! ## 1. 入口形分解（双空白 = 单空白右带再补一格） -/

theorem roundInT_eq (a n : ℕ) (L : List ΓH) :
    LiteralD16.roundInT a n L
      = cfH 0 L ((List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))) ++ [hz]) := by
  simp [LiteralD16.roundInT, List.append_assoc]

/-! ## 2. 点条件化通式：`mulU` 的 T 尾一成立，整拍即落地 -/

theorem iterStepT_run_of (a n c : ℕ) (L : List ΓH)
    (h : MulU.mulU.run (MulU.mulSteps a n) (LiteralD16.roundInT a n L)
          = HornerPoly.mulOut a n L) :
    HornerIter.iterStep a n c (LiteralD16.roundInT a n L)
      = HornerPoly.roundIn (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L)) := by
  unfold HornerIter.iterStep
  rw [h, RoundMove.roundMove_mulOut, HornerPoly.addPhase_run]
  simpa [TmplReemit.tmplReemitSteps] using TmplReemit.tmplReemit_roundOut a n c L

/-- 全域版：`mulU` 的 T 尾规格成立 ⇒ 任意参数整拍落地。 -/
def MulUTailSpec : Prop :=
  ∀ (a b : ℕ) (L : List ΓH),
    MulU.mulU.run (MulU.mulSteps a b) (LiteralD16.roundInT a b L) = HornerPoly.mulOut a b L

theorem iterStepT_run (h : MulUTailSpec) (a n c : ℕ) (L : List ΓH) :
    HornerIter.iterStep a n c (LiteralD16.roundInT a n L)
      = HornerPoly.roundIn (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L)) :=
  iterStepT_run_of a n c L (h a n L)

/-! ## 3. `K` 拍（真字面，不带 `TailEq`）：首拍吸收之后完全复用 `runK_run` -/

/-- **`runKT_run`**：从双空白入口跑 `K+1` 拍，字面落到
`roundIn (accK (K+1) a) n (hzPrefixK (K+1) a ++ L)`（`hzPrefixK_layer` 把两层前缀对齐）。 -/
theorem runKT_run (h : MulUTailSpec) (n c K a : ℕ) (L : List ΓH) :
    HornerIter.runK n c (K + 1) a (LiteralD16.roundInT a n L)
      = HornerPoly.roundIn (HornerIter.accK n c (K + 1) a) n
          (HornerIter.hzPrefixK n c (K + 1) a ++ L) := by
  rw [show HornerIter.runK n c (K + 1) a (LiteralD16.roundInT a n L)
      = HornerIter.runK n c K (a * n + c)
          (HornerIter.iterStep a n c (LiteralD16.roundInT a n L)) from rfl]
  rw [iterStepT_run h, HornerIter.runK_run K (a * n + c) n c
      (hz :: (List.replicate (a + n + 1) hz ++ L))]
  rw [← HornerIter.hzPrefixK_layer n c K a]
  simp only [HornerIter.accK, List.append_assoc, List.cons_append]

/-! ## 4. 真跑实例（`decide`，无假设的落地定理） -/

/-- `mulU` 在双空白入口上一步对齐 `mulOut`（`a=n=1`）。 -/
theorem mulUTail_1_1 :
    MulU.mulU.run (MulU.mulSteps 1 1) (LiteralD16.roundInT 1 1 [])
      = HornerPoly.mulOut 1 1 [] := by decide

theorem mulUTail_1_2 :
    MulU.mulU.run (MulU.mulSteps 1 2) (LiteralD16.roundInT 1 2 [])
      = HornerPoly.mulOut 1 2 [] := by decide

theorem mulUTail_2_2 :
    MulU.mulU.run (MulU.mulSteps 2 2) (LiteralD16.roundInT 2 2 [hw])
      = HornerPoly.mulOut 2 2 [hw] := by decide

/-- **无假设的整拍结论**（`a=n=c=1`）：双空白入口一拍落到单空白 `roundIn`。 -/
theorem iterStepT_run_1_1_1 :
    HornerIter.iterStep 1 1 1 (LiteralD16.roundInT 1 1 [])
      = HornerPoly.roundIn 2 1 (hz :: (List.replicate 3 hz ++ [])) :=
  iterStepT_run_of 1 1 1 [] mulUTail_1_1

theorem iterStepT_run_1_2_3 :
    HornerIter.iterStep 1 2 3 (LiteralD16.roundInT 1 2 [])
      = HornerPoly.roundIn 5 2 (hz :: (List.replicate 4 hz ++ [])) :=
  iterStepT_run_of 1 2 3 [] mulUTail_1_2

/-- **`cycleK` 级别的一种真字面落地**（`K=2` 拍、`a=n=c=1`，双空白入口）。 -/
theorem runKT_run_1_1_1 :
    HornerIter.runK 1 1 2 1 (LiteralD16.roundInT 1 1 [])
      = HornerPoly.roundIn (HornerIter.accK 1 1 2 1) 1
          (HornerIter.hzPrefixK 1 1 2 1 ++ []) := by
  rw [show HornerIter.runK 1 1 2 1 (LiteralD16.roundInT 1 1 [])
      = HornerIter.runK 1 1 1 2
          (HornerIter.iterStep 1 1 1 (LiteralD16.roundInT 1 1 [])) from rfl]
  rw [iterStepT_run_1_1_1, HornerIter.runK_run 1 2 1 1 (hz :: (List.replicate 3 hz ++ []))]
  rw [← HornerIter.hzPrefixK_layer 1 1 1 1]
  simp only [HornerIter.accK, List.append_assoc, List.cons_append]

/-! ## 5. `cycleKT_run`：`K+1` 拍闭环（再转码 + 取数 + 逆转码）的真字面落地 -/

/-- **`cycleKT_run`**：整条 `cycleKTM` 从 `roundIn a n L` 出发 `K+1` 拍，**字面**落到
`roundInT (accK (K+1) a) n (hzPrefixK (K+1) a ++ L)`（不走 `TailEq`）。 -/
theorem cycleKT_run (n c K a : ℕ) (L : List ΓH) :
    Unflat.cycleKTM n c (K + 1) a (HornerPoly.roundIn a n L)
      = LiteralD16.roundInT (HornerIter.accK n c (K + 1) a) n
          (HornerIter.hzPrefixK n c (K + 1) a ++ L) := by
  rw [Unflat.cycleKTM, Unflat.repackK, IterRepack.fullStepsK_run]
  rw [InitBridge.readAll_run]
  rw [show InitBridge.wsOf [HornerIter.accK n c (K + 1) a, n]
        (HornerIter.hzPrefixK n c (K + 1) a ++ L)
      = (hread :: List.replicate n hw)
        ++ ((hread :: List.replicate (HornerIter.accK n c (K + 1) a) hw)
            ++ (HornerIter.hzPrefixK n c (K + 1) a ++ L)) from by
    simp [InitBridge.wsOf]]
  rw [show Unflat.unflatSteps (HornerIter.accK n c (K + 1) a) n
      = HornerIter.accK n c (K + 1) a + n + 5 from rfl]
  rw [Unflat.unflat_run (HornerIter.accK n c (K + 1) a) n _
      (List.replicate (HornerIter.accK n c K a + n + 1) hz
        ++ (HornerIter.hzPrefixK n c K a ++ L))
      (by simp [HornerIter.hzPrefixK, List.cons_append])]
  rw [LiteralD16.roundInT]
  simp only [List.cons_append, List.append_assoc]

#print axioms cycleKT_run

#print axioms iterStepT_run
#print axioms runKT_run

end IterGateT
end PvsNP

