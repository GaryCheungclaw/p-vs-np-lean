/-
# L238 · 解码器 `decU`：ΓH 出口带 → `oneEntry (valR n)` 的布局规格 + 一元核心 + 接口族

本文件**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L238.md）。

目标（L230 §3.2）：`Dec cs : TM Q0 (Option Bool)`，
`Station (Dec cs) (OutM cs) (fun n => oneEntry (polyEval cs n)) (dS cs)`，
`OutM cs` = `mvEraseFin` 出口的 ΓH 块编码带（内含答案的一元块 `hw^{polyEval}`）。

本文件交付（**全部机检、零 sorry**）：
1. **读回** `decBlk_readback`：`decBlk ∘ encBlk = id`（解码器能逐符号回读）；
2. **布局规格** `decIn`（出口钉死成 `oneEntry (valR n)`）+ `decIn_left/head/right` + `decIn_right_length`
   （`valR n + 1` 格）+ `decIn_polyEval`（与 `polyEntry` 逐字对齐）；
3. **一元核心**（真 `run` 等式）：`decU_run` / `decU_runL` / **`decU_band_run`**
   —— 出口带 `hw^m ++ hz^{b+2}`（左带任意 `P'`）在 `2m+1` 步内变成 `ho^m ++ hz^{b+2}`；
   `decU_unary_cost`（`2k+1`）/ `decU_unary_poly`（`≤ 3·(k+1)`）；
4. **接口族** `DecFamily`（出口钉死成 `decIn`、步数多项式）+ `station_comp_dec`
   （`EncFamily ▸ mid ▸ DecFamily` 的单 `cs` 复合 `Station`，步数 `eS+1+pM+1+dS`）
   + `hornerFrontFamily_of_decFamilies`（`EncFamily` + 中间 `Station` + `DecFamily` ⇒ `HornerFrontFamily`）。

诚实口径：**去块编码 / 定位写带机本体未做**（见 NOTES_L238.md §3）：真机要把 4-格块编码
的 `hw` 段缩回一格一元 `1^m`（TM 无删除原语 ⇒ 靠左移压实），本文件把它的「目标带 + 一元核心 +
接口」机检钉死，并复用 `TranscodeU.decU`（`hw^k ↦ ho^k`，带任意左带）作为纯重标号子段。
-/

import PvsNP.MvFrontEnc
import PvsNP.TranscodeU
import PvsNP.MulVarBlankNorm

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace PvsNP
namespace MvFrontDec

open PvsNP.HeadTM3 (ΓH hz ho hw hx cfH)
open PvsNP.SliceFamilyFront (Station oneEntry polyEntry)
open PvsNP.EnumChainFull (Triple tap)
open PvsNP.BlockSim (BState)
open PvsNP.BlankNorm.Enc10 (encBlk decBlk)
open PvsNP.MulVarHornerTM (HSt)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.MvFrontEnc (Q0 EncFamily)

/-! ## 1. 读回：块编码可逆（解码器能逐符号回读源符号） -/

/-- **块读回**：`decBlk` 是 `encBlk` 的左逆 ⇒ 解码器可从 4-格块恢复原 ΓH 符号。 -/
theorem decBlk_readback (g : ΓH) : decBlk (encBlk g) = g :=
  PvsNP.BlankNorm.Enc10.decBlk_encBlk g

/-- 一元块的读回：块编码的 `hw` 读回仍是 `hw`（答案一元块的符号身份）。 -/
theorem decBlk_readback_hw : decBlk (encBlk hw) = hw := decBlk_readback hw

/-! ## 2. 出口规格 `decIn`：`oneEntry (valR n)` -/

/-- 解码器出口：`oneEntry (valR n)` = 左带空、头标 `some false`、右带 `1^{valR n} ++ [none]`。 -/
def decIn (valR : ℕ → ℕ) (n : ℕ) : Triple := oneEntry (valR n)

theorem decIn_left (valR : ℕ → ℕ) (n : ℕ) : (decIn valR n).left = [] := rfl

theorem decIn_head (valR : ℕ → ℕ) (n : ℕ) : (decIn valR n).head = some false := rfl

theorem decIn_right (valR : ℕ → ℕ) (n : ℕ) :
    (decIn valR n).right = List.replicate (valR n) (some true) ++ [none] := rfl

/-- 出口右带格数 = `valR n + 1`（答案一元块 + 终止格）。 -/
theorem decIn_right_length (valR : ℕ → ℕ) (n : ℕ) :
    (decIn valR n).right.length = valR n + 1 := by
  rw [decIn_right, List.length_append, List.length_replicate, List.length_singleton]

/-- 解码器出口对 `polyEval cs` 即 `polyEntry cs`（与 L227 的 `polyEntry` 逐字同一三元组）。 -/
theorem decIn_polyEval (cs : List ℕ) (n : ℕ) :
    decIn (fun n => polyEval cs n) n = polyEntry cs n := rfl

/-! ## 3. 一元核心：`decU`（`hw^k ↦ ho^k`）的真 `run` 等式 + 线性步数 -/

/-- **一元核心（左带空）**：`hw^k` 之后接 `rest`，`2k+1` 步 → 读头回块首 `ho`、状态 4。 -/
theorem decU_run (k : ℕ) (rest : List ΓH) :
    PvsNP.TranscodeU.decU.run (PvsNP.TranscodeU.decUSteps k)
        (cfH 0 [] (List.replicate k hw ++ hz :: rest))
      = cfH 4 [] (List.replicate k ho ++ hz :: rest) :=
  PvsNP.TranscodeU.decU_run k rest

/-- **一元核心（左带任意 `L`）**：出口带左侧的 `L` 原样保留（`mvEraseFin` 出口左带是 `hz :: P'`）。 -/
theorem decU_runL (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    PvsNP.TranscodeU.decU.run (PvsNP.TranscodeU.decUSteps k)
        (cfH 0 L (List.replicate k hw ++ hz :: rest))
      = cfH 4 L (List.replicate k ho ++ hz :: rest) :=
  PvsNP.TranscodeU.decU_runL L k rest

/-- **定位 + 改写（出口带形态）**：`mvEraseFin` 的出口带
`replicate m hw ++ replicate (b+2) hz`（左带 `hz :: P'`）在 `2m+1` 步内把答案一元块
`hw^m` 重标号成 `ho^m`（即 `1^m` 的 ΓH 写法），其余补白原地不动。

这是「在出口带里**定位答案一元块**并改写」的可机检形态：块首即读头（`mvEraseFin` 出口的读头
正落在 `hw` 段首），尾部 `hz^{b+1}` 只是远端补白。 -/
theorem decU_band_run (m b : ℕ) (P' : List ΓH) :
    PvsNP.TranscodeU.decU.run (PvsNP.TranscodeU.decUSteps m)
        (cfH 0 (hz :: P') (List.replicate m hw ++ List.replicate (b + 2) hz))
      = cfH 4 (hz :: P') (List.replicate m ho ++ List.replicate (b + 2) hz) := by
  have hsplit : List.replicate (b + 2) hz = hz :: List.replicate (b + 1) hz := by
    rw [show b + 2 = (b + 1) + 1 from by omega, List.replicate_succ]
  rw [hsplit]
  exact decU_runL (hz :: P') m (List.replicate (b + 1) hz)

/-- 步数闭式：`2k + 1`。 -/
theorem decU_unary_cost (k : ℕ) : PvsNP.TranscodeU.decUSteps k = 2 * k + 1 := rfl

/-- 多项式界（`C = 3`、指数 `1`）：`2k+1 ≤ 3·(k+1)`。 -/
theorem decU_unary_poly (n : ℕ) : PvsNP.TranscodeU.decUSteps n ≤ 3 * (n + 1) ^ 1 := by
  rw [decU_unary_cost, pow_one]; omega

/-! ## 4. 接口族 `DecFamily` 与复合 -/

/-- **解码器接口族**：出口**钉死**成 `decIn (polyEval cs)`（= `polyEntry cs`）、步数多项式界。
`OutM` 由中间 `Station` 选出（ΓH 出口带的 `Triple` 读法）。 -/
structure DecFamily (cs : List ℕ) (OutM : ℕ → Triple) where
  /-- 解码器机器（状态空间 `Q0`，与 L230 的 `Dec` 槽一致）。 -/
  Dec : TM Q0 (Option Bool)
  /-- 步数。 -/
  dS : ℕ → ℕ
  /-- 真 `Station`：`OutM cs n ↦ oneEntry (polyEval cs n)`。 -/
  station : Station Dec OutM (fun (n : ℕ) => oneEntry (polyEval cs n)) dS
  /-- 步数多项式界。 -/
  cost_poly : ∃ C k : ℕ, ∀ (n : ℕ), dS n ≤ C * (n + 1) ^ k

/-- **单 `cs` 三段复合**（解码器侧组装）：`EncFamily` + 中间 `Station` + `DecFamily`
⇒ `Station ((Enc ▸ mid) ▸ Dec)`，步数 `eS n + 1 + pM n + 1 + dS n`。 -/
theorem station_comp_dec (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) (P : ℕ → ℕ)
    (OutM : ℕ → Triple) (pM : ℕ → ℕ)
    (E : EncFamily c cs' b an L P)
    (hM : Station (PvsNP.MvFrontTranslators.midTM b (c :: cs'))
      (PvsNP.MvFrontEnc.encIn c cs' b an L P) OutM pM)
    (D : DecFamily (c :: cs') OutM) :
    Station ((E.Enc.seq (PvsNP.MvFrontTranslators.midTM b (c :: cs'))).seq D.Dec)
      (fun (n : ℕ) => oneEntry n)
      (fun (n : ℕ) => oneEntry (polyEval (c :: cs') n))
      (fun (n : ℕ) => E.eS n + 1 + pM n + 1 + D.dS n) :=
  PvsNP.MvFrontTranslators.station_comp_translators (c :: cs') E.Enc D.Dec hM E.station D.station

/-- **`HornerFrontFamily` 落地（逐 `cs` 组装）**：给定
- `EncFamily` 的 `Station` 族（`hEnc`，出口 `InM cs`）；
- 中间机 `midTM b cs` 的 `Station` 族（`hM`，`InM cs ↦ OutM cs`）；
- `DecFamily` 族（`D`，`OutM cs ↦ oneEntry ∘ polyEval cs`）；
则复合机族即 `HornerFrontFamily`（每次 `Station.comp` 交接 1 步）。 -/
theorem hornerFrontFamily_of_decFamilies (b : ℕ)
    (Enc : List ℕ → TM Q0 (Option Bool))
    (InM OutM : List ℕ → ℕ → Triple)
    (pM eS : List ℕ → ℕ → ℕ)
    (hM : ∀ cs, cs ≠ [] → Station (PvsNP.MvFrontTranslators.midTM b cs)
      (InM cs) (OutM cs) (pM cs))
    (hEnc : ∀ cs, cs ≠ [] → Station (Enc cs) (fun n => oneEntry n) (InM cs) (eS cs))
    (D : ∀ cs, DecFamily cs (OutM cs)) :
    PvsNP.SliceFamilyMvWiring.HornerFrontFamily :=
  PvsNP.MvFrontTranslators.hornerFrontFamily_of_translators b Enc (fun cs => (D cs).Dec)
    InM OutM pM eS (fun cs => (D cs).dS) hM hEnc
    (fun cs _ => (D cs).station)

end MvFrontDec
end PvsNP

#print axioms PvsNP.MvFrontDec.decBlk_readback
#print axioms PvsNP.MvFrontDec.decIn_right_length
#print axioms PvsNP.MvFrontDec.decU_band_run
#print axioms PvsNP.MvFrontDec.decU_unary_poly
#print axioms PvsNP.MvFrontDec.station_comp_dec
#print axioms PvsNP.MvFrontDec.hornerFrontFamily_of_decFamilies
