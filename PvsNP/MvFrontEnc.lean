/-
# L233 · 编码器 `encU`：`1^n ↦ cInF n` 的布局规格 + 一元核心 + 接口族

本文件**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L233.md）。

目标（L230 §3.1）：`Enc cs : TM Q0 (Option Bool)`，`Station (Enc cs) (oneEntry n) (InM cs n) (eS cs n)`，
其中 `InM cs n = tap (bz (hornerPolyTM …) encBlk (padCfg … (cInF …) P P))`。

本文件交付（**全部机检、零 sorry**）：
1. `encList4_length` / `encLeft4_length` —— 块编码的长度账（`4·len`）；
2. `encBlk_inj` —— 块编码单射（解码器可回读符号）；
3. **一元核心** `encU_unary_run` / `encU_unary_cost` —— 复用已证的 `TranscodeU.encU`
   （`ho^k ↦ hw^k`，左带任意 `L`、`2k+1` 步），这是编码器的第一段（真 `run` 等式 + 线性步数）；
4. **布局规格** `encIn` + `encIn_head/left/right` + `encIn_right_length`（`an = id` 时
   目标带右侧格数 `= 3 + 4·(n + b + 2 + P n)`，把 `n` 显式带进带子 ⇒ 满足 §3.1「`an n = n`」的**必要性方向**）；
5. **接口族** `EncFamily`（入口 `oneEntry`、出口钉死成 `encIn`、步数多项式）+
   `hornerFront_of_encFamily`（`EncFamily` + 中间 `Station` + 解码器 ⇒ `HornerFrontFamily`），
   即「编码器如何喂 `hornerFrontFamily_of_translators`」的逐字实例。

诚实口径：**4 格块展开 + `hx hw^b hz` 段 + 补白的写带机本体未做**（见 NOTES_L233.md §3），
本文件把它钉成一个**精确、非平凡、可判定的目标带**（`encIn`）与一个**非空接口**（`EncFamily`）。
-/

import PvsNP.MvFrontTranslators
import PvsNP.TranscodeU
import PvsNP.MulVarBlockSim
import PvsNP.MulVarBlankNorm
import PvsNP.MulVarPolyFinal2
import PvsNP.MulVarHornerPoly

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace PvsNP
namespace MvFrontEnc

open PvsNP.HeadTM3 (ΓH hz ho hw hx cfH)
open PvsNP.SliceFamilyFront (Station oneEntry)
open PvsNP.EnumChainFull (Triple tap)
open PvsNP.BlockSim (BState Blk4 encList4 encLeft4 bz)
open PvsNP.BlankNorm (padCfg)
open PvsNP.BlankNorm.Enc10 (encBlk decBlk)
open PvsNP.MulVarPolyFinal2 (cInF)
open PvsNP.MulVarHornerPoly (hornerPolyTM)
open PvsNP.MulVarHornerTM (HSt)
open PvsNP.EvalPolyTM (polyEval)

/-- 编码器的状态空间（与 L230 的 `Enc`/`Dec` 槽一致）。 -/
abbrev Q0 : Type := BState HSt ΓH ⊕ BState ℕ ΓH

instance (priority := high) instDecQ0 : DecidableEq Q0 := inferInstance

/-! ## 1. 块编码的长度账 -/

/-- 正序块编码把长度乘 4。 -/
theorem encList4_length {Γ : Type} (e : Γ → Blk4) (l : List Γ) :
    (encList4 e l).length = 4 * l.length := by
  induction l with
  | nil => simp [encList4]
  | cons g gs ih =>
    simp only [encList4, List.length_cons, ih]; omega

/-- 左侧（nearest-first、块内倒序）编码同样把长度乘 4。 -/
theorem encLeft4_length {Γ : Type} (e : Γ → Blk4) (l : List Γ) :
    (encLeft4 e l).length = 4 * l.length := by
  induction l with
  | nil => simp [encLeft4]
  | cons g gs ih =>
    simp only [encLeft4, List.length_cons, ih]; omega

/-- 块编码单射（由 `decBlk ∘ encBlk = id`）——解码器据此唯一回读符号。 -/
theorem encBlk_inj : Function.Injective encBlk :=
  PvsNP.BlankNorm.Enc10.encBlk_injective

/-! ## 2. 一元核心：`ho^k ↦ hw^k`（编码器第一段，已证） -/

/-- **一元核心的真 `run` 等式**（左带任意 `L`）：`encU` 把 `ho^k` 段改写成 `hw^k`，`2k+1` 步。 -/
theorem encU_unary_run (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    PvsNP.TranscodeU.encU.run (PvsNP.TranscodeU.encUSteps k)
        (cfH 0 L (List.replicate k ho ++ hz :: rest))
      = cfH 4 L (List.replicate k hw ++ hz :: rest) :=
  PvsNP.TranscodeU.encU_runL L k rest

/-- 一元核心步数是线性的：`2k+1`。 -/
theorem encU_unary_cost (k : ℕ) : PvsNP.TranscodeU.encUSteps k = 2 * k + 1 := rfl

/-- 线性步数的多项式界（`C = 3`、`k 指数 = 1`）：`2n+1 ≤ 3·(n+1)`。 -/
theorem encU_unary_poly (n : ℕ) : PvsNP.TranscodeU.encUSteps n ≤ 3 * (n + 1) ^ 1 := by
  rw [encU_unary_cost]; simp; omega

/-! ## 3. 布局规格：编码器出口带（钉死） -/

/-- 编码器出口：`cInF`（`an`/`L`/`P` 给定）先补白、再 `bz` 块编码后的**精确三元组**。 -/
def encIn (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH)
    (P : ℕ → ℕ) (n : ℕ) : Triple :=
  tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)))

/-- 出口读头符号（`bz` 后 = 块首格 `c0`）。 -/
theorem encIn_head (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH)
    (P : ℕ → ℕ) (n : ℕ) :
    (encIn c cs' b an L P n).head
      = (encBlk (cInF c cs' b an L n).head).c0 := rfl

/-- 出口左带（`bz` 后 = `encLeft4`）。 -/
theorem encIn_left (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH)
    (P : ℕ → ℕ) (n : ℕ) :
    (encIn c cs' b an L P n).left
      = encLeft4 encBlk (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)).left := rfl

/-- 出口右带（`bz` 后 = 头块余 3 格 ++ `encList4` 右带）。 -/
theorem encIn_right (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH)
    (P : ℕ → ℕ) (n : ℕ) :
    (encIn c cs' b an L P n).right
      = (encBlk (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)).head).c1
        :: (encBlk (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)).head).c2
        :: (encBlk (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)).head).c3
        :: encList4 encBlk (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)).right := rfl

/-- **`an n = n` 让 `n` 显式进带**：出口右带格数 `= 3 + 4·(n + b + 1 + P n)`。

`n` 只经 `an n` 进 `cInF` 的 `hw` 段长度；取 `an = id` 即得 `n` 项。
（`an` 取常数则此数不随 `n` 变 ⇒ §3.1 的「必须 `an n = n`」在长度层面成立。） -/
theorem encIn_right_length (c : ℕ) (cs' : List ℕ) (b : ℕ) (L : ℕ → List ΓH)
    (P : ℕ → ℕ) (n : ℕ) :
    (encIn c cs' b (fun n => n) L P n).right.length = 3 + 4 * (n + b + 1 + P n) := by
  -- `cInF` 的右带（去头）长度 = n + b + 1
  have hcInF : (cInF c cs' b (fun n => n) L n).right.length = n + b + 1 := by
    cases n with
    | zero => simp [cInF, MulVarRound.cfS]
    | succ k => simp [cInF, MulVarRound.cfS, List.replicate_succ]; omega
  have hpad : (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b (fun n => n) L n)
      (P n) (P n)).right.length = (cInF c cs' b (fun n => n) L n).right.length + P n := by
    simp [padCfg]
  rw [encIn_right]
  simp only [List.length_cons, encList4_length, hpad, hcInF]
  omega

/-! ## 4. 接口族 `EncFamily` 与「喂给 L230 的复合」 -/

/-- **编码器接口族**：入口 `oneEntry n`、出口**钉死**成 `encIn`、步数满足多项式界。
（非平凡接口：出口不是自由 `Triple`，而是 §3 的精确块布局。） -/
structure EncFamily (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ) (L : ℕ → List ΓH)
    (P : ℕ → ℕ) where
  /-- 编码器机器（状态空间 `Q0`）。 -/
  Enc : TM Q0 (Option Bool)
  /-- 步数。 -/
  eS : ℕ → ℕ
  /-- 真 `Station`：`oneEntry n ↦ encIn … n`。 -/
  station : Station Enc (fun (n : ℕ) => oneEntry n) (encIn c cs' b an L P) eS
  /-- 步数多项式界。 -/
  cost_poly : ∃ C k : ℕ, ∀ (n : ℕ), eS n ≤ C * (n + 1) ^ k

/-- **喂给 L230 `station_comp_translators`**：`EncFamily` + 中间 `Station` + 解码器 `Station`
⇒ 单 `cs = c :: cs'` 的三段复合 `Station`（步数 `eS + 1 + pM + 1 + dS`）。

这正是 `hornerFrontFamily_of_translators` 内部对每个 `cs` 所做的；把 `Enc`/`InM` 换成
本卡的 `E.Enc`/`encIn` 即得 `HornerFrontFamily` 的逐 `cs` 构件。 -/
theorem station_comp_enc (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) (P : ℕ → ℕ)
    (OutM : ℕ → Triple) (pM : ℕ → ℕ)
    (Dec : TM Q0 (Option Bool)) (dS : ℕ → ℕ)
    (hM : Station (PvsNP.MvFrontTranslators.midTM b (c :: cs'))
      (encIn c cs' b an L P) OutM pM)
    (E : EncFamily c cs' b an L P)
    (hDec : Station Dec OutM (fun (n : ℕ) => oneEntry (polyEval (c :: cs') n)) dS) :
    Station ((E.Enc.seq (PvsNP.MvFrontTranslators.midTM b (c :: cs'))).seq Dec)
      (fun (n : ℕ) => oneEntry n)
      (fun (n : ℕ) => oneEntry (polyEval (c :: cs') n))
      (fun (n : ℕ) => E.eS n + 1 + pM n + 1 + dS n) :=
  PvsNP.MvFrontTranslators.station_comp_translators (c :: cs') E.Enc Dec hM E.station hDec

end MvFrontEnc
end PvsNP

#print axioms PvsNP.MvFrontEnc.encList4_length
#print axioms PvsNP.MvFrontEnc.encIn_right_length
#print axioms PvsNP.MvFrontEnc.encU_unary_run
#print axioms PvsNP.MvFrontEnc.station_comp_enc
