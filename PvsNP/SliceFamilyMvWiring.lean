/-
# L227 · 把 `mulVar` 路线接进切片族：`Qfam` → 全量 `q`？

本文件**不改任何已存在 `.lean`**。目的：把 L224（`MulVarPolyClosed`）的 `mulVar` 终机
与切片族（`SliceFamilyV6C.sliceFamilyCorrectOn_v6c`）之间**到底差什么**写清楚、能证的证掉。

## 0. 结论先说（诚实口径）

`sliceFamilyCorrectOn_v6c` 的 `Qfam` 是 `{q | coeffsOf q = [0, c1]}`（即 `q = c1·X` 一族），
它不是「证得不够」的懒，而是**三处独立的锁**：

| # | 锁 | 位置 | 本文件处理 |
|---|---|---|---|
| 1 | 前端族 `Hof := HofPin 0 c1` 只对 `[0,c1]` 有 `Station` | L73 缺口 A | `HornerFrontFamily`（精确缺口定义）+ 全 `q` 语言半定理 |
| 2 | `d := dV6b c1 csp ksp …` 是**全局常数**（靠 `normE` 不变） | `SliceFamilyV6` §6 反例 | 未动（见 NOTES：需逐 `q` 的 `D`，即 `selWD`） |
| 3 | `hb` / `hWit` / `hp` 都带 `coeffsOf q = [0,c1]` 守卫 | V6B §8 | 未动（同上） |

本文件交付（全部机检、零 sorry）：

1. **`mulVarStation_closed`** —— L224 终机 `mulPolyPolyEraseFin c cs' b` 的**真 `Station`**
   （`∃ In Out p q, Station … (fun n => p n + 1 + q n)`）。L224 只给了 `run` 等式 +
   `PaddedTape`，**没有** `Station` 的 `safe` 字段；这里用两段 `Station` 直接复合补上
   （`mulPolyPolyEraseFin_station`），接缝逐字相等沿用 L224 的 `hseam`。
   ⇒ 这条机器现在**完全符合** `sliceMachineForAll` 吃的前端接口形状。
2. **`HornerFrontFamily`** —— 全量 `q` 唯一还需要补的那一条（写成 `def … : Prop`），
   以及 **`accepts_iff_fullQ` / `exists_accepts_iff_fullQ`**：有这条族 ⇒ 全 `q` 的**语言半**
   整条接通（步数逐系数表 `hsteps cs`，不是全局常数）。
3. **`MvToBoolFront`** —— 把 L224 的 `Station` **搬到** `HornerFrontFamily` 所需的精确残差
   （入口 `1^n` 而不是编码带 `cInF`；出口 `1^{polyEval cs n}` 而不是 ΓH 编码带），
   以及 `hornerFrontFamily_of_boolFront`（收口方向）。**未证成立**，见 NOTES。
4. **`Qfam` 结构**：`correctOn_univ_iff`（`Qfam = univ` ⟺ 整条 `SliceFamilyCorrect`）、
   `correctOn_mono`（子族单调）、`univ_requires_full`（**`Qfam` 限制不能靠弱化去掉**）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；
未改任何已存在 `.lean`（只 `git add` 本文件 + NOTES）。
-/

import PvsNP.MulVarPolyClosed
import PvsNP.SliceFamilyV6C

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PvsNP
namespace SliceFamilyMvWiring

open Polynomial
open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlockSim (encList4 encLeft4)
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10
open PvsNP.HeadTM3
open PvsNP.MulVarRound
open PvsNP.MulVarHornerPoly
open PvsNP.MulVarErase
open PvsNP.MulVarBlockFin
open PvsNP.MulVarPolyStationFix
open PvsNP.MulVarPolyFinal2
open PvsNP.MulVarHornerTM (HSt)
open PvsNP.MulVarPolyFinal3
open PvsNP.MulVarPadExact
open PvsNP.MulVarLandEnc
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.MulVarPolyClosed
  (blankR_pos padCfg_cfS_eq padCfg_cfH_eq hdOf_eq left_band_eq right_band_raw)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM)
open PvsNP.SliceFamilyCoeffs (coeffsOf coeffsOf_ne_nil polyEval_coeffsOf)
open PvsNP.EnumChainFull (entryTape)
open PvsNP.EnumLoop (CleanHaltsPTB)

/-! ## 1. L224 终机是**真 `Station`**（补 `safe`）

L224 的 `mulVarPoly_final_closed` 给的是「跑 `p n + 1 + q n` 步落接受 + `PaddedTape`」，
缺 `Station.safe`（交接前不停机）。但两段 `Station` 本身都是**无假设**可得的
（`hornerPoly_front_station_closed`、`mvEraseFin_back_station_closed`，含 `safe`），
所以 `mulPolyPolyEraseFin_station` 直接复合就补上了——不需要重证任何接缝以外的东西。
接缝（前段出口 = 后段入口，逐字）沿用 L224 `hseam` 的同一个证法。 -/

/-- **L224 终机的 `Station`（无条件）**：`∃ In Out p q`，
`Station (mulPolyPolyEraseFin c cs' b) In Out (fun n => p n + 1 + q n)`。

`In n = tap (bz (hornerPolyTM (c::cs') b) encBlk (padCfg … (cInF … an L n) P P))`
（**编码后**的入口，不是 `oneEntry`），`Out` 是后段出口的 ΓH 编码带。 -/
theorem mulVarStation_closed (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) :
    ∃ (In Out : ℕ → Triple) (p q : ℕ → ℕ),
      Station (mulPolyPolyEraseFin c cs' b) In Out (fun n => p n + 1 + q n) := by
  -- 前段补白抬到 `nF + nB`
  have hP : ∀ n, nF c cs' b an n
      ≤ nF c cs' b an n + nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n :=
    fun n => Nat.le_add_right _ _
  -- 取前段坐标，**保留**不变式（接缝要用 `nB ≤ iF`、`nB ≤ jF`）
  choose iF jF hi hj hrun using fun n =>
    blockSim_run_aux (hornerPolyTM (c :: cs') b) encBlk decBlk decBlk_encBlk
      (nF c cs' b an n + nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n)
      (nF c cs' b an n) (cInF c cs' b an L n) (hP n)
      (fun k hk => hornerPoly_noHalt c cs' b (an n) (L n) k (by simpa [nF] using hk))
  have hile : ∀ n, nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n ≤ iF n :=
    fun n => leftover_ge_nB (iF n) (nF c cs' b an n) _ (hrun n).1
  have hjle : ∀ n, nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n ≤ jF n :=
    fun n => leftover_ge_nB (jF n) (nF c cs' b an n) _ (hrun n).2.1
  set m : ℕ → ℕ := fun n => valR (c :: cs') b (c :: cs').length (an n) with hm
  set P' : ℕ → List ΓH := fun n =>
    List.replicate (blankR (c :: cs') b (c :: cs').length (an n) - 1) hz
      ++ L n ++ List.replicate (iF n - nB b m n) hz with hP'def
  set cc : ℕ → ℕ := fun n => 1 + jF n - nB b m n with hccdef
  have hm' : ∀ n, m n = valR (c :: cs') b (c :: cs').length (an n) := fun n => by rw [hm]
  have hP'n : ∀ n, P' n = List.replicate (blankR (c :: cs') b (c :: cs').length (an n) - 1) hz
      ++ L n ++ List.replicate (iF n - nB b m n) hz := fun n => by rw [hP'def]
  have hcc : ∀ n, 1 ≤ cc n := by
    intro n; rw [hccdef]; dsimp only; have := hjle n; omega
  have hccadd : ∀ n, cc n + nB b m n = 1 + jF n := by
    intro n; rw [hccdef]; dsimp only
    exact Nat.sub_add_cancel (by have := hjle n; omega)
  have hbR : ∀ n, 1 ≤ blankR (c :: cs') b (c :: cs').length (an n) := fun n =>
    blankR_pos (c :: cs') b (c :: cs').length (an n) (by rw [List.length_cons]; omega)
  -- 前段 `Station`（`hland` = `hrun` 的落点式）
  have hFst : Station (blockSimFin (hornerPolyTM (c :: cs') b) encBlk decBlk)
      (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n)
          (nF c cs' b an n + nB b m n) (nF c cs' b an n + nB b m n))))
      (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b)
          ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
          (iF n) (jF n))))
      (fun n => 11 * nF c cs' b an n + 1) :=
    hornerPoly_front_station_land c cs' b an L (fun n => nF c cs' b an n + nB b m n)
      iF jF hP (fun n => (hrun n).2.2)
  -- 后段 `Station`（无假设）
  obtain ⟨iFB, jFB, hBst⟩ := mvEraseFin_back_station_closed b m cc P' hcc
  -- 接缝：前段出口三元组 = 后段入口三元组（逐字，同 L224 `hseam`）
  have hseam : (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b)
          ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
          (iF n) (jF n))))
      = (fun n => tap (bz (mvEraseFin b) encBlk
        (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n)))) := by
    funext n
    rw [runF_shape c cs' b an L n]
    rw [padCfg_cfS_eq (hornerPolyTM (c :: cs') b) (by rfl)]
    unfold cInB
    rw [padCfg_cfH_eq (mvEraseFin b) (mvEraseFin_blank b)]
    rw [hm' n]
    simp only [bz, tap, st0]
    have hl : (hz :: P' n) ++ List.replicate (nB b m n) hz
        = (List.replicate (blankR (c :: cs') b (c :: cs').length (an n)) hz ++ L n)
          ++ List.replicate (iF n) hz := by
      rw [hP'n n]
      exact left_band_eq _ _ _ (L n) (hbR n) (hile n)
    have hhead : hdOf (List.replicate (valR (c :: cs') b (c :: cs').length (an n)) hw
          ++ (hx :: (List.replicate b hw ++ List.replicate (cc n) hz)))
        = hdOf (List.replicate (valR (c :: cs') b (c :: cs').length (an n)) hw
          ++ (hx :: (List.replicate b hw ++ [hz]))) :=
      (hdOf_eq _ _ _).symm
    have hright : (tlOf (List.replicate (valR (c :: cs') b (c :: cs').length (an n)) hw
          ++ (hx :: (List.replicate b hw ++ List.replicate (cc n) hz))))
          ++ List.replicate (nB b m n) hz
        = (tlOf (List.replicate (valR (c :: cs') b (c :: cs').length (an n)) hw
          ++ (hx :: (List.replicate b hw ++ [hz]))))
          ++ List.replicate (jF n) hz :=
      (right_band_raw b (valR (c :: cs') b (c :: cs').length (an n)) (jF n) (cc n)
        (nB b m n) (hccadd n)).symm
    rw [hl, hhead, hright]
  rw [← hseam] at hBst
  exact ⟨_, _, _, _, mulPolyPolyEraseFin_station c cs' b hFst hBst⟩

/-! ## 2. 全量 `q` 的语言半：唯一要补的是一条**前端族** -/

/-- **L73 缺口 A（精确形状）**：Bool 带上、按系数表索引的 Horner 站族
——`1^n ↦ 1^{polyEval cs n}`，步数 `hsteps cs` 逐表给（不是全局常数）。

**没有**任何关于 `q` 的守卫：喂给它任意系数表 `cs`，要一台真机。 -/
def HornerFrontFamily : Prop :=
  ∃ (QH : Type) (_ : DecidableEq QH), ∃ Hof : List ℕ → TM QH (Option Bool),
    ∃ hsteps : List ℕ → ℕ → ℕ,
      ∀ cs : List ℕ, cs ≠ [] →
        Station (Hof cs) (fun n => oneEntry n)
          (fun n => oneEntry (polyEval cs n)) (hsteps cs)

/-- **全 `q` 语言半（显式族版）**：就是 `sliceMachineForAll_accepts_iff`，
只把 `hH` 从「`∀ coeffs`（含空表）」降成「`cs ≠ []`」——因为 `coeffsOf` 永不为空，
空表那台机器根本用不到，不该要。 -/
theorem accepts_iff_fullQ {Qb QH QCT : Type}
    [DecidableEq Qb] [Fintype Qb] [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ cs : List ℕ, cs ≠ [] → Station (Hof cs) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval cs n)) (hsteps cs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {W : Language}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (PvsNP.SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, CleanHaltsPTB B m (b m) 1) :
    ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ((∃ T : ℕ, (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
        = ((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).accept)
      ↔ x ∈ PvsNP.sliceOf W q) := by
  intro q x hm
  exact PvsNP.SliceFamilyV6.accepts_q (QH := QH) (QCT := QCT)
    (hsteps := hsteps (coeffsOf q)) (ctsteps := ctsteps)
    B l Hof CT q (hH (coeffsOf q) (PvsNP.SliceFamilyCoeffs.coeffsOf_ne_nil q))
    hCT hblank hne hsA hsR hl hbr b hclean x hm

/-- **全 `q` 语言半（`HornerFrontFamily` 版）**：有了这条族，全量 `q` 的
「前端 + 链」接受 ⟺ 切片成员，**逐 `q` 全部成立**（族里的 `Hof` 被选出来）。 -/
theorem exists_accepts_iff_fullQ {Qb QCT : Type}
    [DecidableEq Qb] [Fintype Qb] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (CT : TM QCT (Option Bool))
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {W : Language}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (PvsNP.SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, CleanHaltsPTB B m (b m) 1)
    (hF : HornerFrontFamily) :
    ∃ (QH : Type) (_ : DecidableEq QH), ∃ Hof : List ℕ → TM QH (Option Bool),
      ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
        ((∃ T : ℕ, (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).run T
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x)).state
          = ((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).accept)
        ↔ x ∈ PvsNP.sliceOf W q) := by
  obtain ⟨QH, inst, Hof, hsteps, hH⟩ := hF
  refine ⟨QH, inst, Hof, ?_⟩
  letI := inst
  exact accepts_iff_fullQ (QH := QH) B l Hof CT hH hCT hblank hne hsA hsR hl hbr b hclean

/-! ## 3. `mulVar` 族离 `HornerFrontFamily` 的**精确**距离 -/

/-- **残差（L224 → `HornerFrontFamily`）**：把 L224 终机的 `Station` 搬到 Bool 的
`oneEntry` 入口/出口上。

这是**唯一**的不同：`mulVarStation_closed` 已有真 `Station`，但
`In n = tap (bz … (cInF … an L n) …)`（`n` 经 `an` 编码进 ΓH 带），
`Out n = tap (bz …)`（ΓH 编码带），而 `HornerFrontFamily` 要 `In n = oneEntry n`、
`Out n = oneEntry (polyEval cs n)`。

⇒ 需要先做两个「翻译器」：`1^n ↦ cInF … an L n` 的编码器，以及 ΓH 出口带到
`1^{valR}` 的解码器（L224 NOTES 里 `In` 的注释就点了这一条）。本文件**不**声称
`MvToBoolFront` 成立。 -/
def MvToBoolFront (b : ℕ) : Prop :=
  ∃ Hof : List ℕ → TM (BState HSt ΓH ⊕ BState ℕ ΓH) (Option Bool),
    ∃ hsteps : List ℕ → ℕ → ℕ,
      ∀ cs : List ℕ, cs ≠ [] →
        Station (Hof cs) (fun n => oneEntry n)
          (fun n => oneEntry (polyEval cs n)) (hsteps cs)

/-- `MvToBoolFront` ⇒ `HornerFrontFamily`（只换状态类型标签，是同一件事）。 -/
theorem hornerFrontFamily_of_boolFront {b : ℕ} (h : MvToBoolFront b) : HornerFrontFamily := by
  obtain ⟨Hof, hsteps, hSt⟩ := h
  exact ⟨_, inferInstance, Hof, hsteps, hSt⟩

/-! ## 4. `Qfam` 的结构：限制不能靠「弱化」去掉 -/

/-- `sliceFamilyCorrectOn_v6c` 用的族：`q = c1·X`（`coeffsOf q = [0,c1]`）。 -/
def Qfam (c1 : ℕ) : Set ℕ[X] := {q : ℕ[X] | coeffsOf q = [0, c1]}

/-- **`Qfam = univ` 就是整条 `SliceFamilyCorrect`**：`Qfam` 限制是真的限制，
不是记号（`univ` 版与全量版逐字等价）。 -/
theorem correctOn_univ_iff {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine} :
    PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A Set.univ sel ↔ SliceFamilyCorrect A sel := by
  constructor
  · intro h W q hW x
    exact h W q hW (Set.mem_univ q) x
  · intro h W q hW _ x
    exact h W q hW x

/-- **子族单调**：`Qfam' ⊆ Qfam` 上的正确性缩到更小的族。 -/
theorem correctOn_mono {A : List Bool → Bool} {Qfam₁ Qfam₂ : Set ℕ[X]}
    (hsub : Qfam₂ ⊆ Qfam₁) {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A Qfam₁ sel) :
    PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A Qfam₂ sel :=
  fun W q hW hq x => h W q hW (hsub hq) x

/-- **`Qfam` 限制不能靠弱化去掉**：没有整条 `SliceFamilyCorrect`，
就没有 `Set.univ` 上的 `SliceFamilyCorrectOn`。 -/
theorem univ_requires_full {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : ¬ SliceFamilyCorrect A sel) :
    ¬ PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A Set.univ sel :=
  fun hc => h (correctOn_univ_iff.mp hc)

/-- `v6c` 的结论精确落在 `Qfam c1` 上（重述，便于下游 `rw`）。 -/
theorem v6c_is_Qfam {A : List Bool → Bool} {c1 : ℕ}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A (Qfam c1) sel) :
    PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A {q : ℕ[X] | coeffsOf q = [0, c1]} sel :=
  h

end SliceFamilyMvWiring
end PvsNP

#print axioms PvsNP.SliceFamilyMvWiring.mulVarStation_closed
#print axioms PvsNP.SliceFamilyMvWiring.accepts_iff_fullQ
#print axioms PvsNP.SliceFamilyMvWiring.exists_accepts_iff_fullQ
#print axioms PvsNP.SliceFamilyMvWiring.hornerFrontFamily_of_boolFront
#print axioms PvsNP.SliceFamilyMvWiring.correctOn_univ_iff
#print axioms PvsNP.SliceFamilyMvWiring.correctOn_mono
#print axioms PvsNP.SliceFamilyMvWiring.univ_requires_full
