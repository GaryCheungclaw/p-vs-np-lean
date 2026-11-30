import PvsNP.MulVarPadExact
import PvsNP.MulVarLandEnc

/-!
# L224 · `mulVar` 路线**无条件终装**：`mulVarPoly_final_closed`

本文件不改任何已存在 `.lean`。按 L221（`429f64f`）的配方把两段 `Station` 拼成
**无条件**的终装定理：整条 `run` 等式 + 出口带形，零假设。

## 关键修正（相对 L221 NOTES 的一处改进）

L221 说接缝「只要 `nB ≤ iF`」。实际上**右带**还差一个条件，且它是免费的：

- 后段入口是 `padCfg (mvEraseFin b) (cInB …) (nB) (nB)`——右带被补了 `nB` 格 `hz`，
  编码后是 `(some false)^{4·nB}`，**不是** `none`，`PaddedTape` 吸收不了。
  所以右带必须**逐字相等**（不是「只差远端空白」）。
- 前段出口右带后缀是 `encList4 (tlOf R ++ hz^{jF})`，后段入口是
  `encList4 (tlOf R' ++ hz^{nB})`（`hx` 之后的尾巴一致）。要逐字相等需
  `1 + jF = cc + nB`，故取 **`cc n := 1 + jF n - nB n`**，并要求 `nB ≤ jF`。
- `nB ≤ iF` **和** `nB ≤ jF` 都由 `blockSim_run_aux` 的**对称**不变式
  `i + k ≥ n ∧ j + k ≥ n`（`n := nF + nB`、`k := nF`）免费给出。

于是整条接缝是**三元组逐字相等**（`p = q = 0`），`PaddedTape` 只用自反性。

| 定理 | 内容 |
|---|---|
| `blankR_pos` | `0 < r ⇒ 0 < blankR cs b r a`（前段左空白前缀非空，`a+b+2 ≥ 2`） |
| `padCfg_cfS_eq` / `padCfg_cfH_eq` | `padCfg` 作用在 `cfS`/`cfH` 上的显式形 |
| `hdOf_eq` | `hdOf (hw^i ++ (hx :: X))` 与 `X` 无关（只看 `i` 是否为 0） |
| `flat_zero` / `flat_succ` | `tlOf` 之后的右带尾：`hw^k ++ (hx :: R) ++ hz^j` 的平面形 |
| `right_band_raw` | 右带逐字相等（`cc + nB = 1 + jF`） |
| `mulVarPoly_final_closed` | 无条件：`∃ In Mid Out p q, ∀ n, run 等式 ∧ 出口 `PaddedTape`` |

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

**未做（诚实口径）**：步数的四次界（`pc` 系数无上界，见 `NOTES_L224.md`）；
本文件给出的是「步数 = `11·nF + 1 + 1 + 11·nB + 1`」的显式形式，四次多项式界需要
对 `an`/`b`/系数加界，未在此卡内落地。
-/

namespace PvsNP
namespace MulVarPolyClosed

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlockSim (encList4 encLeft4 encList4_cons encLeft4_cons)
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10
open PvsNP.HeadTM3
open PvsNP.MulVarRound
open PvsNP.MulVarHornerPoly
open PvsNP.MulVarErase
open PvsNP.MulVarBlockFin
open PvsNP.MulVarPolyStationFix
open PvsNP.MulVarPolyFinal2
open PvsNP.MulVarPolyFinal3
open PvsNP.MulVarPadExact
open PvsNP.MulVarLandEnc
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape paddedTape_refl)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 前段左空白前缀非空 -/

/-- **`blankR` 在其非零下标上为正**（`(r+1, a)` 分支是 `(a+b+2) + …`）。 -/
theorem blankR_pos (cs : List ℕ) (b : ℕ) : ∀ (r a : ℕ), 0 < r → 0 < blankR cs b r a
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | (r + 1), a, _ => by
      show 0 < (a + b + 2) + blankR cs b r (a * b + pc cs (r + 1))
      omega

/-! ## 2. `padCfg` 的显式形 -/

/-- `padCfg` 作用在显式四元组上（`M.blank = hz`）。 -/
theorem padCfg_mk_eq {Q : Type} (M : TM Q ΓH) (hbl : M.blank = hz) :
    ∀ (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) (i j : ℕ),
      padCfg M ⟨q, l, a, r⟩ i j
        = ⟨q, l ++ List.replicate i hz, a, r ++ List.replicate j hz⟩ := by
  intro q l a r i j
  simp only [padCfg, hbl]

/-- `padCfg` 作用在 `cfS` 上：左带 `l ++ hz^i`、头 `hdOf R`、右带 `tlOf R ++ hz^j`。 -/
theorem padCfg_cfS_eq {Q : Type} (M : TM Q ΓH) (hbl : M.blank = hz) :
    ∀ (q : Q) (l R : List ΓH) (i j : ℕ),
      padCfg M (cfS q l R) i j
        = ⟨q, l ++ List.replicate i hz, hdOf R, tlOf R ++ List.replicate j hz⟩ := by
  intro q l R i j
  rw [cfS_hdTl]
  exact padCfg_mk_eq M hbl q l (hdOf R) (tlOf R) i j

/-- `padCfg` 作用在 `cfH` 上（同上）。 -/
theorem padCfg_cfH_eq (M : TM ℕ ΓH) (hbl : M.blank = hz) :
    ∀ (q : ℕ) (l R : List ΓH) (i j : ℕ),
      padCfg M (cfH q l R) i j
        = ⟨q, l ++ List.replicate i hz, hdOf R, tlOf R ++ List.replicate j hz⟩ := by
  intro q l R i j
  rw [cfH_mk]
  exact padCfg_mk_eq M hbl q l (hdOf R) (tlOf R) i j

/-! ## 3. 头格：只看 `hw` 前缀长度是否为 0 -/

/-- `hdOf (hw^i ++ (hx :: X))` 与 `X` 无关。 -/
theorem hdOf_eq (i : ℕ) (X Y : List ΓH) :
    hdOf (List.replicate i hw ++ (hx :: X)) = hdOf (List.replicate i hw ++ (hx :: Y)) := by
  cases i with
  | zero => rfl
  | succ k => simp [List.replicate_succ, hdOf]

/-! ## 4. 右带尾：`tlOf` 之后的平面形 -/

/-- `hw` 前缀为 0：`tlOf (hx :: R) = R`。 -/
theorem flat_zero (b n j : ℕ) :
    tlOf (hx :: (List.replicate b hw ++ List.replicate n hz)) ++ List.replicate j hz
      = List.replicate b hw ++ List.replicate (n + j) hz := by
  simp only [tlOf, List.append_assoc, List.replicate_add]

/-- `hw` 前缀非 0：`tlOf` 之后剩 `hw^{k} ++ (hx :: R)`。 -/
theorem flat_succ (k b n j : ℕ) :
    tlOf (List.replicate (k + 1) hw ++ (hx :: (List.replicate b hw ++ List.replicate n hz)))
        ++ List.replicate j hz
      = List.replicate k hw ++ (hx :: (List.replicate b hw ++ List.replicate (n + j) hz)) := by
  rw [List.replicate_succ, List.cons_append]
  simp only [tlOf, List.append_assoc, List.cons_append, List.replicate_add]

/-- **右带逐字相等**：`cc + nB = 1 + jF` 时，前段出口右带后缀
`tlOf (hw^i ++ (hx :: (hw^b ++ [hz]))) ++ hz^{jF}` 与后段入口右带后缀
`tlOf (hw^i ++ (hx :: (hw^b ++ hz^{cc}))) ++ hz^{nB}` 逐字相等（`i` 即 `valR`）。 -/
theorem right_band_raw (b i jF cc nB : ℕ) (h : cc + nB = 1 + jF) :
    tlOf (List.replicate i hw ++ (hx :: (List.replicate b hw ++ [hz])))
        ++ List.replicate jF hz
      = tlOf (List.replicate i hw ++ (hx :: (List.replicate b hw ++ List.replicate cc hz)))
        ++ List.replicate nB hz := by
  cases i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rw [show ([hz] : List ΓH) = List.replicate 1 hz from rfl,
        flat_zero, flat_zero, h]
  | succ k =>
    rw [show ([hz] : List ΓH) = List.replicate 1 hz from rfl,
        flat_succ, flat_succ, h]

/-! ## 5. 左带逐字相等（`left_seam` 的直接后果） -/

/-- **左带逐字相等**：`P' = hz^{blankR-1} ++ L ++ hz^{iF-nB}`、`1 ≤ blankR`、`nB ≤ iF` 时，
后段入口左带 `hz :: P' ++ hz^{nB}` 与前段出口左带 `hz^{blankR} ++ L ++ hz^{iF}` 相同。 -/
theorem left_band_eq (blankR iF nB : ℕ) (L : List ΓH) (hb : 1 ≤ blankR) (hi : nB ≤ iF) :
    (hz :: (List.replicate (blankR - 1) hz ++ L ++ List.replicate (iF - nB) hz))
        ++ List.replicate nB hz
      = List.replicate blankR hz ++ L ++ List.replicate iF hz := by
  rw [List.cons_append,
      left_seam L (blankR - 1) iF nB hi,
      Nat.sub_add_cancel hb]

/-! ## 6. 无条件终装 -/

/-- **`mulVarPoly_final_closed`**：**无条件**整条 `run` 等式 + 出口带形。

给定系数 `c :: cs'`、基数 `b`、前段输入规模 `an`、前段左带 `L`，存在入口/交接/出口
三元组与两段步数，使终机 `mulPolyPolyEraseFin c cs' b` 从入口跑 `p + 1 + q` 步落接受态，
出口带子是 `Out n` 的「只差远端空白」加宽版。零额外假设。 -/
theorem mulVarPoly_final_closed (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) :
    ∃ In _Mid Out : ℕ → Triple, ∃ p q : ℕ → ℕ, ∀ n,
      ∃ l : List (Option Bool), ∃ a : Option Bool, ∃ r : List (Option Bool),
        (mulPolyPolyEraseFin c cs' b).run (p n + 1 + q n)
            (ofTap (mulPolyPolyEraseFin c cs' b).start (In n))
          = ⟨(mulPolyPolyEraseFin c cs' b).accept, l, a, r⟩ ∧
          PaddedTape (Out n) ⟨l, a, r⟩ := by
  -- 前段补白抬到 `nF + nB`，`hP` 现成
  have hP : ∀ n, nF c cs' b an n ≤ nF c cs' b an n + nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n :=
    fun n => Nat.le_add_right _ _
  -- `blockSim_run_aux` 取坐标（保留不变式 `hi`/`hj`）
  choose iF jF hi hj hrun using fun n =>
    blockSim_run_aux (hornerPolyTM (c :: cs') b) encBlk decBlk decBlk_encBlk
      (nF c cs' b an n + nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n)
      (nF c cs' b an n) (cInF c cs' b an L n) (hP n)
      (fun k hk => hornerPoly_noHalt c cs' b (an n) (L n) k (by simpa [nF] using hk))
  -- 不变式 `i + k ≥ n`、`j + k ≥ n`（`k = nF`、`n = nF + nB`）⇒ `nB ≤ iF`、`nB ≤ jF`
  have hile : ∀ n, nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n ≤ iF n :=
    fun n => leftover_ge_nB (iF n) (nF c cs' b an n) _ (hrun n).1
  have hjle : ∀ n, nB b (fun n => valR (c :: cs') b (c :: cs').length (an n)) n ≤ jF n :=
    fun n => leftover_ge_nB (jF n) (nF c cs' b an n) _ (hrun n).2.1
  -- 两个自由参数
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
  -- 后段 `Station`
  obtain ⟨iFB, jFB, hBst⟩ := mvEraseFin_back_station_closed b m cc P' hcc
  -- 接缝：前段出口三元组 = 后段入口三元组（逐字）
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
  -- 把后段入口换成前段出口，两段复合
  rw [← hseam] at hBst
  refine ⟨
    (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
      (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n)
        (nF c cs' b an n + nB b m n) (nF c cs' b an n + nB b m n)))),
    (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
      (padCfg (hornerPolyTM (c :: cs') b)
        ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
        (iF n) (jF n)))),
    (fun n => tap (bz (mvEraseFin b) encBlk
      (padCfg (mvEraseFin b) ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n))
        (iFB n) (jFB n)))),
    (fun n => 11 * nF c cs' b an n + 1), (fun n => 11 * nB b m n + 1), ?_⟩
  intro n
  exact mulVarPoly_final (p := fun n => 11 * nF c cs' b an n + 1)
    (q := fun n => 11 * nB b m n + 1) c cs' b hFst hBst n

end MulVarPolyClosed
end PvsNP

#print axioms PvsNP.MulVarPolyClosed.blankR_pos
#print axioms PvsNP.MulVarPolyClosed.padCfg_cfS_eq
#print axioms PvsNP.MulVarPolyClosed.padCfg_cfH_eq
#print axioms PvsNP.MulVarPolyClosed.hdOf_eq
#print axioms PvsNP.MulVarPolyClosed.flat_zero
#print axioms PvsNP.MulVarPolyClosed.flat_succ
#print axioms PvsNP.MulVarPolyClosed.right_band_raw
#print axioms PvsNP.MulVarPolyClosed.left_band_eq
#print axioms PvsNP.MulVarPolyClosed.mulVarPoly_final_closed
