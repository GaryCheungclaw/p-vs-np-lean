import PvsNP.MulVarPolyFinal2

/-!
# L217 · 收尾：`cfS` 右尾公式 + `align_left` + 终机装配（`hland` 单点收口）

本文件只做**纯列表代数**与**装配层**，不改任何已存在 `.lean`。

| 定理 / 定义 | 内容 |
|---|---|
| `cfS_right_rep` | `cfS` 在 `hw^m ++ (hx :: rest)` 上的右带（`m=0` / `m≥1` 两支） |
| `align_left` | 前段出口左带与后段入口左带**逐字相等**的纯列表代数 |
| `hornerPoly_front_station_land` | 直接把 `hout` 填掉（`Out := tap …`，`PaddedTape` 自反），只留 `hland` |
| `mvEraseFin_back_station_land` | 同上（后段） |
| `mulPolyPolyEraseFin` | 终机：`hornerPolyTM (c::cs') b` ▸ `mvEraseFin b`（同一块编码） |
| `mulPolyPolyEraseFin_station` | 两段 `Station` ⇒ 终机 `Station`（步数 `p+1+q`） |
| `mulVarPoly_final` | 终机整条 `run` 等式 + 出口带形（`PaddedTape`） |

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MulVarPolyFinal3

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.MulVarBlockFin
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10
open PvsNP.MulVarHornerPoly
open PvsNP.MulVarHornerTM
open PvsNP.MulVarRound
open PvsNP.MulVarErase
open PvsNP.MulVarErasePad
open PvsNP.HeadTM3
open PvsNP.MulVarPolySeam
open PvsNP.MulVarPolyStationFix
open PvsNP.MulVarPolyAssemble
open PvsNP.MulVarPolyFinal2
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape paddedTape_refl)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. `cfS` 右尾公式 -/

/-- **`cfS` 在 `hw^m ++ (hx :: rest)` 上的右带**：`m = 0` 时读头就是 `hx`、右带 `rest`；
`m = k+1` 时读头 `hw`、右带 `hw^k ++ (hx :: rest)`。与 `cfS_left_rep` / `cfS_head_rep` 配套。 -/
theorem cfS_right_rep {Q' : Type} (q : Q') (L : List ΓH) (m : ℕ) (rest : List ΓH) :
    (cfS q L (List.replicate m hw ++ (hx :: rest))).right
      = match m with
        | 0 => rest
        | (k + 1) => List.replicate k hw ++ (hx :: rest) := by
  cases m <;> rfl

/-! ## 2. 左带对齐（纯列表代数） -/

/-- **左带逐字对齐**：设 `blankR = k+1`（前段左空白前缀非空）、`NB ≤ iF`。则
`hz :: (hz^k ++ L ++ hz^{iF-NB}) ++ hz^NB = hz^{k+1} ++ L ++ hz^iF`。
即后段入口 `cfH 0 (hz :: P')`（`P' = hz^k ++ L ++ hz^{iF-NB}`，再右端陪补 `NB`）
与前段出口（左空白 `hz^{k+1} ++ L`，再右端陪补 `iF`）逐字相等。 -/
theorem align_left (L : List ΓH) (k iF NB : ℕ) (hNB : NB ≤ iF) :
    hz :: ((List.replicate k hz ++ L ++ List.replicate (iF - NB) hz)
        ++ List.replicate NB hz)
      = List.replicate (k + 1) hz ++ L ++ List.replicate iF hz := by
  have hNB' : List.replicate (iF - NB) hz ++ List.replicate NB hz = List.replicate iF hz := by
    rw [← List.replicate_add, Nat.sub_add_cancel hNB]
  simp only [List.replicate_succ, List.cons_append, List.append_assoc, hNB']

/-! ## 3. 前段 `Station`：`hout` 填掉，只留 `hland` -/

/-- **前段 `Station`（`hland` 单点版）**：取 `Out n := tap (bz … (padCfg … (iF n) (jF n)))`，
`hout` 由 `paddedTape_refl` 免费给出；只剩 `hland`（块模拟落点对齐）。 -/
theorem hornerPoly_front_station_land (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) (P : ℕ → ℕ) (iF jF : ℕ → ℕ)
    (hP : ∀ n, nF c cs' b an n ≤ P n)
    (hland : ∀ n, (blockSim (hornerPolyTM (c :: cs') b) encBlk decBlk).run
        (11 * nF c cs' b an n)
        (bz (hornerPolyTM (c :: cs') b) encBlk
          (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)))
        = bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b)
              ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
              (iF n) (jF n))) :
    Station (blockSimFin (hornerPolyTM (c :: cs') b) encBlk decBlk)
      (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n))))
      (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
        (padCfg (hornerPolyTM (c :: cs') b)
          ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
          (iF n) (jF n))))
      (fun n => 11 * nF c cs' b an n + 1) :=
  hornerPoly_front_station c cs' b an L P _ iF jF hP hland
    (fun _ => paddedTape_refl _)

/-! ## 4. 后段 `Station`：`hout` 填掉，只留 `hland` -/

/-- **后段 `Station`（`hland` 单点版）**：`Out n := tap (bz … (padCfg … (iFB n) (jFB n)))`，
`hout` 自反；只剩 `hland`。 -/
theorem mvEraseFin_back_station_land (b : ℕ) (m cc : ℕ → ℕ) (P' : ℕ → List ΓH)
    (iFB jFB : ℕ → ℕ) (hcc : ∀ n, 1 ≤ cc n)
    (hland : ∀ n, (blockSim (mvEraseFin b) encBlk decBlk).run (11 * nB b m n)
        (bz (mvEraseFin b) encBlk
          (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n)))
        = bz (mvEraseFin b) encBlk
            (padCfg (mvEraseFin b)
              ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n))) :
    Station (blockSimFin (mvEraseFin b) encBlk decBlk)
      (fun n => tap (bz (mvEraseFin b) encBlk
        (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n))))
      (fun n => tap (bz (mvEraseFin b) encBlk
        (padCfg (mvEraseFin b)
          ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n))))
      (fun n => 11 * nB b m n + 1) :=
  mvEraseFin_back_station b m cc P' _ iFB jFB hcc hland
    (fun _ => paddedTape_refl _)

/-! ## 5. 终机：`hornerPolyTM (c::cs') b` ▸ `mvEraseFin b` -/

/-- **终机**：前段多项式求值 `hornerPolyTM (c::cs') b`，后段末轮抹模板 `mvEraseFin b`，
两端共用 `Enc10` 块编码（`encBlk / decBlk`）。 -/
def mulPolyPolyEraseFin (c : ℕ) (cs' : List ℕ) (b : ℕ) :
    TM (BState HSt ΓH ⊕ BState ℕ ΓH) (Option Bool) :=
  mulPolyTM (hornerPolyTM (c :: cs') b) (mvEraseFin b) encBlk decBlk

/-- **终机 `Station`**：前段 `Station` + 后段 `Station`（同一 `Mid`）⇒ 终机 `Station`，
步数 `p n + 1 + q n`（交接 1 步）。由 `mulPoly_station_block` 直接给。 -/
theorem mulPolyPolyEraseFin_station {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}
    (c : ℕ) (cs' : List ℕ) (b : ℕ)
    (hF : Station (blockSimFin (hornerPolyTM (c :: cs') b) encBlk decBlk) In Mid p)
    (hB : Station (blockSimFin (mvEraseFin b) encBlk decBlk) Mid Out q) :
    Station (mulPolyPolyEraseFin c cs' b) In Out (fun n => p n + 1 + q n) :=
  mulPoly_station_block encBlk decBlk hF hB

/-- **`mulVarPoly_final`**：终机整条 `run` 等式。跑 `p n + 1 + q n` 步落到接受态，
落带是 `Out n` 的「只差远端空白」加宽版。由 `mulPoly_run` 直接给。 -/
theorem mulVarPoly_final {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}
    (c : ℕ) (cs' : List ℕ) (b : ℕ)
    (hF : Station (blockSimFin (hornerPolyTM (c :: cs') b) encBlk decBlk) In Mid p)
    (hB : Station (blockSimFin (mvEraseFin b) encBlk decBlk) Mid Out q) (n : ℕ) :
    ∃ L : List (Option Bool), ∃ a : Option Bool, ∃ R : List (Option Bool),
      (mulPolyPolyEraseFin c cs' b).run (p n + 1 + q n)
          (ofTap (mulPolyPolyEraseFin c cs' b).start (In n))
        = ⟨(mulPolyPolyEraseFin c cs' b).accept, L, a, R⟩ ∧
      PaddedTape (Out n) ⟨L, a, R⟩ := by
  have h := mulPoly_run hF hB n
  simpa only [mulPolyPolyEraseFin, mulPolyTM] using h

end MulVarPolyFinal3
end PvsNP

#print axioms PvsNP.MulVarPolyFinal3.cfS_right_rep
#print axioms PvsNP.MulVarPolyFinal3.align_left
#print axioms PvsNP.MulVarPolyFinal3.hornerPoly_front_station_land
#print axioms PvsNP.MulVarPolyFinal3.mvEraseFin_back_station_land
#print axioms PvsNP.MulVarPolyFinal3.mulPolyPolyEraseFin_station
#print axioms PvsNP.MulVarPolyFinal3.mulVarPoly_final
