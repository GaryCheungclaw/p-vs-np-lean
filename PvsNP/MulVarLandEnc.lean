import PvsNP.MulVarPolyFinal3

/-!
# L219 · 编码层补白分配律 + 两段 `Station` 的无条件（`aux` 取坐标）版

本文件不改任何已存在 `.lean`。三块内容：

| 定理 | 内容 |
|---|---|
| `encList4_replicate_hz` / `encLeft4_replicate_hz` | 空白符号的 4 格编码恰是 `some false ×4` 的重复：`encLeft4 encBlk (hz^i) = (some false)^{4i}` |
| `encList4_pad` / `encLeft4_pad` | 补白的分配律：`encLeft4 encBlk (X ++ hz^i) = encLeft4 encBlk X ++ (some false)^{4i}` |
| `front_land_of_aux` / `back_land_of_aux` | `hland` 由 `blockSim_run_aux` **直接给出**（坐标 `iF,jF` 用 `Classical.choose` 取出，非假设） |
| `hornerPoly_front_station_closed` / `mvEraseFin_back_station_closed` | 两段 `Station` 的**无假设**版（只 `∃ iF jF`，等价于「落点多出的补白格数存在」） |
| `pad_count_det` | 两段拼接的真正卡点：补白格数被带长唯一决定（`some false ≠ none`） |
| `some_false_ne_none` | `PaddedTape` 不能吸收 `some false`：编码后的补白不是「远端空白」 |

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MulVarLandEnc

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlockSim (encList4 encLeft4 encList4_cons encLeft4_cons)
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
open PvsNP.MulVarPolyFinal3
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape paddedTape_refl)
open PvsNP.SliceFamilyFront (Station)
open PvsNP.MulUEnc (encList4_append encLeft4_append)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 空白补白的编码 -/

/-- 空白符号重复的整带编码：`4i` 个 `some false`。 -/
theorem encList4_replicate_hz (i : ℕ) :
    encList4 encBlk (List.replicate i hz) = List.replicate (4 * i) (some false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ, encList4_cons, encBlk_hz, ih]
    rw [show 4 * (i + 1) = 4 * i + 4 by ring, List.replicate_add]
    rw [show (some false :: some false :: some false :: some false ::
          List.replicate (4 * i) (some false))
        = List.replicate 4 (some false) ++ List.replicate (4 * i) (some false) from rfl]
    rw [← List.replicate_add, ← List.replicate_add]
    rw [show 4 + 4 * i = 4 * i + 4 by omega]

/-- 左带版（块内倒序，但四格同为 `some false`，所以同形）。 -/
theorem encLeft4_replicate_hz (i : ℕ) :
    encLeft4 encBlk (List.replicate i hz) = List.replicate (4 * i) (some false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ, encLeft4_cons, encBlk_hz, ih]
    rw [show 4 * (i + 1) = 4 * i + 4 by ring, List.replicate_add]
    rw [show (some false :: some false :: some false :: some false ::
          List.replicate (4 * i) (some false))
        = List.replicate 4 (some false) ++ List.replicate (4 * i) (some false) from rfl]
    rw [← List.replicate_add, ← List.replicate_add]
    rw [show 4 + 4 * i = 4 * i + 4 by omega]

/-- **补白分配律（整带）**：`encList4 encBlk (X ++ hz^i) = encList4 encBlk X ++ (sf)^{4i}`。 -/
theorem encList4_pad (X : List ΓH) (i : ℕ) :
    encList4 encBlk (X ++ List.replicate i hz)
      = encList4 encBlk X ++ List.replicate (4 * i) (some false) := by
  rw [encList4_append, encList4_replicate_hz]

/-- **补白分配律（左带）**：`encLeft4 encBlk (X ++ hz^i) = encLeft4 encBlk X ++ (sf)^{4i}`。 -/
theorem encLeft4_pad (X : List ΓH) (i : ℕ) :
    encLeft4 encBlk (X ++ List.replicate i hz)
      = encLeft4 encBlk X ++ List.replicate (4 * i) (some false) := by
  rw [encLeft4_append, encLeft4_replicate_hz]

/-! ## 2. 补白格数被带长唯一决定（拼接卡点的可检形式） -/

/-- `some false` 不是空白：编码后的补白格不能当「远端空白」吸收。 -/
theorem some_false_ne_none : (some false : Option Bool) ≠ none := by decide

/-- **补白格数被带长唯一决定**：同一前缀之后补 `a` 块 vs `b` 块 `some false`，
列表相等迫使 `a = b`。这就是两段 `Station` 拼接必须 `iF = nB`（逐格）的算术原因。 -/
theorem pad_count_det (X : List ΓH) (a b : ℕ)
    (h : encLeft4 encBlk X ++ List.replicate (4 * a) (some false)
        = encLeft4 encBlk X ++ List.replicate (4 * b) (some false)) :
    a = b := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hlen
  omega

/-! ## 3. 前段 `hland` 由 `blockSim_run_aux` 给出（坐标为 `choose`，非假设） -/

/-- **前段 `hland`（无条件）**：存在 `iF, jF` 使 `_land` 的落点等式成立。
直接实例化 `blockSim_run_aux`（`n := P n`、`k := nF n`），不停机前提来自
`hornerPoly_noHalt`，`nF ≤ P` 来自 `hP`。 -/
theorem front_land_of_aux (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) (P : ℕ → ℕ) (hP : ∀ n, nF c cs' b an n ≤ P n) :
    ∃ iF jF : ℕ → ℕ, ∀ n,
      (blockSim (hornerPolyTM (c :: cs') b) encBlk decBlk).run
          (11 * nF c cs' b an n)
          (bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n)))
        = bz (hornerPolyTM (c :: cs') b) encBlk
            (padCfg (hornerPolyTM (c :: cs') b)
              ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
              (iF n) (jF n)) := by
  choose iF jF hi hj hrun using fun n =>
    blockSim_run_aux (hornerPolyTM (c :: cs') b) encBlk decBlk decBlk_encBlk (P n)
      (nF c cs' b an n) (cInF c cs' b an L n) (hP n)
      (fun m hm => hornerPoly_noHalt c cs' b (an n) (L n) m (by simpa [nF] using hm))
  exact ⟨iF, jF, fun n => (hrun n).2.2⟩

/-- **前段 `Station`（无假设）**：`∃ iF jF`，两段接口成立、步数 `11 * nF + 1`。 -/
theorem hornerPoly_front_station_closed (c : ℕ) (cs' : List ℕ) (b : ℕ) (an : ℕ → ℕ)
    (L : ℕ → List ΓH) (P : ℕ → ℕ) (hP : ∀ n, nF c cs' b an n ≤ P n) :
    ∃ iF jF : ℕ → ℕ,
      Station (blockSimFin (hornerPolyTM (c :: cs') b) encBlk decBlk)
        (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
          (padCfg (hornerPolyTM (c :: cs') b) (cInF c cs' b an L n) (P n) (P n))))
        (fun n => tap (bz (hornerPolyTM (c :: cs') b) encBlk
          (padCfg (hornerPolyTM (c :: cs') b)
            ((hornerPolyTM (c :: cs') b).run (nF c cs' b an n) (cInF c cs' b an L n))
            (iF n) (jF n))))
        (fun n => 11 * nF c cs' b an n + 1) := by
  obtain ⟨iF, jF, hland⟩ := front_land_of_aux c cs' b an L P hP
  exact ⟨iF, jF,
    hornerPoly_front_station_land c cs' b an L P iF jF hP hland⟩

/-! ## 4. 后段 `hland` 同上 -/

/-- **后段 `hland`（无条件）**：`n := nB n`、`k := nB n`，不停机前提
`mvEraseFin_noHalt_gen`（用 `hcc`）。 -/
theorem back_land_of_aux (b : ℕ) (m cc : ℕ → ℕ) (P' : ℕ → List ΓH)
    (hcc : ∀ n, 1 ≤ cc n) :
    ∃ iFB jFB : ℕ → ℕ, ∀ n,
      (blockSim (mvEraseFin b) encBlk decBlk).run (11 * nB b m n)
        (bz (mvEraseFin b) encBlk
          (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n)))
        = bz (mvEraseFin b) encBlk
            (padCfg (mvEraseFin b)
              ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n)) := by
  choose iFB jFB hi hj hrun using fun n =>
    blockSim_run_aux (mvEraseFin b) encBlk decBlk decBlk_encBlk (nB b m n)
      (nB b m n) (cInB b m cc P' n) le_rfl
      (fun k hk => mvEraseFin_noHalt_gen (m n) b (cc n) (hcc n) (P' n) k
        (by simpa [nB] using hk))
  exact ⟨iFB, jFB, fun n => (hrun n).2.2⟩

/-- **后段 `Station`（无假设）**：`∃ iFB jFB`，步数 `11 * nB + 1`。 -/
theorem mvEraseFin_back_station_closed (b : ℕ) (m cc : ℕ → ℕ) (P' : ℕ → List ΓH)
    (hcc : ∀ n, 1 ≤ cc n) :
    ∃ iFB jFB : ℕ → ℕ,
      Station (blockSimFin (mvEraseFin b) encBlk decBlk)
        (fun n => tap (bz (mvEraseFin b) encBlk
          (padCfg (mvEraseFin b) (cInB b m cc P' n) (nB b m n) (nB b m n))))
        (fun n => tap (bz (mvEraseFin b) encBlk
          (padCfg (mvEraseFin b)
            ((mvEraseFin b).run (nB b m n) (cInB b m cc P' n)) (iFB n) (jFB n))))
        (fun n => 11 * nB b m n + 1) := by
  obtain ⟨iFB, jFB, hland⟩ := back_land_of_aux b m cc P' hcc
  exact ⟨iFB, jFB,
    mvEraseFin_back_station_land b m cc P' iFB jFB hcc hland⟩

end MulVarLandEnc
end PvsNP

#print axioms PvsNP.MulVarLandEnc.encList4_replicate_hz
#print axioms PvsNP.MulVarLandEnc.encLeft4_replicate_hz
#print axioms PvsNP.MulVarLandEnc.encList4_pad
#print axioms PvsNP.MulVarLandEnc.encLeft4_pad
#print axioms PvsNP.MulVarLandEnc.pad_count_det
#print axioms PvsNP.MulVarLandEnc.front_land_of_aux
#print axioms PvsNP.MulVarLandEnc.hornerPoly_front_station_closed
#print axioms PvsNP.MulVarLandEnc.back_land_of_aux
#print axioms PvsNP.MulVarLandEnc.mvEraseFin_back_station_closed
