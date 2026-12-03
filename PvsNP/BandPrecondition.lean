/-
# L15o · 5 格模型为什么不行：写回的前提是「带面 ≥ 11 格、偏移 1..10 非空白」

只新建本文件 `PvsNP/BandPrecondition.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 判决（先说不夸大）

1. **写回（`22` 步 = `1` 接口 + `6` 扫描 + `4` 块内 + `11` 回扫）有一条从来没写下来的前提**：
   回扫从偏移 `10` 起步、一路往左、撞空白才停；要恰好走 `11` 步，带面偏移 `1..10`
   这 `10` 格必须全非空白，第 `0` 格是停靠的空白。于是**带面至少 `11` 格**，且
   `1..10` 非空白 —— 这就是 `BandOK`。
2. **真机带面（`cLap`，`18` 格）满足**：偏移 `0` 是空白（停靠点），`1..10` 是 `2/3`
   （计数字段），`BandOK` 成立；`11` 格前缀 `sPad` 同样成立（它就是真机带面的前 `11` 格）。
3. **L15j 的 5 格玩具 `sLap` 不满足**：带面只有 `5` 格，偏移 `6` 起已经越界（读回空白），
   回扫从偏移 `10` 一进去就撞空白，只走 `1` 步。所以「5 格模型」**不满足写回前提**，
   L15l 的断点解释成**前提不成立**，不是模型算错，也不是相位 / 坐标系不够。
4. 充分性证到：**`BandOK c → 回扫步数 = 11`**（`rwCount` 与 `delta23` 的 `14` 号回扫分支
   同构：非空白左移、撞空白停）。整圈 `R24p'` 的充分性本卡没展开，如实退到这一步。
5. 数字：带长 `11` vs `5`，回扫步数 `11` vs `1`；`11 ≠ 1`，`5 ≠ 11`，`5 < 11`。
-/

import PvsNP.SavitchBandShort

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBandPrecondition

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW SavitchWriteBack
  SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset SavitchBandShort

/-! ## §1 前提：带面偏移 `1..10` 全非空白（第 `0` 格是停靠空白） -/

/-- 带面第 `i` 格（越界一律当空白——真机的带面外也全是空白）。 -/
def bandAt (c : Cfg Q24 Alph) (i : ℕ) : Alph :=
  (SavitchSimRel24.band24 c).getD i blankA

/-- 可判定的检查器：偏移 `1..10` 共 `10` 格是否全非空白。 -/
def bandOKb (c : Cfg Q24 Alph) : Bool :=
  (List.range 10).all (fun i => bandAt c (i + 1) != blankA)

/-- **`BandOK`（写回前提，按实际偏移写死）**：偏移 `1..10` 共 `10` 格全非空白。
    回扫从偏移 `10` 起、往左撞空白停，所以这 `10` 格非空白 + 第 `0` 格空白 = `11` 步。 -/
def BandOK (c : Cfg Q24 Alph) : Prop := bandOKb c = true

instance (c : Cfg Q24 Alph) : Decidable (BandOK c) := by
  unfold BandOK
  infer_instance

/-- 从 `BandOK` 取出任意一格（偏移 `1..10`）非空白。 -/
theorem bandAt_ne_of_bandOK (c : Cfg Q24 Alph) (h : BandOK c) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ 10) : bandAt c i ≠ blankA := by
  have hall : ∀ j ∈ List.range 10, bandAt c (j + 1) ≠ blankA := by
    simpa [BandOK, bandOKb] using h
  have hm : i - 1 ∈ List.range 10 := by
    simp only [List.mem_range]
    omega
  have hh := hall (i - 1) hm
  rwa [Nat.sub_add_cancel h1] at hh

/-- 11 格前缀模型（真机带面的前 `11` 格）。 -/
def prefixCfg : Cfg Q24 Alph := sPad

/-- L15j 的 5 格玩具模型。 -/
def toyCfg : Cfg Q24 Alph := sLap

/-- **真机带面满足前提**（`18` 格带面，偏移 `0` 空白、`1..10` 是 `2/3`）。 -/
theorem cLap_band_ok : BandOK cLap := by decide

/-- **前缀满足前提**（它就是真机带面的前 `11` 格）。 -/
theorem prefix_band_ok : BandOK prefixCfg := by decide

/-- **5 格玩具不满足前提**（偏移 `6` 起就已在带面外，读回空白）。 -/
theorem band_precondition_needed : ¬ BandOK toyCfg := by decide

/-! ## §2 充分性（退一步版）：`BandOK → 回扫步数 = 11` -/

/-- 回扫步数模型：`n` = 当前头所在偏移；非空白就左移一步，撞空白那一步也计入。
    与 `delta23` 的 `14` 号回扫分支（`g = blankA` 才回 `127`，否则左移）同构。 -/
def rwCount (c : Cfg Q24 Alph) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if bandAt c n = blankA then 1 else 1 + rwCount c n

/-- **`BandOK c → 回扫 `11` 步**（把 L15l 的「`11` vs `1`」因果链坐实）。 -/
theorem band_ok_implies_rewind_steps (c : Cfg Q24 Alph) (h : BandOK c) :
    rwCount c 11 = 11 := by
  have h1 : bandAt c 1 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h2 : bandAt c 2 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h3 : bandAt c 3 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h4 : bandAt c 4 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h5 : bandAt c 5 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h6 : bandAt c 6 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h7 : bandAt c 7 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h8 : bandAt c 8 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h9 : bandAt c 9 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  have h10 : bandAt c 10 ≠ blankA := bandAt_ne_of_bandOK c h (by omega) (by omega)
  by_cases h0 : bandAt c 0 = blankA
  · simp [rwCount, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  · simp [rwCount, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- 真机带面就是这一条：`BandOK cLap` 且回扫恰好 `11` 步（与 `rewind_len_real` 对上）。 -/
theorem real_machine_rewind :
    BandOK cLap ∧ rwCount cLap 11 = 11 :=
  ⟨cLap_band_ok, band_ok_implies_rewind_steps cLap cLap_band_ok⟩

/-- **玩具只走 `1` 步**（偏移 `10` 就是空白，回扫当场停）。 -/
theorem toy_rewind_steps : rwCount toyCfg 11 = 1 := by decide

/-- **对照**：同一个回扫函数，真机 `11` 步、玩具 `1` 步——差的是带面，不是坐标系。 -/
theorem rewind_steps_differ : rwCount cLap 11 = 11 ∧ rwCount toyCfg 11 = 1 :=
  ⟨real_machine_rewind.2, toy_rewind_steps⟩

/-! ## §3 最小带长：前提要求带面至少 `11` 格 -/

/-- **最小带长**：`BandOK` 要求偏移 `10` 存在且非空白，所以带面长度至少 `11`。 -/
theorem min_band_width (c : Cfg Q24 Alph) (h : BandOK c) :
    11 ≤ (SavitchSimRel24.band24 c).length := by
  by_contra hlt
  have hle : (SavitchSimRel24.band24 c).length ≤ 10 := by omega
  have hnone : (SavitchSimRel24.band24 c)[10]? = none := List.getElem?_eq_none hle
  have hblank : bandAt c 10 = blankA := by
    simp [bandAt, List.getD_eq_getElem?_getD, hnone]
  exact bandAt_ne_of_bandOK c h (by omega) (by omega) hblank

/-- **5 格不够**：`5 < 11`，玩具带面比前提短 `6` 格。 -/
theorem five_cells_too_short : (5 : ℕ) < 11 := by decide

/-- 玩具带面长度就是 `5`（不够 `11` 格前提）。 -/
theorem toy_band_len : (SavitchSimRel24.band24 toyCfg).length = 5 := by decide

/-- 前缀带面长度就是 `11`（正好满足前提的下界）。 -/
theorem prefix_band_len : (SavitchSimRel24.band24 prefixCfg).length = 11 := by decide

/-! ## §4 数字 -/

/-- **`11 ≠ 1`**（带够格时回扫 `11` 步 vs 5 格玩具只有 `1` 步）。 -/
theorem num_eleven_ne_one : (11 : ℕ) ≠ 1 := by decide

/-- **`5 ≠ 11`**（两种带长）。 -/
theorem num_five_ne_eleven : (5 : ℕ) ≠ 11 := by decide

#eval (rwCount cLap 11, rwCount toyCfg 11)
#eval ((SavitchSimRel24.band24 prefixCfg).length, (SavitchSimRel24.band24 toyCfg).length)
#eval (SavitchSimRel24.band24 cLap).length
#eval (List.range 11).map (fun i => repr (bandAt toyCfg i))
#eval (List.range 11).map (fun i => repr (bandAt prefixCfg i))

/-! ## §5 公理表 -/

#print axioms bandAt_ne_of_bandOK
#print axioms cLap_band_ok
#print axioms prefix_band_ok
#print axioms band_precondition_needed
#print axioms band_ok_implies_rewind_steps
#print axioms real_machine_rewind
#print axioms toy_rewind_steps
#print axioms rewind_steps_differ
#print axioms min_band_width
#print axioms five_cells_too_short
#print axioms toy_band_len
#print axioms prefix_band_len
#print axioms num_eleven_ne_one
#print axioms num_five_ne_eleven

end SavitchBandPrecondition
end PvsNP
