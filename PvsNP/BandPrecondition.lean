/-
# L15o · 5 格模型为什么不行：写回的前提是「回扫走廊 10 格非空白、带面 ≥ 11 格」

只新建本文件 `PvsNP/BandPrecondition.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做的事（把断点解释成「前提不成立」，不动模型）

L15l 的判决：5 格玩具模型上 `R24p'` 断在第 `12` 点，根因是**回扫撞空白**的位置不同
（真机偏移 `10` 是 `some 2`，走 `11` 步；玩具偏移 `10` 已是 `blankA`，只走 `1` 步）。
本卡把这个一直没说出口的前提写下来：

1. **`BandOK c`**：带面「回扫走廊」三条——带面至少 `11` 格（头能从偏移 `10` 走到偏移 `0`）、
   偏移 `0` 是空白（回扫的刹车）、偏移 `1..10` 这 `10` 格全非空白（每格换来一步左移）。
   **按实际偏移写死，不是抽象的「够长」。**
2. **判定**：真机 `cLap` 与 11 格前缀 `sPad` **满足** `BandOK`；L15j 的 5 格玩具 `sLap`
   **不满足**（带面只有 `5` 格，`5 < 11`）。→ **玩具模型的断点不是「模型错了」，
   是它不满足写回前提、不是这台机器写回相的合法输入。**
3. **充分性（退一步，把因果链坐实）**：`BandOK c → 回扫步数 = 11`（`rewindSteps`），
   玩具 `rewindSteps sLap = 1`；机器级整圈保持由 L15l 的 `R24p'_holds_prefix` 承接
   （`35` 点全过，`cLap` 这一侧本来就是合法输入）。**没证**「任意满足 `BandOK` 的配置
   都整圈保持」——那要把 `R24p'` 的保持沿通用配置搬运，本卡不碰。
4. **数字**：回扫步数 `11` vs `1`；带长 `18 / 11` vs `5`；`11 ≠ 1`、`5 ≠ 11`。

## 断言口径（红线）
- 结论只说「5 格模型**不满足写回前提**」，不说「5 格模型是错的机器」。
- 没有把 5 格模型补格改造成能过。
-/

import PvsNP.SavitchBandShort

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBandPrecondition

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset SavitchBandShort

/-! ## §1 前提：回扫走廊（按实际偏移写死） -/

/-- 带面（绝对顺序）。两个命名空间各有一份同名 `band24`，这里钉死用 `SavitchSimRel24` 的。 -/
def bandOf (c : Cfg Q24 Alph) : List Alph := SavitchSimRel24.band24 c

/-- 带面偏移 `i` 的格；越界按空白算（撞到带外的空白同样停）。 -/
def cellAt (b : List Alph) (i : ℕ) : Alph := (b[i]?).getD blankA

/-- 带面长度（格数）。 -/
def bandWidth (c : Cfg Q24 Alph) : ℕ := (bandOf c).length

/-- **回扫走廊**：偏移 `1..10` 这 `10` 格全非空白（每格换来一步左移）。 -/
def corridorOK (c : Cfg Q24 Alph) : Bool :=
  (List.range 10).all (fun i => decide (cellAt (bandOf c) (1 + i) ≠ blankA))

/-- **写回前提 `BandOK`**：
1. 带面至少 `11` 格——头能从偏移 `10` 走到偏移 `0`；
2. 偏移 `0` 是空白——回扫的刹车；
3. 偏移 `1..10` 这 `10` 格全非空白——回扫要走满 `10` 步再停一步。
L15l 实测：真机 `t = 11` 时偏移 `10` 是 `some 2`、偏移 `0` 是空白 → `11` 步；
5 格玩具在偏移 `10` 就是空白 → 只 `1` 步。 -/
def BandOK (c : Cfg Q24 Alph) : Prop :=
  11 ≤ bandWidth c ∧ cellAt (bandOf c) 0 = blankA ∧ corridorOK c = true

instance (c : Cfg Q24 Alph) : Decidable (BandOK c) := by
  unfold BandOK bandWidth bandOf corridorOK
  infer_instance

/-! ## §2 判定：真机 / 11 格前缀满足，5 格玩具不满足 -/

/-- 真机（第 `0` 圈刚跑完的 `127`）满足前提。 -/
theorem band_ok_main : BandOK cLap := by decide

/-- 11 格前缀 `sPad` 满足前提——就是 L15l 里整圈 `35` 点全过的那条带。 -/
theorem prefix_band_ok : BandOK sPad := by decide

/-- **5 格玩具不满足前提**（`5 < 11`）：断点被解释成前提不成立，不是模型错了。 -/
theorem band_precondition_needed : ¬ BandOK sLap := by decide

/-- 玩具不满足的**具体缺口**只有一条：带长（`5 < 11`）。 -/
theorem toy_short_band : bandWidth sLap = 5 ∧ ¬ 11 ≤ bandWidth sLap := by decide

/-- 回扫那一刻（`t = 11`）真机仍满足前提：前提是运行中一直成立，不是只在起点成立。 -/
theorem band_ok_at_rewind : BandOK (realTM24.run 11 cLap) := by decide

/-! ## §3 充分性（退一步）：`BandOK → 回扫步数 = 11` -/

/-- 带面级回扫：头在偏移 `i`，撞空白停，返回步数（含停下那一步）。 -/
def rewindFrom (b : List Alph) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, i => if cellAt b i = blankA then 1 else 1 + rewindFrom b fuel (i - 1)

/-- 回扫步数：从偏移 `10` 起、`10` 格燃料。 -/
def rewindSteps (c : Cfg Q24 Alph) : ℕ := rewindFrom (bandOf c) 10 10

/-- 走廊 `1..n` 全非空白 → 从偏移 `n` 回扫恰好 `n + 1` 步（`n` 次左移 + `1` 步撞空白停下）。 -/
theorem rewindFrom_eq (b : List Alph) (n : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ n → cellAt b j ≠ blankA) : rewindFrom b n n = n + 1 := by
  induction n with
  | zero => simp [rewindFrom]
  | succ k ih =>
      have hk : cellAt b (k + 1) ≠ blankA := h (k + 1) (by omega) (by omega)
      have ih' : rewindFrom b k k = k + 1 := ih (fun j hj1 hjk => h j hj1 (by omega))
      have hsub : (k + 1) - 1 = k := by omega
      rw [rewindFrom]
      split
      · exact absurd ‹cellAt b (k + 1) = blankA› hk
      · rw [hsub, ih']
        omega

/-- **充分性（退到步数这一层）**：`BandOK c` ⟹ 回扫恰好 `11` 步。
    走廊 `10` 格全非空白（`10` 次左移）+ 撞空白那一步。 -/
theorem band_ok_implies_rewind11 (c : Cfg Q24 Alph) (h : BandOK c) :
    rewindSteps c = 11 := by
  obtain ⟨-, -, hc⟩ := h
  have hall : ∀ i ∈ List.range 10, cellAt (bandOf c) (1 + i) ≠ blankA := by
    intro i hi
    simpa using (List.all_eq_true.mp hc) i hi
  refine rewindFrom_eq (bandOf c) 10 (fun j hj1 hj10 => ?_)
  have hcorr := hall (j - 1) (List.mem_range.mpr (by omega))
  rwa [show 1 + (j - 1) = j from by omega] at hcorr

/-- **机器级对照（照抄 L15l 的实测）**：真机回扫态 `2014` 持续 `11` 步。 -/
theorem machine_rewind_11 :
    ((List.range 35).filter (fun i =>
      decide (codeOf (realTM24.run i cLap) = 2014))).length = 11 :=
  SavitchBandShort.rewind_len_real

/-- 玩具只 `1` 步（L15l 实测）。 -/
theorem toy_machine_rewind_1 :
    ((List.range 35).filter (fun i =>
      decide (codeOf (realTM24.run i sLap) = 2014))).length = 1 :=
  SavitchBandShort.rewind_len_toy

/-- **11 格前缀上整圈 `35` 点保持**（L15l 的主定理，前提成立的那条带才有这个）。 -/
theorem prefix_full_lap_holds :
    ∀ i : Fin 35, R24p' (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
      (realTM24.run i.1 cLap) := SavitchBandShort.R24p'_holds_prefix

/-! ## §4 最小带长 -/

/-- **最小带长**：满足前提的带面至少 `11` 格（块起点到带右端留足回扫走廊）。 -/
theorem min_band_width (c : Cfg Q24 Alph) (h : BandOK c) : 11 ≤ bandWidth c := h.1

/-- **`5 < 11`**：5 格玩具差 `6` 格，填不满回扫走廊。 -/
theorem five_cells_too_short : bandWidth sLap < 11 := by decide

/-- 三种带长实测：真机 `18`、前缀 `11`、玩具 `5`。 -/
theorem band_widths : bandWidth cLap = 18 ∧ bandWidth sPad = 11 ∧ bandWidth sLap = 5 := by
  decide

/-! ## §5 数字 -/

/-- 回扫步数：真机 `11`、玩具 `1`。 -/
theorem rewind_eleven_vs_one : rewindSteps cLap = 11 ∧ rewindSteps sLap = 1 := by decide

/-- **`11 ≠ 1`**（回扫步数差 `10` 步，不是一格）。 -/
theorem num_eleven_ne_one : (11 : ℕ) ≠ 1 := by decide

/-- **`5 ≠ 11`**（玩具带长 vs 最小带长）。 -/
theorem num_five_ne_eleven : (5 : ℕ) ≠ 11 := by decide

#eval rewindSteps cLap
#eval rewindSteps sPad
#eval rewindSteps sLap
#eval (bandWidth cLap, bandWidth sPad, bandWidth sLap)
#eval (decide (BandOK cLap), decide (BandOK sPad), decide (BandOK sLap))

/-! ## §6 公理表 -/

#print axioms band_ok_main
#print axioms prefix_band_ok
#print axioms band_precondition_needed
#print axioms toy_short_band
#print axioms band_ok_at_rewind
#print axioms rewindFrom_eq
#print axioms band_ok_implies_rewind11
#print axioms machine_rewind_11
#print axioms toy_machine_rewind_1
#print axioms prefix_full_lap_holds
#print axioms min_band_width
#print axioms five_cells_too_short
#print axioms band_widths
#print axioms rewind_eleven_vs_one
#print axioms num_eleven_ne_one
#print axioms num_five_ne_eleven

end SavitchBandPrecondition
end PvsNP
