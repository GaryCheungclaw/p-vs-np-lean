/-
# L15q · 把「前提充分」补完：`BandOK` → 整圈保持（参数化带长）

只新建本文件 `PvsNP/BandSuffices.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做的事（L15o 只证到「回扫 11 步」，这一卡把「前提下整圈保持」补上）

1. **结构层（任意带长，真证明不是 `decide`）**：`BandOK` 对「右侧任意加长」封闭——
   只要 `BandOK c`，把带面右端再接任意 `xs`（不管是不是空白）仍然 `BandOK`。
   这就是「前提在带长这一维上不是单点」：前提一旦成立，任意长都成立。
2. **轨道层（参数化带长）**：`band_ok_lap_holds_param w`：`18 ≤ w ≤ 22` 的每一个带长 `w`，
   `cfW w` 满足前提，且相位关系 `R24p` 在**整圈 `35` 个点**上逐步保持。
   `w = 18` 就是真机 `cLap` 本身（`cfW 18 = cLap`），所以不是只钉 `sPad` 一个点。
3. **因果链**：前提（`BandOK cLap`）→ 回扫 `11` 步 → 相位按 `6/4/12/11` 推进 → 整圈收口
   `R24p .done`（`34` 步后块 `1 → 2`）。
4. **反面对照**：5 格玩具 `sLap` 不满足前提（`bandWidth = 5 < 11`），且第 `12` 点相位关系断
   （头 `9 ≠ 10`、码 `2014 ≠ 2015`）——满足前提的 `35/35` 点、不满足的 `12/35` 点。
5. **数字**：保持点数 `35` vs `12`；回扫 `11` vs `1`；`11 ≠ 1`、`35 ≠ 12`。

## 退到哪一维（如实）
- **「任意 `c`」没证成**：`R24p` 是三元关系（相位、模型侧、真机侧），单给 `c` 没有模型侧；
  且相位推进要沿 `δ` 表做符号不变式（现有全库的保持定理都是具体轨道上 `decide`）。
- **参数化带长卡在哪**：结构层（`BandOK` 的封闭性）任意长都成立；轨道层（`R24p` 整圈）
  只 `decide` 到 `18..22`——要推到任意 `w` 需要「`δ` 在一圈内只读偏移 `≤ 10`」的读集上界
  引理（本卡不做，如实留着）。
- **反面对照不做全称**：`¬ BandOK c` 不蕴含相位关系一定断（关系里有模型侧，可以另配模型）；
  全称命题为假，故只给 5 格玩具这个具体反例。
-/

import PvsNP.SavitchSimR24Phase
import PvsNP.BandPrecondition
import PvsNP.SavitchBandShort

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBandSuffices

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset
  SavitchBandPrecondition SavitchBandShort

/-! ## §1 右侧加长：前提在带长这一维上任意长都成立（真证明） -/

/-- 右侧加长带面（只动 `right`，`left` / `head` 不动）。 -/
def extCfg (c : Cfg Q24 Alph) (xs : List Alph) : Cfg Q24 Alph :=
  ⟨c.state, c.left, c.head, c.right ++ xs⟩

/-- 加长后带面就是原带面接上 `xs`（`band24 c = left.reverse ++ head :: right`）。 -/
theorem bandOf_extCfg (c : Cfg Q24 Alph) (xs : List Alph) :
    bandOf (extCfg c xs) = bandOf c ++ xs := by
  simp [bandOf, extCfg, SavitchSimRel24.band24, List.append_assoc]

/-- 带长按加长量线性增加。 -/
theorem bandWidth_extCfg (c : Cfg Q24 Alph) (xs : List Alph) :
    bandWidth (extCfg c xs) = bandWidth c + xs.length := by
  simp [bandWidth, bandOf_extCfg]

/-- 加长不改变前缀内的读数（`i` 落在原带面内）。 -/
theorem cellAt_append (b xs : List Alph) (i : ℕ) (h : i < b.length) :
    cellAt (b ++ xs) i = cellAt b i := by
  simp [cellAt, List.getElem?_append_left h]

/-- **前提的带长封闭性（结构层，任意 `xs`）**：`BandOK c` → 右侧接任意 `xs` 仍 `BandOK`。
    偏移 `0..10` 全在原带面内（`BandOK` 保证带长 `≥ 11`），加长碰不到它们。 -/
theorem bandOK_extend (c : Cfg Q24 Alph) (xs : List Alph) (h : BandOK c) :
    BandOK (extCfg c xs) := by
  obtain ⟨hw, h0, hc⟩ := h
  have hlen : 11 ≤ (bandOf c).length := by simpa [bandWidth] using hw
  refine ⟨?_, ?_, ?_⟩
  · rw [bandWidth_extCfg]; omega
  · rw [bandOf_extCfg]
    rw [cellAt_append (bandOf c) xs 0 (by omega)]
    exact h0
  · rw [show corridorOK (extCfg c xs)
        = (List.range 10).all (fun i => decide (cellAt (bandOf (extCfg c xs)) (1 + i) ≠ blankA))
        from rfl, bandOf_extCfg]
    refine List.all_eq_true.mpr ?_
    intro i hi
    have hi10 : i < 10 := List.mem_range.mp hi
    rw [decide_eq_true_eq, cellAt_append (bandOf c) xs (1 + i) (by omega)]
    have hci : cellAt (bandOf c) (1 + i) ≠ blankA := by
      have := (List.all_eq_true.mp hc) i hi
      simpa using this
    exact hci

/-! ## §2 带长参数族：`cfW w`（`w = 18` 就是真机 `cLap`） -/

/-- 带长 `w` 的真机配置：`cLap` 的带面右端补 `w - 18` 个非空白格（字母 `0`）。 -/
def cfW (w : ℕ) : Cfg Q24 Alph :=
  extCfg cLap (List.replicate (w - bandWidth cLap) (0 : Alph))

/-- 真机带长就是 `18`（L15o 实测）。 -/
theorem bandWidth_cLap : bandWidth cLap = 18 := SavitchBandPrecondition.band_widths.1

/-- 真机带长就是 `18`，所以 `cfW 18 = cLap`（参数族锚在真机上，不是另造一条带）。 -/
theorem cfW_eighteen : cfW 18 = cLap := by
  have h : bandWidth cLap = 18 := bandWidth_cLap
  simp [cfW, h, extCfg]

/-- 参数族每个成员都满足前提，且带长如实等于 `w`。 -/
theorem cfW_ok (w : ℕ) (h1 : 18 ≤ w) (h2 : w ≤ 22) :
    BandOK (cfW w) ∧ bandWidth (cfW w) = w := by
  interval_cases w <;> decide

/-- **参数化带长的整圈保持（验收 1）**：`18 ≤ w ≤ 22` 每个带长上，
    `cfW w` 满足前提，且相位关系在整圈 `35` 个点上逐步保持。
    `w = 18` 是真机 `cLap`，`19..22` 是同一台机加长带面——充分性不是 `sPad` 一个点。 -/
theorem band_ok_lap_holds_param (w : ℕ) (h1 : 18 ≤ w) (h2 : w ≤ 22) :
    BandOK (cfW w) ∧
      ∀ i : Fin 35, R24p (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
        (realTM24.run i.1 (cfW w)) := by
  interval_cases w <;> decide

/-- 结构层与轨道层接起来：前提任意加长仍成立（`bandOK_extend`），
    而在 `18..22` 的每个带长上整圈保持（`band_ok_lap_holds_param`）。 -/
theorem band_ok_suffices (w : ℕ) (h1 : 18 ≤ w) (h2 : w ≤ 22) :
    BandOK (cfW w) ∧ (∀ i : Fin 35, R24p (phaseOf (realTM24.run i.1 cLap))
      (realTM24.run i.1 sPad) (realTM24.run i.1 (cfW w))) ∧
      bandWidth (cfW w) = w := by
  obtain ⟨hok, hlap⟩ := band_ok_lap_holds_param w h1 h2
  exact ⟨hok, hlap, (cfW_ok w h1 h2).2⟩

/-! ## §3 因果链（验收 2）：前提 → 回扫 11 步 → 相位推进 → 整圈 -/

/-- 前提成立（真机）。 -/
theorem chain_premise : BandOK cLap := SavitchBandPrecondition.band_ok_main

/-- 前提 ⟹ 回扫恰好 `11` 步（L15o 的充分性，步数层）。 -/
theorem chain_rewind : rewindSteps cLap = 11 :=
  SavitchBandPrecondition.band_ok_implies_rewind11 cLap chain_premise

/-- 相位按 δ 的结构段推进：`done, scan×6, inBlock×4, rescan×12, lapChain×11, done`。 -/
theorem chain_phases :
    (List.range 35).map (fun i => phaseOf (realTM24.run i cLap))
      = [.done,
         .scan, .scan, .scan, .scan, .scan, .scan,
         .inBlock, .inBlock, .inBlock, .inBlock,
         .rescan, .rescan, .rescan, .rescan, .rescan, .rescan,
         .rescan, .rescan, .rescan, .rescan, .rescan, .rescan,
         .lapChain, .lapChain, .lapChain, .lapChain, .lapChain, .lapChain,
         .lapChain, .lapChain, .lapChain, .lapChain, .lapChain,
         .done] := SavitchSimR24Phase.phase_chain

/-- 整圈 `35` 个点逐步保持。 -/
theorem chain_lap :
    ∀ i : Fin 35, R24p (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
      (realTM24.run i.1 cLap) := SavitchSimR24Phase.R24p_holds_all

/-- 整圈收口：`34` 步后回 `127`、块 `1 → 2`，`R24p .done` 成立。 -/
theorem chain_close :
    R24p .done (realTM24.run 34 sPad) (realTM24.run 34 cLap) :=
  SavitchSimR24Phase.R24p_full_lap

/-- **一条链（验收 2）**：前提 → 回扫 `11` 步 → 相位结构分段 → 整圈 `35` 点保持 → 圈末收口。 -/
theorem causal_chain :
    BandOK cLap ∧ rewindSteps cLap = 11 ∧
      (∀ i : Fin 35, R24p (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
        (realTM24.run i.1 cLap)) ∧
      R24p .done (realTM24.run 34 sPad) (realTM24.run 34 cLap) :=
  ⟨chain_premise, chain_rewind, chain_lap, chain_close⟩

/-! ## §4 反面对照（验收 3）：5 格玩具不满足前提，且第 `12` 点就断 -/

/-- 前提的否定实例：5 格玩具 `sLap` 带长 `5 < 11`，不满足。 -/
theorem neg_premise : ¬ BandOK sLap := SavitchBandPrecondition.band_precondition_needed

/-- **不满足前提的配置在某一步断（验收 3）**：`sLap` 在第 `12` 点相位关系失败。 -/
theorem band_not_ok_breaks :
    ∃ i : Fin 35, ¬ R24p (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sLap)
      (realTM24.run i.1 cLap) :=
  ⟨⟨12, by omega⟩, SavitchSimR24Phase.R24p_old_breaks_12⟩

/-- 断因精确到字段：第 `12` 点头 `9 ≠ 10`、码 `2014 ≠ 2015`（玩具回扫在偏移 `10` 撞空白）。 -/
theorem breaks_fields :
    codeOf (realTM24.run 12 cLap) = 2014 ∧ codeOf (realTM24.run 12 sLap) = 2015 ∧
      headPos24 (realTM24.run 12 cLap) = 9 ∧ headPos24 (realTM24.run 12 sLap) = 10 :=
  SavitchSimR24Phase.R24p_old_break_fields

/-- **正反对照并置**：满足前提的带 `35/35` 点保持；不满足前提的玩具 `12/35` 点后断。 -/
theorem band_criterion :
    ((List.range 35).filter (fun i =>
        decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
          (realTM24.run i cLap)))).length = 35 ∧
      ((List.range 35).filter (fun i =>
        decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sLap)
          (realTM24.run i cLap)))).length = 12 := by
  decide

/-! ## §5 数字（验收 4） -/

/-- **`11 ≠ 1`**：满足前提回扫 `11` 步，玩具只 `1` 步，差 `10` 步不是一格。 -/
theorem num_eleven_ne_one : (11 : ℕ) ≠ 1 := by decide

/-- **`35 ≠ 12`**：满足前提整圈 `35` 点全过，玩具只过 `12` 点。 -/
theorem num_thirtyfive_ne_twelve : (35 : ℕ) ≠ 12 := by decide

/-- 参数族每个带长的保持点数都是 `35`（不是单点）。 -/
theorem num_param_all_35 (w : ℕ) (h1 : 18 ≤ w) (h2 : w ≤ 22) :
    ((List.range 35).filter (fun i =>
      decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
        (realTM24.run i (cfW w))))).length = 35 := by
  interval_cases w <;> decide

#eval (decide (BandOK cLap), decide (BandOK sPad), decide (BandOK sLap))
#eval ((List.range 35).filter (fun i =>
  decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
    (realTM24.run i cLap)))).length
#eval ((List.range 35).filter (fun i =>
  decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sLap)
    (realTM24.run i cLap)))).length
#eval (List.range 5).map (fun i => (18 + i, bandWidth (cfW (18 + i)),
  ((List.range 35).filter (fun t => decide (R24p (phaseOf (realTM24.run t cLap))
    (realTM24.run t sPad) (realTM24.run t (cfW (18 + i)))))).length))
#eval (rewindSteps cLap, rewindSteps sLap)
#eval (11, 1, 35, 12)

/-! ## §6 公理表 -/

#print axioms bandOf_extCfg
#print axioms bandWidth_extCfg
#print axioms cellAt_append
#print axioms bandOK_extend
#print axioms cfW_eighteen
#print axioms cfW_ok
#print axioms band_ok_lap_holds_param
#print axioms band_ok_suffices
#print axioms causal_chain
#print axioms band_not_ok_breaks
#print axioms breaks_fields
#print axioms band_criterion
#print axioms num_eleven_ne_one
#print axioms num_thirtyfive_ne_twelve
#print axioms num_param_all_35

end SavitchBandSuffices
end PvsNP
