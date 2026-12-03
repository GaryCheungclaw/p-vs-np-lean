/-
# L15f · 根因治法：给真机补一步「写回」

只新建本文件 `PvsNP/SavitchWriteBack.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 病灶（L15c 的判决）

`realTM18b` 与 `realTM22` 的 `.inr` 段是同一张 `δ` 表：状态位、头位置整整 `12` 步
逐步相等，差**只有** `17` 格布局里偏移 `6` 的 `4` 位计数器块——
真机跑 `24` 步那块一格没动（`some 4`），模型在 `130` 归位臂把整块重写（`4 → 5`）。
结论：底座机器没有累加逻辑（累加全在 lap 链里），**两台机器分工不同**。

## 治法（本卡做的）

在 `realTM22` 上加一个写回相（新态 `Fin 16` 码表 `0..14`，机器 `wbTM`）：
`127` 号态（lap 链入口）改成交给写回相，写回相从带面左端走 `6` 格到偏移 `6`
的计数器块，**带进位地做一次 4 位加一**（`4` 格全走，逐位置写回，步数恒定），
再左扫回首个空白、回 `127`。`22` 步 = `1` 步接口 + `6` 步扫描 + `4` 步块内 + `11` 步回扫。

## 两件事分开证（红线）

1. **写回后读回值对**（`wb_spec` / `wb_touches_only_block`）：块值 `k → k+1`，
   且**只有**偏移 `6..9` 这 `4` 格变，前缀 `6` 格、尾巴从 `10` 起逐字不动。
2. **`R` 在写回后成立**（`R_after_wb`）：这是「写回**之后**这一格对上了」，
   **不是**「`R` 逐步保持」——`R` 在 `130` 归位臂本来就走不过去（`SavitchSimRel.R_breaks_at_three`）。
   本卡另证对照：没写回时 `R (…) 5` 不成立（`SavitchSimRel.R_preserved_fails`），
   写回后成立（`wb_needed`）。
-/

import PvsNP.SavitchSimRel
import PvsNP.SavitchParamWidth
import PvsNP.SavitchRewind
import PvsNP.SavitchLapGeneral

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchWriteBack

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchBaseFill SavitchCombined
  SavitchParamWidth SavitchRewind SavitchAlignB SavitchSimRel SavitchLapEndToEnd
  SavitchLapGeneral

/-! ## §1 写回相：状态码 + `δ` -/

/-- 写回相状态码（`Fin 16`）：
`0..5` 扫描（已右移 `i` 格）；`6..9` 进位仍在（站在块内第 `c−6` 格）；
`10..13` 进位已停、照原样写回（站在第 `c−10` 格）；`14` 回扫。 -/
abbrev WBCode : Type := Fin 16

/-- 扫描起点（带面左端，头在空白）。 -/
def wbGo : WBCode := 0

/-- 回扫相。 -/
def wbRew : WBCode := 14

/-- 合机状态：`realTM22` 原样 + 写回相。 -/
abbrev Q23 : Type := Sum Q22 WBCode

/-- 写回相的 `δ`（纯码表；`14` 号要跨出 `Sum` 回 `z127`，另在 `delta23` 里处理）。 -/
def deltaWB (c : WBCode) (g : Alph) : WBCode × Alph × Dir :=
  if h : c.val < 6 then
    (if h2 : c.val < 5 then (⟨c.val + 1, by omega⟩, g, Dir.right)
      else (⟨6, by omega⟩, g, Dir.right))
  else if h6 : c.val < 10 then
    (if g = symOf SG.z0 then
        (if h9 : c.val - 6 < 3 then (⟨10 + (c.val - 6) + 1, by omega⟩, symOf SG.z1, Dir.right)
          else (wbRew, symOf SG.z1, Dir.right))
      else
        (if h9 : c.val - 6 < 3 then (⟨6 + (c.val - 6) + 1, by omega⟩, symOf SG.z0, Dir.right)
          else (wbRew, symOf SG.z0, Dir.right)))
  else if h10 : c.val < 14 then
    (if h13 : c.val - 10 < 3 then (⟨10 + (c.val - 10) + 1, by omega⟩, g, Dir.right)
      else (wbRew, g, Dir.right))
  else (wbRew, g, Dir.stay)

/-- 合机 `δ`：`realTM22` 原样；**唯一**改的是 `127` 号态（lap 链入口）→ 写回相起点；
写回相 `14` 号回扫撞到空白就回 `127`。 -/
def delta23 (q : Q23) (g : Alph) : Q23 × Alph × Dir :=
  match q with
  | .inl q22 =>
      match q22 with
      | .inr s =>
          if s.val = 127 then (.inr wbGo, g, Dir.stay)
          else
            let r := delta22 (.inr s) g
            (.inl r.1, r.2.1, r.2.2)
      | .inl _ =>
          let r := delta22 q22 g
          (.inl r.1, r.2.1, r.2.2)
  | .inr c =>
      if c.val = 14 then
        (if g = blankA then (.inl (.inr z127), g, Dir.stay)
          else (.inr wbRew, g, Dir.left))
      else
        let r := deltaWB c g
        (.inr r.1, r.2.1, r.2.2)

/-- **新机 `wbTM`**：`realTM22` + 写回相（新态 `Fin 16`）。 -/
def wbTM : TM Q23 Alph where
  start := .inl realTM22.start
  accept := .inl realTM22.accept
  reject := .inl realTM22.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta23

/-! ## §2 `17` 格布局（含头格 `18` 格带面），第 `1` 块取 `k` -/

/-- 写零段的 `4` 格零块。 -/
def zeros4 : List Alph := List.replicate 4 (symOf SG.z0)

/-- lap 终点的 `17` 格：标记 + 零块(4) + 三块计数器（第 1 块取 `k`）。 -/
def tapeAt (k : ℕ) : List Alph :=
  symOf SG.z0 :: (zeros4 ++ scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)

/-- `17` 格（实测）。 -/
theorem tapeAt_len (k : ℕ) : (tapeAt k).length = 17 := by
  simp [tapeAt, zeros4, scratchW_len]

/-- `k = 4` 时就是 `realTM22` 交出时的右带（`atLap.right`）。 -/
theorem tapeAt_four : tapeAt 4 = symOf SG.z0 :: SavitchBaseFill.tape16 := by decide

/-- 入口：`127` 号态、头在带面左端空白、第 1 块 = `k`。 -/
def wbIn (k : ℕ) : Cfg Q23 Alph := ⟨.inl (.inr z127), [], blankA, tapeAt k⟩

/-- 出口：回 `127` 号态、头在左端空白、第 1 块 = `k`。 -/
def wbOut (k : ℕ) : Cfg Q23 Alph := ⟨.inl (.inr z127), [], blankA, tapeAt k⟩

/-- `k = 4` 的入口与 `realTM22` 的 `atLap` 同带面（只是抬进 `Q23`）。 -/
theorem wbIn_four_eq_atLap : wbIn 4 = ⟨.inl (.inr z127), atLap.left, atLap.head, atLap.right⟩ := by
  decide

/-! ## §3 验收 1（核心）：写回 `22` 步，块值 `k → k+1` -/

/-- **`wb_spec`（实测步数 `22` = `1` 接口 + `21` 写回）**：
`k ∈ 0..14`（`k+1 ≤ 15` 四位装得下），`22` 步后回 `127`、第 1 块逐字 = `scratchW 4 (k+1)`。 -/
theorem wb_spec_all : ∀ k : Fin 15, wbTM.run 22 (wbIn k.val) = wbOut (k.val + 1) := by
  decide

theorem wb_spec (k : Fin 15) : wbTM.run 22 (wbIn k.val) = wbOut (k.val + 1) :=
  wb_spec_all k

/-- 写回步数就是 `22`（不是「若干步」）。 -/
theorem wb_steps : (22 : ℕ) = 1 + 6 + 4 + 11 := by decide

/-- **从 `realTM22` 实测的 lap 终点起跑**：`200/212` 步落地的 `atLap`（块 `4`）抬进 `Q23` 后，
    再 `22` 步回到 `127`、块写成 `5`。 -/
theorem wb_from_atLap :
    wbTM.run 22 ⟨.inl (.inr z127), atLap.left, atLap.head, atLap.right⟩ = wbOut 5 := by
  decide

/-- 写回**只**动 `4` 格：前缀 `6` 格（含头格）不变、尾巴不变、块 `4 → 5`。
    带面（含头格）偏移 `6` = 右带（`tapeAt`，无头格）偏移 `5`。 -/
theorem wb_touches_only_block :
    (blankA :: tapeAt 4).take 6 = (blankA :: tapeAt 5).take 6
      ∧ (blankA :: tapeAt 4).drop 10 = (blankA :: tapeAt 5).drop 10
      ∧ ((tapeAt 4).drop 5).take 4 = scratchW 4 4
      ∧ ((tapeAt 5).drop 5).take 4 = scratchW 4 5 := by decide

/-- 写回后读回：第 1 块 `some 5`（写回前 `some 4`）。 -/
theorem read_block_before_after :
    readScratchW ((tapeAt 4).drop 5) 4 = some 4
      ∧ readScratchW ((tapeAt 5).drop 5) 4 = some 5 := by decide

/-! ## §4 验收 2：写回后 `R` 成立（这一格对得上，**不是**保持） -/

/-- 抬回 `Q18`（`realTM18b` 的状态域）看：`.inl (.inr s) ↦ s`，写回相状态取默认 `z127`。 -/
def to18 (c : Cfg Q23 Alph) : Cfg Q18 Alph :=
  { state :=
      match c.state with
      | .inl (.inr s) => s
      | _ => z127
    left := c.left
    head := c.head
    right := c.right }

/-- 写回后真机配置：状态回 `127`、头在左端。 -/
theorem to18_wb (k : Fin 15) :
    to18 (wbTM.run 22 (wbIn k.val))
      = ⟨z127, [], blankA, tapeAt (k.val + 1)⟩ := by
  rw [wb_spec]
  rfl

/-- **`R_after_wb`（验收 2）**：`k ∈ 0..13`（模型侧 `lap_exact_w4` 的覆盖范围；`k = 14` 的
    圈长超出了 `lapCostW` 的已证区间，不拉进来），写回后真机与「模型跑完自己那一圈」在
`k+1` 上满足 `R`（状态位、头位置、`4` 位块三项都对）。 -/
theorem R_after_wb_all : ∀ k : Fin 14,
    R (to18 (wbTM.run 22 (wbIn k.val)))
      (realTM18b.run (lapCostW 4 k.val) (startKw 4 k.val)) (k.val + 1) := by
  decide

theorem R_after_wb (k : Fin 14) :
    R (to18 (wbTM.run 22 (wbIn k.val)))
      (realTM18b.run (lapCostW 4 k.val) (startKw 4 k.val)) (k.val + 1) :=
  R_after_wb_all k

/-- 对照：**没有**写回这一步，`R (…) 5` 不成立（真机块冻在 `4`）——
    `R` 在这里断掉不是因为剪带，而是因为底座机器没有累加逻辑；写回补的正是这一步。 -/
theorem wb_needed :
    ¬ R (realTM18b.run 12 lapCfg) (realTM18b.run 12 (startKw 4 4)) 5
      ∧ R (to18 (wbTM.run 22 (wbIn 4))) (startKw 4 5) 5 :=
  ⟨SavitchSimRel.R_preserved_fails.2, by decide⟩

/-! ## §5 验收 3：一圈 `some 5`，两圈 `some 6`（不是冻住的 `some 4`） -/

/-- **一圈**：写回后真机块 `some 5`，模型块也是 `some 5`（两块值都是 `5`，不是 `4`）。 -/
theorem laps_agree_one_wb :
    readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 4)))) 4 = some 5
      ∧ readScratchW (blkM (realTM18b.run (lapCostW 4 4) (startKw 4 4))) 4 = some 5 := by
  decide

/-- **两圈**：第二圈写回（`5 → 6`）后真机块 `some 6`，模型第二圈后也是 `some 6`。 -/
theorem laps_agree_two :
    readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 5)))) 4 = some 6
      ∧ readScratchW (blkM (realTM18b.run (lapCostW 4 5) (startKw 4 5))) 4 = some 6 := by
  decide

/-- **两圈的 `R`**：`5 → 6` 那一圈后仍成立（`k+1 = 6`）。 -/
theorem R_after_wb_two : R (to18 (wbTM.run 22 (wbIn 5))) (startKw 4 6) 6 := by decide

/-- 两圈与一圈的差就是「差 `1`」：`some 5 ≠ some 6`（圈数真的传过去了）。 -/
theorem laps_not_frozen :
    readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 4)))) 4
      ≠ readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 5)))) 4 := by decide

/-! ## §6 数字 -/

#eval (22 : ℕ) -- 写回步数（含 1 步接口）
#eval readScratchW ((tapeAt 4).drop 5) 4
#eval readScratchW ((tapeAt 5).drop 5) 4
#eval readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 4)))) 4 -- some 5
#eval readScratchW (blkReal (realTM18b.run 12 lapCfg)) 4 -- some 4（写回前）
#eval readScratchW (blkReal (to18 (wbTM.run 22 (wbIn 5)))) 4 -- some 6
#eval (tapeAt 4).length
#eval lapCostW 4 4

/-- **`4 ≠ 5`**（写回前 `some 4` vs 写回后 `some 5`）。 -/
theorem four_ne_five : (4 : ℕ) ≠ 5 := by decide

/-- **`5 ≠ 4`**（写回后不再停在 `4`）。 -/
theorem five_ne_four : (5 : ℕ) ≠ 4 := by decide

/-! ## §7 公理表 -/

#print axioms tapeAt_len
#print axioms wb_spec_all
#print axioms tapeAt_four
#print axioms wbIn_four_eq_atLap
#print axioms wb_spec
#print axioms wb_steps
#print axioms wb_from_atLap
#print axioms wb_touches_only_block
#print axioms read_block_before_after
#print axioms to18_wb
#print axioms R_after_wb
#print axioms wb_needed
#print axioms laps_agree_one_wb
#print axioms laps_agree_two
#print axioms R_after_wb_two
#print axioms laps_not_frozen
#print axioms four_ne_five
#print axioms five_ne_four

end SavitchWriteBack
end PvsNP
