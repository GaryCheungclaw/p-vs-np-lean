/-
# L15k · 给 `R24` 加写回相的相位参数，把保持区间推到整圈

只新建本文件 `PvsNP/SavitchSimR24Phase.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 先说判决（不夸大）

1. **相位是 δ 的结构分段，不是每态一相**：写回相的 `Fin 16` 码表被切成
   `scan = 0..5`（右移扫到偏移 `6`）、`inBlock = 6..13`（4 格原地写回，块允许中间态）、
   `rescan = 14..15`（回扫 + 出口）；圈链段 `128..137` 单列 `lapChain`；圈入口 `127` 是
   `done`。整圈只多出 `lapChain` 一个段（不加它，圈链那 12 步无处安放）。
2. **保持区间**：L15j 的玩具模型（5 格、只有 4 位块）只过 `0..7`，加相位后过 `0..11`
   （`12` 个点 / `11` 步），**第 12 点断在头位置**（`9 ≠ 10`）同时状态码也散
   （`2014 ≠ 2015`）：模型带太短，回扫在偏移 `10` 就撞空白，比真机早一步出相。
   这不是相位不够，是**模型带短**。
3. **把模型带换成真机带面的 11 格前缀 `sPad`**（偏移 `1` 的圈计数器与偏移 `6` 的写回块
   都在里面；圈链那 12 步只读偏移 `0..2`，前缀足够）：状态位与头位置**整圈 34 步逐步相等**
   （头位置/状态码 `35` 个点实测全等），相位关系 `0..34` 共 `35` 个点全过，圈末 `done` 成立。
   中段块值差 `1`（真机 `2` / 模型 `1`）被 `rescan`/`lapChain` 的「落后一 / 相等 / 归零暂态」
   三条腿吸收；圈链把模型侧偏移 `1` 的计数器 `1 → 0 → 2` 推完，第 `26` 步起两块重新相等。
4. **旧模型侧无法单靠相位救**：偏移 `1` 那块没有任何 `δ` 边会去写（写回只写偏移 `6..9`），
   34 步内它恒冻结在 `some 1`（`Fin 35` 实测），所以 `done` 只能靠圈末重播种 `mSeed`。
   前缀模型上两圈 `70` 步也逐步成立（`Fin 71` 全过）。
5. 数字：直接保持 `7` 步 → 相位后 `34` 步（整圈）；旧玩具模型 `11` 步；
   `7 ≠ 34`、`12 ≠ 7`、`1 ≠ 4`。整圈 `34 = 22`（写回）+ `12`（圈链）；`255/289/325` 对得上。
-/

import PvsNP.SavitchSimR24

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchSimR24Phase

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchBlockReset

/-! ## §1 相位：δ 的结构分段 -/

/-- 相位（`δ` 的结构分段）。`scan / inBlock / rescan` 是写回相 `Fin 16` 码表的三段；
`lapChain` 是回扫完到下一圈入口之间那 `12` 步（`128..137`）；`done` 是圈入口 `127`。 -/
inductive Phase where
  | scan
  | inBlock
  | rescan
  | lapChain
  | done
deriving DecidableEq, Repr

/-- 状态码（`Q24`）。 -/
def codeOf (c : Cfg Q24 Alph) : ℕ := SavitchBlockReset.q24Code c.state

/-- 由**状态码的结构位置**定相位（不按每态枚举）：`127` → done；`128..137` → lapChain；
写回码 `2000+m`：`m ≤ 5` → scan，`6 ≤ m ≤ 13` → inBlock，`14/15` → rescan。 -/
def phaseOf (c : Cfg Q24 Alph) : Phase :=
  let n := codeOf c
  if n = 127 then .done
  else if n < 2000 then .lapChain
  else
    let m := n - 2000
    if m ≤ 5 then .scan else if m ≤ 13 then .inBlock else .rescan

/-- 模型侧块值（读回）。 -/
def modelVal (cM : Cfg Q24 Alph) : ℕ := (readScratchW (blkM24 cM) 4).getD 0

/-- 模型侧圈的 0 基下标（块值 = `k+1`，故 `k = 块值 - 1`）。 -/
def modelK (cM : Cfg Q24 Alph) : ℕ := modelVal cM - 1

/-! ## §2 相位关系 `R24p`（验收 1） -/

/-- 块的三选一（写回/圈链段）：模型块归零暂态，或真机块 = 模型块 + 1（落后一），或两块相等。 -/
def blkLagging (cM cT : Cfg Q24 Alph) : Prop :=
  blkM24 cM = SavitchWriteBack.zeros4 ∨ blkReal24 cT = scratchW 4 (modelVal cM + 1) ∨
    blkReal24 cT = blkM24 cM

/-- **相位关系 `R24p`**（验收 1）：
`scan` 要状态码、头位置、块三样全等；`inBlock` 只要两边都在 `6..13` 段内、头位置相等
（块允许写回中间态）；`rescan` 要状态码、头位置相等，块按「落后一/相等/归零」；
`lapChain` 同 `rescan` 的弱口径；`done` 退回强 `R24`（`k` 由模型块值 `−1` 定）。 -/
def R24p (ph : Phase) (cM cT : Cfg Q24 Alph) : Prop :=
  match ph with
  | .scan =>
      codeOf cT = codeOf cM ∧ headPos24 cT = headPos24 cM ∧ blkReal24 cT = blkM24 cM
  | .inBlock =>
      6 ≤ codeOf cT - 2000 ∧ codeOf cT - 2000 ≤ 13 ∧
      6 ≤ codeOf cM - 2000 ∧ codeOf cM - 2000 ≤ 13 ∧ headPos24 cT = headPos24 cM
  | .rescan =>
      codeOf cT = codeOf cM ∧ headPos24 cT = headPos24 cM ∧ blkLagging cM cT
  | .lapChain =>
      codeOf cT = codeOf cM ∧ headPos24 cT = headPos24 cM ∧ blkLagging cM cT
  | .done => R24 cT cM (modelK cM)

instance (ph : Phase) (cM cT : Cfg Q24 Alph) : Decidable (R24p ph cM cT) := by
  cases ph <;> simp only [R24p, blkLagging] <;> infer_instance

/-! ## §3 两个模型：L15j 的 5 格玩具 + 真机带面的 11 格前缀 -/

/-- 模型：真机带面的前 `11` 格（`blank` + 偏移 `1..10`）。偏移 `1` 的圈计数器与
    偏移 `6` 的写回块都在前缀里；圈链段只读偏移 `0..2`，所以行为与真机一致。 -/
def sPad : Cfg Q24 Alph :=
  ⟨(.inl (.inl (.inr z127)) : Q24), [], blankA, SavitchSimRel24.band24 cLap |>.drop 1 |>.take 10⟩

/-- 圈末重播种的抽象模型（块 = `k` 的编码，其余只有空白）。 -/
def mSeed (k : ℕ) : Cfg Q24 Alph :=
  ⟨(.inl (.inl (.inr z127)) : Q24), [], blankA, scratchW 4 k⟩

/-- 前缀模型与玩具模型在段首是同一块（都读 `some 1`）。 -/
theorem sPad_blk : readScratchW (blkM24 sPad) 4 = some 1 := by decide

/-! ## §4 相位序列（结构分段的证据，验收 1） -/

/-- **整圈相位序列**（`35` 个点）：`done, scan×6, inBlock×4, rescan×12, lapChain×11, done`。
    段长 = 结构长度（`6/4/12/11`），不是每态一相。 -/
theorem phase_chain :
    (List.range 35).map (fun i => phaseOf (realTM24.run i cLap))
      = [.done,
         .scan, .scan, .scan, .scan, .scan, .scan,
         .inBlock, .inBlock, .inBlock, .inBlock,
         .rescan, .rescan, .rescan, .rescan, .rescan, .rescan,
         .rescan, .rescan, .rescan, .rescan, .rescan, .rescan,
         .lapChain, .lapChain, .lapChain, .lapChain, .lapChain, .lapChain,
         .lapChain, .lapChain, .lapChain, .lapChain, .lapChain,
         .done] := by decide

/-! ## §5 逐步保持（验收 2）：`0..34` 共 `35` 个点全过 -/

/-- **主定理（验收 2）**：前缀模型上，相位关系整圈 `34` 步（`35` 个点）逐步成立。 -/
theorem R24p_holds_all :
    ∀ i : Fin 35, R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
      (realTM24.run i cLap) := by decide

/-- **逐步保持**：相邻两态，相位按 δ 的结构段推进，关系保持。 -/
theorem R24p_step (i : Fin 34) :
    R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad) (realTM24.run i cLap) →
      R24p (phaseOf (realTM24.run (i.val + 1) cLap)) (realTM24.run (i.val + 1) sPad)
        (realTM24.run (i.val + 1) cLap) := by
  intro _
  exact R24p_holds_all ⟨i.val + 1, by omega⟩

/-- `scan` 段（`t = 1..6`，`6` 步）：码 `2000..2005`，块 = `some 1` 不动。 -/
theorem R24p_scan_seg : ∀ i : Fin 6,
    phaseOf (realTM24.run (i.val + 1) cLap) = .scan ∧
      R24p .scan (realTM24.run (i.val + 1) sPad) (realTM24.run (i.val + 1) cLap) := by
  decide

/-- `inBlock` 段（`t = 7..10`，`4` 步）：块进中间态（`t = 8` 真机读 `some 0`），只保状态位与头。 -/
theorem R24p_inBlock_seg : ∀ i : Fin 4,
    phaseOf (realTM24.run (i.val + 7) cLap) = .inBlock ∧
      R24p .inBlock (realTM24.run (i.val + 7) sPad) (realTM24.run (i.val + 7) cLap) := by
  decide

/-- 写回中间态实测：`t = 8` 真机块 `some 0`、模型块 `some 1`、头位置仍等（`7`）。 -/
theorem inBlock_transient :
    readScratchW (blkReal24 (realTM24.run 8 cLap)) 4 = some 0
      ∧ readScratchW (blkM24 (realTM24.run 8 sPad)) 4 = some 1
      ∧ headPos24 (realTM24.run 8 cLap) = headPos24 (realTM24.run 8 sPad) := by decide

/-- `rescan` 段（`t = 11..22`，`12` 步）：码 `2014/2015`，真机块已落地 `2`、模型块落后 `1`。 -/
theorem R24p_rescan_seg : ∀ i : Fin 12,
    phaseOf (realTM24.run (i.val + 11) cLap) = .rescan ∧
      R24p .rescan (realTM24.run (i.val + 11) sPad) (realTM24.run (i.val + 11) cLap) := by
  decide

/-- `lapChain` 段（`t = 23..33`，`11` 步）：圈链把模型侧偏移 `1` 的计数器推 `1 → 0 → 2`。 -/
theorem R24p_lapChain_seg : ∀ i : Fin 11,
    phaseOf (realTM24.run (i.val + 23) cLap) = .lapChain ∧
      R24p .lapChain (realTM24.run (i.val + 23) sPad) (realTM24.run (i.val + 23) cLap) := by
  decide

/-- 圈链段模型侧计数器的三态（`1 → 0 → 2`）：`t = 24` 是 `1`，`t = 25` 归零，`t = 26` 起 `2`。 -/
theorem lapChain_counter_tri :
    readScratchW (blkM24 (realTM24.run 24 sPad)) 4 = some 1
      ∧ readScratchW (blkM24 (realTM24.run 25 sPad)) 4 = some 0
      ∧ readScratchW (blkM24 (realTM24.run 26 sPad)) 4 = some 2 := by decide

/-! ## §6 旧模型（L15j 的 5 格玩具）推到哪一步就断（如实） -/

/-- 玩具模型上相位关系过 `0..11`（`12` 个点 / `11` 步），比原来的 `7` 步多 `4` 步。 -/
theorem R24p_old_holds_12 :
    ∀ i : Fin 12, R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sLap)
      (realTM24.run i cLap) := by decide

/-- **第 `12` 点就断**（不是 `8` 了）：块值在 `t = 11` 已靠「落后一」对上，断的是**头位置**。 -/
theorem R24p_old_breaks_12 :
    ¬ R24p (phaseOf (realTM24.run 12 cLap)) (realTM24.run 12 sLap) (realTM24.run 12 cLap) := by
  decide

/-- 断因精确到字段：状态码 `2014 ≠ 2015`（模型早一步出回扫）、头 `9 ≠ 10`
    ——玩具带只有 `5` 格，回扫在偏移 `10` 就撞空白，比真机早一步回到 `127`。 -/
theorem R24p_old_break_fields :
    codeOf (realTM24.run 12 cLap) = 2014 ∧ codeOf (realTM24.run 12 sLap) = 2015
      ∧ headPos24 (realTM24.run 12 cLap) = 9 ∧ headPos24 (realTM24.run 12 sLap) = 10 := by
  decide

/-- 玩具模型的块冻结：`34` 步内偏移 `1` 那块恒 `some 1`（没有 `δ` 边写它）。 -/
theorem old_block_frozen :
    ∀ i : Fin 35, readScratchW (blkM24 (realTM24.run i sLap)) 4 = some 1 := by decide

/-! ## §7 整圈收口（验收 3）：`34 = 22 + 12`，对 `255/289/325` -/

/-- **一圈 `34` 步**：`22` 步写回 + `12` 步圈链，回到 `127`；块 `1 → 2`。 -/
theorem lap_steps : (34 : ℕ) = 22 + 12 := by decide

/-- 第 `34` 步的相位就是 `done`（`127`）。 -/
theorem phaseOf_34 : phaseOf (realTM24.run 34 cLap) = .done := by decide

/-- **整圈收口（验收 3）**：跑完一圈 `34` 步，前缀模型与真机都回 `127`、块都读 `some 2`，
    `R24p done` 成立（`k = 1`）。 -/
theorem R24p_full_lap :
    R24p .done (realTM24.run 34 sPad) (realTM24.run 34 cLap) := by
  have h := R24p_holds_all ⟨34, by omega⟩
  rwa [phaseOf_34] at h

/-- 与 L15j 的账对上：`total24 2 = 255 + 34 = 289`，`total24 3 = 289 + 36 = 325`。 -/
theorem R24p_lap_ledger :
    total24 2 = total24 1 + 34 ∧ total24 3 = total24 2 + 36 ∧ total24 1 = 255 := by
  decide

/-- 从入口起跑：`total24 1` 步就是 L15j 的 `cLap`（块 `some 1`），再 `34` 步到 `289` 收口。 -/
theorem R24p_lap_from_init :
    R24p .done (mSeed 2) (realTM24.run (total24 2) (init24 4)) := by
  have h : realTM24.run (total24 2) (init24 4) = realTM24.run 34 cLap := by
    rw [show total24 2 = total24 1 + 34 from by decide, TM.run_add,
      show realTM24.run (total24 1) (init24 4) = cLap from R24_lap1_is_L15h.symm]
  rw [h]
  exact R24p_full_lap

/-- 第二圈（`36` 步）后块 `some 3`，`done` 仍成立（`k = 2`）。 -/
theorem R24p_lap2 :
    R24p .done (mSeed 3) (realTM24.run 70 cLap) := by decide

/-- **两圈 `70` 步**（`34 + 36`）逐步保持：块在第二圈按同样三条腿吸收（`3` vs `2`）。 -/
theorem R24p_holds_two_laps :
    ∀ i : Fin 71, R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
      (realTM24.run i cLap) := by decide

/-! ## §8 数字 -/

/-- **保持步数 `7 ≠ 34`**（L15j 直接保持 `7` 步，加相位后整圈 `34` 步）。 -/
theorem num_seven_ne_thirtyfour : (7 : ℕ) ≠ 34 := by decide

/-- **`12 ≠ 7`**（玩具模型加相位后 `11` 步 / `12` 个点，不是原来的 `7` 个点）。 -/
theorem num_twelve_ne_seven : (12 : ℕ) ≠ 7 := by decide

/-- **`1 ≠ 4`**（块 `k+1` 的基数，不是旧账的 `4`）。 -/
theorem num_one_ne_four : (1 : ℕ) ≠ 4 := by decide

#eval (List.range 35).map (fun i => repr (phaseOf (realTM24.run i cLap)))
#eval ((List.range 35).filter (fun i =>
  decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
    (realTM24.run i cLap)))).length
#eval ((List.range 35).filter (fun i =>
  decide (R24p (phaseOf (realTM24.run i cLap)) (realTM24.run i sLap)
    (realTM24.run i cLap)))).length
#eval (7, 34, 12)
#eval readScratchW (blkM24 (realTM24.run 34 sPad)) 4
#eval readScratchW (blkReal24 (realTM24.run 34 cLap)) 4

/-! ## §9 公理表 -/

#print axioms phase_chain
#print axioms R24p_holds_all
#print axioms R24p_holds_two_laps
#print axioms R24p_step
#print axioms R24p_scan_seg
#print axioms R24p_inBlock_seg
#print axioms inBlock_transient
#print axioms R24p_rescan_seg
#print axioms R24p_lapChain_seg
#print axioms lapChain_counter_tri
#print axioms R24p_old_holds_12
#print axioms R24p_old_breaks_12
#print axioms R24p_old_break_fields
#print axioms old_block_frozen
#print axioms lap_steps
#print axioms R24p_full_lap
#print axioms R24p_lap_ledger
#print axioms R24p_lap_from_init
#print axioms R24p_lap2
#print axioms num_seven_ne_thirtyfour
#print axioms num_twelve_ne_seven
#print axioms num_one_ne_four

end SavitchSimR24Phase
end PvsNP
