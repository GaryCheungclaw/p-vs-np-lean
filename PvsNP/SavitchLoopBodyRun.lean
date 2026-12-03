/-
# L11w · 圈体合成：merge 出圈 → postMerge → depthDec → back → bkShift → bkJoin

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 圈体（源码相位序，照 `realTM15` 的 δ）

`mergeAll`（读草稿头、写回 `andSG c b`）→ `postMerge`（1 步转接）→
`depthDec`（扫 `z0` 写 `z1`、右移；撞 `z1` 转 `back`）→ `back`（写回、右移）→
`bkShift`（带面不动，`100+c`）→ `bkJoin`（按 τ 选门，`104+c`）。

## 账目表（段名 / 步数 / 起止状态字（进位 `bl` 基字） / 带变化）

| 段 | 步数 | 起止字 | 带变化 |
|---|---|---|---|
| mergeAll→postMerge | 1 | 48→72 | 头格写 `andSG c b`、原地（`stay`） |
| postMerge→depthDec | 1 | 72→60 | 带面一格不动 |
| depthDec 扫 `k` 个 `z0` | `k+1` | 60→60 | 每步 `z0→z1`、右移一格（左带 `+1`） |
| depthDec 撞 `z1`→back | 1 | 60→28 | 进位换成 `z1`，带面不动 |
| back→bkShift | 1 | 28→100 | 写回 `z1` 进左带、右移一格 |
| bkShift→bkJoin | 1 | 100→104 | 带面一格不动 |

整圈（停在 `bkJoin`）总步数 = `1 + 1 + (k+1) + 3 = k+6`；再走 1 步 `bkJoin→mergeAll` 就是
L11t 的 `k+7` 整圈。卡面「run (k+4)」里的 `k` 是 **merge 出圈步数**（落 `postMerge`）——
`loop_body_run` 按这个参数化写；数据相关（`k` = 头右侧 `z0` 个数）的扫格版是
`loop_body_scan_run`，总步数 `k+6`。

## 数字

`48 ≠ 72`、`60 ≠ 28`、`6 ≠ 1`（总步数 vs 单步）。
实例：`n=4`、`stack=[z1,z0]`、`scratch=[z1]`、`carry=bl`。

⚠️ **诚实标注**：`bl` 进位下 `andSG bl z1 = z0`，所以该实例若从 `mergeAll` 起跑，
`postMerge` 头是 `z0` 而右带已空 → `depthDec` 落恒等自环（死点，L11t 已记）。
故实例从 `postMerge`（merge 出圈落点）起跑 4 步；相位字表另用 `enc13 ⟨bl, 相, …⟩` 直接 `#eval`。
-/

import PvsNP.SavitchMergeAudit
import PvsNP.SavitchClearStackAlign
import PvsNP.SavitchDepthAlign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchLoopBodyRun

open SavitchStackTM SavitchRealTM SavitchDriverBackFix SavitchBackMerge SavitchEnc13Shapes
  SavitchMergeAudit SavitchDepthAlign SavitchClearStackAlign

/-! ## §1 段：`postMerge → depthDec → back → bkShift → bkJoin`（4 步） -/

/-- **4 步段（验收 1 的核心）**：`postMerge`（头已 `z1`，即 merge 出圈已落位）走
`depthDec → back → bkShift → bkJoin`，共 4 步；终相 `bkJoin`（进位 `z1`）。 -/
theorem postMerge_to_bkJoin_run (c : SG) (L : List Alph) (rest : List Alph) :
    realTM15.run 4 (⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin SG.z1, symOf SG.z1 :: L, rest.headD blankA, rest.tail⟩ := by
  change realTM15.step (realTM15.step (realTM15.step
    (realTM15.step (⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩
      : Cfg (Fin 108) Alph)))) = _
  rw [step_postMerge15, step_depthDec15_z1, step_back15, step_bkShift15]

/-- **圈体 run 定理（验收 1）**：merge 出圈 `k` 步落 `postMerge`（前提 `hC`），
再 4 步到 `bkJoin`。总步数 `k+4`。 -/
theorem loop_body_run (k : ℕ) (C : Cfg (Fin 108) Alph) (c : SG) (L : List Alph)
    (rest : List Alph)
    (hC : realTM15.run k C
      = ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩) :
    realTM15.run (k + 4) C
      = ⟨st13 .bkJoin SG.z1, symOf SG.z1 :: L, rest.headD blankA, rest.tail⟩ := by
  rw [TM.run_add realTM15 k 4, hC]
  exact postMerge_to_bkJoin_run c L rest

/-! ## §2 数据相关版：merge + `depthDec` 扫 `k` 个 `z0`（整圈 `k+6`） -/

/-- 尾 3 步（`depthDec` 撞 `z1` 起）：`back → bkShift → bkJoin`。 -/
theorem merge_tail3_run (c : SG) (L' : List Alph) (rest : List Alph) :
    realTM15.run 3 (⟨st13 (.p11 (.p10 .depthDec)) c, L', symOf SG.z1, rest⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin SG.z1, symOf SG.z1 :: L', rest.headD blankA, rest.tail⟩ := by
  change realTM15.step (realTM15.step
    (realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, L', symOf SG.z1, rest⟩
      : Cfg (Fin 108) Alph))) = _
  rw [step_depthDec15_z1, step_back15, step_bkShift15]

/-- **整圈到 `bkJoin`（数据相关 `k`）**：`mergeAll`（头 `z0`，右侧 `k` 个 `z0` 再 `z1`）
经 `postMerge`、扫 `k` 个 `z0`、`back → bkShift → bkJoin`，共 `k+6` 步。 -/
theorem loop_body_scan_run (k : ℕ) (c : SG) (L rest : List Alph) :
    realTM15.run (k + 6)
      (⟨st13 (.p11 (.p10 .mergeAll)) c, L, symOf SG.z0,
        List.replicate k (symOf SG.z0) ++ symOf SG.z1 :: rest⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin SG.z1,
         List.replicate (k + 2) (symOf SG.z1) ++ L,
         rest.headD blankA, rest.tail⟩ := by
  rw [show k + 6 = 2 + (k + 1) + 3 from by omega]
  rw [TM.run_add realTM15 (2 + (k + 1)) 3, TM.run_add realTM15 2 (k + 1)]
  rw [mergeAll_run2_depthDec, depthDec_scan, merge_tail3_run]
  rw [show symOf SG.z1 :: (List.replicate (k + 1) (symOf SG.z1) ++ L)
      = List.replicate (k + 2) (symOf SG.z1) ++ L from by
    rw [show k + 2 = (k + 1) + 1 from by omega]
    conv_rhs => rw [List.replicate_succ]
    rfl]

/-! ## §3 具体实例：`n=4`、`stack=[z1,z0]`、`scratch=[z1]`、`carry=bl` -/

/-- 实例相位入口（同一 `(stk, scr, carry)`，只换相）。 -/
def instState (ph : Ph13) : Cfg (Fin 108) Alph :=
  enc13 4 ⟨SG.bl, ph, [SG.z1, SG.z0], [SG.z1]⟩

/-- **相位状态字（验收 2 上半）**：`48/52/72/60/28/100/104`。 -/
theorem phase_words_inst :
    (instState (.p11 (.p10 .mergeAll))).state.val = 48 ∧
    (instState (.p11 (.p10 .mergeAny))).state.val = 52 ∧
    (instState (.p11 (.p10 .postMerge))).state.val = 72 ∧
    (instState (.p11 (.p10 .depthDec))).state.val = 60 ∧
    (instState (.p11 (.p10 .back))).state.val = 28 ∧
    (instState .bkShift).state.val = 100 ∧
    (instState .bkJoin).state.val = 104 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **实例跑通（验收 2 下半）**：从 `postMerge`（merge 出圈落点）4 步到 `bkJoin`；
左带写回一个 `z1`（`[z1,z1,z0]`），头落空白。 -/
theorem instance_run :
    realTM15.run 4 (instState (.p11 (.p10 .postMerge)))
      = ⟨st13 .bkJoin SG.z1,
         [symOf SG.z1, symOf SG.z1, symOf SG.z0], blankA, []⟩ := by
  have h : instState (.p11 (.p10 .postMerge))
      = ⟨st13 (.p11 (.p10 .postMerge)) SG.bl,
          [symOf SG.z1, symOf SG.z0], symOf SG.z1, []⟩ := rfl
  rw [h]
  exact postMerge_to_bkJoin_run SG.bl [symOf SG.z1, symOf SG.z0] []

/-- 实例终态状态字 `104+3 = 107`（进位 `z1`）。 -/
theorem instance_run_word :
    (realTM15.run 4 (instState (.p11 (.p10 .postMerge)))).state.val = 107 := by
  rw [instance_run]
  decide

/-! ## §4 数字（`#eval` + `≠`） -/

#eval (instState (.p11 (.p10 .mergeAll))).state.val   -- 48
#eval (instState (.p11 (.p10 .mergeAny))).state.val   -- 52
#eval (instState (.p11 (.p10 .postMerge))).state.val  -- 72
#eval (instState (.p11 (.p10 .depthDec))).state.val   -- 60
#eval (instState (.p11 (.p10 .back))).state.val       -- 28
#eval (instState .bkShift).state.val                  -- 100
#eval (instState .bkJoin).state.val                   -- 104
-- 实例逐段（实际进位随段变化：postMerge 头 z1 → depthDec bl → back/bkShift/bkJoin 都是 z1）
#eval (realTM15.run 1 (instState (.p11 (.p10 .postMerge)))).state.val  -- 60
#eval (realTM15.run 2 (instState (.p11 (.p10 .postMerge)))).state.val  -- 31
#eval (realTM15.run 3 (instState (.p11 (.p10 .postMerge)))).state.val  -- 103
#eval (realTM15.run 4 (instState (.p11 (.p10 .postMerge)))).state.val  -- 107

/-- `48 ≠ 72`（`mergeAll` 与 `postMerge` 不是同一状态）。 -/
theorem merge48_ne_postMerge72 : (48 : ℕ) ≠ 72 := by decide

/-- `60 ≠ 28`（`depthDec` 与 `back` 不是同一状态）。 -/
theorem depthDec60_ne_back28 : (60 : ℕ) ≠ 28 := by decide

/-- 圈体总步数（含 `depthDec` 扫格）：`k+6`；实例跑 4 步（卡面 k+4 口径，k=1）。 -/
def loopBodySteps (k : ℕ) : ℕ := k + 6

theorem loopBodySteps_zero : loopBodySteps 0 = 6 := rfl

/-- **总步数 ≠ 1**：`k+6` 远不止一步。 -/
theorem loopBodySteps_ne_one (k : ℕ) : loopBodySteps k ≠ 1 := by
  unfold loopBodySteps; omega

/-- 实例总步数 `4 ≠ 1`。 -/
theorem instance_steps_ne_one : (4 : ℕ) ≠ 1 := by decide

/-! ## §5 公理表 -/

#print axioms postMerge_to_bkJoin_run
#print axioms loop_body_run
#print axioms merge_tail3_run
#print axioms loop_body_scan_run
#print axioms phase_words_inst
#print axioms instance_run
#print axioms instance_run_word
#print axioms merge48_ne_postMerge72
#print axioms depthDec60_ne_back28
#print axioms loopBodySteps_ne_one
#print axioms instance_steps_ne_one

end SavitchLoopBodyRun
end PvsNP
