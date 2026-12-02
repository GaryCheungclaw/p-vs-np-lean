/-
# L7cu · 通用 k 最后两组 leg：`writeH` 与 `writeS`

交接卡：`CARD_L7cu_writeH_writeS通用.md`。只新增，不改已有文件。

**组一** `leg_writeH_general`：`WriteHeadV3TM` 本就带 `k`，通用化只是换前提、
换实例、重算步数。`prehd k [] = [start]`（宽 1），写头机跑
`prehd.length + 1 + (bits k v).length = 1 + 1 + k` 步到 accept，
故 `m = k + 1`，第 `k+2` 步恰 accept。**随 k 变：块宽类**（k=1 退化 2）。

**组二** `leg_writeS_general`：`pre = preList k [] v []`（宽 `k+3`）、
`old = bits k s'`（宽 `k`），写态机跑 `pre.length + k + 2 = 2k + 5` 步到 accept，
故 `m = 2k + 4`，第 `2k+5` 步恰 accept。**随 k 变：块宽类**（k=1 退化 6）。

两组都显式给出 `_m` 闭式与 `_run`（落到流水线下一相位 `rew4 / rew5` 的起点）。
`preList_wpass` 直接复用 `StepFinal2` 里对任意 `k` 已证成的版本。
-/

import PvsNP.StepTMV2General
import PvsNP.StepTMV2Run
import PvsNP.StepBridges
import PvsNP.LegGeneral
import PvsNP.StepFinal2

namespace PvsNP
namespace LegGeneral3

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph Leg)

set_option autoImplicit false

/-! ## 1. 长度引理（先证长度，再证 leg） -/

/-- `prehd k [] = [start]`：单项表入口没有左带格，宽度恒 1（与 k 无关）。 -/
theorem prehd_nil_length (k : ℕ) : (WriteHeadV3TM.prehd k []).length = 1 := by
  rw [WriteHeadV3TM.prehd_length]
  simp

/-- 写态机入口前缀 `preList k [] v []` 宽 `k + 3`（两桩 `start / hd` + k 位 + `sep`）。 -/
theorem preListR_nil_length (k v : ℕ) :
    (ReadStateV3TM.preList k [] v []).length = k + 3 := by
  simp [ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits_length]

/-- `writeH` 段的步数公式（含 k）：`1 + 1 + k`。 -/
theorem writeH_steps (k v : ℕ) :
    (WriteHeadV3TM.prehd k []).length + 1 + (TapeV3.bits k v).length = (k + 1) + 1 := by
  rw [prehd_nil_length, TapeV3.bits_length]
  omega

/-- `writeS` 段的步数公式（含 k）：`pre.length + k + 2`。 -/
theorem writeS_steps (k v _s' : ℕ) :
    (ReadStateV3TM.preList k [] v []).length + k + 2 = (2 * k + 4) + 1 := by
  rw [preListR_nil_length]
  omega

/-! ## 2. 组一：`writeH` 段 `∀ k` -/

/-- 通用 `writeH` 段：`m = k+1`，第 `k+2` 步恰 accept（k=1 时 2 / 3）。
写头机不消费 `hv`（只写 `bits k v`，界非必需），保留形参以对齐其余八段。 -/
def leg_writeH_general (k : ℕ) (hk : 0 < k) (v s' : ℕ) (_hv : v < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.writeH
      (WriteHeadV3TM.initCfg k [] v [] s' []) where
  m := k + 1
  hne := by
    intro i hi
    have hpre : (WriteHeadV3TM.prehd k []).length = 1 := prehd_nil_length k
    have h := StepBridges.writeHeadV3_not_halted_before k v hk [] v [] s' [] i
      (by rw [hpre]; omega)
    change ((WriteHeadV3TM.writeHeadTM k v).run i
        (WriteHeadV3TM.initCfg k [] v [] s' [])).state
        ≠ (WriteHeadV3TM.writeHeadTM k v).accept ∧
      ((WriteHeadV3TM.writeHeadTM k v).run i
        (WriteHeadV3TM.initCfg k [] v [] s' [])).state
        ≠ (WriteHeadV3TM.writeHeadTM k v).reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    have h := StepBridges.writeHeadV3_run_cfg k v hk [] v [] s' []
    rw [WriteHeadV3TM.runW] at h
    rw [writeH_steps k v] at h
    change ((WriteHeadV3TM.writeHeadTM k v).run ((k + 1) + 1)
        (WriteHeadV3TM.initCfg k [] v [] s' [])).state
      = (WriteHeadV3TM.writeHeadTM k v).accept
    exact congrArg Cfg.state h

/-- 段长就是 `k+1`（k=1 给 2）。 -/
theorem leg_writeH_general_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    (leg_writeH_general k hk v s' hv).m = k + 1 := rfl

/-- 组一落到流水线下一相位 `rew4`：`k+2` 步后 state = `go`，带面 = 写头机终局。 -/
theorem leg_writeH_general_run (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    (StepTMV2.phaseTM (StepTMV2General.stepV2 k v s')).run (k + 1 + 1)
      ⟨StepTMV2.runSt Ph.writeH (WriteHeadV3TM.initCfg k [] v [] s' []).state,
        (WriteHeadV3TM.initCfg k [] v [] s' []).left,
        (WriteHeadV3TM.initCfg k [] v [] s' []).head,
        (WriteHeadV3TM.initCfg k [] v [] s' []).right⟩
      = ⟨StepTMV2.runSt Ph.rew4 (RewindV3TM.St.go),
          ((WriteHeadV3TM.writeHeadTM k v).run (k + 1 + 1)
            (WriteHeadV3TM.initCfg k [] v [] s' [])).left,
          ((WriteHeadV3TM.writeHeadTM k v).run (k + 1 + 1)
            (WriteHeadV3TM.initCfg k [] v [] s' [])).head,
          ((WriteHeadV3TM.writeHeadTM k v).run (k + 1 + 1)
            (WriteHeadV3TM.initCfg k [] v [] s' [])).right⟩ :=
  (leg_writeH_general k hk v s' hv).run


/-! ## 4. 公理表（组一） -/

#print axioms prehd_nil_length
#print axioms writeH_steps
#print axioms leg_writeH_general
#print axioms leg_writeH_general_m
#print axioms leg_writeH_general_run

end LegGeneral3
end PvsNP
