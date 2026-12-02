/-
# L7cx2 · 桥补闭合：`c*_eq` 的通用 `k` 版

交接卡：`CARD_L7cx_桥补闭合.md`。只新增，不改已有文件。

把 `StepV2RunGeneral.c3g … c9g`（`nextCfg` 抽象入口）接到各 frozen 模板的
定义域上。k=1 版在 `StepFinal2.c3_eq … c9_eq`，这里按
`StepBridges.readHeadV3_run_cfg / readStateV3_run_cfg / …`（全 config 等式）
逐条机械搬运；写法照抄 `StepFinal2.c2_eq / c3_eq`（`cfg_ext` + 四分量），
不手搓结构字面量（`Qph` 是普通 def，`simp`/`rw` 在 implicit transparency 下看不穿）。
-/

import PvsNP.StepV2RunGeneral
import PvsNP.StepFinal2
import PvsNP.StepBridges

namespace PvsNP
namespace StepV2RunGeneralBridge

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph Leg Chain SameTape nextCfg phaseTM runSt)
open PvsNP.StepV2RunGeneral

set_option autoImplicit false

/-! ## 1. 长度小引理（搬运的地基） -/

theorem junk_length (k : ℕ) (L : List ℕ) :
    (ReadHeadV3TM.junk k L).length = L.length * (k + 1) + 1 := by
  simp [ReadHeadV3TM.junk, TapeV3.cells_length]

theorem seen_length (k h : ℕ) (R : List ℕ) (s : ℕ) (tail : List (Option V3Sym)) :
    (ReadHeadV3TM.seen k h R s tail).length
      = k + 1 + (R.length * (k + 1) + 1 + (k + 1 + 1 + tail.length)) := by
  simp [ReadHeadV3TM.seen, TapeV3.bits_length, TapeV3.cells_length,
    TapeV3.cell_length]
  omega

theorem wsLeft_len (k s : ℕ) (pre : List V3Sym) :
    (StepBridges.wsLeft k s pre).length = pre.length + 1 + k :=
  StepBridges.wsLeft_length k s pre

/-! ## 2. `c2g_eq`：`rew1` 一步后 = 读头机 `initCfg` -/

theorem c2g_eq (k v s' : ℕ) :
    c2g k v s'
      = ReadHeadV3TM.initCfg k [] v [] s' [] :=
  StepFinal2.cfg_ext rfl
    ((LegGeneral.c2_left k v s').trans (LegGeneral.init_left k v s').symm)
    ((LegGeneral.c2_head k v s').trans (LegGeneral.init_head k v s').symm)
    ((LegGeneral.c2_right k v s').trans (LegGeneral.init_right k v s').symm)

/-! ## 3. `c3g_eq`：`readH` 终局 = `rew2` 入口（`junk k []`） -/

theorem c3g_eq (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    c3g k v s' (2 * k + 5)
      = StepFinal2.rewCfg [] (some V3Sym.hd) []
          (ReadHeadV3TM.seen k v [] s' []) := by
  have _hk := hk
  have h := StepBridges.readHeadV3_run_cfg k v [] [] s' [] hv
    (by simp : ∀ x ∈ ([] : List ℕ), x < 2 ^ k)
  have hlen : (ReadHeadV3TM.preList k [] v []).length
      + ([] : List ℕ).length * (k + 1) + k + 3 = 2 * k + 5 + 1 := by
    rw [LegGeneral.preList_nil_length k v]; simp; omega
  rw [hlen] at h
  refine StepFinal2.cfg_ext rfl ?_ ?_ ?_
  · unfold c3g nextCfg StepTMV2General.stepV2
    dsimp only [StepTMV2General.Mph, Ph.next]
    rw [c2g_eq k v s']
    exact (congrArg Cfg.left h).trans
      (by simp [ReadHeadV3TM.junk, TapeV3.cells, StepFinal2.rewCfg])
  · unfold c3g nextCfg StepTMV2General.stepV2
    dsimp only [StepTMV2General.Mph, Ph.next]
    rw [c2g_eq k v s']
    exact congrArg Cfg.head h
  · unfold c3g nextCfg StepTMV2General.stepV2
    dsimp only [StepTMV2General.Mph, Ph.next]
    rw [c2g_eq k v s']
    exact congrArg Cfg.right h

/-! ## 4. 公理表 -/

#print axioms junk_length
#print axioms seen_length
#print axioms wsLeft_len
#print axioms c2g_eq
#print axioms c3g_eq

end StepV2RunGeneralBridge
end PvsNP
