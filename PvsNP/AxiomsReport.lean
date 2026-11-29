/-
  AxiomsReport.lean —— V2 集中公理总表（只读报告文件，不改动任何既有模块）
  目的：给 V1 复核中 14 个「不自报公理」的文件补一个自证入口。
  用法：lake env lean PvsNP/AxiomsReport.lean
-/
import PvsNP.PadExact
import PvsNP.MulUCnt
import PvsNP.MulUHsafe
import PvsNP.AddUHsafe
import PvsNP.SingleFull
import PvsNP.SingleFull2
import PvsNP.SingleFull3
import PvsNP.SingleFull4
import PvsNP.SingleFull5
import PvsNP.IterPhysical
import PvsNP.InitBridgeWire
import PvsNP.RoundStepsMono
import PvsNP.MulStepsMono

-- PadExact
#print axioms PvsNP.PadExact.run_pad_exact
#print axioms PvsNP.PadExact.addU_pad_exact_decide
#print axioms PvsNP.PadExact.mulU_pad_exact_refute

-- MulUCnt
#print axioms PvsNP.MulUCnt.mulU_cnt
#print axioms PvsNP.MulUCnt.cntFullMulU_eq
#print axioms PvsNP.MulUCnt.mulU_cnt_eq_cntFullMulU

-- MulUHsafe
#print axioms PvsNP.MulUHsafe.mulU_hsafe

-- AddUHsafe
#print axioms PvsNP.AddUHsafe.addU_hsafe

-- SingleFull
#print axioms PvsNP.SingleFull.rm_noHalt
#print axioms PvsNP.SingleFull.phase1_run

-- SingleFull2
#print axioms PvsNP.SingleFull2.phase1_run3
#print axioms PvsNP.SingleFull2.singleTM3_upto_40

-- SingleFull3
#print axioms PvsNP.SingleFull3.singleTM3_upto_65
#print axioms PvsNP.SingleFull3.rmR_run_le

-- SingleFull4
#print axioms PvsNP.SingleFull4.halted4_iff
#print axioms PvsNP.SingleFull4.run_one4
#print axioms PvsNP.SingleFull4.phase1_run4

-- SingleFull5
#print axioms PvsNP.SingleFull5.halted5_iff
#print axioms PvsNP.SingleFull5.singleδ5_of_lt

-- IterPhysical
#print axioms PvsNP.IterPhysical.iterStep_physical
#print axioms PvsNP.IterPhysical.runKP_run

-- InitBridgeWire
#print axioms PvsNP.InitBridgeWire.wholeRun_physical
#print axioms PvsNP.InitBridgeWire.wholeRun_steps_le

-- RoundStepsMono
#print axioms PvsNP.RoundStepsMono.roundSteps_mono
#print axioms PvsNP.RoundStepsMono.wholeRun_closed_form

-- MulStepsMono
#print axioms PvsNP.MulStepsMono.roundSteps_mono_uncond
#print axioms PvsNP.MulStepsMono.wholeRun_closed_form'
