/-
# T32：关键定理名漂移检查（gate 前护栏）

零证明、零 sorry：本文件只做
1. `#check <全限定名>` —— 确认名字还在（重构没改名 / 没丢）
2. `#print axioms <全限定名>` —— 顺手记录公理依赖

⚠️ 六个模块当前**没有 `.olean`**（未被 build），故其 9 条名字无法 `#check`，
本文件末尾以注释形式列出（源码侧已 grep 确认存在）。详见 `scratch/nameguard.md`：
`CoefAssemble` / `Whole2Bridge` / `WalkTail` / `CntFullFinal` / `ThreePack` / `InitToHome`。
-/
import PvsNP.SingleFull4
import PvsNP.SingleFull5
import PvsNP.IterPhysical
import PvsNP.InitBridgeWire
import PvsNP.MulStepsMono
import PvsNP.SingleClosed
import PvsNP.IterSingle
import PvsNP.CrossMove
import PvsNP.PadCountMulU
import PvsNP.MulUCnt
import PvsNP.HrestProof
import PvsNP.SeamBridge2
import PvsNP.ChainWire
import PvsNP.ZoneControl2
import PvsNP.HSemAssembly
import PvsNP.FinalStatement
import PvsNP.DeviceLayerInst
import PvsNP.FourNoHalt
import PvsNP.ThreeSemantic
import PvsNP.SelfRefEnum
import PvsNP.SelfRefSem
import PvsNP.PrefixGap
import PvsNP.SyncLemma
import PvsNP.UniversalSim
import PvsNP.CoefAssemble
import PvsNP.Whole2Bridge
import PvsNP.WalkTail
import PvsNP.CntFullFinal
import PvsNP.ThreePack
import PvsNP.InitToHome

/-! ## D 线 -/

#check @PvsNP.SingleFull4.singleTM4_run
#print axioms PvsNP.SingleFull4.singleTM4_run
#check @PvsNP.SingleFull5.singleTM5_flip
#print axioms PvsNP.SingleFull5.singleTM5_flip
#check @PvsNP.IterPhysical.iterStep_physical
#print axioms PvsNP.IterPhysical.iterStep_physical
#check @PvsNP.IterPhysical.iterStepsFK_physical
#print axioms PvsNP.IterPhysical.iterStepsFK_physical
#check @PvsNP.InitBridgeWire.wholeRun_physical
#print axioms PvsNP.InitBridgeWire.wholeRun_physical
#check @PvsNP.MulStepsMono.iterStepsKP_closed_form'
#print axioms PvsNP.MulStepsMono.iterStepsKP_closed_form'
#check @PvsNP.SingleClosed.iterStep_single'
#print axioms PvsNP.SingleClosed.iterStep_single'
#check @PvsNP.IterSingle.iterStepsSingle_run
#print axioms PvsNP.IterSingle.iterStepsSingle_run
#check @PvsNP.IterSingle.iterStepsSingle_eq
#print axioms PvsNP.IterSingle.iterStepsSingle_eq
#check @PvsNP.CrossMove.ferry_run
#print axioms PvsNP.CrossMove.ferry_run

/-! ## E 线 -/

#check @PvsNP.PadCountMulU.seamThenEval_count_run
#print axioms PvsNP.PadCountMulU.seamThenEval_count_run
#check @PvsNP.MulUCnt.mulU_cnt
#print axioms PvsNP.MulUCnt.mulU_cnt
#check @PvsNP.HrestProof.Eiter_closed
#print axioms PvsNP.HrestProof.Eiter_closed
#check @PvsNP.SeamBridge2.bridgeThenEval_run''''
#print axioms PvsNP.SeamBridge2.bridgeThenEval_run''''

/-! ## T 线 -/

#check @PvsNP.ChainWire.chain_run
#print axioms PvsNP.ChainWire.chain_run
#check @PvsNP.ZoneCtl2.zone_contract2
#print axioms PvsNP.ZoneCtl2.zone_contract2
#check @PvsNP.HSemAssembly.hsem_of_device
#print axioms PvsNP.HSemAssembly.hsem_of_device
#check @PvsNP.FinalStatement.hsem_conditional
#print axioms PvsNP.FinalStatement.hsem_conditional
#check @PvsNP.DevLayer.deviceLayer_param
#print axioms PvsNP.DevLayer.deviceLayer_param
#check @PvsNP.DevFourN.DevInstN.hsem_inst'
#print axioms PvsNP.DevFourN.DevInstN.hsem_inst'
#check @PvsNP.DevFourN.three_run
#print axioms PvsNP.DevFourN.three_run
#check @PvsNP.DevThree4.three_run_from_init
#print axioms PvsNP.DevThree4.three_run_from_init
#check @PvsNP.SelfRefEnum.hsem_of_encoding
#print axioms PvsNP.SelfRefEnum.hsem_of_encoding
#check @PvsNP.SelfRefSem.hsem_not_implied
#print axioms PvsNP.SelfRefSem.hsem_not_implied
#check @PvsNP.SelfRefSem.no_single_D_suffices
#print axioms PvsNP.SelfRefSem.no_single_D_suffices
#check @PvsNP.PrefixGap.flipAccept_needs_prefix_gap
#print axioms PvsNP.PrefixGap.flipAccept_needs_prefix_gap
#check @PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed
#print axioms PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed
#check @PvsNP.UniversalSim.complementDeciderInit_all
#print axioms PvsNP.UniversalSim.complementDeciderInit_all

/-! ## T34 已补 olean：以下 9 条已进入 `#check`

D 线
* `PvsNP.CoefAssemble.coefRun_run`
* `PvsNP.CoefAssemble.coefRun_halted`
* `PvsNP.Whole2Bridge.whole2_then_bridge_run`

E 线
* `PvsNP.WalkTail.seamThenEval_blank_run`
* `PvsNP.CntFullFinal.seamThenEval_count_final`
* `PvsNP.CntFullFinal.cntFull_final`

T 线
* `PvsNP.DevThreePack.three_run_accept`
* `PvsNP.InitToHome.bridge_iff_residual`
* `PvsNP.InitToHome.strictness_jWalk`
-/

/-! ## D 线（补齐） -/

#check @PvsNP.CoefAssemble.coefRun_run
#print axioms PvsNP.CoefAssemble.coefRun_run
#check @PvsNP.CoefAssemble.coefRun_halted
#print axioms PvsNP.CoefAssemble.coefRun_halted
#check @PvsNP.Whole2Bridge.whole2_then_bridge_run
#print axioms PvsNP.Whole2Bridge.whole2_then_bridge_run

/-! ## E 线（补齐） -/

#check @PvsNP.WalkTail.seamThenEval_blank_run
#print axioms PvsNP.WalkTail.seamThenEval_blank_run
#check @PvsNP.CntFullFinal.seamThenEval_count_final
#print axioms PvsNP.CntFullFinal.seamThenEval_count_final
#check @PvsNP.CntFullFinal.cntFull_final
#print axioms PvsNP.CntFullFinal.cntFull_final

/-! ## T 线（补齐） -/

#check @PvsNP.DevThreePack.three_run_accept
#print axioms PvsNP.DevThreePack.three_run_accept
#check @PvsNP.InitToHome.bridge_iff_residual
#print axioms PvsNP.InitToHome.bridge_iff_residual
#check @PvsNP.InitToHome.strictness_jWalk
#print axioms PvsNP.InitToHome.strictness_jWalk
