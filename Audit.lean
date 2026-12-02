import PvsNP.RoundLoop
import PvsNP.SpaceLedger
import PvsNP.StepUniformH
import PvsNP.TabFromH
import PvsNP.TuringMachine
import PvsNP.WalkWall
import PvsNP.RoundCopy
import PvsNP.RoundCtx
import PvsNP.DecCtr
import PvsNP.LoopS1b
import PvsNP.LoopClosed
import PvsNP.PhaseLoop
import PvsNP.PhaseHandoff
import PvsNP.PhaseRearm
import PvsNP.PhaseCycle
import PvsNP.CarryBackRead3
import PvsNP.CarryBackH
import PvsNP.ApplyTMWalk
import PvsNP.ApplyTM
import PvsNP.Complexity
import PvsNP.Main
import PvsNP.TqbfRoute
import PvsNP.EnumInit
import PvsNP.QueryDiag
import PvsNP.PolyBound
import PvsNP.Relativization
import PvsNP.Enumeration
import PvsNP.Pairing
import PvsNP.OracleVerifiers
import PvsNP.Verifier
import PvsNP.SpaceSim
import PvsNP.SpaceMono2
import PvsNP.BudgetGap
import PvsNP.TagDecide
import PvsNP.Collapse
import PvsNP.NaturalProofs
import PvsNP
import PvsNP.T9Loop
import PvsNP.T9Loop2
import PvsNP.T9Loop3
import PvsNP.T9Loop4
import PvsNP.T9Loop5
import PvsNP.T9Total
import PvsNP.SeamGuard
import PvsNP.SeamGuard2
import PvsNP.PolyLayout
import PvsNP.SpaceBoundTM
import PvsNP.CollapseFinal
import PvsNP.HoldCfgH
import PvsNP.SkipMulTM
import PvsNP.Fetch3H
import PvsNP.S1cTailTM
import PvsNP.T9Loop9
import PvsNP.T9Loop10
import PvsNP.OracleAsk
import PvsNP.VerifierSlot
import PvsNP.SetSegTMRun
import PvsNP.ApplyDynTM
import PvsNP.StepAccRun
import PvsNP.ShiftTMRun
import PvsNP.SetupTMRun
import PvsNP.DecTM
import PvsNP.ReemitH
import PvsNP.RestartTM
import PvsNP.RoundSystemReal
import PvsNP.Reemit2H
import PvsNP.ReemitSegsH
import PvsNP.ReemitOrderH
import PvsNP.RoundRegionReset
import PvsNP.TapeDecoder
import PvsNP.TapeLayout
import PvsNP.InterpStep
import PvsNP.InterpStepFix
import PvsNP.FixedStateBlock
import PvsNP.InterpFull
import PvsNP.SymEncoding
import PvsNP.Wiring
import PvsNP.AlgAskedFree
import PvsNP.AlgMachineSep
import PvsNP.AlgMachineSep2
import PvsNP.Audit5Fixes
import PvsNP.CertVerifyTM
import PvsNP.UnivSimTM
import PvsNP.UniversalSpaceSim
import PvsNP.SliceGapCert
import PvsNP.BarrierSingle
import PvsNP.PhaseSpace
import PvsNP.PhaseSpaceFix
import PvsNP.CertEnumTM
import PvsNP.CertSearchAssemble
import PvsNP.AcceptBridge
import PvsNP.Regression
import PvsNP.CarryTradeoffSharp
import PvsNP.InterpCost
import PvsNP.InterpStepTM
import PvsNP.SimStepBridge
import PvsNP.StateMoveTM
import PvsNP.WalkTM
import PvsNP.SecureDagUnsat
import PvsNP.NaturalRepair
import PvsNP.TableDeckTM
import PvsNP.NondetTM
open PvsNP PvsNP.Natural
#print axioms PvsNP.T9.srcGrow_run
#print axioms PvsNP.T9.srcGrow_tape_len
#print axioms PvsNP.T9.srcShrink_run
#print axioms PvsNP.T9.srcShrink_tape_len
#print axioms PvsNP.T9.srcSeg_len_iff
#print axioms PvsNP.T9.srcSeg_rewrite_len
#print axioms PvsNP.T9.oneStep_mirror_stable
#print axioms PvsNP.T9.oneStep_state_takes_mirror
#print axioms PvsNP.T9.loopInv_step
#print axioms PvsNP.T9.rounds_run

#print axioms PvsNP.RoundSystemReal.realT_step
#print axioms PvsNP.RoundSystemReal.realT_run_eq
#print axioms PvsNP.RoundSystemReal.realT_step_exit
#print axioms PvsNP.RoundSystemReal.exitHand_run
#print axioms PvsNP.RoundSystemReal.exitHand_run_pRegion
#print axioms PvsNP.RoundSystemReal.realR_step
#print axioms PvsNP.RoundSystemReal.realR_run_lift
#print axioms PvsNP.RoundSystemReal.realR_round
#print axioms PvsNP.T9.oneStep_rounds
#print axioms PvsNP.T9B2.sk_run
#print axioms PvsNP.T9B2.hlink_false
#print axioms PvsNP.T9B2.outCells_ne_inCells
#print axioms PvsNP.T9B2.hlink_cursor
#print axioms PvsNP.T9B2.skOut_right_ne_entry_right

-- T9 第四批（T9Loop4）：一轮 = mirrorWrite ▸ seekSlot 的复合机 + k 轮
#print axioms PvsNP.T9C.roundInv
#print axioms PvsNP.T9C.round_closed_iff
#print axioms PvsNP.T9C.hlink_uninhabited
#print axioms PvsNP.T9C.oneStepOut_ne_roundIn_right
#print axioms PvsNP.T9C.mm_safe
#print axioms PvsNP.T9C.sk_safe
#print axioms PvsNP.T9C.round_run
#print axioms PvsNP.T9C.round2_run
#print axioms PvsNP.T9C.round3_run
#print axioms PvsNP.T9C.round_steps_bound

-- T9 第五批（T9Loop5）：mmInGen 解耦（状态格 q / 镜像格 mir 两个独立参数）
#print axioms PvsNP.T9D.mmGen_run
#print axioms PvsNP.T9D.mmGen_safe
#print axioms PvsNP.T9D.mmInGen_self
#print axioms PvsNP.T9D.mwGen_run
#print axioms PvsNP.T9D.roundGen_run
#print axioms PvsNP.T9D.roundGenInv
#print axioms PvsNP.T9D.roundGen_feeds_next
#print axioms PvsNP.T9D.roundGen_needs_decoupling
#print axioms PvsNP.T9D.roundGen2_run
#print axioms PvsNP.T9D.roundGen3_run
#print axioms PvsNP.T9D.roundGen3_steps_bound
#print axioms exists_oracle_diag
#print axioms OTM.unfold_eval
#print axioms queryLang_mem_OracleP
#print axioms testLang_mem_OracleNP
#print axioms testLang_not_mem_OracleP_bgs
#print axioms bgs_separation
#print axioms OracleP_subset_OracleNP
#print axioms P_subset_NP
#print axioms PvsNP.slice_mem_OracleP_collapseA
#print axioms sliceLang_mem_OracleP_upspace
#print axioms bgs_collapse
#print axioms bgs_collapse_rawFragment
#print axioms univ_mem_OracleP
#print axioms acceptAllOTM_decides
#print axioms OracleNPRawSlice_trivial_subset_OracleP
#print axioms P_ne_NP
#print axioms tagEncode_injective
#print axioms spaceLang_iff_oracle
#print axioms tagWriting_orun
#print axioms tagQuery_after_tag
#print axioms tagQueryOTM_decides_oracle
#print axioms spaceLang_mem_OracleP
#print axioms PSPACE_subset_OracleP_tqbf
#print axioms kindLang_mem_OracleP_hardSlice
#print axioms upSliceLang_mem_OracleP_hardSlice
#print axioms const_false_has_circuit
#print axioms GapBridge.ps_run
#print axioms GapBridge.ps_rounds
#print axioms GapBridge.ps_fin
#print axioms GapBridge.ps_safe
#print axioms GapBridgeN.markN_safe0
#print axioms GapBridgeN.markN_safe1
#print axioms GapBridgeN.markN_safe2
#print axioms GapBridge3.bridge3_run
#print axioms GapBridge3.bridge3_run_safe
#print axioms GapBridge.ps_pre_accept
#print axioms GapBridge.ps_sweep
#print axioms StepB.sB1_run
#print axioms StepB.sB2_run
#print axioms StepB.sB3_run
#print axioms StepB.sB4_run
#print axioms StepB.sB5_run
#print axioms StepB.stepB_run
#print axioms StepB.stepB_run_safe
#print axioms StepB.tail3_run
#print axioms StepB.tail3_run_b3
#print axioms StepB.tail3_run_b3_safe
#print axioms StepB.tail3_run_slotOut
#print axioms Link7.link_run
#print axioms Link7.link_run_safe
#print axioms Link7.link_run_from_hit
#print axioms Link7.b3_run
#print axioms Link7.walkX_run
#print axioms StepB.b3Right_ne_tail9
#print axioms StepB.b3RightNoZ_ne_tail9
#print axioms StepB.b3Right_ne_mrEntry
#print axioms StepB.slotOut_rev
#print axioms StepB.decCfgW₂_append
#print axioms StepB.slotWrite_run
#print axioms StepB.slotWrite_phys
#print axioms StepB.zMark_run
#print axioms StepB.zMark_tape
#print axioms StepB.toSlot0_run
#print axioms StepB.toSlot0_run_state
#print axioms StepB.eraseSlot_run
#print axioms StepB.eraseSlot_run_state
#print axioms StepB.pushSlot_run
#print axioms StepB.pushSlot_run_state
#print axioms StepB.dirStepR_run
#print axioms StepB.dirStepL_run

#print axioms PvsNP.EnumLoop.loop_found
#print axioms PvsNP.EnumLoop.loop_none
#print axioms PvsNP.EnumLoop.loop_rounds
#print axioms PvsNP.EnumLoop.loop_accepts_only_on_reject
#print axioms PvsNP.EnumLoop.loop_decides
#print axioms PvsNP.EnumLoop.loop_walk
#print axioms PvsNP.EnumLoop.loop_some_reject_accepts
#print axioms PvsNP.EnumLoop.loop_none_poly
#print axioms PvsNP.EnumLoop.loop_found_poly
#print axioms PvsNP.EnumLoop.decInput_encInput
#print axioms PvsNP.EnumLoop.encInput_inj
#print axioms PvsNP.EnumLoop.init_ne_home
#print axioms StepB.oneStep_run
#print axioms StepB.oneStep_run_state
#print axioms StepB.slotWriteS_run
#print axioms StepB.slotWriteS_run_state
#print axioms StepB.slotNavX_run
#print axioms StepB.toSlot0_run
#print axioms StepB.rearm_run
#print axioms StepB.tm3_run

-- 第 7 步 ▸ 链式模拟 接缝（`ChainJoin.lean`，2026-11-26）
#print axioms PvsNP.ChainJoin.handoff
#print axioms PvsNP.ChainJoin.handoff_step
#print axioms PvsNP.ChainJoin.handoff_step_apply
#print axioms PvsNP.ChainJoin.phase12_run_cfg_safe
#print axioms PvsNP.ChainJoin.phase12Steps_eq
#print axioms PvsNP.ChainJoin.oneStepThenPhase12

-- 左分支镜像 `slotSep`（2026-11-26）
#print axioms PvsNP.BranchMirror.slotSep_run
#print axioms PvsNP.BranchMirror.slotSep_run_state
#print axioms PvsNP.BranchMirror.slotSep_on_dirStepL
#print axioms PvsNP.BranchMirror.dirStepL_run_state
#print axioms PvsNP.BranchMirror.tail3L_run

-- T7 第三批 第 3 件（EnumInner）：真内层机 `Bpar` + 修正接口 + 反例定理
#print axioms PvsNP.EnumLoop.Bpar_cleanHaltsPT
#print axioms PvsNP.EnumLoop.Bpar_not_cleanHaltsB
#print axioms PvsNP.EnumLoop.CleanHaltsPT_of_CleanHaltsB
#print axioms PvsNP.EnumLoop.B1_cleanHaltsB

-- T7 乙路线（EnumQuot）：尾随空白等价 + 商空间判定 + 端到端总装
#print axioms PvsNP.EnumQuot.tailEq_step
#print axioms PvsNP.EnumQuot.tailEq_run
#print axioms PvsNP.EnumQuot.tailEq_halt_iff
#print axioms PvsNP.EnumQuot.stop_shape_iff
#print axioms PvsNP.EnumQuot.loop_accepts_of_reject_padded
#print axioms PvsNP.EnumQuot.seq_chain_run
-- T7 甲路线（EnumLoopBlanks）：接口重述到 `homeBlanks · tail`，真 `Bpar` 取 `tail = 1`
#print axioms PvsNP.EnumLoop.loop_overflow_step_b
#print axioms PvsNP.EnumLoop.loop_roundPT
#print axioms PvsNP.EnumLoop.loop_roundsPT
#print axioms PvsNP.EnumLoop.loop_walkPT
#print axioms PvsNP.EnumLoop.loop_some_reject_acceptsPT
#print axioms PvsNP.EnumLoop.loop_nonePT
#print axioms PvsNP.EnumLoop.loop_nonePT_zero
#print axioms PvsNP.EnumLoop.loop_accepts_onlyPT
#print axioms PvsNP.EnumLoop.loop_decidesPT
#print axioms PvsNP.EnumLoop.Bpar_run_blanksOne_full
#print axioms PvsNP.EnumLoop.Bpar_cleanHaltsPTB
#print axioms PvsNP.EnumLoop.loop_accepts_of_Bpar_reject

-- T9 时间界合成（PolyAssemble / PolySteps / PolyInterface，2026-11-26）
#print axioms PvsNP.polyStep_iff_exists_poly
#print axioms PvsNP.seq_run_polyStep
#print axioms PvsNP.not_polyStep_enum_loop
#print axioms PvsNP.oneStepSteps_polyStep
#print axioms PvsNP.tail3Lsteps_polyStep
#print axioms PvsNP.enumDeciderSteps_polyStep
#print axioms PvsNP.spaceDecider_d_of_polyStep
#print axioms PvsNP.routeA_unavailable_for_enum_loop

-- T3 stepB 装配（StepBAssemble）：dirStep 分支机 + stepB2 + stepTM
#print axioms PvsNP.StepBAssemble.dirStep_run_right
#print axioms PvsNP.StepBAssemble.dirStep_run_left
#print axioms PvsNP.StepBAssemble.dirStep_nohalt_right
#print axioms PvsNP.StepBAssemble.dirStep_nohalt_left
#print axioms PvsNP.StepBAssemble.stepB2_run
#print axioms PvsNP.StepBAssemble.stepB2Out_tape_eq_stepBOut
#print axioms PvsNP.StepBAssemble.stepTM_run

-- T9 · G1 规模参数 ↔ 输入长度（PolyGaps，2026-11-26 晚）
#print axioms PvsNP.G1.stepsOnInput_quad
#print axioms PvsNP.G1.candLen_le_input
#print axioms PvsNP.G1.tableRows_le_input
#print axioms PvsNP.G1.stateSym_le_input
#print axioms PvsNP.G1.cfgW_le_input
#print axioms PvsNP.G1.qav_le_width
#print axioms PvsNP.G1.stepAsteps_unbounded
#print axioms PvsNP.G1.tail3steps_unbounded
#print axioms PvsNP.G1.stepA_steps_le_of_len
#print axioms PvsNP.G1.stepA_steps_le_input
#print axioms PvsNP.G1.stepA_steps_le_input_cfgW
#print axioms PvsNP.G1.perRound_stepsOnInput
#print axioms PvsNP.G1.enumTotal_stepsOnInput
#print axioms PvsNP.EnumLoop.init_no_none_in_right
#print axioms PvsNP.EnumLoop.padBlankTM_run
#print axioms PvsNP.EnumLoop.padBlankTM_run_homeBlanks
#print axioms PvsNP.EnumLoop.pad_nonhalt
#print axioms PvsNP.EnumLoop.seq_run_inr_noReject
#print axioms PvsNP.EnumLoop.closeTM_step_handoff
#print axioms PvsNP.EnumLoop.closeTM_run_from_handoff
#print axioms PvsNP.EnumLoop.closeTM_safe
#print axioms PvsNP.EnumLoop.loop_noReject_of_run
#print axioms PvsNP.EnumLoop.closeTM_noReject
#print axioms PvsNP.EnumLoop.closeTM_run_accept_Bpar
#print axioms PvsNP.EnumLoop.closeTM_run_reject_Bacc

-- T9 · 布局定义（PolyLayout，2026-11-26 深夜）：合法性 ⇒ 五条长度账 + 每趟步数
#print axioms PvsNP.Tape.canon_legal
#print axioms PvsNP.Tape.canon_A_length
#print axioms PvsNP.Tape.Legal.npad_le
#print axioms PvsNP.Tape.Legal.u_le
#print axioms PvsNP.Tape.Legal.pad2_le
#print axioms PvsNP.Tape.Legal.kk_le
#print axioms PvsNP.Tape.Legal.m_le
#print axioms PvsNP.Tape.Legal.k_le
#print axioms PvsNP.Tape.perRound_steps_le_of_legal
#print axioms PvsNP.Tape.stepsOnInput_pow_add
#print axioms PvsNP.Tape.perRound_stepsOnInput_of_space
#print axioms PvsNP.Tape.perRound_stepsOnInput_canon
#print axioms PvsNP.Tape.stepBsteps_le_of_legal
#print axioms PvsNP.Tape.polyStep_pow_add
#print axioms PvsNP.Tape.perRoundSteps_polyStep_of_space
#print axioms PvsNP.Tape.perRoundSteps_polyStep_canon

-- T9 第二批（T9Loop2）：镜像格刷新机 markMirror + mirrorWrite 接缝
#print axioms PvsNP.T9B2.mm_run
#print axioms PvsNP.T9B2.mirrorWrite_seam

-- T9 · G4 路线 B 算术（PolyRouteB）：2^m ≤ (M+1)^S 与显式 d
#print axioms PvsNP.two_pow_le_pow_of_two_mul_le
#print axioms PvsNP.two_pow_mul_le_configCount
#print axioms PvsNP.spaceDecider_d_of_enumSteps
#print axioms PvsNP.enumSteps_fit_of_le_routeBd

-- T9 剥段机（EnumStrip）：带长单调 ⇒ 逐字接入口构造性不可能 + Padded 接缝
#print axioms PvsNP.EnumLoop.run_tapeLen_le
#print axioms PvsNP.EnumLoop.unreachable_loopEntry
#print axioms PvsNP.EnumLoop.unreachable_padEntry

-- G2/G5 空间界与停机（SpaceBoundTM）：单步±1 / 单调 / 终点⇒全程 / loopTM 实例 / 收口
#print axioms PvsNP.step_space_le_succ
#print axioms PvsNP.space_le_step_space
#print axioms PvsNP.run_space_le_add
#print axioms PvsNP.run_space_le_run
#print axioms PvsNP.run_space_le_of_final
#print axioms PvsNP.halted_run_of_halted_le
#print axioms PvsNP.seq_halt_from
#print axioms PvsNP.homeAt_space_le
#print axioms PvsNP.loopTM_none_halt_space
#print axioms PvsNP.loopTM_found_halt_space
#print axioms PvsNP.spaceDecider_d_of_finalSpace
#print axioms PvsNP.spaceDecider_d_of_halt_le
#print axioms PvsNP.spaceDecider_d_of_workspace

-- T9 剥段机（EnumStrip）：stripTM 本体 + Padded 接缝
#print axioms PvsNP.EnumLoop.strip_encInput_run
#print axioms PvsNP.EnumLoop.strip_init_run
#print axioms PvsNP.EnumLoop.strip_exit_padded
#print axioms PvsNP.EnumLoop.strip_handoff_padded

-- T9 剥段机收尾（EnumStrip §8）：strip_nonhalt + 复合机 stripTM ▸ closeTM
#print axioms PvsNP.EnumLoop.strip_nonhalt
#print axioms PvsNP.EnumLoop.stripClose_run
#print axioms PvsNP.EnumLoop.stripClose_run_state
#print axioms PvsNP.EnumLoop.stripClose_accepts
#print axioms PvsNP.EnumLoop.stripClose_safe_le

-- T9 铺带机（LayoutTape）：writeTM + layoutTM + Padded 落点
#print axioms PvsNP.LayoutTape.padded_run
#print axioms PvsNP.LayoutTape.padded_run_state
#print axioms PvsNP.LayoutTape.writeTM_run
#print axioms PvsNP.LayoutTape.layoutTM_padded
#print axioms PvsNP.LayoutTape.layoutTM_chain_state

-- T3 左向写机（StepLeftWrite）：磨段 + 写段 + 出口
#print axioms PvsNP.StepLeftWrite.toSepAny
#print axioms PvsNP.StepLeftWrite.roundL
#print axioms PvsNP.StepLeftWrite.roundsL
#print axioms PvsNP.StepLeftWrite.exitL
-- T9 收口（CollapseFinal）：109 行四格 —— d/k/m 免费 + 极性 + 语义束
#print axioms PvsNP.CollapseFinal.sliceGap_verbatim
#print axioms PvsNP.CollapseFinal.exists_d_of_poly_space_steps
#print axioms PvsNP.CollapseFinal.exists_fin_form
#print axioms PvsNP.CollapseFinal.sliceGap_of_simulation
#print axioms PvsNP.TM.swapOut_run
#print axioms PvsNP.TM.swapOut_accept_iff
/-! T9 总装（T9Total）：一轮 run/步数/段序 + 接不上的两条符号级理由 + k 轮账 + 计数层 -/
#print axioms PvsNP.T9Total.round_run
#print axioms PvsNP.T9Total.round_run_state
#print axioms PvsNP.T9Total.roundSteps_test
#print axioms PvsNP.T9Total.roundOut_left
#print axioms PvsNP.T9Total.roundOut_right
#print axioms PvsNP.T9Total.roundIn_right
#print axioms PvsNP.T9Total.preS_append_ns
#print axioms PvsNP.T9Total.roundOutRight_preS
#print axioms PvsNP.T9Total.roundInRight_preS
#print axioms PvsNP.T9Total.roundOut_right_no_sep
#print axioms PvsNP.T9Total.roundOut_ne_roundIn
#print axioms PvsNP.T9Total.roundOut_cells_ne_inCells
#print axioms PvsNP.T9Total.roundSteps_linear
#print axioms PvsNP.T9Total.roundsSteps_eq_sum
#print axioms PvsNP.T9Total.roundsSteps_closed
#print axioms PvsNP.T9Total.count_m1_overflow
#print axioms PvsNP.T9Total.count_m2_overflow
#print axioms PvsNP.T9Total.roundsSteps_m1
#print axioms PvsNP.T9Total.roundsSteps_m2

-- 外层枚举整链（EnumChainTM）：终点空间账显式 Cs=2 / Ds=1
#print axioms PvsNP.EnumChain.chainTM_space_le
#print axioms PvsNP.EnumChain.chainTM_space_le_Bacc
#print axioms PvsNP.EnumChain.chainTM_space_le_accept
/-! 接缝守卫（SeamGuard）：`seq` 没有形状检查（带子瞎子）+ T9 轮接缝「硬注入后不在任何轮入口上」 -/
#print axioms PvsNP.SeamGuard.seq_bridge_blind
#print axioms PvsNP.SeamGuard.seq_bridge_tape
#print axioms PvsNP.SeamGuard.seq_handoff_not_entry
#print axioms PvsNP.SeamGuard.roundOut_right_ne_anyRoundIn_right
#print axioms PvsNP.SeamGuard.roundOut_tape_ne_roundIn
#print axioms PvsNP.SeamGuard.roundIn_state_eq_start
#print axioms PvsNP.SeamGuard.twoRound_run_first
#print axioms PvsNP.SeamGuard.twoRound_run_handoff
#print axioms PvsNP.SeamGuard.twoRound_handoff_not_any_entry
-- T9 搬段缝判定（T9Loop6）：置换/空白 0 + 导航机 + 源段原地改
#print axioms PvsNP.T9E.oneStepOut_seam_closed_iff
#print axioms PvsNP.T9E.oneStepOut_seam_never
#print axioms PvsNP.T9E.walkR_run
#print axioms PvsNP.T9E.walkL_run
#print axioms PvsNP.T9E.srcShrink_run_g
-- 外层枚举整链 · 接受侧前提消解（EnumCandLen）：行长账 + 抵达前不停机 + 真机 Bpar
#print axioms PvsNP.EnumChain.loop_accept_cand_len
#print axioms PvsNP.EnumChain.loop_found_blanks_nonhalt
#print axioms PvsNP.EnumChain.loop_accept_budget
#print axioms PvsNP.EnumChain.chainTM_space_le_accept_found
#print axioms PvsNP.EnumChain.homeBlanks_space_any
#print axioms PvsNP.EnumChain.loop_walk_accepts
#print axioms PvsNP.EnumChain.loop_found_blanks_rounds
#print axioms PvsNP.EnumChain.loop_accept_space_of_rounds
#print axioms PvsNP.EnumChain.chainTM_space_le_accept_rounds
#print axioms PvsNP.EnumChain.Bpar_rejectRound
#print axioms PvsNP.EnumChain.Bpar_acceptRound
#print axioms PvsNP.EnumChain.chainTM_space_le_accept_Bpar
/-! 接缝守卫 2（SeamGuard2）：三处「只盘点、没修」的隐患修掉 ——
    stepAOut 全参数形状/否证（含 restore 空转、cmpU 立即拒绝）、T9Total 守卫绑当前定义（形状+否定成对）、
    roundsSteps_closed 归位到 T9Total.Steps（纯算术 + 机器读数否证） -/
#print axioms PvsNP.SeamGuard2.stepAOut_left_no_y
#print axioms PvsNP.SeamGuard2.stepAOut_left_length
#print axioms PvsNP.SeamGuard2.stepAOut_head_ne_y
#print axioms PvsNP.SeamGuard2.stepAOut_head_ne_o
#print axioms PvsNP.SeamGuard2.stepAOut_ne_restore_entry
#print axioms PvsNP.SeamGuard2.stepAOut_to_restore_noop
#print axioms PvsNP.SeamGuard2.stepAOut_ne_cmpU_entry
#print axioms PvsNP.SeamGuard2.stepAOut_to_cmpU_reject
#print axioms PvsNP.SeamGuard2.roundTM_run_shape
#print axioms PvsNP.SeamGuard2.roundTM_run_ne_roundIn
#print axioms PvsNP.SeamGuard2.roundTM_no_self_loop
#print axioms PvsNP.T9Total.Steps.roundsSteps_closed
#print axioms PvsNP.T9Total.Steps.roundsSteps_closed_arith_only
#print axioms PvsNP.T9Total.Steps.roundsSteps_no_machine_reading
#print axioms PvsNP.T5.b2n_testBit
#print axioms PvsNP.T5.parFrom_cand
#print axioms PvsNP.T5.parity_forces
#print axioms PvsNP.T5.six_m_add_twelve_le_pow
#print axioms PvsNP.T5.budget_le_configCount
#print axioms PvsNP.T5.chainTM_space_le_accept_Bpar_auto
#print axioms PvsNP.T5.chainTM_space_le_accept_Bpar_poly
#print axioms PvsNP.T5.chainTM_space_le_accept_Bpar_configBudget
-- T9 第八批（T9Loop8）：原地对调机 segSwap（区左旋 |B| 次）+ 接缝 = roundIn 入口
#print axioms PvsNP.T9G.sr_loop_run
#print axioms PvsNP.T9G.sr_loop_safe
#print axioms PvsNP.T9G.segSwap_core
#print axioms PvsNP.T9G.segSwap_seam
#print axioms PvsNP.T9G.segSwap_seam_roundIn
#print axioms PvsNP.T9G.oneStepOut_right_eq_seam_entry
#print axioms PvsNP.T9G.segSwap_from_oneStep
#print axioms PvsNP.T9G.seam_exit_noY
#print axioms PvsNP.T9G.oneStep_segSwap_roundTM
-- T9 第七批（T9Loop7）：srcShrink 不停机 + 真 k 轮状态推进（5→3→1）
#print axioms PvsNP.T9F.srcShrink_safe
#print axioms PvsNP.T9F.walkR_safe
#print axioms PvsNP.T9F.walkL_safe
#print axioms PvsNP.T9F.walkR_adv
#print axioms PvsNP.T9F.walkL_adv
#print axioms PvsNP.T9F.sw_run
#print axioms PvsNP.T9F.adv2_run
#print axioms PvsNP.T9F.adv_run
#print axioms PvsNP.T9F.chain2_run
#print axioms PvsNP.T9F.full3_run
#print axioms PvsNP.T9F.states_531_distinct
#print axioms PvsNP.T9F.three_round_mirrors
#print axioms PvsNP.T9F.adv_tape_len
#print axioms PvsNP.sliceGap_iff_exists_sliceSpec
#print axioms PvsNP.query_truth
#print axioms PvsNP.enumSpaceDecider_d_unbounded
#print axioms PvsNP.query_space_unbounded
#print axioms PvsNP.upspaceOracleTrunc_ne
#print axioms PvsNP.rejectTM_acceptsInSpace_false
#print axioms PvsNP.relativeLang_reject_eq_empty
#print axioms PvsNP.sliceGap_of_rejectTM
#print axioms PvsNP.tagEncode_succ
#print axioms PvsNP.isTag_cons_false
#print axioms PvsNP.isTag_cons_true
#print axioms PvsNP.scanModeN_spec
#print axioms PvsNP.isTagB_iff
#print axioms PvsNP.encBit_val
#print axioms PvsNP.tagScan_step
#print axioms PvsNP.tagScan_scan
#print axioms PvsNP.tagScan_step_blank
#print axioms PvsNP.tagScanOut_zero
#print axioms PvsNP.TM.space_move_le
#print axioms PvsNP.TM.space_step_le
#print axioms PvsNP.TM.space_run_le
#print axioms PvsNP.TM.space_init_le
#print axioms PvsNP.two_mul_add_le
#print axioms PvsNP.tagScan_decides
/-! T5' halt（HaltBound）：停机后冻结入口 + `K` 显式化（`∀ i ≤ 常数 + n^d`）+ `configCount` 接整机实数 -/
#print axioms PvsNP.HaltBound.run_eq_of_halted_run
#print axioms PvsNP.HaltBound.space_le_of_halted_run_of_final
#print axioms PvsNP.HaltBound.closeTM_Bpar_run_accept
#print axioms PvsNP.HaltBound.chainTM_space_le_accept_Bpar_of_N
#print axioms PvsNP.HaltBound.eight_m_add_fifteen_le_pow
#print axioms PvsNP.HaltBound.chainTM_space_le_accept_Bpar_poly_all
#print axioms PvsNP.HaltBound.chainTM_state_card
#print axioms PvsNP.HaltBound.option_bool_card
#print axioms PvsNP.HaltBound.le_configCount_self
#print axioms PvsNP.HaltBound.chainTM_space_le_accept_Bpar_configCount
#print axioms PvsNP.HaltBound.chainTM_run_accept_Bpar_configCount
#print axioms PvsNP.HaltBound.chainTM_space_le_accept_Bpar_configCount_S
-- T3 左向端到端（StepLeftEnd）：五台机左向形状 + leftStep
#print axioms PvsNP.StepLeftEnd.fiveL_run
#print axioms PvsNP.StepLeftEnd.leftStep_run
#print axioms PvsNP.StepLeftEnd.leftStep_safe
#print axioms PvsNP.StepLeftEnd.navL_runB
/-! T9 SpaceDecider 实例（SDInst）：整链包成 `SpaceDecider`（`Fin 3` 字母表 + 语义） -/
#print axioms PvsNP.SDInst.acceptsInSpaceBound_of_run
#print axioms PvsNP.SDInst.chainFinTM_acceptsInSpaceBound
#print axioms PvsNP.SDInst.chainDecider_acceptsInSpace_eq
#print axioms PvsNP.SDInst.le_budget
#print axioms PvsNP.SDInst.two_mul_le_configCount
#print axioms PvsNP.SDInst.halt_within_configCount
#print axioms PvsNP.SDInst.chainTM_run_accept_at_halt
#print axioms PvsNP.SDInst.chainTM_run_state_configCount
#print axioms PvsNP.SDInst.chainTM_acceptsInSpaceBound_accept
#print axioms PvsNP.SDInst.chainDecider_acceptsInSpace
#print axioms PvsNP.SDInst.Demo.demo_acceptsInSpace
#print axioms PvsNP.tqbfOracle_encode
#print axioms PvsNP.sliceGapFor_upspace_iff
#print axioms PvsNP.bgs_collapse_of_pspace_and_slice
#print axioms PvsNP.tqbf_route_of_obligations
#print axioms PvsNP.codeBits_budget_lt_length
#print axioms PvsNP.negChain_run_stateG
#print axioms PvsNP.negChain_decides
#print axioms PvsNP.negChain_step_ok_other
#print axioms PvsNP.outG_acc_or_rej
-- T9 原地对调机（T9Loop8）：单次左旋 + i 次左旋
#print axioms PvsNP.T9G.sr_rot
#print axioms PvsNP.T9G.sr_loop_run
#print axioms PvsNP.T9G.sr_loop_safe
#print axioms PvsNP.VerifierSlot.chainStateCardGen
#print axioms PvsNP.VerifierSlot.chainFinTMGen_acceptsInSpaceBound
#print axioms PvsNP.VerifierSlot.chainDeciderGen
#print axioms PvsNP.VerifierSlot.chainTM_run_accept_of_rounds
#print axioms PvsNP.VerifierSlot.chainGen_accept_and_space
#print axioms PvsNP.VerifierSlot.budget_gen
#print axioms PvsNP.VerifierSlot.chainDeciderGen_acceptsInSpace
-- T3 左向循环接缝（StepLeftLoop）：B 尾部一般化 + 一轮自接 + 出口=下一轮入口
#print axioms PvsNP.StepLeftLoop.leftRestB_length
#print axioms PvsNP.StepLeftLoop.rev_leftRestB
#print axioms PvsNP.StepLeftLoop.rev_leftCells_fourB
#print axioms PvsNP.StepLeftLoop.navLOutB_split
#print axioms PvsNP.StepLeftLoop.leftRoundB_run
#print axioms PvsNP.StepLeftLoop.leftRoundB_safe
#print axioms PvsNP.StepLeftLoop.leftRoundOut_left_formB
#print axioms PvsNP.StepLeftLoop.loopOut_tape
#print axioms PvsNP.StepLeftLoop.loopIn_tape
#print axioms PvsNP.StepLeftLoop.loopStep_run
#print axioms PvsNP.StepLeftLoop.loopStep_safe
#print axioms PvsNP.StepLeftLoop.loopNext
#print axioms PvsNP.StepLeftLoop.loop2_run
#print axioms PvsNP.StepLeftLoop.loop3_run

-- T3 左向收尾（StepLeftLoop §9/§10）：n 轮归纳 + 真循环机
#print axioms PvsNP.StepLeftLoop.loopN_run
#print axioms PvsNP.StepLeftLoop.loopN_run_closed
#print axioms PvsNP.StepLeftLoop.leftLoop_nRounds

-- T9 原地对调 segSwap（T9Loop8 §收尾）：出口无 y + 真拼接
#print axioms PvsNP.T9G.seam_exit_noY
#print axioms PvsNP.T9G.oneStep_segSwap_roundTM
#print axioms PvsNP.T9G.segSwap_seam

-- codeOracle 路线：打印机器
#print axioms PvsNP.codePrinterInner_run
#print axioms PvsNP.codeQuery_budget_lt_length
#print axioms PvsNP.codeOracle_route_of_obligations

-- codeOracle 路线：预算算术 + 空间单调（收尾件 1 / 2）
#print axioms PvsNP.pow_le_padLen
#print axioms PvsNP.pow_add_le_padLen_succ
#print axioms PvsNP.acceptsInSpace_eq_of_le_of_halts
#print axioms PvsNP.ceTM_acc_one
#print axioms PvsNP.ceTM_acc_fortySix
#print axioms PvsNP.acceptsInSpace_not_mono_space
#print axioms PvsNP.naive_padLen_bridge_fails
-- codeOracle 收尾：预算算术 + 空间单调反例（路线级否定）
#print axioms PvsNP.pow_add_le_padLen_succ
#print axioms PvsNP.acceptsInSpace_not_mono_space
#print axioms PvsNP.naive_padLen_bridge_fails
-- T9 第九批（T9Loop9）：整轮 oneStep ▸ segSwap ▸ roundTM 的闭环核账（G2）
#print axioms PvsNP.T9H.loop_run
#print axioms PvsNP.T9H.loopOut_tape_eq_roundGenIn
#print axioms PvsNP.T9H.loopOut_right_ne_oneStepIn
#print axioms PvsNP.T9H.loop_tapeLen
#print axioms PvsNP.T9H.loop_exit_rewrite_len
#print axioms PvsNP.T9H.loop_exit_len_forces_k
#print axioms PvsNP.T9H.loop_exit_rewrite_shrink
-- T9 第十批（T9Loop10）：搬段逆收口 + 搬完仍不是 oneStepIn（全参数全称否定）
#print axioms PvsNP.T9I.back_run
#print axioms PvsNP.T9I.backOut_right_form
#print axioms PvsNP.T9I.encCellW_val_inj
#print axioms PvsNP.T9I.block_tail_ne
#print axioms PvsNP.T9I.noS_append_s_inj
#print axioms PvsNP.T9I.encCellsW_inj
#print axioms PvsNP.T9I.backOut_right_ne_oneStepIn
#print axioms PvsNP.T9I.loopBack_run

-- T7 铺带机：任意输入现算并铺 encInput
#print axioms PvsNP.PadInput.padTM_pre
#print axioms PvsNP.PadInput.padTM_tab

-- T7 收口第三批（EnumInit）：整链反向定理 + 端到端判定
#print axioms PvsNP.EnumInit.revInv_zeroPT_gen
#print axioms PvsNP.EnumInit.revInv_allPT_gen
#print axioms PvsNP.EnumInit.loop_state4_witness
#print axioms PvsNP.EnumInit.pad_run_gen
#print axioms PvsNP.EnumInit.pad_pre_gen
#print axioms PvsNP.EnumInit.pad_nonhalt_gen
#print axioms PvsNP.EnumInit.close_handoff_gen
#print axioms PvsNP.EnumInit.close_phase_state
#print axioms PvsNP.EnumInit.close_state_after
#print axioms PvsNP.EnumInit.close_accept_split
#print axioms PvsNP.EnumInit.stripClose_accept_split
#print axioms PvsNP.EnumInit.stripClose_accept_witness
#print axioms PvsNP.EnumInit.stripClose_accepts_of_reject
#print axioms PvsNP.EnumInit.stripClose_decides
#print axioms PvsNP.EnumInit.cleanHaltsPTB_of_rounds
#print axioms PvsNP.EnumInit.stripClose_decides_rounds

-- T9 收口机（T9Loop11）：差异表 + 八段总装 + 接缝逐字等于 oneStepIn
#print axioms PvsNP.T9J.closeFix_run
#print axioms PvsNP.T9J.loopBack_closeFix_run

-- 语义层地基（Clock）：时钟接口 + 表驱动单步 + 单步空间账
#print axioms PvsNP.haltsInTime_mono
#print axioms PvsNP.haltsInSpace_iff_steps
#print axioms PvsNP.haltsInSpace_of_haltsInTime
#print axioms PvsNP.haltsInSpace_mono
#print axioms PvsNP.step_space_le
#print axioms PvsNP.decDir_dirCode
#print axioms PvsNP.space_castCfg
#print axioms PvsNP.halted_iff_val
#print axioms PvsNP.castCfg_move
#print axioms PvsNP.tableTMOf_delta
#print axioms PvsNP.tableTM_step
#print axioms PvsNP.tableTM_init
#print axioms PvsNP.step_sim
#print axioms PvsNP.tableTM_step_space

-- §4 多步模拟（Clock）：run 层对应 + 空间逐点相等 + 停机时刻一致
#print axioms PvsNP.tableTM_halted_iff
#print axioms PvsNP.tableTM_run
#print axioms PvsNP.tableTM_run_init
#print axioms PvsNP.tableTM_run_space_eq
#print axioms PvsNP.tableTM_run_space_eq_init
#print axioms PvsNP.tableTM_halts_iff
#print axioms PvsNP.tableTM_run_space_le
#print axioms PvsNP.tableTM_simulates
#print axioms PvsNP.tableTM_haltsInSpace_transfer

-- 严格空间口径（ClockStrict）：DSPACEStrict + 解释器迁移
#print axioms PvsNP.strictly_imp_weakly
#print axioms PvsNP.DSPACEStrict_subset_PSPACE
#print axioms PvsNP.runInSpace_castCfg
#print axioms PvsNP.acceptsInSpaceBound_eq
#print axioms PvsNP.tableTM_strict_decides

-- 严格切片义务（SliceStrict）：SliceGapStrictFor + 严格口径坍缩装配
#print axioms PvsNP.sliceGapStrictFor_imp
#print axioms PvsNP.bgs_collapse_of_dspace_and_slice
#print axioms PvsNP.codeOracle_route_of_obligations_strict
#print axioms PvsNP.DSPACEStrict_subset_OracleP_codeOracle2

-- G5 切片一（ParseSeg）：一元段读取机 segTM
#print axioms PvsNP.ParseSeg.segTM_spec
#print axioms PvsNP.ParseSeg.segTM_decU
#print axioms PvsNP.ParseSeg.segTM_decodes

-- G5 切片二（ParseQueryTM）：两段一元串接 = parseQuery
#print axioms PvsNP.ParseQueryTM.pq_spec
#print axioms PvsNP.ParseQueryTM.pq_spec_on_input
#print axioms PvsNP.ParseQueryTM.pq_decodes
#print axioms PvsNP.ParseQueryTM.pq_decodes_tape
#print axioms PvsNP.HeadTM.headTM_spec
#print axioms PvsNP.HeadTM.rev_left
#print axioms PvsNP.HeadTM.decHead_spec
#print axioms PvsNP.HeadTM.headTM_decodes
#print axioms PvsNP.HeadTM.headTM_decodes_nil
#print axioms PvsNP.HeadTM.init_eq
#print axioms PvsNP.HeadTM.headTM_run_bool
#print axioms PvsNP.HeadTM.headTM_decodes_pure

/-! ### G5c：headTM2（读头部五段） -/
#print axioms PvsNP.HeadTM2.scanGen
#print axioms PvsNP.HeadTM2.scanK
#print axioms PvsNP.HeadTM2.scanM
#print axioms PvsNP.HeadTM2.headTM2_spec
#print axioms PvsNP.HeadTM2.decHead2_spec
#print axioms PvsNP.HeadTM2.headTM2_decodes
#print axioms PvsNP.HeadTM3.headTM3_spec
#print axioms PvsNP.HeadTM3.decHead3_spec
#print axioms PvsNP.HeadTM3.headTM3_decodes
#print axioms PvsNP.HeadTM3.headTM3_input_headPrefix

-- G5e：真实口径（`unary v = 1^v 0`）的头部解析
#print axioms PvsNP.HeadTM4.scanGen0
#print axioms PvsNP.HeadTM4.scanGenAll
#print axioms PvsNP.HeadTM4.phase1_raw
#print axioms PvsNP.HeadTM4.read3_raw
#print axioms PvsNP.HeadTM4.read5_raw
#print axioms PvsNP.HeadTM4.read12_raw
#print axioms PvsNP.HeadTM4.skipM_hm_then
#print axioms PvsNP.HeadTM4.decHead4_spec
#print axioms PvsNP.HeadTM4.rev_left4
#print axioms PvsNP.HeadTM4.headTM4_spec_real
#print axioms PvsNP.HeadTM4.headTM4_spec_real_nil
#print axioms PvsNP.HeadTM4.headTM4_decode_real
#print axioms PvsNP.HeadTM4.headTM4_decode_real_nil
#print axioms PvsNP.TabTM.sum_map_succ
#print axioms PvsNP.TabTM.tabTM_δ_o
#print axioms PvsNP.TabTM.tabTM_δ_z
#print axioms PvsNP.TabTM.run_gen
#print axioms PvsNP.TabTM.pile_rev
#print axioms PvsNP.TabTM.map_inpB_encNats
#print axioms PvsNP.TabTM.decNats_blocks
#print axioms PvsNP.TabTM.tabTM_spec
#print axioms PvsNP.TabTM.tabTM_spec_nil
#print axioms PvsNP.TabTM.tabTM_tape
#print axioms PvsNP.TabTM.tabTM_tape_nil
#print axioms PvsNP.TabTM.tabTM_decodes
#print axioms PvsNP.TabTM.tabTM_decode_nil

-- G5g：单带一元乘法 `ArithTM`
#print axioms PvsNP.ArithTM.nHw_append
#print axioms PvsNP.ArithTM.nHw_cons_z
#print axioms PvsNP.ArithTM.nHw_rep_hw
#print axioms PvsNP.ArithTM.nHw_blocks
#print axioms PvsNP.ArithTM.copyTM_δ_o
#print axioms PvsNP.ArithTM.copyTM_δ_z
#print axioms PvsNP.ArithTM.copyTM_spec
#print axioms PvsNP.ArithTM.mulSteps_eq
#print axioms PvsNP.ArithTM.mulSteps_zero_left
#print axioms PvsNP.ArithTM.mulSteps_zero_right
#print axioms PvsNP.ArithTM.mulTM_spec
#print axioms PvsNP.ArithTM.mulCount
#print axioms PvsNP.ArithTM.mulTM_tape_count
#print axioms PvsNP.ArithTM.mulTM_decodes
#print axioms PvsNP.ArithTM.mulTM_zero_left
#print axioms PvsNP.ArithTM.mulTM_zero_right
#print axioms PvsNP.ArithTM.mulCount_zero_left
#print axioms PvsNP.ArithTM.mulCount_zero_right
#print axioms PvsNP.SkipTM.skipSteps_cons
#print axioms PvsNP.SkipTM.segs_append
#print axioms PvsNP.SkipTM.segs_take_drop
#print axioms PvsNP.SkipTM.segs_rev_cons
#print axioms PvsNP.SkipTM.run_gen
#print axioms PvsNP.SkipTM.skipTM_spec
#print axioms PvsNP.SkipTM.skipTM_spec_all
#print axioms PvsNP.SkipTM.skipSteps_take
#print axioms PvsNP.SkipTM.skipTM_final_state
#print axioms PvsNP.SkipTM.skipTM_tape
#print axioms PvsNP.SkipTM.skipTM_tape_nil

#print axioms PvsNP.WalkLeft.walkLeftCore
#print axioms PvsNP.WalkLeft.walkLeftGen
#print axioms PvsNP.WalkLeft.walkRightGen
#print axioms PvsNP.WalkLeft.walkRightGen_halt
#print axioms PvsNP.WalkLeft.walkRightGen_hz
#print axioms PvsNP.WalkLeft.walkRoundGen
#print axioms PvsNP.SkipDyn.skipDynTM_run
#print axioms PvsNP.SkipDyn.skipDynTM_halt
#print axioms PvsNP.SkipDyn.skipDynTM_tape
#print axioms PvsNP.SkipDyn.skipDynSteps
#print axioms PvsNP.Read3TM.read3TM_spec
#print axioms PvsNP.Read3TM.read3TM_tape
#print axioms PvsNP.Read3TM.blockRun
#print axioms PvsNP.Lookup.CfgH.decCellH_encCellH
#print axioms PvsNP.Lookup.CfgH.encCfgH_length
#print axioms PvsNP.Lookup.CfgH.embSH_encU
#print axioms PvsNP.HoldCfg.holdCfg_spec
#print axioms PvsNP.HoldCfg.holdCfg_spec_replicate
#print axioms PvsNP.HoldCfg.roundStep
#print axioms PvsNP.HoldCfg.loop_iter
#print axioms PvsNP.HoldCfg.finish
#print axioms PvsNP.Fetch3.arith_stage
#print axioms PvsNP.Fetch3.arith_stage_count
#print axioms PvsNP.Fetch3.fetch3_run_partial
#print axioms PvsNP.Fetch3.fetch3_run
#print axioms PvsNP.Fetch3.fetch3_tape

#print axioms PvsNP.SkipMul.skipMulTM_run
#print axioms PvsNP.SkipMul.skipMulTM_halt
#print axioms PvsNP.SkipMul.skipMulSteps
#print axioms PvsNP.SkipMul.run_gen
#print axioms PvsNP.SkipMul.countRun
#print axioms PvsNP.SkipMul.scanAllH
#print axioms PvsNP.SkipMul.demo_run

#print axioms PvsNP.Fetch3H.fetch3H_run
#print axioms PvsNP.Fetch3H.fetch3H_tape
#print axioms PvsNP.Fetch3H.demo_fetch3H

#print axioms PvsNP.S1cTail.s1cTail_run
#print axioms PvsNP.S1cTail.s1cTail_halt
#print axioms PvsNP.S1cTail.s1cTail_tape
#print axioms PvsNP.S1cTail.s1cTail_tape_nil
#print axioms PvsNP.S1cTail.s1cTail_after_fetch3H
#print axioms PvsNP.S1cTail.s1cTail_totalLen
#print axioms PvsNP.S1cTail.s1cTail_space_le
#print axioms PvsNP.S1cTail.demo_s1cTail

#print axioms PvsNP.HoldCfgH.holdCfgH_spec

#print axioms PvsNP.WalkWall.toWallTM
#print axioms PvsNP.WalkWall.toWall_run
#print axioms PvsNP.WalkWall.toWall_halt

#print axioms PvsNP.RoundCopy.holdCfgH_spec_tail
#print axioms PvsNP.RoundCopy.roundTM

#print axioms PvsNP.RoundCtx.roundTM2
#print axioms PvsNP.RoundCtx.round_run_gen
#print axioms PvsNP.DecCtr.decCtr
#print axioms PvsNP.DecCtr.decCtr_spec
#print axioms PvsNP.DecCtr.decCtr_last
#print axioms PvsNP.DecCtr.decCtr_spec_safe
#print axioms PvsNP.DecCtr.decCtr_last_safe
#print axioms PvsNP.LoopS1b.shellTM
#print axioms PvsNP.LoopS1b.iter_run
#print axioms PvsNP.LoopS1b.last_run
#print axioms PvsNP.LoopS1b.loop_run
#print axioms PvsNP.LoopS1b.s1b_spec
#print axioms PvsNP.RoundCopy.round_run
#print axioms PvsNP.RoundCopy.round_safe
#print axioms PvsNP.RoundCopy.roundStep_tail
#print axioms PvsNP.RoundCopy.emitSep_run
#print axioms PvsNP.RoundCopy.toWall_safe

#print axioms PvsNP.LoopS1b.pCost_eval
#print axioms PvsNP.LoopS1b.T_sum
#print axioms PvsNP.LoopS1b.T_closed
#print axioms PvsNP.LoopS1b.regOf_eq_flatten
#print axioms PvsNP.LoopS1b.s1b_spec_closed
#print axioms PvsNP.LoopS1b.s1b_spec_shape

#print axioms PvsNP.PhaseLoop.pass_append
#print axioms PvsNP.PhaseLoop.InvR
#print axioms PvsNP.PhaseLoop.EndR
#print axioms PvsNP.PhaseLoop.iter_run_R
#print axioms PvsNP.PhaseLoop.last_run_R
#print axioms PvsNP.PhaseLoop.loop_run_R
#print axioms PvsNP.PhaseLoop.phase_run
#print axioms PvsNP.PhaseLoop.phase_bound
#print axioms PvsNP.PhaseLoop.Aof
#print axioms PvsNP.PhaseLoop.roundCost
#print axioms PvsNP.PhaseLoop.endR_round_entry
#print axioms PvsNP.PhaseLoop.phase_region_pass
#print axioms PvsNP.PhaseLoop.phase_then_round
#print axioms PvsNP.PhaseLoop.phase_handoff
#print axioms PvsNP.PhaseLoop.rearmTM
#print axioms PvsNP.PhaseLoop.rearm_pre
#print axioms PvsNP.PhaseLoop.rearm_run
#print axioms PvsNP.PhaseLoop.rearm_safe
#print axioms PvsNP.PhaseLoop.TS
#print axioms PvsNP.PhaseLoop.loop_short
#print axioms PvsNP.PhaseLoop.loop_short_safe
#print axioms PvsNP.PhaseLoop.cycle_loop
#print axioms PvsNP.PhaseLoop.cycle_rearm
#print axioms PvsNP.PhaseLoop.cycle_handoff
#print axioms PvsNP.PhaseLoop.cycCost
#print axioms PvsNP.PhaseLoop.cycle_bound

#print axioms PvsNP.CarryBack.walkGen
#print axioms PvsNP.CarryBack.walkGen_tape
#print axioms PvsNP.CarryBack.walkToHs
#print axioms PvsNP.CarryBack.carryToCfg
#print axioms PvsNP.CarryBack.carryToCfg_tape
#print axioms PvsNP.CarryBack.carryToCfg_halt
#print axioms PvsNP.CarryBackRead3.trail_length
#print axioms PvsNP.CarryBackRead3.read3_carry
#print axioms PvsNP.CarryBackRead3.read3_then_carry
#print axioms PvsNP.CarryBackRead3.read3_then_carry_tape
#print axioms PvsNP.CarryBackRead3.carrySteps
#print axioms PvsNP.CarryBackRead3.totalSteps
#print axioms PvsNP.ApplyTM.stepOf
#print axioms PvsNP.ApplyTM.walkHit
#print axioms PvsNP.ApplyTM.writeR
#print axioms PvsNP.ApplyTM.writeL
#print axioms PvsNP.ApplyTM.walkHomeL
#print axioms PvsNP.ApplyTM.writePat
#print axioms PvsNP.ApplyTM.applyTM_right
#print axioms PvsNP.ApplyTM.applyTM_stay
#print axioms PvsNP.ApplyTM.applyTM_left
#print axioms PvsNP.SetStateTM.replicate_cons_append
#print axioms PvsNP.SetStateTM.setState_run
#print axioms PvsNP.ClosedSafe.move_state
#print axioms PvsNP.ClosedSafe.closed_invariant
#print axioms PvsNP.SetStateTM.walkPrefix
#print axioms PvsNP.SetStateTM.setState_run_prev
#print axioms PvsNP.SetStateTM.setState_safe
#print axioms PvsNP.SetStateR.walkHomeLDir
#print axioms PvsNP.SetStateR.walkPrefixL
#print axioms PvsNP.SetStateR.eraseRight
#print axioms PvsNP.SetStateR.setStateR_segments
#print axioms PvsNP.SetStateR.setStateR_run
#print axioms PvsNP.SetStateR.setStateR_run_prev
#print axioms PvsNP.SetStateR.setStateR_safe
#print axioms PvsNP.LoopWrap.run_round_continue
#print axioms PvsNP.LoopWrap.run_round_stop
#print axioms PvsNP.LoopWrap.run_iterate
#print axioms PvsNP.StepLoop.stepLoop_round_continue
#print axioms PvsNP.StepLoop.stepLoop_round_stop
#print axioms PvsNP.StepLoop.stepLoop_run
#print axioms PvsNP.ApplyTM.walkHomeL_state
#print axioms PvsNP.ApplyTM.applyTM_run_prev_right
#print axioms PvsNP.ApplyTM.applyTM_safe_right
#print axioms PvsNP.ApplyTM.applyTM_run_prev_stay
#print axioms PvsNP.ApplyTM.applyTM_safe_stay
#print axioms PvsNP.ApplyTM.applyTM_run_prev_left
#print axioms PvsNP.ApplyTM.applyTM_safe_left
#print axioms PvsNP.ApplyDyn.bδ_emb
#print axioms PvsNP.ApplyDyn.step_emb
#print axioms PvsNP.ApplyDyn.run_emb
#print axioms PvsNP.ApplyDyn.applyDyn_right
#print axioms PvsNP.ApplyDyn.applyDyn_stay
#print axioms PvsNP.ApplyDyn.applyDyn_left
#print axioms PvsNP.ApplyDyn.applyDyn_safe_right
#print axioms PvsNP.ApplyDyn.applyDyn_safe_stay
#print axioms PvsNP.ApplyDyn.applyDyn_safe_left
#print axioms PvsNP.ApplyDyn.applyDyn_ex_right
#print axioms PvsNP.ApplyDyn.applyDyn_ex_stay
#print axioms PvsNP.ApplyDyn.applyDyn_ex_left
#print axioms PvsNP.roundTM
#print axioms PvsNP.round_run
#print axioms PvsNP.round_run_stay
#print axioms PvsNP.round_run_left
#print axioms PvsNP.Round2.walkR_run
#print axioms PvsNP.Round2.walkL_run
#print axioms PvsNP.Round2.phase12
#print axioms PvsNP.Round2.phase12_safe
#print axioms PvsNP.Round2.phase123
#print axioms PvsNP.Round2.phase123_safe
#print axioms PvsNP.Round2.round2_run
#print axioms PvsNP.Round2.round2_run_prev
#print axioms PvsNP.Round2.round2_safe
#print axioms PvsNP.Round2.round2_not_halted
#print axioms PvsNP.LoopInst.tabFrom_cons
#print axioms PvsNP.LoopInst.Rgt_zero
#print axioms PvsNP.LoopInst.cellsOf_replicate_length
#print axioms PvsNP.LoopInst.costR_eq
#print axioms PvsNP.LoopInst.drop_two
#print axioms PvsNP.LoopInst.Rgt_at
#print axioms PvsNP.LoopInst.Rgt_succ
#print axioms PvsNP.LoopInst.loop_run_fixed
#print axioms PvsNP.DecodeSt.decSt_run
#print axioms PvsNP.DecodeSt.decSt_run_bl
#print axioms PvsNP.DecodeSt.decSt_safe
#print axioms PvsNP.DecodeSym.p12_run
#print axioms PvsNP.DecodeSym.cntL
#print axioms PvsNP.DecodeSym.sepToHs
#print axioms PvsNP.DecodeSym.hsToWall
#print axioms PvsNP.DecodeSym.decSym_run_nil
#print axioms PvsNP.DecodeSym.decSym_run_snoc
#print axioms PvsNP.DecodeSym.decSym_run
#print axioms PvsNP.DecodeSym.decSym_run_cellsH
#print axioms PvsNP.DecodeSym.decSym_safe
#print axioms PvsNP.DecodeSymW.scanHhd
#print axioms PvsNP.DecodeSymW.cntR
#print axioms PvsNP.DecodeSymW.backToSep
#print axioms PvsNP.DecodeSymW.hsToWall
#print axioms PvsNP.DecodeSymW.decSymW_core
#print axioms PvsNP.DecodeSymW.pad_decomp
#print axioms PvsNP.DecodeSymW.decSymW_run
#print axioms PvsNP.DecodeSymW.decSymW_safe
#print axioms PvsNP.SetSeg.setSeg_segments
#print axioms PvsNP.SetSeg.setSeg_run
#print axioms PvsNP.SetSeg.setSeg_run_prev
#print axioms PvsNP.SetSeg.setSeg_safe
#print axioms PvsNP.RoundDyn.decSymW_noSymsel
#print axioms PvsNP.RoundDyn.decSymW_safe_cells
#print axioms PvsNP.RoundDyn.phase1
#print axioms PvsNP.RoundDyn.phase2
#print axioms PvsNP.RoundDyn.phase3
#print axioms PvsNP.RoundDyn.phase4
#print axioms PvsNP.RoundDyn.phase5
#print axioms PvsNP.RoundDyn.roundDyn_run
#print axioms PvsNP.RoundDyn.roundDyn_safe
#print axioms PvsNP.RoundDyn.roundDyn_safe_run
#print axioms PvsNP.RoundDyn.phase3_stay
#print axioms PvsNP.RoundDyn.phase3_left
#print axioms PvsNP.RoundDyn.phase5d
#print axioms PvsNP.RoundDyn.roundDyn_run_stay
#print axioms PvsNP.RoundDyn.roundDyn_run_left
#print axioms PvsNP.StepDyn.stepδ_agree
#print axioms PvsNP.StepDyn.step_eq_of_P
#print axioms PvsNP.StepDyn.run_transfer
#print axioms PvsNP.StepDyn.stepDyn_run_halt
#print axioms PvsNP.StepDyn.inv1
#print axioms PvsNP.StepDyn.inv2
#print axioms PvsNP.StepDyn.inv5
#print axioms PvsNP.StepDyn.noHaltEntry_round
#print axioms PvsNP.StepDyn.stepDyn_run_right
#print axioms PvsNP.StepDyn.stepDyn_run_stay
#print axioms PvsNP.StepDyn.stepDyn_run_left
#print axioms PvsNP.SimRel.rep_tape
#print axioms PvsNP.SimRel.rep_round_right
#print axioms PvsNP.SimRel.rep_round_stay
#print axioms PvsNP.SimRel.rep_round_left
#print axioms PvsNP.SimIterate.costOf_eq_right
#print axioms PvsNP.SimIterate.costOf_eq_stay
#print axioms PvsNP.SimIterate.costOf_eq_left
#print axioms PvsNP.SimIterate.stepDynTM_nirrel
#print axioms PvsNP.SimIterate.sim_round
#print axioms PvsNP.SimIterate.sim_iterate
#print axioms PvsNP.SimIterate.sim_halts
#print axioms PvsNP.SimIterate.cellsOf_length
#print axioms PvsNP.SimIterate.cellsOf_lc_length
#print axioms PvsNP.SimIterate.costOf_le
#print axioms PvsNP.SimInit.padL_initPad
#print axioms PvsNP.SimInit.pad_step
#print axioms PvsNP.SimInit.pad_run
#print axioms PvsNP.SimInit.pad_run_info
#print axioms PvsNP.SimInit.stepOk_pad
#print axioms PvsNP.SimInit.initEnc_rep
#print axioms PvsNP.SimInit.lc_padL
#print axioms PvsNP.SimInit.sim_init_halts_core
#print axioms PvsNP.SimInit.sim_init_halts
#print axioms PvsNP.SimInit.sim_init_halts_enc
#print axioms PvsNP.SimBound.pad2_initPadR
#print axioms PvsNP.SimBound.padR_step
#print axioms PvsNP.SimBound.padR_run
#print axioms PvsNP.SimBound.pad2_step
#print axioms PvsNP.SimBound.pad2_run
#print axioms PvsNP.SimBound.pad2_run_info
#print axioms PvsNP.SimBound.stepOk_pad2
#print axioms PvsNP.SimBound.initEncR_rep
#print axioms PvsNP.SimBound.lc_pad2
#print axioms PvsNP.SimBound.rc_pad2
#print axioms PvsNP.SimBound.sim_init_halts2_core
#print axioms PvsNP.SimBound.sim_init_halts2
#print axioms PvsNP.SimBound.sim_init_halts2_enc
#print axioms PvsNP.SimBound.left_len_step
#print axioms PvsNP.SimBound.left_len_run
#print axioms PvsNP.SimBound.padded_left_len
#print axioms PvsNP.SimBound.lc_width
#print axioms PvsNP.SimBound.stepOk_initPadR
#print axioms PvsNP.SimBound.sim_steps_bound
#print axioms PvsNP.SimBound.sim_init_steps_poly
#print axioms PvsNP.StepAcc.stepAccδ_agree
#print axioms PvsNP.StepAcc.stepAcc_step_eq
#print axioms PvsNP.StepAcc.run_transfer_round
#print axioms PvsNP.StepAcc.run_transfer_acc
#print axioms PvsNP.StepAcc.stepAcc_run_acc
#print axioms PvsNP.StepAcc.stepAcc_run_rej
#print axioms PvsNP.StepAcc.stepAcc_run_right
#print axioms PvsNP.StepAcc.stepAcc_run_stay
#print axioms PvsNP.StepAcc.stepAcc_run_left
#print axioms PvsNP.StepAcc.acc_rep_round_right
#print axioms PvsNP.StepAcc.acc_rep_round_stay
#print axioms PvsNP.StepAcc.acc_rep_round_left
#print axioms PvsNP.StepAcc.sim_round_acc
#print axioms PvsNP.StepAcc.sim_iterate_acc
#print axioms PvsNP.StepAcc.sim_acc
#print axioms PvsNP.StepAcc.sim_rej
#print axioms PvsNP.StepAcc.sim_init_acc
#print axioms PvsNP.StepAcc.sim_init_rej

#print axioms PvsNP.ShiftTM.shiftRTM_run
#print axioms PvsNP.ShiftTM.shiftRTM_run_prev
#print axioms PvsNP.ShiftTM.shiftRTM_safe

-- E3 摊开机（SetupTMRun）：分相规格 + 主定理 + 步数闭式（2026-11-28）
#print axioms PvsNP.SetupTM.TOut_eq
#print axioms PvsNP.SetupTM.margin_one_cons
#print axioms PvsNP.SetupTM.margin_one
#print axioms PvsNP.SetupTM.margin_run
#print axioms PvsNP.SetupTM.exH_one
#print axioms PvsNP.SetupTM.ex_one
#print axioms PvsNP.SetupTM.exTail_run
#print axioms PvsNP.SetupTM.phaseD
#print axioms PvsNP.SetupTM.home_walk
#print axioms PvsNP.SetupTM.phaseE
#print axioms PvsNP.SetupTM.phaseF
#print axioms PvsNP.SetupTM.setupTM_run_syms
#print axioms PvsNP.SetupTM.setupTM_run

-- E4 判定器（DecTM）：衔接两条 + 应用两条（2026-11-28）
#print axioms PvsNP.DecTM.decTM_run_setup
#print axioms PvsNP.DecTM.decTM_run_sim
#print axioms PvsNP.DecTM.decTM_run_split
#print axioms PvsNP.DecTM.dec_acc
#print axioms PvsNP.DecTM.dec_rej

-- E5 插垫机（PadGrow）：右侧插垫 padRTM（2026-11-28）
#print axioms PvsNP.PadGrow.padRSteps_eq
#print axioms PvsNP.PadGrow.padR_run

-- E5 插垫机（PadGrow）：左侧插垫 padLTM（2026-11-28）
#print axioms PvsNP.PadGrow.lw_add
#print axioms PvsNP.PadGrow.padLSteps
#print axioms PvsNP.PadGrow.padL_run

-- E6 四合一判定器（DecPad）：列表恒等式 + 参数化 Rep（2026-11-28）
#print axioms PvsNP.DecPad.TOutPadLR_eq_initEncR
#print axioms PvsNP.DecPad.initEncR_rep_j
#print axioms PvsNP.DecPad.rep_after_pad

-- E6 四合一判定器主体（DecPad，2026-11-28）
#print axioms PvsNP.DecPad.decP_run_setup
#print axioms PvsNP.DecPad.decP_run_padL
#print axioms PvsNP.DecPad.decP_run_padR
#print axioms PvsNP.DecPad.decP_run_split
#print axioms PvsNP.DecPad.decP_acc
#print axioms PvsNP.DecPad.decP_rej
#print axioms PvsNP.DecPad.padRGSteps_cellRegion

-- E7 判定语义（DecSem）：AcceptWithin + 前提打包 + accept⟺语义（非空输入）
#print axioms PvsNP.DecSem.acceptsWithin_iff_run
#print axioms PvsNP.DecSem.acceptsWithin_pad_iff
#print axioms PvsNP.DecSem.stepOk_geom
#print axioms PvsNP.DecSem.stepAcc_step_not_acc
#print axioms PvsNP.DecSem.decP_accept_of_accepts
#print axioms PvsNP.DecSem.decP_accept_imp
#print axioms PvsNP.DecSem.decP_accept_iff
#print axioms PvsNP.DecSem.decP_accept_of_accepts_default
#print axioms PvsNP.DecSem.decP_accept_iff_default

-- E7b 空输入整条链（SetupNil + DecSemNil，2026-11-28）
#print axioms PvsNP.SetupTM.margin_nil
#print axioms PvsNP.SetupTM.wr_run_blank
#print axioms PvsNP.SetupTM.setupNil_prefix
#print axioms PvsNP.SetupTM.setupTM_run_pre_fin_nil
#print axioms PvsNP.SetupTM.setupTM_run_nil
#print axioms PvsNP.SetupTM.setupStepsNil_eq_eval
#print axioms PvsNP.DecSemNil.setupNil_run_left
#print axioms PvsNP.DecSemNil.decP_run_setup_nil
#print axioms PvsNP.DecSemNil.decP_run_split_nil
#print axioms PvsNP.DecSemNil.decP_acc_nil
#print axioms PvsNP.DecSemNil.decP_rej_nil
#print axioms PvsNP.DecSemNil.decP_accept_of_accepts_nil
#print axioms PvsNP.DecSemNil.decP_accept_imp_nil
#print axioms PvsNP.DecSemNil.decP_accept_iff_nil
#print axioms PvsNP.DecSemNil.decP_accept_iff_nil_default

-- E8a 空间账（SpaceBound，2026-11-28）：通用带长增长 + 非空白格多项式界
#print axioms PvsNP.SpaceBound.step_totalLen_le
#print axioms PvsNP.SpaceBound.run_totalLen_le
#print axioms PvsNP.SpaceBound.totalLen_init_le
#print axioms PvsNP.SpaceBound.nbnd_le_totalLen
#print axioms PvsNP.SpaceBound.run_nbnd_le
#print axioms PvsNP.SpaceBound.costOf_le_40
#print axioms PvsNP.SpaceBound.sum_costOf_le
#print axioms PvsNP.SpaceBound.expandSteps_le
#print axioms PvsNP.SpaceBound.setupSteps_le
#print axioms PvsNP.SpaceBound.setupStepsNil_le
#print axioms PvsNP.SpaceBound.padLSteps_le
#print axioms PvsNP.SpaceBound.padRGSteps_le
#print axioms PvsNP.SpaceBound.pad_run_len_le
#print axioms PvsNP.SpaceBound.decPSteps_le
#print axioms PvsNP.SpaceBound.decPStepsNil_le
#print axioms PvsNP.SpaceBound.decP_space_bound
#print axioms PvsNP.SpaceBound.decP_space_bound_nil

-- P2 回填接线（CarryBackH，2026-11-28）：read3 / s1cTail 出口 ▸ cbTM 一路到配置段右墙 hs
#print axioms PvsNP.CarryBackH.hm_notMem_segsH
#print axioms PvsNP.CarryBackH.s1cTail_carry
#print axioms PvsNP.CarryBackH.s1cTail_carry_steps
#print axioms PvsNP.CarryBackH.s1cTail_carry_tape
#print axioms PvsNP.CarryBackH.s1cTail_carry_halt
#print axioms PvsNP.CarryBackH.read3_then_carryCfg
#print axioms PvsNP.CarryBackH.read3_then_carryCfg_steps
#print axioms PvsNP.CarryBackH.read3_then_carryCfg_tape
#print axioms PvsNP.CarryBackH.read3_then_carryCfg_steps_trail
#print axioms PvsNP.CarryBackH.hm_notMem_trailH
#print axioms PvsNP.CarryBackH.s1cTail_after_fetch3H_carry
#print axioms PvsNP.CarryBackH.s1cTail_after_fetch3H_carry_steps
#print axioms PvsNP.CarryBackH.carryToCfg_totalLen
#print axioms PvsNP.CarryBackH.s1cTail_carry_space_le
#print axioms PvsNP.CarryBackH.s1cTail_carry_totalLen
#print axioms PvsNP.CarryBackH.demo_s1cTail_carry
#print axioms PvsNP.CarryBackH.demo_s1cTail_carry_spec
#print axioms PvsNP.CarryBackH.demo_read3_then_carryCfg

-- P3 定稿（PatchSymTM，2026-11-28）：S4 哨兵口径 —— 主规格三向 + decide 三实例 + 空间界
#print axioms PvsNP.PatchSym.hhd_ne_all
#print axioms PvsNP.PatchSym.hhd_ne_copy
#print axioms PvsNP.PatchSym.hhd_ne_head
#print axioms PvsNP.PatchSym.patchSym_run_right
#print axioms PvsNP.PatchSym.patchSym_run_stay
#print axioms PvsNP.PatchSym.patchSym_run_left
#print axioms PvsNP.PatchSym.patchSym_ex_right
#print axioms PvsNP.PatchSym.patchSym_ex_stay
#print axioms PvsNP.PatchSym.patchSym_ex_left
#print axioms PvsNP.PatchSym.patchSym_space
#print axioms PvsNP.PatchSym.patchSym_space_right
#print axioms PvsNP.PatchSym.patchSym_space_stay
#print axioms PvsNP.PatchSym.patchSym_space_left

-- P4 定稿（PatchStateTM，2026-11-28）：S5 状态段改写 encU q' —— patchSym ▸ patchState 接线 + 合并闭式 + 空间界 + 两实例
#print axioms PvsNP.PatchState.patchState_mid_right
#print axioms PvsNP.PatchState.patchState_run
#print axioms PvsNP.PatchState.patchState_run_stay
#print axioms PvsNP.PatchState.patchState_run_left
#print axioms PvsNP.PatchState.patchState_run_from_sym_exit
#print axioms PvsNP.PatchState.patchState_space
#print axioms PvsNP.PatchState.patchState_space_right
#print axioms PvsNP.PatchState.patchState_ex_right_shrink
#print axioms PvsNP.PatchState.patchState_ex_stay_grow

-- P5 总装（StepHTM，2026-11-28）：五件串成「模拟一步」—— fetch3H ▸ s1cTail ▸ cbTM ▸ patchSym ▸ patchState
#print axioms PvsNP.StepH.stepHSteps_eq
#print axioms PvsNP.StepH.stepH_read_to_cfg
#print axioms PvsNP.StepH.stepH_run
#print axioms PvsNP.StepH.stepH_exit_is_entry
#print axioms PvsNP.StepH.stepH_space
#print axioms PvsNP.StepH.stepHTM_demo
#print axioms PvsNP.StepH.stepHSteps_demo

-- P6e（2026-11-28）：stepHTM 单机全参数版（9 段 seq 串接，步数 stepHSteps + 4）
#print axioms PvsNP.StepHSafe.stepHTM_run
#print axioms PvsNP.StepHSafe.stepHTM_run_demo
#print axioms PvsNP.StepHSafe.seq_noHalt
#print axioms PvsNP.StepHSafe.patchState_noHalt

-- P8c（2026-11-28）：预算耗尽拒绝路 + 双向 iff（路线 1：回扫拆前缀）
#print axioms PvsNP.BudgetLoopH2.chkState_run_cont_pre
#print axioms PvsNP.BudgetLoopH2.blh_round_cont
#print axioms PvsNP.BudgetLoopH2.blh_run_reject_exhaust
#print axioms PvsNP.BudgetLoopH2.budgetLoopH_accepts_iff
#print axioms PvsNP.BudgetLoopH2.budgetLoopH_rejects_iff
#print axioms PvsNP.BudgetLoopH2.blh_exhaust_g3_demo

-- P8d（2026-11-28）：多格预算罐 shellTM6（左走跳 hz / 右走回位）——真 g 回合
#print axioms PvsNP.BudgetLoopH3.blh3_round_cont
#print axioms PvsNP.BudgetLoopH3.blh3_consume_g
#print axioms PvsNP.BudgetLoopH3.blh3_reject_exhaust
#print axioms PvsNP.BudgetLoopH3.blh3_accepts_iff
#print axioms PvsNP.BudgetLoopH3.blh3_rejects_iff
#print axioms PvsNP.BudgetLoopH3.blh3_consume_g3_demo
#print axioms PvsNP.BudgetLoopH3.blh3_exhaust_g3_demo

-- P8d+（2026-11-28）：G3c/G3e —— 一致膨胀机 + 步数钟宽度/走针
#print axioms PvsNP.ExpandTM.expand_run
#print axioms PvsNP.ExpandTM.expand_count_rep
#print axioms PvsNP.ExpandTM.expand_noHalt
#print axioms PvsNP.clockWidth_run
#print axioms PvsNP.tickTM_borrow
#print axioms PvsNP.three_sq_le_clockBits
#print axioms PvsNP.queryClock_covers
#print axioms PvsNP.clockBits_le_poly

-- P11/P12（2026-11-28）：计数器重灌 + 一元乘法（无参数）
#print axioms PvsNP.CntRefillH.cntRefill_run
#print axioms PvsNP.CntRefillH.cntRefill_space
#print axioms PvsNP.CntRefillH.cntRefill_noHalt
#print axioms PvsNP.MulOnTapeH.mulTape_run
#print axioms PvsNP.MulOnTapeH.mulTape_steps
#print axioms PvsNP.MulOnTapeH.mulTape_space

-- P18（2026-11-29，第四棒）：一次完整仿真步的一致版（物理带形态）
#print axioms PvsNP.StepUniformH.pRegion_phys
#print axioms PvsNP.StepUniformH.stepUniform_run_right
#print axioms PvsNP.StepUniformH.stepUniform_run_stay
#print axioms PvsNP.StepUniformH.stepUniform_run_left
#print axioms PvsNP.StepUniformH.read_state_WGQ
#print axioms PvsNP.StepUniformH.stepUniform_state_is_q
#print axioms PvsNP.StepUniformH.run_cellCount_le
#print axioms PvsNP.StepUniformH.stepUniform_space_right
#print axioms PvsNP.StepUniformH.demo_table_untouched
#print axioms PvsNP.StepUniformH.demo_readRegion_left

-- P17（2026-11-29）：值驱动表格展开机 TabFromH（段数从带上一元块读）
#print axioms PvsNP.TabFromH.phase
#print axioms PvsNP.TabFromH.sweep
#print axioms PvsNP.TabFromH.loop_run
#print axioms PvsNP.TabFromH.inCfg_step
#print axioms PvsNP.TabFromH.tabFrom_run
#print axioms PvsNP.TabFromH.loopSteps_le
#print axioms PvsNP.TabFromH.tabFrom_steps
#print axioms PvsNP.TabFromH.tabFrom_run_bound
#print axioms PvsNP.TabFromH.pile_len
#print axioms PvsNP.TabFromH.segs_len
#print axioms PvsNP.TabFromH.tabFrom_space
#print axioms PvsNP.TabFromH.tabFrom_demo2
#print axioms PvsNP.TabFromH.tabFrom_demo01

-- P18（2026-11-29）：桥件 BridgeH（moveBlk 出口 → 计数相入口；hz→hm 左墙重写）
#print axioms PvsNP.BridgeH.wall_run
#print axioms PvsNP.BridgeH.wall_space
#print axioms PvsNP.BridgeH.wall_mid
#print axioms PvsNP.BridgeH.wall_noHalt
#print axioms PvsNP.BridgeH.wall_from_mbOut
#print axioms PvsNP.BridgeH.wall_tape
#print axioms PvsNP.BridgeH.wall_countRun
#print axioms PvsNP.BridgeH.wall_then_count
#print axioms PvsNP.BridgeH.demo_run
#print axioms PvsNP.BridgeH.demo_run_zero

-- P18（2026-11-29，第五棒）：段搬移 cMoveTM（prep 出口左带三块 → 右带；hs→c0）
#print axioms PvsNP.SegCMoveH.blkRev_eq
#print axioms PvsNP.SegCMoveH.cMove1_run
#print axioms PvsNP.SegCMoveH.cMove1_space
#print axioms PvsNP.SegCMoveH.cMove3_run
#print axioms PvsNP.SegCMoveH.cMove3_final
#print axioms PvsNP.SegCMoveH.cMove3_skeleton
#print axioms PvsNP.SegCMoveH.cMove3_right_vs_c3In
#print axioms PvsNP.SegCMoveH.cMove3_space
#print axioms PvsNP.SegCMoveH.demo1
#print axioms PvsNP.SegCMoveH.demo3

#print axioms PvsNP.RoundMachine.roundFull3_run
#print axioms PvsNP.RoundMachine.rearmTM_nh
#print axioms PvsNP.RoundMachine.rearmStep_run
#print axioms PvsNP.RoundMachine.rearmManyStep_run
#print axioms PvsNP.RoundMachine.rearmSegment_stateOut
#print axioms PvsNP.RoundMachine.roundFull_closed
#print axioms PvsNP.RoundMachine.roundFull_closed_length

-- P23c（2026-11-29，第十一棒 A）：往返计数机 cntTripTM（一趟往返 + 每圈同一形 + 收尾 + 相位隔离）
#print axioms PvsNP.RearmCountLoop.pRegionC_zero
#print axioms PvsNP.RearmCountLoop.pRegionC_length
#print axioms PvsNP.RearmCountLoop.demo_trip
#print axioms PvsNP.RearmCountLoop.demo_trip_empty
#print axioms PvsNP.RearmCountLoop.rep_cons_swap
#print axioms PvsNP.RearmCountLoop.walkScan
#print axioms PvsNP.RearmCountLoop.repHW
#print axioms PvsNP.RearmCountLoop.repHJ
#print axioms PvsNP.RearmCountLoop.backWalk
#print axioms PvsNP.RearmCountLoop.cntTrip_run
#print axioms PvsNP.RearmCountLoop.cntTrip_empty_run
#print axioms PvsNP.RearmCountLoop.cntLoop_round
#print axioms PvsNP.RearmCountLoop.cntLoop_exit
#print axioms PvsNP.RearmCountLoop.cntRearm_δ_hand
#print axioms PvsNP.RearmCountLoop.cntRearm_δ_back
#print axioms PvsNP.RearmCountLoop.cntRearm_δ_inl
#print axioms PvsNP.RearmCountLoop.cntRearm_δ_inr
#print axioms PvsNP.RearmCountLoop.cntTrip_seq_hand

-- P23b（2026-11-29，第十棒）：闭环重排机 RearmLoop（单门自复位、一台机连跑 k 程）
#print axioms PvsNP.RearmLoop.rearmerTM_step_halt
#print axioms PvsNP.RearmLoop.rearmerTM_run_eq
#print axioms PvsNP.RearmLoop.rearmerTM_nh
#print axioms PvsNP.RearmLoop.rearmer_pass_run
#print axioms PvsNP.RearmLoop.rearmer_pass_tape
#print axioms PvsNP.RearmLoop.rearmer_k_run
#print axioms PvsNP.RearmLoop.rearmer_stateOut
#print axioms PvsNP.RearmLoop.rearmer_close_pass
#print axioms PvsNP.RearmLoop.rearmer_full_run

-- P18（2026-11-29，第六棒）：整条 prep 链焊死（kick / cMove_noHalt / mulTape 空白填充 / 六台真串）
#print axioms PvsNP.PrepFullH.blk_cons
#print axioms PvsNP.PrepFullH.srOutTape_eq_mbEntry
#print axioms PvsNP.PrepFullH.kick_run
#print axioms PvsNP.PrepFullH.kick_noHalt
#print axioms PvsNP.PrepFullH.cMove_walk_state
#print axioms PvsNP.PrepFullH.cMove_noHalt
#print axioms PvsNP.PrepFullH.mulTape_pad_run
#print axioms PvsNP.PrepFullH.mbWall_run
#print axioms PvsNP.PrepFullH.srMbWall_run
#print axioms PvsNP.PrepFullH.mulSrMbWall_run
#print axioms PvsNP.PrepFullH.kickMulSrMbWall_run
#print axioms PvsNP.PrepFullH.full_run
#print axioms PvsNP.PrepFullH.prepFull_run

-- P25（2026-11-29，第七棒 C）：重发机 ReemitH（相位机 + 一格重发）
#print axioms PvsNP.ReemitH.round_ge
#print axioms PvsNP.ReemitH.p0_eat
#print axioms PvsNP.ReemitH.skip2
#print axioms PvsNP.ReemitH.skip5

-- P18（2026-11-29，第七棒）：revHaltTM 收尾停机变体 + mulTape 两格空白稳健性 + prepChain 真串接
#print axioms PvsNP.PrepGlueH.hswap4
#print axioms PvsNP.PrepGlueH.hwalk
#print axioms PvsNP.PrepGlueH.revHalt_walk_run
#print axioms PvsNP.PrepGlueH.revHalt_noHalt
#print axioms PvsNP.PrepGlueH.revHalt_run
#print axioms PvsNP.PrepGlueH.revHalt_tape_eq_revTM
#print axioms PvsNP.PrepGlueH.padC2_run_two
#print axioms PvsNP.PrepGlueH.mulTape_pad_left
#print axioms PvsNP.PrepGlueH.padC2_demo
#print axioms PvsNP.PrepGlueH.prepHalt_run
#print axioms PvsNP.PrepGlueH.prepChain_run

-- P29（2026-11-29，第八棒 B）：空间账 SpaceLedger（分段 cellCount 界 + 整圈 g·K + 追加式 n^(D+1)）
#print axioms PvsNP.SpaceLedger.cellCount_eq_totalLen
#print axioms PvsNP.SpaceLedger.cellCount_iterate_le
#print axioms PvsNP.SpaceLedger.run_iterate_eq
#print axioms PvsNP.SpaceLedger.round_space_bound
#print axioms PvsNP.SpaceLedger.Seg.resetTM_space
#print axioms PvsNP.SpaceLedger.Seg.cntRefill3_space
#print axioms PvsNP.SpaceLedger.Seg.prepChain_space
#print axioms PvsNP.SpaceLedger.Round.roundSteps_le_poly
#print axioms PvsNP.SpaceLedger.Layout.cellCount_of_blocks
#print axioms PvsNP.SpaceLedger.Layout.append_overflows_budget
#print axioms PvsNP.SpaceLedger.Layout.exponent_must_exceed
#print axioms PvsNP.SpaceLedger.Layout.append_layout_fits

-- P30（2026-11-29，第九棒 B）：出口分流机 exitSplitTM（一步决定：ho ⇒ 接受、其余 ⇒ 拒绝）
#print axioms PvsNP.RoundLoop.exitSplit_drain
#print axioms PvsNP.RoundLoop.exitSplit_dichotomy
#print axioms PvsNP.RoundLoop.exitSplit_halts_one
#print axioms PvsNP.RoundLoop.exitSplit_accepts_iff
#print axioms PvsNP.RoundLoop.exitSplit_rejects_iff
#print axioms PvsNP.RoundLoop.exitSplit_cellCount
#print axioms PvsNP.RoundLoop.exitSplit_demo_ho
#print axioms PvsNP.RoundLoop.exitSplit_demo_hz

#print axioms PvsNP.SegTransport.toLeft_run
#print axioms PvsNP.SegTransport.toRight_run
#print axioms PvsNP.SegTransport.toLeft_drain
#print axioms PvsNP.SegTransport.toRight_drain
#print axioms PvsNP.SegTransport.segTransport_roundtrip
#print axioms PvsNP.SegTransport.segTransport_roundtrip_tape
#print axioms PvsNP.SegTransport.toLeft_blh3_entry
#print axioms PvsNP.SegTransport.toRight_blh3_exit
#print axioms PvsNP.SegTransport.toLeft_cells

-- P30（2026-11-29，第十二棒 B）：类型稳定的重启件 RestartTM（闭环 TM）
#print axioms PvsNP.RestartTM.LoopSystem.step_inl
#print axioms PvsNP.RestartTM.LoopSystem.step_inr
#print axioms PvsNP.RestartTM.LoopSystem.step_accept
#print axioms PvsNP.RestartTM.LoopSystem.step_back
#print axioms PvsNP.RestartTM.LoopSystem.run_inl
#print axioms PvsNP.RestartTM.LoopSystem.run_inr
#print axioms PvsNP.RestartTM.LoopSystem.run_clock
#print axioms PvsNP.RestartTM.LoopSystem.loopTM_delta_round
#print axioms PvsNP.RestartTM.LoopSystem.loopTM_iterate
#print axioms PvsNP.RestartTM.LoopSystem.loopTM_iterate_noHalt

-- P30（2026-11-29，第十三棒 A）：前置标块 MarkPreH（markTM 整块 + 复原 + 整圈账）
#print axioms PvsNP.MarkPreH.mark_run_block
#print axioms PvsNP.MarkPreH.unmark_run_block
#print axioms PvsNP.MarkPreH.markVerify_run
#print axioms PvsNP.MarkPreH.markRestore_run
#print axioms PvsNP.MarkPreH.markVerify_run_three
#print axioms PvsNP.MarkPreH.markRestore_run_three
#print axioms PvsNP.MarkPreH.markVerify_run_length
#print axioms PvsNP.MarkPreH.markVerify_regionC
#print axioms PvsNP.MarkPreH.markRestore_regionC
#print axioms PvsNP.MarkPreH.roundFullTotal_entry
#print axioms PvsNP.MarkPreH.roundFullTotal_run
#print axioms PvsNP.MarkPreH.roundFullTotal_steps
#print axioms PvsNP.MarkPreH.roundFullTotal_next

-- P30（2026-11-29，第十四棒 A）：标块机两个位移相 WalkPosH（墙→块首 / 块尾→墙）
#print axioms PvsNP.WalkPosH.walkToBlock_run
#print axioms PvsNP.WalkPosH.markVerify_wp
#print axioms PvsNP.WalkPosH.markVerify_wp_agrees
#print axioms PvsNP.WalkPosH.restore_agrees
#print axioms PvsNP.WalkPosH.walkBack_run
#print axioms PvsNP.WalkPosH.wallRoundTrip_run
#print axioms PvsNP.WalkPosH.roundTrip_region
#print axioms PvsNP.Reemit2H.reemitTwo_run
#print axioms PvsNP.Reemit2H.reemitTwo_tape
#print axioms PvsNP.Reemit2H.reemitTwo_space
#print axioms PvsNP.ReemitSegsH.reemitSegs_run
#print axioms PvsNP.ReemitSegsH.reemitSegs_tape
#print axioms PvsNP.ReemitSegsH.reemitSegs_space

-- P31（2026-11-29，第十五棒 A）：从墙到墙的完整一圈 WallRoundH（回合 ▸ 标块 ▸ 空手回墙 ▸ 收数）
#print axioms PvsNP.WallRoundH.retWalk
#print axioms PvsNP.WallRoundH.markTrip_run
#print axioms PvsNP.WallRoundH.retRun
#print axioms PvsNP.WallRoundH.rearmTrip_run
#print axioms PvsNP.WallRoundH.wallToWall_run
#print axioms PvsNP.WallRoundH.wallToWall_stateOut_eq_rearmTape
#print axioms PvsNP.WallRoundH.wallToWall_region

-- P31（2026-11-29，第十六棒 A）：整圈迭代 RoundIterate（三元组滚动 realStep + k 圈闭式 + 接预算钟）
#print axioms PvsNP.RoundIterate.realStep_key
#print axioms PvsNP.RoundIterate.realStep_precond
#print axioms PvsNP.RoundIterate.rollFun_idem
#print axioms PvsNP.RoundIterate.roundIterate_closed
#print axioms PvsNP.RoundIterate.roundIterate_closed_explicit
#print axioms PvsNP.RoundIterate.roundIterate_canonical
#print axioms PvsNP.RoundIterate.stateIn_roll_nf
#print axioms PvsNP.RoundIterate.stateIn_roll_length
#print axioms PvsNP.RoundIterate.stateOut_roll
#print axioms PvsNP.RoundIterate.pRegion_roll
#print axioms PvsNP.RoundIterate.roundIterate_run
#print axioms PvsNP.RoundIterate.roundIterate_run_closed
#print axioms PvsNP.RoundIterate.rounds_full_shape
#print axioms PvsNP.RoundIterate.rounds_cost_eq_budget
#print axioms PvsNP.RoundIterate.rounds_budget_joint_shape
#print axioms PvsNP.RoundIterate.rounds_via_roundSystem
#print axioms PvsNP.RoundIterate.cell_ne_headcell
#print axioms PvsNP.RoundIterate.headcell_length
#print axioms PvsNP.RoundIterate.marker_swap_length

-- P31（2026-11-29，第十七棒 A）：搬标记机 MarkerSwapH（cell a ++ headcell b ↦ headcell a ++ cell b）
#print axioms PvsNP.MarkerSwapH.mswap_not_halted
#print axioms PvsNP.MarkerSwapH.ms_scan_right_aux
#print axioms PvsNP.MarkerSwapH.ms_scan_left_aux
#print axioms PvsNP.MarkerSwapH.mswap_run_split
#print axioms PvsNP.MarkerSwapH.mswap_run
#print axioms PvsNP.MarkerSwapH.mswap_out_shape
#print axioms PvsNP.MarkerSwapH.mswap_tapeStr
#print axioms PvsNP.MarkerSwapH.mswap_demo
#print axioms PvsNP.MarkerSwapH.mswap_space
#print axioms PvsNP.MarkerSwapH.mswapTape_spec
#print axioms PvsNP.MarkerSwapH.roundIterate_with_mswap
#print axioms PvsNP.MarkerSwapH.roundIterate_with_mswap_chain

-- P32（2026-11-29，第十二棒 C）：ReemitOrderH（读索引机 + 两趟恒等次序 + 两段任意次序）
#print axioms PvsNP.ReemitOrderH.pickScan_run
#print axioms PvsNP.ReemitOrderH.pickScan_tape
#print axioms PvsNP.ReemitOrderH.reorderId_run
#print axioms PvsNP.ReemitOrderH.reorderId_tape
#print axioms PvsNP.ReemitOrderH.twoSegs_rev_tape
#print axioms PvsNP.ReemitOrderH.twoSegs_id_tape
#print axioms PvsNP.ReemitOrderH.nineSegs_order
#print axioms PvsNP.ReemitOrderH.segsTape_append

-- ===== 以下由 scratch/audit_A.txt 合并（主会话，2026-11-29） =====
-- ============================================================================
-- A2 线登记行（2026-11-29，P33）：走头腿 WallHeadH + 一回合整机 RoundLoopFull
-- 用法：贴进 Audit.lean 末尾（本文件不改 Audit.lean 本身）。
-- 每行 = 定理名 + 一句话；`#print axioms` 行放在最后一段，可直接粘贴。
-- 全部已 `lake env lean` 验过：零 error / 零 sorry / 零 admit。
-- ============================================================================
-- ── PvsNP/WallHeadH.lean（走头两条腿）──────────────────────────────────────
-- PvsNP.WallHeadH.wh1_scan          -- ① 右扫：引用通用 walkHit，|P|+2 步撞到 hhd，不与 hhd 混写
-- PvsNP.WallHeadH.wh1_dec_hz_aux    -- ① 解块体（hz 串相位）：左扫 hz^k，|Z|+1 步落到块的 ho 串首，且沿途不停机
-- PvsNP.WallHeadH.wh1_dec_ho_aux    -- ① 解块体（ho 串相位）：左扫 ho^(a+1)，|Ho|+1 步落到 cell a 首格 hz，且沿途不停机
-- PvsNP.WallHeadH.wh1_run           -- ① 主定理：墙 → 模拟区首格，nL+2W+2 步，出口=headcell a ++ cell b 的 mswap 入口带形
-- PvsNP.WallHeadH.wh1_out_shape     -- ① 出口三元投影：left / head / right 逐项写清
-- PvsNP.WallHeadH.wh1_tapeStr       -- ① 整条带子逐字不变：走头一字不写（只有 head 位置变）
-- PvsNP.WallHeadH.wh1_noWrite       -- ① δ 层「不踩坏态」：wh1δ 任何一步都不改符号
-- PvsNP.WallHeadH.simRegion_to_wall -- ② 模拟区首格 → 墙：引用既有 retWalk，nL+2 步，一字不写
-- PvsNP.WallHeadH.wallSteps         -- ② 的步数闭式 nL+2（= retWalk 的 |A|+2）
-- PvsNP.WallHeadH.wh1_demo          -- ① 的 decide 复验（W=4,a=0，10 步）
-- PvsNP.WallHeadH.wh1_demo_raw      -- ① 同上，逐字写出带子（[hz,ho,hz,hz] → [ho,hz,hz]）
-- PvsNP.WallHeadH.simRegion_to_wall_demo -- ② 的 decide 复验（retTM 2 步回墙）
-- ── PvsNP/RoundLoopFull.lean（一回合整机 + k 圈）────────────────────────────
-- PvsNP.RoundLoopFull.retLeg        -- ③ 回墙腿：RT.turn 起步 = s_turn 1 步 + retWalk nL+2 步（复合体交接落点）
-- PvsNP.RoundLoopFull.mswapRet_run  -- 内层 mswap ▸ ret 整段（**无条件**）：2W+2 +1+ nL+3 步
-- PvsNP.RoundLoopFull.swapRig_run   -- 整圈主定理：墙 → 墙，cell a ++ headcell b ↦ headcell a ++ cell b，2nL+4W+9 步
-- PvsNP.RoundLoopFull.roundLoop_run -- k 圈迭代：吃 roundIterate_run 的 hR 槽位，K 圈后状态段滚到 stateIn (n+q-k) k k
-- PvsNP.RoundLoopFull.rigSteps_eq   -- 整圈步数闭式：rigSteps W nL = 2·nL + 4W + 9
-- PvsNP.RoundLoopFull.seq_noHalt_from -- 通用件：把两半的「沿途不停机」抬到 TM.seq 复合体上
-- PvsNP.RoundLoopFull.swapRig_run_hnh -- 整圈主定理格语言版（**无条件**，2nL+4W+9 步）
-- PvsNP.RoundLoopFull.swapRig_demo  -- 真机 decide 复验：W=2,a=b=0，真跑 17 步，[hz,ho,hhd,ho] → [hhd,ho,hz,ho]
-- PvsNP.RoundLoopFull.swapRig_demo_cell -- 同上，格语言：cell 0 ++ headcell 0 ↦ headcell 0 ++ cell 0
-- ── 可直接粘贴的 #print axioms 行 ───────────────────────────────────────────
#print axioms PvsNP.WallHeadH.wh1_scan
#print axioms PvsNP.WallHeadH.wh1_dec_hz_aux
#print axioms PvsNP.WallHeadH.wh1_dec_ho_aux
#print axioms PvsNP.WallHeadH.wh1_run
#print axioms PvsNP.WallHeadH.wh1_tapeStr
#print axioms PvsNP.WallHeadH.wh1_noWrite
#print axioms PvsNP.WallHeadH.simRegion_to_wall
#print axioms PvsNP.RoundLoopFull.retLeg
#print axioms PvsNP.RoundLoopFull.mswapRet_run
#print axioms PvsNP.RoundLoopFull.swapRig_run
#print axioms PvsNP.RoundLoopFull.swapRig_run_hnh
#print axioms PvsNP.RoundLoopFull.roundLoop_run
#print axioms PvsNP.RoundLoopFull.seq_noHalt_from
#print axioms PvsNP.RoundLoopFull.swapRig_demo
#print axioms PvsNP.RoundLoopFull.swapRig_demo_cell
-- ============================================================================
-- A3 线登记行（2026-11-29，P33）：停表义务补完 + 标签回入口族
-- ============================================================================
-- ── PvsNP/WallHeadH.lean（逐相位不停机）──────────────────────────────────────
-- PvsNP.WallHeadH.not_halted_run_le  -- 停机吸收：¬halted(run n) ⇒ ∀j≤n, ¬halted(run j)（一个端点够全程）
-- PvsNP.WallHeadH.wh1_penult         -- wh1Steps-1 步后状态 = dec2（h1nh 的端点检查）
-- PvsNP.WallHeadH.wh1_noHalt         -- **h1nh 成品**：i < wh1Steps ⇒ 状态 ≠ done ∧ ≠ bad
-- PvsNP.WallHeadH.ms_penult          -- mswapSteps-1 步后状态 = 3（h2nh 的端点检查）
-- PvsNP.WallHeadH.ms_noHalt          -- **h2nh 成品**：i < mswapSteps ⇒ 状态 ≠ 0 ∧ ≠ 4
-- PvsNP.WallHeadH.retWalk_penult     -- walk 相位倒数一格：|A|+1 步后头到 hs、状态仍 walk
-- PvsNP.WallHeadH.rt_penult          -- turn 起步 |A|+2 步后状态仍 walk（h3nh 的端点检查）
-- PvsNP.WallHeadH.ret_noHalt         -- **h3nh 成品**：i < |A|+3 ⇒ 状态 ≠ done
-- ── PvsNP/RoundLoopFull.lean（无条件化 + 标签回入口族）──────────────────────
-- PvsNP.RoundLoopFull.mswapRet_noHalt -- 内层 mswap ▸ ret 全程 ≠ inr done（seq_noHalt_from 实例）
-- PvsNP.RoundLoopFull.swapRig_noHalt  -- 整圈机全程 ≠ inr (inr done) 且 ≠ inl bad（给 loopTM 同步用）
-- PvsNP.RoundLoopFull.swapRig_run_cell -- 整圈主定理（出口格语言 headcell a ++ cell b）
-- PvsNP.RoundLoopFull.loopTM          -- 回合机：同表 + 1 条回标边（accept/reject 挪到不可达 inl bad）
-- PvsNP.RoundLoopFull.loop_step_eq    -- 非接缝格局上 loopTM.step = swapRigTM.step
-- PvsNP.RoundLoopFull.loop_eq_swapRig -- 接缝前 loopTM 与 swapRigTM 逐字同步
-- PvsNP.RoundLoopFull.loopRound_swap  -- **一回合：标签回入口族**（入口 inr (inr done) → 同一标签，带子搬标记）
-- PvsNP.RoundLoopFull.loopK_run       -- K 回合记账（costSum；每圈账由 loopRound_swap 供给）
-- PvsNP.RoundLoopFull.loopRound_demo  -- decide 真机复验（W=2,a=b=0，18 步，入口标签=出口标签）
#print axioms PvsNP.WallHeadH.not_halted_run_le
#print axioms PvsNP.WallHeadH.wh1_noHalt
#print axioms PvsNP.WallHeadH.ms_noHalt
#print axioms PvsNP.WallHeadH.rt_penult
#print axioms PvsNP.WallHeadH.ret_noHalt
#print axioms PvsNP.RoundLoopFull.mswapRet_noHalt
#print axioms PvsNP.RoundLoopFull.swapRig_run
#print axioms PvsNP.RoundLoopFull.swapRig_run_cell
#print axioms PvsNP.RoundLoopFull.swapRig_noHalt
#print axioms PvsNP.RoundLoopFull.loopRound_swap
#print axioms PvsNP.RoundLoopFull.loopK_run
#print axioms PvsNP.RoundLoopFull.loopRound_demo
-- ============================================================================
-- A4 线登记行（2026-11-29，P33）：区域复位机 RoundRegionReset
-- 文件：PvsNP/RoundRegionReset.lean（只 lake env lean 验过：零 error/零 sorry/零 admit）
-- ============================================================================
-- PvsNP.RoundRegionReset.rstTM            -- 9 态复位机：headcell a ++ cell b ↦ cell a ++ headcell b（W/a/b 不进状态）
-- PvsNP.RoundRegionReset.reset_run        -- ① 主定理（逐字搬区，头回墙 hs、左带 L 不变）
-- PvsNP.RoundRegionReset.reset_out_shape  -- ①′ 出口带形
-- PvsNP.RoundRegionReset.reset_noWrite    -- ①″ 复位机不写任何新符号（只抹旧标记、补新标记）
-- PvsNP.RoundRegionReset.rst_noHalt       -- ② 全程不停机（rstSteps 之内状态 ≠ fin/≠ bad）
-- PvsNP.RoundRegionReset.reset_noHalt     -- ②′ 对外名
-- PvsNP.RoundRegionReset.reset_space      -- ③ 空间中性
-- PvsNP.RoundRegionReset.reset_demo       -- ④ W=2 的 decide 小实例（12 步真跑）
-- PvsNP.RoundRegionReset.seqTripTM        -- ⑤ TM.seq 直连：swapRigTM.seq rstTM
-- PvsNP.RoundRegionReset.seqTrip_run      -- ⑤′ 一圈：入口区逐字回到入口区，落 inr fin
-- PvsNP.RoundRegionReset.loop2TM          -- ⑥ 单台接缝机（回合 accept → 复位起点；复位 accept → 回合起点）
-- PvsNP.RoundRegionReset.trip2_run        -- ⑥′ 一圈真机：trip2Steps 步后带回入口形与入口标签
-- PvsNP.RoundRegionReset.trip2Steps_eq    -- ⑥″ 步数闭式 4·nL + 6·W + 19
-- PvsNP.RoundRegionReset.loopK_family_run -- ⑦ k 圈族版（右带 reg : ℕ → List ΓH 逐圈给）
-- PvsNP.RoundRegionReset.loopK_trip2_run  -- ⑦′ K 圈真机：K·trip2Steps 步后带子逐字不动
-- PvsNP.RoundRegionReset.loopK_trip2_family -- ⑦″ 族版实例
-- PvsNP.RoundRegionReset.swapRig_nh       -- ⑧ 自带副本（本 checkout 的 RoundLoopFull.olean 落后于源码）
#print axioms PvsNP.RoundRegionReset.reset_run
#print axioms PvsNP.RoundRegionReset.reset_noHalt
#print axioms PvsNP.RoundRegionReset.trip2_run
#print axioms PvsNP.RoundRegionReset.loopK_family_run
#print axioms PvsNP.RoundRegionReset.loopK_trip2_run
#print axioms PvsNP.RoundRegionReset.seqTrip_run
#print axioms PvsNP.RoundRegionReset.reset_demo


-- ===== 以下由 scratch/audit_B.txt 合并（主会话，2026-11-29） =====
-- ============================================================================
-- B 线登记行（P33：ReemitSwapH + ReemitPermH）
-- 用法：主会话把下面每行（去掉行首「-- 」）粘进 Audit.lean 的对应分组。
-- 不改 Audit.lean 本身；本文件只是登记清单。
-- ============================================================================
-- --- PvsNP/ReemitSwapH.lean：把 LayoutSegH 的段交换接到「源区任意位置」 ---
-- PvsNP.ReemitSwapH.dsegs —— 带前后定界的段表，与 segsTape 只差首尾各一个 hz
-- PvsNP.ReemitSwapH.dsegs_shift —— dsegs ns = hz :: segsTape ns ++ [hz]（ns ≠ []）
-- PvsNP.ReemitSwapH.dsegs_pair —— 段表里「位置 |L|、|L|+1」那两段的显式拆分
-- PvsNP.ReemitSwapH.dsegs_mark —— dsegs L = (markLeft L).reverse ++ [hz]
-- PvsNP.ReemitSwapH.dsegs_length —— |dsegs ns| = |ns| + ns.sum + 1
-- PvsNP.ReemitSwapH.dsegs_length_swap —— 换位不改源区总长（hz^N 框架不变）
-- PvsNP.ReemitSwapH.swapGen_le —— 复用 bubbleR_run：段交换的左侧上下文泛化（a ≤ b，3(b−a) 步）
-- PvsNP.ReemitSwapH.swapGen_ge —— 复用 bubbleL_run：同上，另一方向（b ≤ a，3(a−b) 步）
-- PvsNP.ReemitSwapH.markTM —— 标定机：走到换位对前的定界把它临时改成 hx，再走到段间定界停下
-- PvsNP.ReemitSwapH.mark_run —— 标定整机：从源区左墙起跑，|L| + L.sum + a + 3 步到交换入口
-- PvsNP.ReemitSwapH.unmarkTM —— 还原机：左行越过新首段、把假墙改回 hz、再左行回墙
-- PvsNP.ReemitSwapH.unmarkCore —— 还原核心：b + |V| + 3 步，出口左栈空、读头在左墙
-- PvsNP.ReemitSwapH.relay_le —— 三机接力（a ≤ b）：交换出口交给还原机，出口带逐字 = 换位后的源区
-- PvsNP.ReemitSwapH.relay_ge —— 同上，b ≤ a
-- PvsNP.ReemitSwapH.relay_tape_le —— 接力出口带串 = hx :: permTape (L ++ [b,a] ++ M) D
-- PvsNP.ReemitSwapH.relay_tape_ge —— 同上，左向
-- PvsNP.ReemitSwapH.stage_tape_le —— 整段（标定→交换→还原）从源区入口 ⇒ 换位后的源区入口带串
-- PvsNP.ReemitSwapH.stage_tape_ge —— 同上，左向
-- --- PvsNP/ReemitPermH.lean：把接力串成任意排列的冒泡脚本 ---
-- PvsNP.ReemitPermH.swapAt —— 段表第 i、i+1 段互换（可计算，一元位置编码）
-- PvsNP.ReemitPermH.swapAt_length —— 换位不改段数
-- PvsNP.ReemitPermH.swapAt_split —— swapAt |L| (L ++ [a,b] ++ M) = L ++ [b,a] ++ M
-- PvsNP.ReemitPermH.AtEntry —— 源区入口谓词：左栈空、读头在左墙、右边 = permTape ns D
-- PvsNP.ReemitPermH.stageCfg —— 一步整段（三台机），入口由段表 + 上一步配置给出
-- PvsNP.ReemitPermH.stageCfg_eq —— 一步的出口仍是源区入口形，段表换成 swapAt i ns
-- PvsNP.ReemitPermH.runScript —— 脚本：逐步在位置 i 换位，每步从上一出口带重新起机
-- PvsNP.ReemitPermH.ValidScript —— 脚本合法性：逐步校验 i + 1 < |ns_t|
-- PvsNP.ReemitPermH.runScript_tape —— 任意合法脚本：整条跑完的带串 = hx :: permTape (applyScript σ ns) D
-- PvsNP.ReemitPermH.reemitPerm_run —— 主定理：任意合法脚本从源区入口起跑，出口 = 排列后的源区带串
-- PvsNP.ReemitPermH.markLeft_length —— |markLeft L| = L.sum + |L|
-- PvsNP.ReemitPermH.stageCost_closed —— 一步代价全闭式：2(L.sum+|L|) + a + b + 3|a−b| + 6
-- PvsNP.ReemitPermH.scriptCost —— 脚本总代价（逐步累加，段表随步更新）
-- PvsNP.ReemitPermH.perm_k2 —— k=2：applyScript [0] [a,b] = [b,a]
-- PvsNP.ReemitPermH.valid_k2 —— k=2 的脚本合法
-- PvsNP.ReemitPermH.perm_k3 —— k=3：applyScript [1,0] [1,2,3] = [3,1,2]（decide）
-- PvsNP.ReemitPermH.valid_k3 —— k=3 的脚本合法（decide）
-- PvsNP.ReemitPermH.tape_k2 —— k=2 的出口带串（直接套主定理）
-- PvsNP.ReemitPermH.tape_k3 —— k=3 的出口带串
-- ============================================================================
-- 公理（各定理只应依赖这三条）：
--   propext, Classical.choice, Quot.sound
-- 建议 Audit.lean 里对上面列出的主定理各加一行 #print axioms。
-- 注：本文件未加任何 axiom，也没用 native_decide（k=3 的实例走 decide，只依赖内核归约）。
-- ============================================================================


-- ===== 以下由 scratch/audit_C.txt 合并（主会话，2026-11-29） =====
-- PvsNP.UniformStepWire.stepRTM —— 执行半边接成的一台机（PS ▸ 一步换相 ▸ SSt，零编译期参数）
-- PvsNP.UniformStepWire.step_inl —— PS 相位单步运输：stepRTM.step 就是 patchSymFrom.step 打 Sum.inl
-- PvsNP.UniformStepWire.step_switch —— PS.halt 处一步 stay 换相到 SSt.s0（带子不动）
-- PvsNP.UniformStepWire.step_inr —— SSt 相位单步运输：stepRTM.step 就是 setStateFrom.step 打 Sum.inr
-- PvsNP.UniformStepWire.run_inl —— PS 相位整段运输（带显式闸门：n 步内不进 PS.halt）
-- PvsNP.UniformStepWire.run_inr —— SSt 相位整段运输（无条件，done 在两台机里都是停机态）
-- PvsNP.UniformStepWire.halted_inr_iff —— stepRTM 在 inr s 上停机 ⇔ setStateFrom 在 s 上停机
-- PvsNP.UniformStepWire.stepRTM_run_glue —— 接线主引理：patchSymFrom 端点 + 闸门 + setStateFrom 端点 ⇒ 整步端点
-- PvsNP.UniformStepWire.pRegion_bridge —— 参数区 pRegion++hz::rest 与 hw::regionRight 两种写法一致
-- PvsNP.UniformStepWire.gate_right —— Dir.right 入口起 N1 步内状态不踩 PS.halt（搬 PhaseNoHalt.patchSymFrom_noHalt）
-- PvsNP.UniformStepWire.stepRTM_run_right —— 整步主规格（right）：入口带形 → 出口带形逐字，步数 N1+1+(2q'+2q+12)
-- PvsNP.UniformStepWire.stepRTM_noHalt_right —— 整步全程不停机：NoHaltG 到 N1+1+(2q'+2q+10)（真证，非口述）
-- PvsNP.UniformStepWire.entryL_eq_stateIn —— 入口左带就是回合布局状态段 RoundDrv.stateIn（rfl）
-- PvsNP.UniformStepWire.exitL_eq_stateOut —— 出口左带就是回合布局新状态段 RoundDrv.stateOut
-- PvsNP.UniformStepWire.agree_patchState_right —— 与旧 patchStateTM(=applyTM▸setStateTM) 逐字一致：右带同一表达式（前提：带上显式给 q' 与 W、n≥q'+1）
-- PvsNP.UniformStepWire.agree_left_tape —— 新旧出口左带只差 hz^(q'+1)（= 新机带上多出的 hw^q'++[hz] 被抹平），贴 hs 的 ho^(q'+1)::[hz] 逐字相同
-- PvsNP.PhaseNoHaltD.pRegion_bridge —— pRegion d ++ hz::rest = hw :: regionRight d rest（三向通用桥）
-- PvsNP.PhaseNoHaltD.patchSymFrom_prefix —— .pre → 读参数区 → back → scan d（A+2+(W+g'+q'+5)+(|pRegion|+1+|A|+2) 步，d 通用）
-- PvsNP.PhaseNoHaltD.patchSymFrom_run_prev_stay —— stay 核心段跑到停机前一步（状态 home，2|cellsL|+2W+3 步）
-- PvsNP.PhaseNoHaltD.patchSymFrom_run_prev_left —— left 核心段（含 seekL 2W）跑到停机前一步（2|cellsL|+2W+3 步）
-- PvsNP.PhaseNoHaltD.patchSymFrom_noHalt_stay —— stay 全程不停机（上界 2|格区|+2(W+g'+q'+5)+2|cellsL|+2W+9）
-- PvsNP.PhaseNoHaltD.patchSymFrom_noHalt_left —— left 全程不停机（同一上界，cellsL = vsL'++[w]）
-- PvsNP.UniformStepDL.gate_stay —— stay 相位闸门（上界 stepsPSD，无填充步）
-- PvsNP.UniformStepDL.gate_left —— left 相位闸门（上界 stepsPSL）
-- PvsNP.UniformStepDL.stepRTM_run_stay —— stay 整步主规格（入口带形→出口带形逐字，stepsPSD+1+2q'+2q+12）
-- PvsNP.UniformStepDL.stepRTM_run_left —— left 整步主规格（出口 headcell W w ++ cell W g'，stepsPSL+1+2q'+2q+12）
-- PvsNP.UniformStepDL.stepRTM_noHalt_stay —— stay 全程不停机（stepsPSD+1+2q'+2q+10）
-- PvsNP.UniformStepDL.stepRTM_noHalt_left —— left 全程不停机（stepsPSL+1+2q'+2q+10）
-- PvsNP.UniformStepDL.agree_patchState_stay —— 与旧 patchStateTM stay 逐字一致（右带同一表达式）
-- PvsNP.UniformStepDL.agree_patchState_left —— 与旧 patchStateTM left 逐字一致（出口 headcell W w ++ cell W g'）
-- PvsNP.UniformStepFetch.stepFetchTM —— 整步机（含读表）：fetch3H ▸ 一步换相 ▸ stepRTM，一台机一个 δ，状态 (ℕ⊕ℕ)⊕(PS⊕SSt)
-- PvsNP.UniformStepFetch.step_inl —— 读表相位单步运输（前提 s ≠ fetchHalt=inr 3）
-- PvsNP.UniformStepFetch.step_switch —— fetchHalt 处一步 stay 换相到 stepRTM.start（带子一字不动）
-- PvsNP.UniformStepFetch.halted_inr_iff —— 复合机在 inr s 上停机 ⇔ stepRTM 在 s 上停机
-- PvsNP.UniformStepFetch.step_inr —— 执行相位单步运输（无条件：停机态两边一致）
-- PvsNP.UniformStepFetch.run_inl_fetch —— 读表相位整段运输（显式闸门：n 步内不进 fetchHalt）
-- PvsNP.UniformStepFetch.run_inr_step —— 执行相位整段运输（无条件）
-- PvsNP.UniformStepFetch.stepFetch_run_glue —— 接线主引理：读表端点+闸门+换相 1 步+执行端点 ⇒ 整步端点（步数 N₁+1+N₂）
-- PvsNP.UniformStepFetch.stepFetch_run_right —— 整步（right）：入口带形→出口带形逐字，步数 = N₁+1+(stepsPS+1+2q'+2q+12)
-- PvsNP.UniformStepFetch.stepFetch_run_stay —— 整步（stay）：出口载荷 rtPayloadStay，步数 N₁+1+(stepsPSD+1+…)
-- PvsNP.UniformStepFetch.stepFetch_run_left —— 整步（left）：出口载荷 rtPayloadLeft，步数 N₁+1+(stepsPSL+1+…)
-- PvsNP.UniformStepFetch.fetch3H_reads —— 读表内容面：fetch3H 出口左带 out3 q' g' dcode（三元组读成 o 块）
-- PvsNP.UniformStepFetch.fetch3H_reads_tape —— 读表带串面：整条带上三元组 = entry q' g' dcode，跳过的项原封不动
-- PvsNP.UniformStepFetch.demo_switch —— decide 实例：换相一步（fetchHalt → inl PS.pre），带子不动
-- PvsNP.UniformStepFetch.demo_stable —— decide 实例：接受态上再跑 3 步不动
-- PvsNP.UniformStepFetch.demo_stepFetch_right —— 主规格 N₁=0 / W=4 实例（换相 + 执行半边一条链）
-- PvsNP.UniformStepAlign.exitL_align —— 左带逐字对齐：BL.length = n+q'+1 ⇒ exitL n q q' = 旧机出口左带
-- PvsNP.UniformStepAlign.payload_align —— 右带载荷逐字对齐（right）：rtPayload = cellsOf++cell W g'++headcell W u++cellsOf（rfl）
-- PvsNP.UniformStepAlign.payload_stay_align —— 同上（stay，头标留在本格）
-- PvsNP.UniformStepAlign.payload_left_align —— 同上（left，头标在左邻格 w）
-- PvsNP.UniformStepAlign.align_exit_tape —— 出口带串逐字一致：新 stepFetch 出口 = 旧 stepHTM 出口（前提 BL.length=n+q'+1 与尾巴 hw::regionRight = trace++hd::rest）
-- PvsNP.SegOut3.segOut3TM —— o 块段 → 状态段搬运机（状态 0..6，只有 6 停；长度全在带上，状态不烧计数）
-- PvsNP.SegOut3.scanMark —— 通用扫块：a+1 格 σ 全改写成 ρ，读头回到块后一格
-- PvsNP.SegOut3.retPrev —— 阶段 5 右行 cells 再撞 hs（不含最后停机那步）
-- PvsNP.SegOut3.segOut3_run_pre —— 停机前一步：srcSeg q q' (n+1) 跑 2(n+1)+2q+2q'+9 → ⟨5, entryL (n+2) q q', hs⟩
-- PvsNP.SegOut3.segOut3_run_succ —— 主定理：跑 2(n+1)+2q+2q'+10 → ⟨6, entryL (n+2) q q', hs⟩（出口逐字）
-- PvsNP.SegOut3.segOut3_noHalt —— 整段 2(n+1)+2q+2q'+10 步内状态恒 ≠ 6（真证）
-- PvsNP.SegOut3.noHaltG_iff_state —— halted c ↔ c.state = 6（唯一停机态）
-- PvsNP.FetchPhaseNoHalt.skipMul_noHalt_gen —— skipMul 全程不停机（左带尾巴任意）
-- PvsNP.FetchPhaseNoHalt.fetchPhase_noHalt —— fetch3H 整段闸门：cntSteps+skipSteps+1+((q'+1)+(g'+1)+(dcode+1)) 步内状态 ≠ fetchHalt
-- PvsNP.FetchPhaseNoHalt.stepFetch_noHalt_right —— 整步不停机（right）
-- PvsNP.FetchPhaseNoHalt.stepFetch_noHalt_stay —— 整步不停机（stay）
-- PvsNP.FetchPhaseNoHalt.stepFetch_noHalt_left —— 整步不停机（left）
-- PvsNP.SegOut3.segOut3_run_pre —— srcSeg q q' (n+1) 跑 2(n+1)+2q+2q'+9 步到 ⟨5, entryL (n+2) q q', hs, r0⟩（停机前一步）
-- PvsNP.SegOut3.segOut3_run_succ —— 主定理：…+10 步逐字到 ⟨6, entryL (n+2) q q', hs, r0⟩
-- PvsNP.SegOut3.segOut3_run —— 一般 K ≥ 1：2K+2q+2q'+10 步 → entryL (K+1) q q'（长度全在带上）
-- PvsNP.SegOut3.segOut3_noHalt —— 整段 2(n+1)+2q+2q'+10 步内状态恒 ≠ 6
-- PvsNP.SegOut3.segOut3_NoHaltG' —— 同上，NoHaltG 口径（一般 K ≥ 1）


-- ===== 以下由 scratch/audit_D.txt 合并（主会话，2026-11-29） =====
-- PvsNP.EnumChainFull.move_padded — TM.move 保持「只差远端空白」的带子关系（六个方向/边界）
-- PvsNP.EnumChainFull.move_state — TM.move 不改状态
-- PvsNP.EnumChainFull.step_padded — 单步保持 PaddedTape 且状态相同（状态可用等式对齐）
-- PvsNP.EnumChainFull.run_padded — 任意步数保持 PaddedTape 且状态相同
-- PvsNP.EnumChainFull.init_tap_eq — 两台 inp=some 的机在同一输入上 TM.init 带子逐字相同
-- PvsNP.EnumChainFull.chainFront_accept_iff — (前端 ▸ 整链) 从 TM.init x 起接受 ⟺ 存在长度 mOf x 的被拒候选（双向，步数 p x + 1 + N）
-- PvsNP.EnumChainFull.idAccTM_front — 零步直通机满足 ChainFront 接口（接口非空）
-- PvsNP.EnumChainFull.chainFront_nonvacuous — 非空性推论：输入即编码时复合机接受 ⟺ 存在被拒候选
-- PvsNP.EnumChainFull.closeTM_Bpar_one_accept — decide 真跑：closeTM Bpar 在 m=1 上 19 步接受
-- PvsNP.EnumChainFull.loopTM_Bpar_one_step5 — decide 真跑：枚举机同一候选 5 步进自增态
-- PvsNP.ChainFrontUnary.unaryTM_run — 一元物化机主定理：TM.init x 跑 2|x|+4 步 → ⟨accept, [], some false, 1^{|x|} ++ [none]⟩
-- PvsNP.ChainFrontUnary.unaryTM_noHalt — 交接前不停机：j < 2|x|+4 时状态既非接受也非拒绝
-- PvsNP.ChainFrontUnary.unaryTM_front — 出口带形与一元块入口 UnaryEntry(|x|) 只差远端一格空白（PaddedTape）
-- PvsNP.ChainFrontUnary.unaryTM_frontHalf — unaryTM 满足 ChainFront 前一半（blank / 出口 / 不停机），步数 2|x|+4
-- PvsNP.ChainFrontUnary.rewrite_run — 右扫相位整段真跑：|R|+1 步把 g::R 全改写成 1，头停末尾空白
-- PvsNP.ChainFrontUnary.return_run — 左扫相位整段真跑：k+2 步把 1^k 搬进右文、头落标记 0 上接受
-- PvsNP.ChainFrontUnary.rewrite_state — 右扫相位状态轨迹：i < |R|+1 时状态恒为 2
-- PvsNP.ChainFrontUnary.return_state — 左扫相位状态轨迹：i < k+2 时状态恒为 3
-- PvsNP.ChainFrontUnary.unaryTM_run_zero — decide 真跑：|x|=0 出口带形
-- PvsNP.ChainFrontUnary.unaryTM_run_one — decide 真跑：|x|=1 出口带形
-- PvsNP.ChainFrontUnary.unaryTM_run_two — decide 真跑：|x|=2 出口带形
-- PvsNP.TranscodeU.trTM_run — 三段式转码机主定理：s^k 整块改 t^k，跑 2k+1 步（线性），读头回块首、左带空、状态 4
-- PvsNP.TranscodeU.trTM_runL — 左带任意 L 版：左带 L 原样保存，读头回块首（链入口带标记格靠这条）
-- PvsNP.TranscodeU.encU_run — encU 主定理：ho^k ↦ hw^k，2k+1 步逐字到出口
-- PvsNP.TranscodeU.decU_run — decU 主定理：hw^k ↦ ho^k，2k+1 步逐字到出口
-- PvsNP.TranscodeU.decU_encU_tape — decU∘encU = id 带层面：转出去再转回来整条带子一格不差
-- PvsNP.TranscodeU.decU_encU_tape_bits — Option Bool 带面往返：1^k ↦ hw^k ↦ 1^k（c2h 映射逐格）
-- PvsNP.TranscodeU.map_h2c_c2h — 带面往返 h2c∘c2h = id（Option Bool 三符号嵌入的左逆）
-- PvsNP.TranscodeU.encU_run_three — decide 真跑：k=3 ho^3 ↦ hw^3
-- PvsNP.HornerUnary.horner_chain — 链契约：任意算术机 A 把 hw^n↦hw^m（左带原样、读头回块首），整链 markTM→encU→A→decU 从 some false::1^n++rest 跑到 some false::1^m++rest，步数 1+(2n+1)+tA+(2m+1)
-- PvsNP.HornerUnary.horner_run — 恒等多项式 polyEval[0,1] n = n 的完整实例：三段转码全真跑，出口 1^{polyEval[0,1] n} ++ rest
-- PvsNP.HornerUnary.horner_run_blank — 同上，rest 全空白前提版
-- PvsNP.HornerUnary.polyEval_linear — polyEval [0,1] n = n
-- PvsNP.HornerUnary.markTM_step — 标记格跳过机单步（some false 格留左带，读头进块首）
-- PvsNP.HornerUnary.c2h_chain — Option Bool 链入口逐格搬到 ΓH
-- PvsNP.HornerUnary.horner_run_three — decide 真跑：n=3 整条链


-- PvsNP.RoundIterateFit.costSum_const             -- 0 常成本：costSum (fun _ => c) K = K*c
-- PvsNP.RoundIterateFit.roundIterate_family_run   -- 1 ★ 族槽位主定理（reg : ℕ → List ΓH 逐圈给，st 也逐圈给）
-- PvsNP.RoundIterateFit.roundIterate_family_run_closed -- 1′ 族版闭式（K≥1 ⇒ 左带 stateIn (n+q-k) k k、右带 reg K）
-- PvsNP.RoundIterateFit.roundIterate_family_run_fixed  -- 1″ 不动点版（p.2.1=p.2.2 ⇒ roundIterate r p = p）
-- PvsNP.RoundIterateFit.roundIterate_run_of_family     -- 2 旧固定右带版 = 族版取常函数（接口对账：旧槽位容不下族）
-- PvsNP.RoundIterateFit.loop2TM_family_step       -- 3 loop2TM 逐圈事实（吃 trip2_run，三元组 (n,k,k) 原样不动）
-- PvsNP.RoundIterateFit.loop2TM_K_iterate         -- 3′ ★ K 圈真机整段主定理（costSum (fun _ => trip2Steps) K）
-- PvsNP.RoundIterateFit.loop2TM_K_closed          -- 3″ 闭式：K≥1 圈带子逐字回入口形，步数 K*trip2Steps
-- PvsNP.RoundIterateFit.loop2TM_K_closed_explicit -- 3‴ 步数显式 K*(4*nL+6*W+19)
-- PvsNP.RoundIterateFit.loop2TM_K_shape           -- 3⁗ 接参数区（pRegionC ↦ pRegion，同 rounds_full_shape）
-- PvsNP.RoundIterateFit.loop2TM_demo_two          -- 4 decide 小例 W=2,K=2：62 步真跑，带子 [hz,ho,hhd,ho] 回原样
-- PvsNP.RoundIterateFit.loop2TM_demo_two_raw      -- 4′ 同一条从主定理出（不靠 62 步 decide）
-- PvsNP.DropSegOut3.cellCount_run_mono —— 格数单调：一次 step 不减少 left.length + right.length（逐字删格不可能的根）
-- PvsNP.DropSegOut3.drop_exact_impossible —— 单带机跑不成「B ++ T → T」（B ≠ []）；axioms: propext, Classical.choice, Quot.sound
-- PvsNP.DropSegOut3.drop_exact_impossible_cons —— 共享首格版（c₀ :: B ++ T → c₀ :: T）也不行
-- PvsNP.DropSegOut3.drop_out3_srcSeg_impossible —— out3 q' g' dcode T 跑成 srcSeg q q' K 不可能（接口按字面不可满足）
-- PvsNP.DropSegOut3.delBlk / delBlk_length —— 被删块 o^dcode · z · o^g' · z，长 dcode+g'+2
-- PvsNP.DropSegOut3.out3_split —— out3 = z :: (delBlk ++ o^q' ++ T)
-- PvsNP.DropSegOut3.run_pad —— 左带深端垫任意 pads，整段运行逐字不变（L 从不空）
-- PvsNP.DropSegOut3.pRegion_regionRight —— 右带参数区 pRegion 与 regionRight 三向逐字统一（一次要 W,g',q' 三段一元槽）
-- PvsNP.DropSegOut3.regionRight_dir_blocks —— dcode 只选方向 d，不进带子
-- PvsNP.DropSegOut3.step_after_seg_right/stay/left —— 搬运机出口 → 执行半边（两款载荷 rtPayloadStay/rtPayloadLeft 真接上）
-- PvsNP.DropSegOut3.step_after_srcSeg_right —— srcSeg 起「搬运+执行+分流」无条件主定理
-- PvsNP.DropSegOut3.walk_scan —— 左行到 hctr，|B|+1 步，逐字
-- PvsNP.DropSegOut3.sweep_scan —— 右行写回并读标记收趟，|A|+2 步
-- PvsNP.DropSegOut3.core_run —— 一趟 = 2|B|+4 步（深端垫片 +1）
-- PvsNP.DropSegOut3.pass_run —— start 起步一整趟 = 2|A|+5 步
-- PvsNP.DropSegOut3.iterSteps / iterSteps_succ / iterSteps_closed —— 步数递推 + 闭式（m ≤ N: iterSteps m N t + m² = 2m(N+t) + 4m）
-- PvsNP.DropSegOut3.iter_run —— m 趟主定理（计数 m ↦ 0，长度全在带上，状态不烧 q/g）
-- PvsNP.DropSegOut3.drop_run —— 删格主定理：+2 步收尾，出口 hz :: (A ++ hctr :: z^(p₀+m))，读头在标记右邻；axioms: propext, Quot.sound
-- PvsNP.DropSegOut3.drop_noHalt —— 全程状态 ≠ (0, halt)（not_halted_run_le 倒推）；axioms: propext, Quot.sound
-- PvsNP.DropSegOut3.drop_demo / drop_demo_zero —— decide 小例（1 格 7 步；0 格 2 步）
-- PvsNP.DropSegOut3.drop_out3_landing —— 落地形：dcode、g' 两块抹成深端空白，o^q' ++ T 一字不动
-- PvsNP.DropSegOut3.drop_regionRight_landing —— 落地形（A = regionRight W g' q' d rest）
-- PvsNP.DropSegOut3.scratch/diff_C6.md —— 三处接口真差 + 最小补齐（没有 stepFetch_all_run 的原因写清）
-- PvsNP.UniformStepFinal.TrH / tapH —— ΓH 带子三元组（去状态，跨状态类型可比）
-- PvsNP.UniformStepFinal.PadEq —— 方向版深端垫片：t'.left = t.left ++ hz^m，读头/右带逐字同
-- PvsNP.UniformStepFinal.padEq_refl / padEq_trans / padEq_length —— 单位 / 合成（m+k）/ 长度 +m
-- PvsNP.UniformStepFinal.padEq_unique —— 垫片格数由长度差唯一确定（口径钉死）
-- PvsNP.UniformStepFinal.PadEqRel / padEqRel_refl/symm/trans —— 两向垫片等价（真等价关系，propext）
-- PvsNP.UniformStepFinal.padEq_to_rel —— 方向版 ⇒ 两向版
-- PvsNP.UniformStepFinal.PadEq_run —— PadEq m 在整段 run 下保持（未垫左带全程不空；底层 run_pad）
-- PvsNP.UniformStepFinal.exitL_eq / exitL_pad / exitL_pad_length —— exitL (n+m) = exitL n ++ hz^m
-- PvsNP.UniformStepFinal.stepFetch_final_run —— 主定理：stepFetchTM 出口 vs 旧 stepHTM 出口 = PadEq m（读头/右带逐字，左带差 m 格深端空白）
-- PvsNP.UniformStepFinal.stepFetch_final_pad_tight —— 垫片格数 = |delBlk dcode g'| = dcode+g'+2（最紧）
-- PvsNP.UniformStepFinal.PadEq_reindex —— 按算出的格数换名
-- PvsNP.UniformStepFinal.stepHTM_accept_eq/reject_eq/halted_exit / stepFetch_halted_exit —— 两侧出口态都是停机态
-- PvsNP.UniformStepFinal.out3_landing_decomp / out3_landing_cells —— 共享 hz 格数守恒（缺口 2 = 读数口径，不是真缺一格）
-- PvsNP.UniformStepFinal.landing_eq_srcSeg / drop_out3_to_srcSeg —— 删格机出口逐字 = srcSeg q q' K ++ hz^(p₀+|delBlk|)
-- PvsNP.UniformStepFinal.demo_padEq / demo_padEq_not_three / demo_padEq_run / demo_exitL_pad —— decide 小例（含真跑 3 步）
-- PvsNP.MulU.mulU_run — 主定理（a=0 / b=0 / 一般三分，零 sorry）
-- PvsNP.MulU.finalize — 收尾相 S a b b → cfH 9 (hz^{a+b+1}) (hw^{a*b} ++ [hz])
-- PvsNP.MulU.finSteps_eq — finSteps a b = 2*a*b + 2*a + 2*b + 4
-- PvsNP.MulU.reset_step — 归零相 E (a-1) → S (k+1)（含机器修订 δ7 hy = (7,hy,left)）
-- PvsNP.MulU.mulU_run_{0,1,2,3}_{0,1,2,3} — 16 个 decide 真跑（含 a*b=0）
-- PvsNP.MulU.walkL_gen' / d8_first / rev_cons_map / rep_append_single / walkR_rep_map — 新零件
-- PvsNP.AddU.addU_run — 主定理：hw^p ++ hx :: hw^q ++ [hz] → hz :: L | hw^{p+q} ++ [hz]，2*(p+q)+3 步（线性）
-- PvsNP.AddU.addSteps — 2*(p+q) + 3
-- PvsNP.AddU.phaseA_p1 / phaseA_p0 / phaseB / phaseB0 — 四段分相（p≥1 / p=0 / 转身回程 s≥1 / s=0）
-- PvsNP.AddU.walkR_rep / walkL_hw / walkL_hz — 走路零件（左行「吃到接缝格」版）
-- PvsNP.AddU.addU_run_{0,1,2}_{0,1,2} — 9 个 decide 真跑（含 p=0 / q=0 边角）
-- PvsNP.HornerPoly.mulPhase_run — mulU.run (mulSteps a n) (roundIn a n L) = mulOut a n L
-- PvsNP.HornerPoly.addPhase_run — addU.run (addSteps (a*n) c) (addIn a n c L) = roundOut a n c L
-- PvsNP.HornerPoly.hornerRound_run — 一轮 acc := acc*n+c（搬运 htr 显式：tr.run K ... = addIn）
-- PvsNP.HornerPoly.hornerRound_run_of_cfg — 搬运给成配置等式 T = addIn a n c L 的版本
-- PvsNP.RoundMove.roundMove — 搬运机（c 参数化；start 9，accept 1，reject 2，blank hz）
-- PvsNP.RoundMove.rmδ / rmδ_snd_ne_reject — 转移表 + 永不输出 reject（2）
-- PvsNP.RoundMove.walkR_rep / walkL_hw / step_left_hz_nil — 走路零件（含 cfH … [] 首步版）
-- PvsNP.RoundMove.scan_phase / emit_run / approach_pos / approach_zero / back_hx_hz — 四相分相
-- PvsNP.RoundMove.roundMoveSteps — 2*(m+c)+4（线性）
-- PvsNP.RoundMove.roundMove_run — 主定理：cfH 9 (hz::P') (hw^m ++ [hz]) → cfH 0 (hz::P') (hw^m ++ hx :: hw^c ++ [hz])
-- PvsNP.RoundMove.roundMove_noHalt — 三个分相边界都不 halted + 定理 cfH_state / not_halted_cfH
-- PvsNP.RoundMove.roundMove_run_{0,1,2}_{0,1,2} — 9 个 decide 真跑
-- PvsNP.RoundMove.roundMove_mulOut — HornerPoly.mulOut a n L → HornerPoly.addIn a n c L（m = a*n, P' = hz^{a+n} ++ L）
-- PvsNP.RoundMove.hornerRound_full_run — 一轮 acc := acc*n+c，htr 变定理（D8 的前提被兑现）
-- PvsNP.TmplReemit.tmplReemit — n 模板重发机 = roundMove n（c 位换模板宽）
-- PvsNP.TmplReemit.tmplReemitSteps / tmplReemitSteps_eq — 2*(m+n)+4（线性）
-- PvsNP.TmplReemit.tmplReemit_run — 逐字：cfH 9 (hz::P') (hw^m ++ [hz]) → cfH 0 (hz::P') (hw^m ++ hx :: hw^n ++ [hz])
-- PvsNP.TmplReemit.tmplReemit_roundOut — 两轮转接：roundOut a n c L → roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)
-- PvsNP.TmplReemit.tmplReemit_run_{0_0,1_1,2_2} — 3 个 decide 真跑
-- PvsNP.HornerIter.iterStep / iterStepSteps — 一拍（mulU→roundMove→addU→tmplReemit）+ 名义步数
-- PvsNP.HornerIter.hornerIterStep_run — 前提只在入口形 roundIn
-- PvsNP.HornerIter.accK / hzPrefixK / runK / iterStepsK — K 轮累计接口（左带前缀参数化）
-- PvsNP.HornerIter.hzPrefixK_layer — 层拼接（k 轮前缀 + 首轮 hz 层 = k+1 轮前缀）
-- PvsNP.HornerIter.runK_run — K 轮闭式：roundIn a n L → roundIn (accK K a) n (hzPrefixK K a ++ L)
-- PvsNP.SimLoop.idTM — 出口哑机（start=accept=reject=0，从不跑）
-- PvsNP.SimLoop.simLoopTM — 主循环机 = HT.branchLoop idTM STEP HT.start（测试→继续/停→一步→跳回）
-- PvsNP.SimLoop.up — 抬进循环机（状态进 inl，带子三格原样）
-- PvsNP.SimLoop.exitCfg — 出口格局（状态 inr (inl 0) = 接受态）
-- PvsNP.SimLoop.simLoopTM_start/accept/reject/blank — 循环机四条状态常量
-- PvsNP.SimLoop.bl_not_halted_inl — branchLoop 的 inl 侧永不停机
-- PvsNP.SimLoop.bl_delta_inl/accept/reject — branchLoop 的 inl 侧 δ 三条
-- PvsNP.SimLoop.bl_step_inl — branchLoop 在 M 未停时与 M 单步同步
-- PvsNP.SimLoop.bl_step_accept — M 接受 → 交带 Nok.start（同带子）
-- PvsNP.SimLoop.bl_step_reject — M 拒绝 → 交带 Nno.start（同带子）
-- PvsNP.SimLoop.bl_run_inl — branchLoop 在 M 未停区间逐字跟走（整趟）
-- PvsNP.SimLoop.LoopSpec — 接口束（STEP/HT/ht/hs/b/entry + 8 条逐格前提）
-- PvsNP.SimLoop.LoopSpec.sim — 循环机本体
-- PvsNP.SimLoop.LoopSpec.unit — 一圈步数 = ht + 1 + hs + 1
-- PvsNP.SimLoop.LoopSpec.cost — 总步数闭式 = b * unit + (ht + 1)
-- PvsNP.SimLoop.LoopSpec.cost_eq — cost = b * (ht + 2 + hs) + (ht + 1)（ring）
-- PvsNP.SimLoop.LoopSpec.run_test — 测试段 ht 步停在 HT.reject（带子不动）
-- PvsNP.SimLoop.LoopSpec.run_handoff — 交接 1 步：HT.reject → inr (inr STEP.start)
-- PvsNP.SimLoop.LoopSpec.run_step — 仿真段 hs 步停在 inr (inr STEP.accept)，带子 = entry (i+1)
-- PvsNP.SimLoop.LoopSpec.run_iter — 整一圈 unit 步：entry i → entry (i+1)
-- PvsNP.SimLoop.LoopSpec.run_rounds — k 圈到 entry k（k ≤ b，induction）
-- PvsNP.SimLoop.LoopSpec.run — 主定理：run cost = exitCfg (entry b)，带子逐字 = 内层 b 步后
-- PvsNP.SimLoop.LoopSpec.inl_not_halted — inl 那一侧永不是停机态
-- PvsNP.SimLoop.LoopSpec.test_seg_noHalt — 测试段 j < ht 不停机
-- PvsNP.SimLoop.LoopSpec.test_end_noHalt — 测试结束那一格不停机
-- PvsNP.SimLoop.LoopSpec.handoff_end_noHalt — 交接后 inr (inr STEP.start) 不停机
-- PvsNP.SimLoop.LoopSpec.step_seg_noHalt — 仿真段 ht+1+j（j < hs）不停机
-- PvsNP.SimLoop.LoopSpec.step_end_noHalt — 仿真结束 inr (inr STEP.accept) 不停机
-- PvsNP.SimLoop.LoopSpec.run_iter_noHalt — 一整圈（j < unit）不停机
-- PvsNP.SimLoop.LoopSpec.noHalt_prefix — 前 k 圈（j < k*unit）不停机
-- PvsNP.SimLoop.LoopSpec.noHalt — 整趟 cost 步（j < cost）不停机
-- PvsNP.SimLoop.Toy.HT — 停机测试机（读头一格：x→accept，别的→reject，1 步）
-- PvsNP.SimLoop.Toy.STEP — 一步仿真机（o→写 o 右移，x→原地接受，1 步）
-- PvsNP.SimLoop.Toy.entry — 内层第 i 步后带子（i=0,1 头在 o；i=2 头在 x）
-- PvsNP.SimLoop.Toy.spec — LoopSpec 实例（b=2，每格 decide/rfl 真证）
-- PvsNP.BridgeFull.bridge_run — 逐字（入口 oneStepOut 带子 → 出口 oneStepIn 带子），步数 oneStepSteps+1+bridgeSteps；不需要 PadEq
-- PvsNP.BridgeFull.bridge_noHalt — bridge_run 第二分量；整趟不撞 bridgeTM 停机态
-- PvsNP.BridgeFull.bridge_hlink — LoopSpec.step_run/step_safe 形状；⚠ 参数族 vs 定机：真循环还需查表机把 (mn,kn) 从带子解出
-- PvsNP.BridgeFull.brP1..brP6 + *_run — 六段阶梯（A..F），全部 run ∧ nohalt
-- PvsNP.BridgeFull.stageE1 — 修：签名加 (hkn : kn+2≤W)；hta pe 改定向 congrArg（原 rw [← htape] 两边都重写）
-- PvsNP.BridgeFull.oneStepOut_right_eq_brIn — 入口带子逐字对账
-- PvsNP.BridgeFull.brOutRight_eq_oneStepIn — 出口带子逐字对账（A' = A ++ [(a,false)]）
-- PvsNP.BridgeDet.Qdet — 定机状态空间 = Qone ⊕ Qbr（闭，不含任何参数）
-- PvsNP.BridgeDet.bridgeDet — 定机 oneStep.seq bridge；bridgeDet_noParams : 定义里零参数
-- PvsNP.BridgeDet.bridgeDet_run — 整趟逐字（oneStepIn 带形 → 下一趟 oneStepIn 带形），步数 oneStepSteps+1+brT
-- PvsNP.BridgeDet.bridgeDet_safe — 全程不撞 bridgeDet.accept/reject（seq_round .2）
-- PvsNP.BridgeDet.decodeCell + decodeCell_rep/encCellW/encHeadW/first_cell/tSeg — 格值从带子读回（= v+1）
-- PvsNP.BridgeDet.readHdr_run — 查表机 navR：W+1 步从状态槽扫到格子区第一格（步数由带子定）
-- PvsNP.BridgeDet.next_hdr_m/a/k — 出口带子上解出来的 = 下一趟参数（参数由带子提供）
-- PvsNP.BridgeDet.invA_len — |Aof i| = |A₀| + i（迭代不变量 |A| = i 的加初值版）
-- PvsNP.BridgeDet.invA_run — 值界逐趟保持（p.2=false ∧ p.1+2≤W）
-- PvsNP.BridgeDet.invA_cells — 显式界 |encCellsW W (Aof i)| = W*(|A₀|+i)
-- PvsNP.BridgeDet.grow_pres / grow_len_nA — 一趟之内 hA / hAn 的传递
-- PvsNP.WriteBack.navL — 4 态符号驱动左行：0 跨 s / 1 走到槽首标记 x 停（无计数器，步数=|U|+3）
-- PvsNP.WriteBack.navL_run — (s::U)++x::s::L --|U|+3--> ⟨2, s::L, x, U.reverse ++ s::a::R⟩
-- PvsNP.WriteBack.navL_noHalt / writeBack_safe — 左行段 W+2 步内不撞 2/3
-- PvsNP.WriteBack.writeValue = StepCopy2.copyRun — 入口 x|w^pad|s|o^(k+1)|z（copyRun 的入口头写死为 x，正好等于 navL 落点）
-- PvsNP.WriteBack.writeBack_run — navL ▸ copyRun 逐字成立，步数 (W-1)+3+1+((k+1)*(2(W-1)+8)+(W-1)+2k+8)，固定 k 对 W 线性
-- PvsNP.AskDevice.Ctl — 检测机控制态 scan(扫左带找查询块尾) / pending(子机待跑，不动点)
-- PvsNP.AskDevice.detect — 包住内层 TM 的检测机：状态 Q⊕Ctl，带字母表 = 内层 Γ（不占额外格）
-- PvsNP.AskDevice.not_halted_scan / not_halted_pending — 两个控制态都不是停机态
-- PvsNP.AskDevice.step_pending / run_pending / pending_noHalt — pending 是一步不动点、n 步不动点、永不停机
-- PvsNP.AskDevice.step_inl — q≠ask 且未停机 ⇒ 与内层机同格同方向走一步（逐字）
-- PvsNP.AskDevice.run_mirror — 内层前 t 步不进 ask 不停机 ⇒ 检测机带子逐字相同（induction，generalizing c）
-- PvsNP.AskDevice.run_to_scan — 内层第 t 步进 ask ⇒ 检测机 t+1 步在 scan、带子逐字相同（用 TM.run_add）
-- PvsNP.AskDevice.scan_run — 左带全非空白、头非空白 ⇒ k+2 步停在 pending（∃ 右带，归纳 l）
-- PvsNP.AskDevice.askDetect_run — 主定理：t+1+(k+2) 步到 pending（∃ 右带）
-- PvsNP.AskDevice.SubAnswerSpec — 子机接口规格（∃ SpaceDecider 在 |z|^D+D 内判定 A），本棒不实现
-- PvsNP.AskDevice.Smoke.noAsk/oneAsk/twoAsk + 6 条 example — decide 小例
-- PvsNP.AskHang.Ctl — 挂接机控制态 scan / pending / sub qs / after（参数化在子机状态 Qs 上）
-- PvsNP.AskHang.hang — 检测（同 detect）→ pending 交接 1 步 → 子机 b 步 → 收尾 1 步到 after；带字母表 = Γ
-- PvsNP.AskHang.run_succ — run (n+1) = step ∘ run n（Seq.lean 未导入，本地重证）
-- PvsNP.AskHang.step_inl / run_mirror / run_to_scan / scan_run — F1 四条逐字搬运（δ 前半段同形）
-- PvsNP.AskHang.hang_pre_run — 同 askDetect_run：t+1+(k+2) 步到 ⟨pending, [], blank, r'⟩
-- PvsNP.AskHang.step_pending — 交接一步（stay，带子不动）
-- PvsNP.AskHang.step_sub — 子机没停 ⇒ 带子逐字按 S 走（需 M.blank = S.blank）
-- PvsNP.AskHang.step_finish / step_reject — sub accept / sub reject → after（各一步 stay）
-- PvsNP.AskHang.step_after — after 是不动点（留给第三段写回）
-- PvsNP.AskHang.run_sub — 子机 b 步（自己界内不撞 accept/reject）⇒ 带子 = 子机 b 步后的带子
-- PvsNP.AskHang.run_dispatch_sub — 1+j 步：pending → 子机 j 步后的状态（包 sub）
-- PvsNP.AskHang.hang_run — 主定理：t+1+(k+2)+(1+b+1) 步到 after，带子逐字 = 子机 b 步后的带子
-- PvsNP.AskHang.step_inr_inr / run_inr / hang_noHalt — 整段状态都在 Sum.inr ⇒ 不撞外层 accept/reject（不需子机界前提）
-- PvsNP.AskHang.Smoke.oneStep — 1 步接受子机（Fin 3）+ 4 条 decide example（3 步 pending→after / 7 步整段 / after 不动点 / 不 halt）

-- PvsNP.Whole2.cellW_len — if 形式格子长 = W（encCellW/encHeadW 分情况）
-- PvsNP.Whole2.cellW_tail_len — if 形式格子 tail 长 +1 = W
-- PvsNP.Whole2.hdrLeft_tail_length — hdrRight 头段长 = W-1
-- PvsNP.Whole2.cellW_cons — if 形式格子 = o :: tail（头符永远是 o）
-- PvsNP.Whole2.encCellsW_two — encCellsW 开头两格展开
-- PvsNP.Whole2.hdrRight_drop_twoW — ★ 2W 对齐：drop (2W) = 第二格 tail ++ 其余格子区（落在 tail 里，非整格开头）
-- PvsNP.Whole2.hdrRight_split_twoW — ★ E13 的 hsplit 是编码推论（Lg 长 2W，b::R = 第二格 tail ++ 其余）
-- PvsNP.Whole2.encCellW_zero_tail — encCellW W 0 的 tail = z :: w^(W-2)
-- PvsNP.Whole2.encCellsW_cell_headD — 桥入口侧（2W 之后）头符号恒为 o
-- PvsNP.Whole2.brInRight_eq — brInRight = reemitStr ++ 格子区 ++ …（前 2W 符号就是 reemitStr）
-- PvsNP.Whole2.hrest_false_q0 — ★ 证死：第二格 (0,false) 时 hrest 必假（数据侧 z vs 桥侧 o）
-- PvsNP.Whole2.relayR_entry_irrel — ★ 入口口径：前 2W 内容无关（relayR 无条件覆写），整趟只依赖 (b,R) 与 |Lg|
-- PvsNP.Whole2.whole2_run_data — ★ hsplit 消去，只剩具体对齐下的 hrest
-- PvsNP.Whole2.padHead — 垫片：head 格 tail ++ [o]（长 W）
-- PvsNP.Whole2.hdrRightP — 垫片后出口右文 = padHead ++ encCellsW W t（长 W + W|t|）
-- PvsNP.Whole2.padHead_length — |padHead| = W
-- PvsNP.Whole2.pad_align — ★ |padHead| + W + 1 = 2W+1（relayR 窗口与格边界对齐）
-- PvsNP.Whole2.hdrRightP_length — |hdrRightP| = W + W|t|
-- PvsNP.Whole2.hdrRightP_drop_twoW — ★ drop (2W) = encCellsW W (q::t2)（整格，不再落在 tail 里）
-- PvsNP.Whole2.hdrRightP_drop_headD — ★ 2W 后数据侧头 = o（E14 的 z 障碍消失）
-- PvsNP.Whole2.hdrRightP_split_twoW — ★ hsplit 垫片版：Lg 长 2W，b = o，b::R = encCellsW W (q::t2)
-- PvsNP.Whole2.hrest_padded_iff — ★ hrest 垫片版 ⇔ 纯格子表等式（reemitStr 可约掉）
-- PvsNP.Whole2.hrest_padded_of_cells — ★ hrest 可证版（数据即桥串时 rfl）
-- PvsNP.Whole2.run_from_hdr — ★ 整趟（一般出口右文 Hd）：入口 tail ++ s :: o :: Hd，终态/步数与 whole2_run 同
-- PvsNP.Whole2.whole2_run_aligned — ★ 垫片口径整趟：入口 o :: hdrRightP，hrest 退化为纯格子表等式
-- PvsNP.CrossSeam.embSym_inj — ΓL(Fin7) ↪ ΓH(Fin10)：z↦hz o↦1 s↦hx x↦4 w↦hw y↦5 t↦6
-- PvsNP.CrossSeam.eExit_shape — ★ E 侧整趟出口 = (eExitLeft, z, eExitRight)（= whole2_run_aligned，定义相等）
-- PvsNP.CrossSeam.dEntry_shape — roundIn a n L = cfH 0 L (dEntryRight a n)（rfl）
-- PvsNP.CrossSeam.crossSeam_gap — ★ 偏移 a = W-mb-2：E 侧 hz，D 侧 hx
-- PvsNP.CrossSeam.crossSeam_ne — ★ 两带不相等（hz ≠ hx）；差一块：E 的 z^{mb+3} vs D 的 hx :: hw^{mb+1} ++ [hz]（同长 mb+3）
-- PvsNP.CrossSeam.bridgeThenEval_run — ★ 条件式闭环：sh 把 c 带到 roundIn a n L' ⇒ 出口 cfH 9 (hz :: …) ∧ halted ∧ 步数 shSteps + arbSteps
-- PvsNP.CrossSeam.bridgeThenEval_run_seam — 具体版（c = seamIn）
-- PvsNP.SeamShift.seamSh — ΓH 上状态型 ℕ：0 起步/收工 · 1 右行压 hw · 2 块内写 hw · 3 修尾回 hz · 4 左行回块首；accept=reject=12（故状态 0 可当工作态，seamIn(状态0) 能直接喂）
-- PvsNP.SeamShift.seamSh_run — ★ 从 (0, L, hz, hw^n ++ (hz^{mb+3} ++ (hw :: r))) 起，n + 2mb + 9 步到 (0, hw^n ++ (hz :: L), hw, hx :: (hw^{mb+1} ++ (hz :: (hw :: r))))
-- PvsNP.SeamShift.run1 — 状态 1 起跑版（n + 2mb + 8 步）；代 n = W-mb-2 总步数 = W + mb + 7
-- PvsNP.SeamShift.walk1 / walk2 / back4 — 三个相位引理（右行压 hw / 块内写 hw / 左行回块首）
-- PvsNP.SeamShift.rep_cons / peel1 — replicate 与 ++ 形状小件（peel1 是 rfl）


/-! ### 2026-12-01 新增：单带解释器与代数化补丁的公理审计 -/

#print axioms PvsNP.TapeDecoder.readNat_by_fixed_machine
#print axioms PvsNP.TapeLayout.parse_layout
#print axioms PvsNP.TapeLayout.parse_some_layout
#print axioms PvsNP.TapeLayout.layout_injective
#print axioms PvsNP.TapeLayout.step_local
#print axioms PvsNP.TapeLayout.tapeFwd_length
#print axioms PvsNP.InterpStep.interpCtrl_indep
#print axioms PvsNP.InterpStep.stateCountOf_eq_four
#print axioms PvsNP.InterpStep.interpStep_read_exact
#print axioms PvsNP.InterpStep.interpStep_roundtrip
#print axioms PvsNP.InterpStep.layout_grow_one_step
#print axioms PvsNP.InterpStep.interpStep_read_no_early
#print axioms PvsNP.InterpStep.interpStep_roundtrip_no_early
#print axioms PvsNP.FixedStateBlock.stateBlock_length
#print axioms PvsNP.FixedStateBlock.setState_local
#print axioms PvsNP.FixedStateBlock.layoutFixed_length
#print axioms PvsNP.FixedStateBlock.carrySymbol_run
#print axioms PvsNP.FixedStateBlock.carrySymbol_space
#print axioms PvsNP.InterpFull.interpBudget_le
#print axioms PvsNP.InterpFull.interpBound_c_indep
#print axioms PvsNP.InterpFull.interpFullStep_space
#print axioms PvsNP.SymEncoding.bitsToTape_tapeToBits
#print axioms PvsNP.SymEncoding.carryBits_stateCount
#print axioms PvsNP.SymEncoding.shiftCtrl_card_four
#print axioms PvsNP.SymEncoding.carryBits_steps
#print axioms PvsNP.SymEncoding.cells_blowup
#print axioms PvsNP.asked_is_free
#print axioms PvsNP.asked_nonvac_not_free
#print axioms PvsNP.askedNonvac_holds
#print axioms PvsNP.parseFwd_tapeFwd
#print axioms PvsNP.asked_not_imply_askedNonvac_machine


/-! ### 2026-12-02 新增：N97–N104 六文件（StateMoveTM / WalkTM / InterpStepTM / SimStepBridge / InterpCost / CarryTradeoffSharp）

公理记号：P = `propext`，C = `Classical.choice`，Q = `Quot.sound`，∅ = 不依赖任何公理。
每条都在 `lake env lean` 下 `#print axioms` 实测（2026-12-02，HEAD 27925b0），原文见本段末尾。
六文件零 `sorry` / `admit` / 新 `axiom`；全部公理集 ⊆ {P, C, Q}。-/

-- PvsNP.StateMoveTM.moveM_right_run — 右移承重：4 步精确等式，`pre`/`suf`/`c` 任意、零前提（P）
-- PvsNP.StateMoveTM.moveM_left_run — 左移承重：4 步精确等式（P）
-- PvsNP.StateMoveTM.moveM_right_tape — 右移出口摊平 = `tapeFwd (moveRightCons cfg r1 rs)`（`cfg.right = r1::rs`）（P）
-- PvsNP.StateMoveTM.moveM_left_tape — 左移出口摊平 = `tapeFwd (moveLeftCons cfg pre d cfg.head)`（`cfg.left = pre++[d]`）（P）
-- PvsNP.StateMoveTM.moveM_right_noHalt / moveM_left_noHalt — 4 步内不进 accept/reject（P）
-- PvsNP.StateMoveTM.moveM_right_space / moveM_left_space — 出口与入口 `zLen` 相等（不涨格）（P,Q）
-- PvsNP.StateMoveTM.setStateM_step — 写一位、右移一格（前提 `s'.val = s.val + 1`）（P,Q）
-- PvsNP.StateMoveTM.setStateM_run — 步数恰 `width`：`⟨[], w, r⟩ → ⟨⟨width⟩, (stateBlock k').reverse, sep, rest⟩`（前提把入口拼成 `w::r`）（P,C,Q）
-- PvsNP.StateMoveTM.setStateM_tape — 出口摊平 = `layoutFixed width ⟨k', …⟩`（`stateBlock k` 换成 `stateBlock k'`）（P,C,Q）
-- PvsNP.StateMoveTM.setStateM_noHalt — `width` 步内不停机（P,C,Q）
-- PvsNP.StateMoveTM.setStateM_space — `width` 步后 `zLen` 不变（P,C,Q）

-- PvsNP.WalkTM.rewindM_walk — 一般起点版：`|P| = m`、`s+m+1 ≤ n` ⇒ 走 `m+1` 步到带首（P,Q）
-- PvsNP.WalkTM.rewindM_run — 承重：`|P|+1 = n` ⇒ `run n = ⟨accept, [], c, P.reverse ++ a::r⟩`（P,Q）
-- PvsNP.WalkTM.rewindM_noHalt — `n` 步内（不含第 n 步）不进停机态（P,Q）
-- PvsNP.WalkTM.rewindM_space — 入口/出口 `zLen` 相等（P,Q）
-- PvsNP.WalkTM.rewindM_run_ge — 步数下界：`< |P|+1` 步到不了（与 `rewindM_run` 夹成等号）（P,C,Q）
-- PvsNP.WalkTM.walkToMarkM_arrive — `|mid|+1` 步头落在 `mark`、状态 `go`（P）
-- PvsNP.WalkTM.walkToMarkM_run — `|mid|+2` 步停机、头在 `mark`（前提 `a ≠ mark`、`mid` 无 `mark`）（P）
-- PvsNP.WalkTM.walkToMarkM_noHalt — 整段不停机（P,C,Q）
-- PvsNP.WalkTM.walkToMarkM_space — `zLen` 不变（P,Q）
-- PvsNP.WalkTM.walkToMarkM_run_ge — 到标记的步数下界 `|mid|+1`（P,C,Q）
-- PvsNP.WalkTM.walkToMarkM_exit_moveM_entry — 出口左带 = `(已走过部分).reverse`，直接接 `moveM` 入口形状（P）
-- PvsNP.WalkTM.leftLen_run_lip — 通用 Lipschitz：每步头位置至多变一格（`t` 步界）（P,C,Q）

-- PvsNP.InterpStepTM.interpAll_run_gen — 链前段（toLeft 段）一般出口，`2|left|+8` 步（P,Q）
-- PvsNP.InterpStepTM.interpAll_gen_noHalt — 前段 `2|left|+8` 步内不停机（P,C,Q）
-- PvsNP.InterpStepTM.AB_run — 前段 ▸ `rewindM`：`+1+(L+w+2)` 步，出口逐字（P,C,Q）
-- PvsNP.InterpStepTM.ABC_run — 再 ▸ `setStateM`：步数再加 `1+width`（P,C,Q）
-- PvsNP.InterpStepTM.chain4_run — 四段（不含 moveM）精确 run（P,C,Q）
-- PvsNP.InterpStepTM.chain4_tape_stay — stay 支：出口摊平 = `layoutFixed width (c.simStep cfg)`（前提 hnh/hdir/hk'/haN）（P,C,Q）
-- PvsNP.InterpStepTM.chain5_run_right — 五段右移精确 run（出口状态 `Qmv.fin`，带子形状给出）（P,C,Q）
-- PvsNP.InterpStepTM.chain5_run_left — 五段左移精确 run（前提 `cfg.left = pre++[d]`）（P,C,Q）
-- PvsNP.InterpStepTM.chain5_noHalt_right / chain5_noHalt_left — 整链全程不停机（P,C,Q）
-- PvsNP.InterpStepTM.chain5_tape_right — 出口摊平 = `layoutFixed width (moveRightCons ⟨k', cfg.left, aNum, cfg.right⟩ r1 rs)`（P,C,Q）
-- PvsNP.InterpStepTM.chain5_tape_left — 出口摊平 = `layoutFixed width ⟨k', pre, d, aNum :: cfg.right⟩`（P,C,Q）
-- PvsNP.InterpStepTM.chain5_steps — 步数闭式 `4L + 2w + 20`（纯算术，不重数）（P,Q）
-- PvsNP.InterpStepTM.chain5_space_right — `zLen` 两端相等（不是 ≤）（P,C,Q）
-- PvsNP.InterpStepTM.simStep_right / simStep_stay — `simStep` 在 right/stay 两支的计算式（P）
-- PvsNP.InterpStepTM.simStep_right_matches_of_left_nil — `cfg.left = []` 时 `layoutFixed` 与 `moveRightCons` 对齐（P）

-- PvsNP.SimStepBridge.layoutFixed_left_inj — `layoutFixed` 左带部分注入（同 width/state/head/right）（P,Q）
-- PvsNP.SimStepBridge.simStep_mirror_right — 右移精确桥（镜像共轭）：`simStep (revLeftCfg cfg) = revLeftCfg (moveRightCons …)`，**零 hleft**（P）
-- PvsNP.SimStepBridge.simStep_mirror_left — 左移精确桥（镜像共轭），前提只有 `cfg.left = pre++[d]` + 判据（P）
-- PvsNP.SimStepBridge.simStep_mirror_left_blank — 左带空支的镜像桥（空白取 `c.blank % c.m`）（P）
-- PvsNP.SimStepBridge.simStep_right_bridge_iff — 直接形式两边等 **⟺** 左带每一格都等于写符号 `aNum`（P,Q）
-- PvsNP.SimStepBridge.simStep_left_bridge_iff — 同上（左移支，⟺ 每格 = `d`）（P,Q）
-- PvsNP.SimStepBridge.simStep_left_blank_bridge — 左带空支直接桥（`hleft` 本身即前提）（P）
-- PvsNP.SimStepBridge.chain5_tape_right_mirror — 五段链出口带子 = `layoutFixed width (revLeftCfg (c.simStep (revLeftCfg cfg)))`（右移）（P,C,Q）
-- PvsNP.SimStepBridge.chain5_tape_left_mirror — 同上（左移）（P,C,Q）

-- PvsNP.InterpCost.stepCost_eq_chain5 — `stepCost L w` 逐字等于 `chain5_steps` 右端（不重新数）（P,Q）
-- PvsNP.InterpCost.stepCost_le_linear — 单步 ≤ `26·(L+w+1)`（一次多项式）（P,Q）
-- PvsNP.InterpCost.chain5_run_right_cost — 右移一步 **恰** `stepCost L w` 步（等式，把上游步数换名）（P,C,Q）
-- PvsNP.InterpCost.chain5_run_left_cost — 左移一步也恰 `stepCost L w` 步（P,C,Q）
-- PvsNP.InterpCost.runCost_succ — 实际账本一步递推（∅）
-- PvsNP.InterpCost.runCost_eq_sum — `runCost = Σ stepCost`（P,C,Q）
-- PvsNP.InterpCost.runCost_le_budget — 实际账本 ≤ 上界账本（取 `L₀ = cfg.left.length`，无附加前提）（P,C,Q）
-- PvsNP.InterpCost.totalBudget_closed — 精确闭式 `t·stepCost L₀ w + 2·t·(t−1)`（P,C,Q）
-- PvsNP.InterpCost.totalBudget_le_quadratic — ≤ `t·stepCost L₀ w + 2t²`（P,C,Q）
-- PvsNP.InterpCost.totalBudget_poly — 条件版：`L₀,w ≤ n+1` 且 `t ≤ (n+1)^a`（`a ≥ 1`）⇒ ≤ `28·(n+1)^{2a}`（`D = 2a`）（P,C,Q）
-- PvsNP.InterpCost.totalBudget_poly_quadratic — `t ≤ (n+1)²` ⇒ `D = 4`（P,C,Q）
-- PvsNP.InterpCost.no_unconditional_polynomial — `∀ D, ∃ n t, t = 2^n ∧ (n+1)^D < totalBudget t n n`（「总时间多项式」是假的）（P,C,Q）
-- PvsNP.InterpCost.cost_dichotomy — 四件合取：单步多项式 ∧ 二次总账 ∧ 无统一多项式反例 ∧ 条件多项式（P,C,Q）
-- PvsNP.InterpCost.zLen_entry_eq — 带长 = `cellsUsed + width + 2`（P,Q）
-- PvsNP.InterpCost.chain5_space_right_abs — 右移出口 `zLen = cellsUsed + width + 2`（绝对式，非增量）（P,C,Q）
-- PvsNP.InterpCost.chain5_space_left — 左移支同一等式（P,C,Q）
-- PvsNP.InterpCost.zLen_iterate — 每步 `zLen` 不变 ⇒ `t` 步不变（∅）

-- PvsNP.CarryTradeoffSharp.carryMF_scan_to_mark — A 栏 scan 段 `L` 步到 `mark`（照 `scan_to_mark` 重证）（P）
-- PvsNP.CarryTradeoffSharp.A_halted — A 在 `L+3` 步停机（`run` 语句，非 `def`）（P）
-- PvsNP.CarryTradeoffSharp.A_noHalt — `t < L+3` 不停机（精确停机时刻的另一半）（P,Q）
-- PvsNP.CarryTradeoffSharp.B_halted — B（`shiftM`）在 `n+3` 步停机（P）
-- PvsNP.CarryTradeoffSharp.B_noHalt — `t < n+1` 不停机（B 的停机下界）（P,C,Q）
-- PvsNP.CarryTradeoffSharp.blockWidth_spec — `blockWidth m ≤ w ↔ m < 2^w`（最小宽度刻画）（P,C,Q）
-- PvsNP.CarryTradeoffSharp.blockWidth_four — `blockWidth 4 = 3`（不是 `⌈log₂4⌉ = 2`）（∅）
-- PvsNP.CarryTradeoffSharp.tradeoff_states — A 状态 `2m+1`、B 状态 `4`、`4 < 2m+1`（`m ≥ 2`）（P,C,Q）
-- PvsNP.CarryTradeoffSharp.tradeoff_steps — A 恰 `L+3` 停 ∧ B 在 `t < L·s` 不停 ∧ `L+3 ≤ L·s`（同一条定理、同一组 (m,L)）（P,C,Q）
-- PvsNP.CarryTradeoffSharp.no_constant_exchange — `∀ C, ∃ m L, C·(L+3) < L·s`（且 A 状态严格多于 B）：交换比无常数界（P,C,Q）
-- PvsNP.CarryTradeoffSharp.concrete_two_three — `m=2, L=3` 具体数（5/4 状态，6 步 vs [6,8]）（P,C,Q）
-- PvsNP.CarryTradeoffSharp.concrete_five_ten — `m=5, L=10` 具体数（11/4 状态，13 步 vs [30,32]）（P,C,Q）

/- 以上各条的 `#print axioms` 实测（与上面括号里的公理集一致）： -/
#print axioms PvsNP.StateMoveTM.moveM_right_run
#print axioms PvsNP.StateMoveTM.moveM_left_run
#print axioms PvsNP.StateMoveTM.moveM_right_tape
#print axioms PvsNP.StateMoveTM.moveM_left_tape
#print axioms PvsNP.StateMoveTM.moveM_right_noHalt
#print axioms PvsNP.StateMoveTM.moveM_left_noHalt
#print axioms PvsNP.StateMoveTM.moveM_right_space
#print axioms PvsNP.StateMoveTM.moveM_left_space
#print axioms PvsNP.StateMoveTM.setStateM_step
#print axioms PvsNP.StateMoveTM.setStateM_run
#print axioms PvsNP.StateMoveTM.setStateM_tape
#print axioms PvsNP.StateMoveTM.setStateM_noHalt
#print axioms PvsNP.StateMoveTM.setStateM_space
#print axioms PvsNP.WalkTM.rewindM_walk
#print axioms PvsNP.WalkTM.rewindM_run
#print axioms PvsNP.WalkTM.rewindM_noHalt
#print axioms PvsNP.WalkTM.rewindM_space
#print axioms PvsNP.WalkTM.rewindM_run_ge
#print axioms PvsNP.WalkTM.walkToMarkM_arrive
#print axioms PvsNP.WalkTM.walkToMarkM_run
#print axioms PvsNP.WalkTM.walkToMarkM_noHalt
#print axioms PvsNP.WalkTM.walkToMarkM_space
#print axioms PvsNP.WalkTM.walkToMarkM_run_ge
#print axioms PvsNP.WalkTM.walkToMarkM_exit_moveM_entry
#print axioms PvsNP.WalkTM.leftLen_run_lip
#print axioms PvsNP.InterpStepTM.interpAll_run_gen
#print axioms PvsNP.InterpStepTM.interpAll_gen_noHalt
#print axioms PvsNP.InterpStepTM.AB_run
#print axioms PvsNP.InterpStepTM.ABC_run
#print axioms PvsNP.InterpStepTM.chain4_run
#print axioms PvsNP.InterpStepTM.chain4_tape_stay
#print axioms PvsNP.InterpStepTM.chain5_run_right
#print axioms PvsNP.InterpStepTM.chain5_run_left
#print axioms PvsNP.InterpStepTM.chain5_noHalt_right
#print axioms PvsNP.InterpStepTM.chain5_noHalt_left
#print axioms PvsNP.InterpStepTM.chain5_tape_right
#print axioms PvsNP.InterpStepTM.chain5_tape_left
#print axioms PvsNP.InterpStepTM.chain5_steps
#print axioms PvsNP.InterpStepTM.chain5_space_right
#print axioms PvsNP.InterpStepTM.simStep_right
#print axioms PvsNP.InterpStepTM.simStep_stay
#print axioms PvsNP.InterpStepTM.simStep_right_matches_of_left_nil
#print axioms PvsNP.SimStepBridge.layoutFixed_left_inj
#print axioms PvsNP.SimStepBridge.simStep_mirror_right
#print axioms PvsNP.SimStepBridge.simStep_mirror_left
#print axioms PvsNP.SimStepBridge.simStep_mirror_left_blank
#print axioms PvsNP.SimStepBridge.simStep_right_bridge_iff
#print axioms PvsNP.SimStepBridge.simStep_left_bridge_iff
#print axioms PvsNP.SimStepBridge.simStep_left_blank_bridge
#print axioms PvsNP.SimStepBridge.chain5_tape_right_mirror
#print axioms PvsNP.SimStepBridge.chain5_tape_left_mirror
#print axioms PvsNP.InterpCost.stepCost_eq_chain5
#print axioms PvsNP.InterpCost.stepCost_le_linear
#print axioms PvsNP.InterpCost.chain5_run_right_cost
#print axioms PvsNP.InterpCost.chain5_run_left_cost
#print axioms PvsNP.InterpCost.runCost_succ
#print axioms PvsNP.InterpCost.runCost_eq_sum
#print axioms PvsNP.InterpCost.runCost_le_budget
#print axioms PvsNP.InterpCost.totalBudget_closed
#print axioms PvsNP.InterpCost.totalBudget_le_quadratic
#print axioms PvsNP.InterpCost.totalBudget_poly
#print axioms PvsNP.InterpCost.totalBudget_poly_quadratic
#print axioms PvsNP.InterpCost.no_unconditional_polynomial
#print axioms PvsNP.InterpCost.cost_dichotomy
#print axioms PvsNP.InterpCost.zLen_entry_eq
#print axioms PvsNP.InterpCost.chain5_space_right_abs
#print axioms PvsNP.InterpCost.chain5_space_left
#print axioms PvsNP.InterpCost.zLen_iterate
#print axioms PvsNP.CarryTradeoffSharp.carryMF_scan_to_mark
#print axioms PvsNP.CarryTradeoffSharp.A_halted
#print axioms PvsNP.CarryTradeoffSharp.A_noHalt
#print axioms PvsNP.CarryTradeoffSharp.B_halted
#print axioms PvsNP.CarryTradeoffSharp.B_noHalt
#print axioms PvsNP.CarryTradeoffSharp.blockWidth_spec
#print axioms PvsNP.CarryTradeoffSharp.blockWidth_four
#print axioms PvsNP.CarryTradeoffSharp.tradeoff_states
#print axioms PvsNP.CarryTradeoffSharp.tradeoff_steps
#print axioms PvsNP.CarryTradeoffSharp.no_constant_exchange
#print axioms PvsNP.CarryTradeoffSharp.concrete_two_three
#print axioms PvsNP.CarryTradeoffSharp.concrete_five_ten

/-! ### 2026-12-02 一致性抽查（N108，只读核对，未改任何他人文件）

抽查 10 条主定理的 docstring 与实际强度：
1. `moveM_right_run` — 一致（「pre/suf/c 任意、无附加前提」与零前提等式逐字相符）。
2. `setStateM_run` — 一致（docstring 明写入口前提 `(stateBlock k ++ [sep]) ++ rest = w::r`）。
3. `rewindM_run` — 一致（`|P|+1 = n` 与 `hlen` 相同，出口 `⟨n⟩` 即 accept）。
4. `walkToMarkM_run` — **前提披露不全**：docstring 只提「|mid|+2 步、停机、头在 mark」，§0 又说「前提只是 mid 里没有 mark」；实际还有 `ha : a ≠ mark`（头格本身不能是 mark）。定理本身没问题，是注释少了前提。
5. `chain5_steps` — 一致（纯算术闭式）。
6. `chain5_tape_right` — 一致（RHS 与 `layoutFixed width (moveRightCons ⟨k',…⟩ r1 rs)` 逐字相同；`ha'`/`hBS` 是必要前提）。
7. `simStep_right_bridge_iff` — 一致（「⟺ 左带每格 = aNum」正是语句，反例 §6b 机检）。
8. `stepCost_eq_chain5` — 一致（证明即 `rw [chain5_steps]; simp [stepCost]`，确未重数）。
9. `totalBudget_poly` — 一致（`a ≥ 1`、`L₀,w ≤ n+1`、`t ≤ (n+1)^a`、结论 `28·(n+1)^{2a}` 与 docstring 逐项相同）。
10. `no_constant_exchange` — 一致（`∀ C ∃ m L, C·(L+3) < L·s` 且 `4 < |CarryCtrlF m|`，与「交换比无常数界」相符）。

额外两处（不在 10 条内，顺带记）：
- `PvsNP/InterpStepTM.lean` 模块头：「`right`/`left` 只在 `cfg.left` 为空/单元时与 `simStep` 的左字段顺序重合」——已被 N102 的 `simStep_right_bridge_iff` 推翻（充要条件是「左带每格都等于写符号」，`[aNum, aNum]` 也行）。**陈旧断言，建议该文件所属线改头注释**。
- `PvsNP/InterpCost.lean` `runCost_le_budget` docstring：「只要每拍开始时的左带长度 ≤ L₀ + i」——定理实际无条件（取 `L₀ = cfg.left.length`），docstring 把结论说弱了。**措辞不精确，非强度夸大**。

另：`tools/check_docs.py` 报 `PvsNP/InterpCost.lean` 里的 `` `L_i` ``（第 143/160 行注释，数学记法、无此声明）。按「只准改 Audit.lean」的约束本线未动该文件；修法是改写注释（如 `L₀ + i`），不是加白名单。
-/

/-! ### 2026-12-02 · L4 全库复核：D13 真空真 / 修复件 / 机器链四件 的公理登记

登记口径：只登记已存在定理，不改任何被登记文件。
- `SecureDagUnsat`（D13）：旧 `SecureAgainstSmallDag` 前提不可满足（真空真之源）；
- `NaturalRepair`：(S) 分布化口径的可满足修复 + 消费小 DAG 判定器的推论；
- `TableDeckTM`：表段消费机（`item3` 恰好三项 / 支撑态转移）；
- `NondetTM`：`NAccepts ⟺ 存在长度 ≤ t 的游走到接受格局`。 -/
#print axioms PvsNP.Natural.large_secure_witness_false
#print axioms PvsNP.Natural.secureAgainstSmallDag_all_univ
#print axioms PvsNP.Natural.repair_satisfiable
#print axioms PvsNP.Natural.indistSmallDag_implies_nearly_all
#print axioms PvsNP.TableDeck.tblTM_support
#print axioms PvsNP.TableDeck.item3
#print axioms PvsNP.NTM.naccepts_iff_reachable
