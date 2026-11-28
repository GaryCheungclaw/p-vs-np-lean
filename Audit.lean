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
#print axioms exists_slice_space_decider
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
