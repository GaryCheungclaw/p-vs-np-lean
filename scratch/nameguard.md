# T32 · 关键定理名漂移检查报告

- 仓库：`projects/frontier/p-vs-np-lean`（`frontier/p-vs-np-lean`）
- 校验文件：`PvsNP/NameGuard.lean`（零证明 / 零 sorry，只有 `#check` + `#print axioms`）
- 验证命令：`lake env lean PvsNP/NameGuard.lean > /tmp/t32.log 2>&1; echo EXIT=$?`
- 结果：**EXIT=0**（0 error / 0 warning，只有 mathlib 本地改动的提示）

清单 37 条：**T34 已全部 `#check` 通过（37/37）**；真缺失 0 条。

> T34（2026-11-29）：补齐 6 个缺 olean 的模块后，原「待 olean」的 9 条已挪进 `NameGuard.lean` 的 `#check` 段，`lake env lean PvsNP/NameGuard.lean` **EXIT=0、0 error、37 条 `#print axioms` 全出、无 `sorryAx`**。

## 一、存在（`#check` + `#print axioms` 全过，28 条）

| # | 线 | 全限定名 | 公理 |
|---|---|---|---|
| 1 | D | `PvsNP.SingleFull4.singleTM4_run` | propext, Classical.choice, Quot.sound |
| 2 | D | `PvsNP.SingleFull5.singleTM5_flip` | propext, Classical.choice, Quot.sound |
| 3 | D | `PvsNP.IterPhysical.iterStep_physical` | propext, Classical.choice, Quot.sound |
| 4 | D | `PvsNP.IterPhysical.iterStepsFK_physical` | propext, Classical.choice, Quot.sound |
| 5 | D | `PvsNP.InitBridgeWire.wholeRun_physical` | propext, Classical.choice, Quot.sound |
| 6 | D | `PvsNP.MulStepsMono.iterStepsKP_closed_form'` | propext, Classical.choice, Quot.sound |
| 7 | D | `PvsNP.SingleClosed.iterStep_single'` | propext, Classical.choice, Quot.sound |
| 8 | D | `PvsNP.IterSingle.iterStepsSingle_run` | propext, Classical.choice, Quot.sound |
| 9 | D | `PvsNP.IterSingle.iterStepsSingle_eq` | propext, Quot.sound |
| 10 | D | `PvsNP.CrossMove.ferry_run` | propext |
| 11 | E | `PvsNP.PadCountMulU.seamThenEval_count_run` | propext, Classical.choice, Quot.sound |
| 12 | E | `PvsNP.MulUCnt.mulU_cnt` | propext, Classical.choice, Quot.sound |
| 13 | E | `PvsNP.HrestProof.Eiter_closed` | propext, Classical.choice, Quot.sound |
| 14 | E | `PvsNP.SeamBridge2.bridgeThenEval_run''''` | propext, Classical.choice, Quot.sound |
| 15 | T | `PvsNP.ChainWire.chain_run` | propext, Classical.choice, Quot.sound |
| 16 | T | `PvsNP.ZoneCtl2.zone_contract2` | propext, Classical.choice, Quot.sound |
| 17 | T | `PvsNP.HSemAssembly.hsem_of_device` | propext, Classical.choice, Quot.sound |
| 18 | T | `PvsNP.FinalStatement.hsem_conditional` | propext, Classical.choice, Quot.sound |
| 19 | T | `PvsNP.DevLayer.deviceLayer_param` | propext, Classical.choice, Quot.sound |
| 20 | T | `PvsNP.DevFourN.DevInstN.hsem_inst'` | propext, Classical.choice, Quot.sound |
| 21 | T | `PvsNP.DevFourN.three_run` | propext, Quot.sound |
| 22 | T | `PvsNP.DevThree4.three_run_from_init` | propext, Classical.choice, Quot.sound |
| 23 | T | `PvsNP.SelfRefEnum.hsem_of_encoding` | propext, Classical.choice, Quot.sound |
| 24 | T | `PvsNP.SelfRefSem.hsem_not_implied` | propext, Classical.choice, Quot.sound |
| 25 | T | `PvsNP.SelfRefSem.no_single_D_suffices` | propext, Classical.choice, Quot.sound |
| 26 | T | `PvsNP.PrefixGap.flipAccept_needs_prefix_gap` | propext, Classical.choice, Quot.sound |
| 27 | T | `PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed` | propext, Classical.choice, Quot.sound |
| 28 | T | `PvsNP.UniversalSim.complementDeciderInit_all` | propext, Classical.choice, Quot.sound |

> 无 `sorryAx`（干净）。最弱的两条：`ferry_run` 只要 `propext`；`iterStepsSingle_eq`、`three_run` 只要 `propext + Quot.sound`（无 `Classical.choice`）。

## 二、缺失（0 条）

无。清单里 37 个名字在仓库里**全部能找到声明**，没有改名 / 没有丢失。

## 三、T34 已补 olean（原 9 条「待 olean」→ 已 `#check`，9/9 通过）

用 `lake env lean -o .lake/build/lib/lean/PvsNP/<Name>.olean` 逐个补 olean（未 `lake build`、未 `gate.sh`），全绿；随后取消 `NameGuard.lean` 里这 9 条的注释。

| # | 线 | 全限定名 | 源码位置 |
|---|---|---|---|
| 1 | D | `PvsNP.CoefAssemble.coefRun_run` | `PvsNP/CoefAssemble.lean` |
| 2 | D | `PvsNP.CoefAssemble.coefRun_halted` | `PvsNP/CoefAssemble.lean` |
| 3 | D | `PvsNP.Whole2Bridge.whole2_then_bridge_run` | `PvsNP/Whole2Bridge.lean` |
| 4 | E | `PvsNP.WalkTail.seamThenEval_blank_run` | `PvsNP/WalkTail.lean` |
| 5 | E | `PvsNP.CntFullFinal.seamThenEval_count_final` | `PvsNP/CntFullFinal.lean` |
| 6 | E | `PvsNP.CntFullFinal.cntFull_final` | `PvsNP/CntFullFinal.lean` |
| 7 | T | `PvsNP.DevThreePack.three_run_accept` | `PvsNP/ThreePack.lean` |
| 8 | T | `PvsNP.InitToHome.bridge_iff_residual` | `PvsNP/InitToHome.lean` |
| 9 | T | `PvsNP.InitToHome.strictness_jWalk` | `PvsNP/InitToHome.lean` |

### 补 olean 记录（T34）

| 模块 | EXIT | 耗时 | 备注 |
|---|---|---|---|
| `CoefAssemble` | 0 | 9s | D 线 2 条 |
| `Whole2Bridge` | 0 | 11s | D 线 1 条 |
| `WalkTail` | 0 | 10s | E 线 1 条 |
| `CntFullFinal` | 0 | 13s | E 线 2 条 |
| `ThreePack` | 0 | 11s | T 线 1 条（ns=`PvsNP.DevThreePack`）|
| `InitToHome` | 0 | 9s | T 线 2 条 |
| `NameGuard`（复核）| 0 | 9s | 37 条 `#check` + `#print axioms` 全过、0 `sorryAx` |

红：无（6 模块全 EXIT=0）。

## 四、顺带值得记的坑

- 名字**不全在 `PvsNP` 根下**，多数在子命名空间，且子命名空间名≠文件名：
  - `ZoneControl2.lean` → `PvsNP.ZoneCtl2`
  - `FourNoHalt.lean` → `PvsNP.DevFourN`（`hsem_inst'` 更在 `PvsNP.DevFourN.DevInstN`）
  - `ThreeSemantic.lean` → 文件里 5 个 namespace，`three_run_from_init` 在 `PvsNP.DevThree4`
  - `ThreePack.lean` → `PvsNP.DevThreePack`
  - `DeviceLayerInst.lean` → 文件里 6 个 namespace，`deviceLayer_param` 在 `PvsNP.DevLayer`
  - `SyncLemma.lean` 的 `Flip` 只是 `section`，不是 namespace ⇒ 名字是 `PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed`
- 引用时**务必写全限定名**，只写裸名 + `open` 很容易踩空。
