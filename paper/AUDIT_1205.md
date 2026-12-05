# 全库完整性审计 v2 — 编译失败清单

> **结论（2026-12-05）**：commit `1e64c38` 下逐文件类型检查 `lake env lean` —— **1586 / 1586 通过，0 失败**；`PvsNP/ReadsWithinTheorem.lean` 因单文件内存炸弹永久跳过（共 1 个）。口径是**逐文件**检查，不是全库 `lake build`。

**生成时间**：2026-12-05 15:16:38  |  **commit**：`1e64c38`（工作树 6 项未提交）

**脚本**：`scripts/audit_all.sh`（可复用；本报告由它生成）

---

## 一、口径

- 每个 `.lean` 单独 `lake env lean <file>`，2 路并行，单文件硬超时 120s，超时 `killpg` 连带杀 `lake`+`lean`
- 复用现成 `.lake` olean，**不跑 `lake build`**；不修改任何 `.lean` 源文件
- **永久跳过**：`PvsNP/ReadsWithinTheorem.lean`（单文件峰值 9.9GB，内存炸弹）
- 归因**三项分开计数**：`blocked`（只报 olean 缺失，根本没真正编译）/ `self`（无 olean 缺失、真实自身错误）/ `mixed`（两者都有）

## 二、总数

| 指标 | 数量 |
|---|---|
| 清单总文件数 | 1587 |
| 已审计 | 1586 |
| **通过 (rc=0)** | **1586** |
| **失败 (rc≠0)** | **0** |
| ├ 自身报错 `self` | **0** |
| ├ 被依赖 olean 遮挡 `blocked` | 0 |
| ├ 混合 `mixed` | 0 |
| └ 超时 (120s) | 0 |
| 人工跳过 | 1 |
| 未审 | 0 |

## 三、⚠️ 内存炸弹（峰值 RSS > 3GB）

| 文件 | 峰值 RSS |
|---|---|
| `PvsNP/Width3Capacity12Witness.lean` | 5.5 GB |
| `PvsNP/SpaceBound.lean` | 5.4 GB |
| `PvsNP/THRCircuit.lean` | 4.8 GB |
| `PvsNP/Width3Capacity9Face.lean` | 4.7 GB |
| `PvsNP/Width3Capacity11Witness.lean` | 4.4 GB |
| `PvsNP/Width3Capacity13Face.lean` | 4.0 GB |
| `PvsNP/Width3Capacity12Face.lean` | 3.8 GB |
| `PvsNP/SimInit.lean` | 3.8 GB |
| `PvsNP/BandAnyWidth.lean` | 3.7 GB |
| `PvsNP/Q24LapEntryFromC.lean` | 3.6 GB |
| `PvsNP/Width3Capacity10Witness.lean` | 3.5 GB |
| `PvsNP/Depth3N4.lean` | 3.5 GB |
| `PvsNP/SavitchBaseFill.lean` | 3.4 GB |
| `PvsNP/BlockWrapMachine.lean` | 3.4 GB |
| `PvsNP/SavitchBandShort.lean` | 3.3 GB |
| `PvsNP/CoverageWitness.lean` | 3.3 GB |
| `PvsNP/BandW5.lean` | 3.3 GB |
| `PvsNP/ExactBlockOdo.lean` | 3.3 GB |
| `PvsNP/Width3Capacity11Face.lean` | 3.3 GB |
| `PvsNP/Width3Capacity8Face.lean` | 3.3 GB |
| `PvsNP/SavitchSimR24Phase.lean` | 3.2 GB |
| `PvsNP/BridgeClosed.lean` | 3.2 GB |
| `PvsNP/SavitchScanEntrySeam.lean` | 3.2 GB |
| `PvsNP/BandSuffices.lean` | 3.2 GB |
| `PvsNP/Width3Capacity7.lean` | 3.2 GB |
| `PvsNP/SavitchCombined.lean` | 3.2 GB |
| `PvsNP/SavitchRewriteSeg.lean` | 3.1 GB |
| `PvsNP/SliceFamilyFrontSteps.lean` | 3.1 GB |
| `PvsNP/SavitchSimR24.lean` | 3.1 GB |
| `PvsNP/BridgeAssembly.lean` | 3.1 GB |
| `PvsNP/Width3Capacity9Witness.lean` | 3.1 GB |
| `PvsNP/SavitchBlockReset.lean` | 3.1 GB |
| `PvsNP/MCSP.lean` | 3.1 GB |
| `PvsNP/Q24NormEntry.lean` | 3.1 GB |
| `Audit.lean` | 3.1 GB |
| `PvsNP/BandAnyC.lean` | 3.1 GB |
| `PvsNP/SliceFamilyMv.lean` | 3.1 GB |
| `PvsNP/Width3Capacity10Face.lean` | 3.1 GB |
| `PvsNP/ReadSetBound.lean` | 3.1 GB |
| `PvsNP/SliceFamilyCT.lean` | 3.0 GB |
| `PvsNP/SavitchLapLedgerWB.lean` | 3.0 GB |
| `PvsNP/RoundDynRun.lean` | 3.0 GB |
| `PvsNP/SavitchRewind.lean` | 3.0 GB |
| `PvsNP/BlockReadAlt.lean` | 3.0 GB |
| `PvsNP/SavitchLapPredict.lean` | 3.0 GB |
| `PvsNP/SavitchLapEndLoop.lean` | 3.0 GB |
| `PvsNP/NoHaltExtra.lean` | 3.0 GB |
| `PvsNP/SingleFix.lean` | 3.0 GB |
| `PvsNP/PolyGrowth.lean` | 3.0 GB |
| `PvsNP/SavitchPadAll.lean` | 3.0 GB |
| `PvsNP/SavitchDepthEntrySeam.lean` | 3.0 GB |
| `PvsNP/SavitchBlockCapacity.lean` | 3.0 GB |
| `PvsNP/SavitchHaltReach.lean` | 3.0 GB |
| `PvsNP/MulOnTapeH.lean` | 3.0 GB |
| `PvsNP/ShiftTMRun.lean` | 3.0 GB |
| `PvsNP/StepHSafe.lean` | 3.0 GB |
| `PvsNP/SavitchScratchPad.lean` | 3.0 GB |
| `PvsNP/BandPrecondition.lean` | 3.0 GB |
| `PvsNP/SavitchLapEndToEnd.lean` | 3.0 GB |
| `PvsNP/SymRecodeNoEarlyHalt.lean` | 3.0 GB |
| `PvsNP/Width3Capacity5Moments.lean` | 3.0 GB |
| `PvsNP/SavitchAcceptEntry.lean` | 3.0 GB |
| `PvsNP/UniversalEngineGuards.lean` | 3.0 GB |
| `PvsNP.lean` | 3.0 GB |
| `PvsNP/MulVarStationWire.lean` | 3.0 GB |
| `PvsNP/SliceFamilyH.lean` | 3.0 GB |
| `PvsNP/Width3Capacity8Witness.lean` | 3.0 GB |
| `PvsNP/SavitchDeltaReconcile.lean` | 3.0 GB |
| `PvsNP/HeadStayBound.lean` | 3.0 GB |
| `PvsNP/SavitchLedgerGeneral.lean` | 3.0 GB |
| `PvsNP/UniformStep.lean` | 3.0 GB |
| `PvsNP/E48LongRunWitness.lean` | 3.0 GB |
| `PvsNP/MulUCnt.lean` | 3.0 GB |
| `PvsNP/EvalPolyFin.lean` | 3.0 GB |
| `PvsNP/MvFrontCompactEnd.lean` | 3.0 GB |
| `PvsNP/PadGrow.lean` | 3.0 GB |
| `PvsNP/UniversalFinS4.lean` | 3.0 GB |
| `PvsNP/PrepClose.lean` | 3.0 GB |
| `PvsNP/MvFrontCompactEndRun.lean` | 3.0 GB |
| `PvsNP/StepOneStep.lean` | 3.0 GB |
| `PvsNP/MvFrontEncTwoPass.lean` | 3.0 GB |
| `PvsNP/MvFrontCompact.lean` | 3.0 GB |
| `PvsNP/MvFrontCompactDriver.lean` | 3.0 GB |
| `PvsNP/StepDynRun.lean` | 3.0 GB |
| `PvsNP/UniversalDelta.lean` | 3.0 GB |
| `PvsNP/ReadSymbolTM.lean` | 3.0 GB |
| `PvsNP/PadInput.lean` | 3.0 GB |
| `PvsNP/ChkStateH.lean` | 2.9 GB |
| `PvsNP/T9Loop11.lean` | 2.9 GB |
| `PvsNP/MvFrontCompactDriverRun.lean` | 2.9 GB |
| `PvsNP/MvFrontEncStack.lean` | 2.9 GB |
| `PvsNP/UniversalEngineFrameGen.lean` | 2.9 GB |
| `PvsNP/LayRunMain.lean` | 2.9 GB |
| `PvsNP/RoundRegionReset.lean` | 2.9 GB |
| `PvsNP/LayRunClosed.lean` | 2.9 GB |
| `PvsNP/SimIterate.lean` | 2.9 GB |
| `PvsNP/MvFrontCompactRun.lean` | 2.9 GB |
| `PvsNP/Q24Extra22.lean` | 2.9 GB |
| `PvsNP/SliceFamilyChain0.lean` | 2.9 GB |
| `PvsNP/InterpBCompact8Fix.lean` | 2.9 GB |
| `PvsNP/Reemit2H.lean` | 2.9 GB |
| `PvsNP/SliceFamilyMvWiring.lean` | 2.9 GB |
| `PvsNP/InterpBCompact8.lean` | 2.9 GB |
| `PvsNP/OdoPolyBound.lean` | 2.9 GB |
| `PvsNP/SavitchEvalDead.lean` | 2.9 GB |
| `PvsNP/SliceFamilyV6B.lean` | 2.9 GB |
| `PvsNP/BudgetLoopH2.lean` | 2.9 GB |
| `PvsNP/EvalPolyTM.lean` | 2.9 GB |
| `PvsNP/MulVarTapeAlign.lean` | 2.9 GB |
| `PvsNP/RewindInductive.lean` | 2.9 GB |
| `PvsNP/MvFrontEnc.lean` | 2.9 GB |
| `PvsNP/InterpBTranscribeShift.lean` | 2.9 GB |
| `PvsNP/MvFrontEncTape.lean` | 2.9 GB |
| `PvsNP/SavitchLapSymbolic.lean` | 2.9 GB |
| `PvsNP/SliceFamilyOracle.lean` | 2.9 GB |
| `PvsNP/UniversalSymRecode.lean` | 2.9 GB |

## 四、hub 排行（失败文件最常 import 的模块 = 下一个堵塞点）

_无失败文件_

## 五、olean 缺失的堵塞源（谁把别人挡住）

_无 olean 缺失_

