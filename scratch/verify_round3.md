# V3 本轮新增文件复核（只读）

- 仓库：`projects/frontier/p-vs-np-lean`
- HEAD：`2555b57`（另有他人在写的 `Audit.lean` / `PvsNP.lean` / `PvsNP/PhaseNoHalt.lean` 处于 modified，本次**未触碰**）
- 方法：逐文件 `lake env lean PvsNP/<f>.lean`（单独跑，非并行）；未 `lake build`、未 `tools/gate.sh`、未改任何 `.lean`
- 日志：`/tmp/v3_<f>.log`；结果：`/tmp/v3_results.txt`
- 时间：2026-11-29 18:50–18:54

## 结果表

| 文件 | EXIT | sorry 数 | 自报公理（#print axioms 结论） | 心跳上限 | 备注 |
|---|---|---|---|---|---|
| CntFullFinal | 0 | 0（仅注释提及） | ⊆ {propext, choice, Quot.sound} | 2,000,000 | 1 warning（mathlib 本地改动） |
| HFlipReal | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 6 axioms 全绿 |
| FerryCoef | 0 | 0（仅注释） | 无自报（文件内无 #print axioms） | 1,000,000 | — |
| IterSingle | 0 | 0（仅注释） | 无自报 | 2,000,000 | **依赖 SingleClosed 的 stale olean（见下）** |
| SingleClosed | 0 | 0（仅注释） | 无自报 | 4,000,000 | 100 warnings（全为 `if_pos/if_neg` deprecation）；**olean 比源码旧 48s** |
| FourNoHalt | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 6 axioms 绿 |
| DeviceLayerInst | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 8 axioms 绿 |
| DeviceFull | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 7 axioms 绿 |
| DeviceFull2 | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 5 axioms 绿 |
| DeciderExists | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 4 axioms 绿 |
| UniversalSim | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 默认 | 10 axioms 绿 |
| SeamBridge | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 4,000,000 | 6 axioms 绿 |
| SeamBridge2 | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 2,000,000 | 6 axioms 绿 |
| Whole2Bridge | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound}（`whole2BridgeSteps_eq` 无公理） | 2,000,000 | 9 axioms 绿 |
| CoefAssemble | 0 | 0（仅注释） | ⊆ {propext, Classical.choice, Quot.sound} | 1,000,000 | 4 axioms 绿 |
| ThreeSemantic | **1** | 0（仅注释） | 无自报（未跑完） | 默认 | 🔴 **8 个 error**，见下 |

> 说明：`grep -c "sorry\|admit"` 每个文件都返回 1——全部命中文件头注释「判据：零 sorry / admit」。实际代码无 `sorry`/`admit`；15 个绿文件的编译日志里**没有任何** `declaration uses 'sorry'` 警告，可交叉确认。

## 红文件详情：`PvsNP/ThreeSemantic.lean`（未跟踪，18:50 仍在改）

前 3 条错误：

1. `429:87 error: unsolved goals` —— `ring` 未闭合，提示改用 `ring_nf`；目标是 `ZoneCtl2.zoneTM2 t q` 的 `nextCfg` 首步等式
2. `438:15 error: Failed to rewrite using equation theorems for threeS2`
3. `445:11 error(lean.unknownIdentifier): Unknown identifier zone_run_seam`

其余（到 512 行）均为类型不匹配，根因一致：`Cfg (Q ⊕ DevPrefix.PS) (Option Bool)` 与期望的 `Cfg (Q ⊕ WS) (Option Bool)` 互不匹配——即 `DevPrefix` 的 state 类型和 `ZoneCtl2/WS` 尚未打通，`#print axioms` 段根本没跑到。

结论：**该文件是半成品，不是可验收状态**；`FourNoHalt` 的 olean 是好的（绿），问题在 ThreeSemantic 自身拼装层。

## 汇总

- 绿：**15 / 16**（EXIT=0，且 0 sorry，公理 ⊆ 三条标准公理）
- 红：**1**（ThreeSemantic，8 errors，state 类型未打通）
- 缺 olean：**5**（DeviceFull2 / Whole2Bridge / CoefAssemble / CntFullFinal / ThreeSemantic）——其中 4 个已用 `lake env lean` 直接通过（源文件可编译，只是尚未产出 olean）；ThreeSemantic 本身红，未补 olean

## 需要主会话在 gate 前处理（≤3 条）

1. **ThreeSemantic.lean 是红半成品**（untracked，18:50 还在改）。gate 前要么让写它的线收尾/移除，要么从范围内剔除；否则会污染 gate。
2. **SingleClosed 的 olean 比源码旧 48s**，而 `IterSingle` 是拿这份 stale olean 编过的。建议 gate 前重新构建 `SingleClosed`（`lake env lean -o .lake/build/lib/lean/PvsNP/SingleClosed.olean PvsNP/SingleClosed.lean`）再复跑 `IterSingle`，否则 IterSingle 的绿不算数。
3. **4 个文件缺 olean**（DeviceFull2 / Whole2Bridge / CoefAssemble / CntFullFinal）——源码已单独通过，但下游若 import 它们（目前无人 import）会报 unknown module；跑 gate 前先 `lake build` 到它们（或 `lake env lean -o` 补），否则 gate 的 `lake build` 阶段会顺带重编（属正常，非阻塞）。

无阻塞级公理问题：所有绿文件 `#print axioms` 均在 `{propext, Classical.choice, Quot.sound}` 内。
