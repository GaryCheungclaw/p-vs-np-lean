# V4 复核报告 · 本轮新增文件（只读）

- 仓库：`projects/frontier/p-vs-np-lean`，HEAD `3dd5269`
- 时间：2026-11-29 19:36–19:50
- 方式：逐个 `lake env lean PvsNP/<f>.lean`（不带 `-o`，不产出 olean，不改任何 `.lean`），`sorry`/`admit` 用 grep 计数，`^set_option` 用 grep 计数
- 范围 26 个文件，实际存在 25 个；`LoopRelaxed.lean` **不存在**（仍在被写，已跳过）

| 文件 | EXIT | sorry/admit 行数 | 心跳上限 | 备注 |
|---|---|---|---|---|
| IterSingle | 0 | 1（注释文字，非 tactic） | 2000000 | 1 warning（deprecated `if_neg`） |
| DeciderExists | 0 | 1（注释） | 无 | 2 warnings |
| HFlipReal | 0 | 2（注释） | 无 | 1 warning |
| UniversalSim | 0 | 2（注释） | 无 | 14 warnings（多为 `if_neg` 弃用/未用 simp 参数） |
| SyncLemma | 0 | 1（注释） | 无 | 9 warnings |
| PrefixGap | 0 | 1（注释） | 无 | 1 warning |
| InitToHome | 0 | 1（注释） | 无 | 1 warning |
| HsemCounter | 0 | 1（注释） | 1600000 | 1 warning |
| FinalStatement | 0 | 1（注释） | 无 | 1 warning |
| HsemInit | 0 | 1（注释） | 无 | 1 warning |
| RejectDecider | 0 | 2（注释） | 无 | 46 warnings（最多，全是弃用/未用 simp 参数类） |
| HsemGraded | 0 | 1（注释） | 无 | 1 warning |
| DeviceGradedInst | 0 | 1（注释） | 无 | 3 warnings |
| GradedCodec | 0 | 1（注释） | 无 | 3 warnings |
| PrefixSuff | 0 | 1（注释） | 无 | 14 warnings |
| PrefixClassK | 0 | 1（注释） | 无 | 11 warnings；⚠️ 他人正在写，仅只读编译 |
| RelaxedClean | 0 | 1（注释） | 无 | 7 warnings |
| LoopRelaxed | — | — | — | **文件不存在（跳过）** |
| SeamBridge | 0 | 1（注释） | 4000000 | 6 warnings；心跳上限最高 |
| SeamBridge2 | 0 | 1（注释） | 2000000 | 1 warning |
| Whole2Bridge | 0 | 1（注释） | 2000000 | 1 warning |
| CoefAssemble | 0 | 1（注释） | 1000000 | 1 warning |
| FerryCoef | 0 | 1（注释） | 1000000 | 3 warnings |
| ThreeSemantic | 0 | 1（注释） | 无 | 1 warning |
| ThreePack | 0 | 1（注释） | 无 | 3 warnings |
| NameGuard | 0 | 1（注释） | 无 | 1 warning |

> 说明：所有 `sorry/admit` grep 命中均位于中文注释或文件名说明句（如「零 sorry」「不给 sorry」），**无一处是真实 tactic**；编译日志中 **无一条 `declaration uses 'sorry'`**。

## 一、红的几个

**0 个**。25/25 全绿（EXIT=0，无 error）。

## 二、缺 olean 的几个

**0 个**。全部文件在现有 `.lake/build/lib/lean/PvsNP`（1921 个 olean）下直接编译通过，未需要 `-o` 补 olean。

## 三、需要主会话在 gate 前处理的清单

1. `RejectDecider.lean` 有 46 条 warning（Deprecated `if_neg`、unused simp arg 为主）——不影响 gate 通过，但若 gate 对 warning 有计数器需先确认阈值。
2. `SeamBridge.lean` 心跳上限 4000000（全场最高，其余 ≤2M）——CI/低配机器上可能超时，建议 gate 单列跑或降到可接受值（仅建议，未改动）。
3. `LoopRelaxed.lean` 不在仓库里：若 V4 清单要求它入 gate，需要写它的人先落盘；`PrefixClassK.lean` 当前可编译但正在被写，gate 前请再跑一次。
