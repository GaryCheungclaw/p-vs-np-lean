# 复现清单依赖图审计（C21）

**日期**：2026-12-06 · 方法：只解析 `^import PvsNP.X`（**零编译**，本机不跑重活）

## 结论（三个数）

- 清单 **143 条**；其中 **90 条**被别的条目 import 覆盖，**必须直接跑的只有 53 条**（`lake build` 会顺着依赖自动建）。
- **20 个模块被清单内条目 import 但自己不在清单里** —— 这是「从零复现时缺料」的风险点。
- **3 个孤岛**：`BarrierEscape`, `Width3Capacity8Witness`, `ApproxTable`（不被别人 import、也不 import 别人）。

## 一、清单外被依赖的模块（按被依赖次数）

| 模块 | 被几个清单内条目依赖 | 谁依赖它（前 3） | 建议 |
|---|---|---|---|
| `ModTwoDegreeLowerBound` | 5 | `Gf3Parity`, `AndDegree`, `ACC0NoParity` | 补进清单 |
| `PHP` | 4 | `PHPLower`, `ResolutionWidth`, `PHPRestriction` | 补进清单 |
| `Dnf` | 3 | `RestrictionBase`, `SwitchingStatement`, `CircuitDnfBridge` | 补进清单 |
| `ShortClause` | 3 | `Parity3Construct`, `TermCapacity`, `Parity6Search` | 补进清单 |
| `ACC0Algebraize` | 2 | `ACC0ModBinary`, `THRDegreeFail` | 可加可不加 |
| `Restriction` | 2 | `RestrictionBase`, `PHPRestriction` | 可加可不加 |
| `Width3Capacity5` | 2 | `Width3Capacity5Moments`, `EvenCovered` | 可加可不加 |
| `ACC0ModThreeConditional` | 1 | `ACC0NoParity` | 靠传递已覆盖，不必单列 |
| `ACC0Syntax` | 1 | `CircuitDnfBridge` | 靠传递已覆盖，不必单列 |
| `CodeOracleRoute` | 1 | `SliceGapDecide` | 靠传递已覆盖，不必单列 |
| `Depth3Conditional` | 1 | `Parity6Search` | 靠传递已覆盖，不必单列 |
| `Depth3DNFPart` | 1 | `Depth3AllGates` | 靠传递已覆盖，不必单列 |
| `Enumeration` | 1 | `SliceGapDecide` | 靠传递已覆盖，不必单列 |
| `F2Repr` | 1 | `Gf3Parity` | 靠传递已覆盖，不必单列 |
| `HakenConditionalSize` | 1 | `HakenGoodRestrict` | 靠传递已覆盖，不必单列 |
| `KillWideTerms` | 1 | `FssAssembly` | 靠传递已覆盖，不必单列 |
| `ModThreeDegreeClose` | 1 | `CircDegreeDepth` | 靠传递已覆盖，不必单列 |
| `NaturalProofs` | 1 | `NaturalProofsMechanism` | 靠传递已覆盖，不必单列 |
| `ProofAnalysis` | 1 | `ParityCnfLower` | 靠传递已覆盖，不必单列 |
| `VertexCover` | 1 | `CoverTradeoff` | 靠传递已覆盖，不必单列 |

> 注意：这些文件**磁盘上都存在**，`lake build` 会自动建它们，所以现在的清单不会红。风险在于「清单被当成完整依赖声明」时，照着清单复制文件的人会缺料。

## 二、最小覆盖

直接跑 **53 条**（其余 90 条靠 import 传递）即可覆盖全部 143 条。但这**不等于可以删**：清单是「逐文件可复现声明」，每条都得单独可跑；这组数字只用于说明「从零构建的最短路径」。

## 三、孤岛（与整条链无关）

| 模块 | 判断 |
|---|---|
| `BarrierEscape` | 屏障线的旁支，与 6-cube 25 点链无关；留在清单无害 |
| `Width3Capacity8Witness` | 8-face 线的见证，本机内存大不进清单的另一条线；**可能是真遗漏**，见下 |
| `ApproxTable` | 近似表工具，无人 import；可能已被 Tables 取代 → 待查 |

## 四、待办（下一轮）

1. `Width3Capacity8Witness` 是否该进清单（它属于 8-face 线，那条线整体在 GitHub CI 上跑）。
2. `ApproxTable` 是否是死文件（若被 `Width3Capacity7Tables` 取代，应从清单剔除）。
3. 20 个外依赖里被依赖 ≥3 次的 3 个（`ModTwoDegreeLowerBound` / `PHP` / `ShortClause` / `Dnf`）建议显式补进清单，让清单自身成为完整的依赖声明。
