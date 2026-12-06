> ⚠️ **重算说明（2026-12-07 00:12）**：本报告首版基于 00:00 的 143 条快照，之后清单两次扩表（+4 外依赖补入、+BruteForceNonConstructive）已到 **152 条**。
> 152 口径重算结果：**必须直跑的根 = 54 条、被 import 覆盖 = 98 条、清单外被依赖模块 = 22 个、olean 陈旧 = 86/152**。
> 下文 §1 / §5 里的 143/53/90/80 均为**当时的快照数字**，保留作历史；以本节与文末 §6 为准。

# 复现清单的依赖图审计（C21）

**对象**：`verify_all.sh` 的清单（**本报告按 152 条口径重算**；首版 143 是 00:00 的过期快照）（`PvsNP/<Name>.lean`）
**方法**：只解析每个文件的 `^import PvsNP.X` 行建有向图；**零编译**（未跑 `lake build` / `lake env lean`，本机 16GB 且有别的活在跑）
**快照时间**：2026-12-07 00:00（源文件与 olean 的 mtime 在别的进程编译时会变，§5 的数字是快照）

---

## 结论（一句话 + 五个数）

> 143 条里只有 **53 条是「根」**（不被任何其他清单条目 import），其余 90 条全部可由 import 传递覆盖；
> 但**当前脚本的跑法（`lake env lean`）吃不到这个压缩**，而且 **86/152 条的 olean 比源文件旧** —— 清单真正的漏洞不是「少列了文件」，而是「PASS 证明的是当前文件 × 旧依赖快照」。

| 数 | 值 |
|---|---|
| 清单条数 / 去重后 | 152 / 152（无重复、源文件全部存在） |
| 清单内 import 边 | 217 条 |
| **最小覆盖条数（根数）** | **53** |
| 被传递覆盖的条数 | 90 |
| 清单外直连依赖 / 其传递闭包 | 20 个 / 173 个（全部存在，闭包内无真 `sorry`、无自声明 `axiom`） |

---

## 一、图的形状

- 无环（DFS 三色检验：无 cycle）。
- 最长依赖链 **13 层**，链顶是 `HakenMonotone`。深度分布：

  | 深度 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | 文件数 | 27 | 24 | 22 | 21 | 8 | 11 | 5 | 7 | 7 | 5 | 3 | 2 | 1 |

- 有 **27 条**不 import 任何清单内模块（它们只吃 Mathlib 或清单外模块）；但**没有一条是零 import 的**（每条至少 `import Mathlib...`），所以「自足模块」在本清单里不存在。
- 被 import 最多的清单内模块（入度）：`HakenMeasure`(10)、`ResolutionWidth`(9)、`PHPRestriction`(9)、`RestrictRefutation`(7)、`HakenIterate`(7)。全是 Haken/PHP 链的底座模块 —— 这条链的耦合度远高于其他段。

---

## 二、清单外被依赖的模块（复现时的「隐形依赖」）

直连 20 个。按「被几个清单内模块依赖」排序：

| # | 模块 | 被依赖数 | 谁依赖它（全部） | 传递闭包 | 建议 |
|---|---|---|---|---|---|
| 1 | `ModTwoDegreeLowerBound` | 5 | `ACC0ModBinaryCircuit`, `ACC0NoParity`, `AndDegree`, `Gf3Parity`, `THRDegreeFail` | 19 个模块，深 7 | **必加** |
| 2 | `PHP` | 4 | `HakenMeasure`, `PHPLower`, `PHPRestriction`, `ResolutionWidth` | 2 个，深 1 | **必加** |
| 3 | `Dnf` | 3 | `CircuitDnfBridge`, `RestrictionBase`, `SwitchingStatement` | 1 个（自身） | **建议加** |
| 4 | `ShortClause` | 3 | `Parity3Construct`, `Parity6Search`, `TermCapacity` | 1 个 | **建议加** |
| 5 | `ACC0Algebraize` | 2 | `ACC0ModBinary`, `THRDegreeFail` | 14 个，深 9 | **必加** |
| 6 | `Restriction` | 2 | `PHPRestriction`, `RestrictionBase` | 1 个 | **建议加** |
| 7 | `Width3Capacity5` | 2 | `EvenCovered`, `Width3Capacity5Moments` | 1 个 | **建议加** |
| 8 | `ACC0ModThreeConditional` | 1 | `ACC0NoParity` | 16 个，深 11 | 不必单列 |
| 9 | `ACC0Syntax` | 1 | `CircuitDnfBridge` | 2 个（1008 行的大件） | **必加** |
| 10 | `CodeOracleRoute` | 1 | `SliceGapDecide` | **139 个，深 19** | **必加**（隐藏大链） |
| 11 | `Depth3Conditional` | 1 | `Parity6Search` | 2 个 | 不必单列 |
| 12 | `Depth3DNFPart` | 1 | `Depth3AllGates` | 1 个 | 不必单列 |
| 13 | `Enumeration` | 1 | `SliceGapDecide` | 6 个，深 3 | **建议加** |
| 14 | `F2Repr` | 1 | `Gf3Parity` | 2 个 | 不必单列 |
| 15 | `HakenConditionalSize` | 1 | `HakenGoodRestrict` | 1 个 | 不必单列 |
| 16 | `KillWideTerms` | 1 | `FssAssembly` | 3 个，深 2 | 不必单列 |
| 17 | `ModThreeDegreeClose` | 1 | `CircDegreeDepth` | 2 个 | 不必单列 |
| 18 | `NaturalProofs` | 1 | `NaturalProofsMechanism` | 3 个，深 2 | 不必单列 |
| 19 | `ProofAnalysis` | 1 | `ParityCnfLower` | 1 个 | 不必单列 |
| 20 | `VertexCover` | 1 | `CoverTradeoff` | 4 个，深 3 | 不必单列 |

**三点值得单说**：

1. **`CodeOracleRoute` 是本清单最深的坑**：只有 `SliceGapDecide` 一条依赖，但它背后拖着 **139 个未列模块、19 层深**。`SliceGapDecide` 的 PASS 实际上是在说「这 139 个模块的旧逻辑下通过」，而这 139 个模块没有一个被清单单独检查过。
2. `ModTwoDegreeLowerBound` 被 5 条依赖、自己又有 19 个模块的闭包 —— 它是 ACC⁰/GF(3)/AND-degree 三条线的公共地基，却没进清单。
3. 清单外的 173 个模块我做了「剥注释后」的真 `sorry` / `axiom` 扫描：**0 个 `sorry`、0 个自声明 `axiom`**（143 条本身同样为 0）。`ACC0Algebraize` 里那个「`mod k≠1` 输出占位 0」是**有意为之且有用定理标明它错**（`mod_placeholder_gap`），不算隐藏缺口。

---

## 三、冗余：为什么是 53

规则：若 `A` 的 import 闭包含 `B`，则「建 `A`」本身就建了 `B`。于是

- 定义 **根** = 不被任何其他清单条目 import 的模块。共 **53** 个（恰好等于入度为 0 的集合，已验证两者同一）。
- 每个根只能被自己覆盖（别的根到不了它）⇒ 覆盖下界 ≥ 53；53 个根又能覆盖全部 143（已验证无遗漏）⇒ **最小覆盖 = 53，且这是精确值，不是贪心估计**。
- 90 条是「只有唯一根覆盖它」的条目，即拿掉就真的没人管的条目；另外 **343** 是 53 个根覆盖面之和，说明平均每个根带 6.5 个下游（Haken 段重叠最重：`HakenTwoXBarrier` 一个根带 30 条）。

⚠️ **但这 53 不能直接当 verify_all.sh 的清单**，原因见 §5。

---

## 四、孤岛（既不被清单内模块 import、也不 import 清单内模块）：8 个

| 模块 | 它 import 什么 | 判断 |
|---|---|---|
| `AndDegree` | `ModTwoDegreeLowerBound`（清单外） | **留**。它自己是「AND 次数」这条结论的落点，不是中间件 |
| `RestrictionBase` | `Dnf` + `Restriction`（均清单外） | **留**，但注意：`verify_all.sh` 注释说「`SwitchingStatement` 用到 `RestrictionBase`」—— **实际 `SwitchingStatement` 只 import `PvsNP.Dnf` 和 `PvsNP.DecisionTree`，不 import 它**。注释与代码漂移（见 §6） |
| `THRDegreeFail` | `ACC0Algebraize` + `ModTwoDegreeLowerBound` | **留**。S3 负结果（次数法对 THR 必失效）就是它的定理，天然是叶子 |
| `FssAssembly` | `KillWideTerms` | **留**。FSS 装配的终点 |
| `PHPLower` | `PHP` | **留**。PHP 下界的落点 |
| `BarrierEscape` | 仅 Mathlib | **留**（零项目依赖 ⇒ 永不会被别人的重构弄红，检查成本也最低） |
| `Width3Capacity8Witness` | 仅 Mathlib | **留**（同上） |
| `ApproxTable` | 仅 Mathlib | **可疑**：无人 import、也不是任何一条主定理的落点。要么它被论文正文直接引用（那就留），要么它是历史遗留。建议 grep 论文正文确认后再决定 |

（另一种口径「连清单外 import 也没有」的孤岛只有 3 个：`BarrierEscape`、`Width3Capacity8Witness`、`ApproxTable`。按任务给的定义是 8 个，两者都列出来免得口径打架。）

---

## 五、两个硬发现（比「少列文件」更该修）

### 5.1 `lake env lean` 不建 import ⇒ 143 条压不到 53

`verify_all.sh` 逐条跑的是 `lake env lean PvsNP/X.lean`。这条命令**只 elaborate X 本身**，import 全部从已有的 `.olean` 读，**不会重建依赖**（重建是 `lake build` 的活）。所以：

- 「A 的检查隐含 B」**只在 `lake build A` 口径下成立**；
- 用现在的跑法，从清单里删掉 B ⇒ B 的源码永远不会被检查（oleans 在就照样 PASS）；
- 清单里那些精心维护的「必须排在后面」的注释，对 `lake env lean` 其实**无效**（顺序不影响）；只对 `lake build` 有意义。

**结论**：53 是「最短构建路径」，不是「可以删到 53 条」。真要压缩，得把脚本改成对 53 个根跑 `lake build PvsNP.<Root>`（顺带把依赖也编了），那才是既覆盖全部、又检查依赖的版本。

### 5.2 80/143 的 olean 比源文件旧（快照）

用 `mtime(source) > mtime(olean)+1s` 判：

- 清单 152 条里 **86 条**的 olean 旧于源码（例：`ACC0NoParity.lean` 是 12-06 01:12，其 olean 是 12-05 16:47）；
- 173 个清单外闭包里 **162 个**同样旧；
- 典型滞后量约 9 天（约 776000 秒），看起来像 12-05 有过一次整树重写/格式化。

含义：`lake env lean X.lean` 的 PASS = 「X 的**当前源码** 对 **旧依赖快照** 类型检查通过」。如果那次整树重写改动了某条依赖的**陈述**，PASS 是假的。（注：检查期间有别的东西在编译，`HakenMonotone.olean` 的 mtime 正好是 23:58，所以这组数会动。）

**修法**（不动 152 条清单也能做）：跑之前先 `lake build` 53 个根一次，`Lake` 会把旧 olean 重建成当前源码，stale 问题自动消失，且这 53 次 build 顺带覆盖了全部 173+143 个模块。

---

## 六、顺带发现的两处文档漂移

1. `verify_all.sh` 注释：「`SwitchingStatement` 用到 `RestrictionBase`」—— 实际没有这条 import（见 §4 表）。
2. `paper/ARTIFACT.md` §1 写「源文件数 1574 个」，实际 `ls PvsNP/*.lean | wc -l` = **1693**。

---

## 七、附录：53 个根（理论最短构建集）

按段落分组，括号内为它覆盖面大小（含自己）：

- **p6/p7 PARITY（8）**：`DnfSharp3`(4)、`DegreeVsSize`(3)、`AndDegree`(1)、`CoverTradeoff`(2)、`ParityDnfTight`(3)、`ParityCircuitGap`(3)、`ParityCnfLower`(3)、`Parity6Search`(2)
- **p7 深度3 / 次数（3）**：`MajorityParityExample`(4)、`Depth3LowerCNF`(9)、`CircDegreeDepth`(2)
- **p8 屏障（2）**：`AdvantageBarrierEscapes`(4)、`PRFSparse`(5)
- **p9 深度3（4）**：`Boundary`(8)、`CoverageWitness`(3)、`SubcubeHalf`(4)、`SymmetricBoundCapacity`(5)
- **AC⁰（3）**：`RestrictionBase`(1)、`TreeToDnfCnf`(7)、`BarrierEscape`(1)
- **ACC⁰（3）**：`ACC0BinaryXor`(3)、`ACC0UnboundedGuard`(4)、`THRDegreeFail`(1)
- **FSS/AR1 + LADDER（2）**：`FssAssembly`(1)、`ApproxTable`(1)
- **n=宽3 容量（13）**：`Width3Capacity6Witness`(2)、`Width3Capacity7Face`(3)、`Width3Capacity7Extremal`(2)、`Width3Capacity7No307`(7)、`Width3Capacity7Coverage`(5)、`Width3Capacity8Face`(6)、`Width3Capacity8Witness`(1)、`Width3Capacity9Face`(6)、`Width3Capacity9Witness`(5)、`Width3Capacity10Face`(6)、`Width3Capacity10Witness`(5)、`Width3Capacity11Face`(6)、`Width3Capacity11Witness`(5)
- **Haken/PHP（14）**：`PHPLower`(1)、`SizeWidthConditional`(2)、`HakenVacuity`(10)、`HakenEncodeProof`(9)、`HakenOldWrapperFalse`(12)、`HakenStandardize`(19)、`HakenNoGo`(25)、`HakenBiasedSanity`(7)、`HakenTwoXBarrier`(30)、`HakenSurvivalImpact`(4)、`HakenTailClean`(19)、`HakenMonotone`(27)、`SliceGapSuffices`(2)、`HakenLayerBridge`(27)
- **其他（1）**：`RestrictDiff`(6)

---

## 八、建议（按性价比排序）

1. **先修 stale olean**（§5.2）：跑清单前 `lake build` 53 个根一次。这一步同时解决「依赖没被检查」和「olean 比源码旧」两个问题，成本最低。
2. **清单补 5 个外依赖**：`ModTwoDegreeLowerBound`、`PHP`、`ACC0Algebraize`、`ACC0Syntax`、`CodeOracleRoute`（最后这个是 139 个模块的入口，最该被点名）。补 5 条让清单从「结果清单」变成「可自证的依赖声明」。
3. **再补 5 个便宜的**：`Dnf`、`Restriction`、`ShortClause`、`Width3Capacity5`、`Enumeration`（都在 350 行以内，闭包 ≤6）。
4. **删/留判定**：`ApproxTable` 查一下论文正文是否引用；不被引用就提出清单。其余 7 个孤岛都留。
5. **改两处注释**（`SwitchingStatement` 与 `RestrictionBase` 的关系；`ARTIFACT.md` 的 1574→1693）。

## 6. 152 条口径重算（2026-12-07 00:12）

跑法：`python3 scripts/depgraph.py`（纯静态，零编译）。结果：

| 量 | 143 快照（00:00） | **152 重算（00:12）** |
|---|---|---|
| 清单条数 | 143 | **152** |
| 必须直跑的根 | 53 | **54** |
| 被 import 传递覆盖 | 90 | **98** |
| 清单外被依赖模块 | 20 | **22** |
| olean 比源码旧 | 80 | **86** |

新增的 9 条里有 1 条（`BruteForceNonConstructive`）自带 import，所以根 +1、覆盖 +8；外依赖从 20 涨到 22 是因为补进清单的 4 个模块又带进来 2 个新的清单外依赖（`Restriction`、`ACC0ModThreeConditional` 一类）。
