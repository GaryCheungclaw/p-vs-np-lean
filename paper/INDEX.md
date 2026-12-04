# paper 目录：p1 到 p9

本目录共 9 篇，只登记 Lean 里机检过的结论。状态标签只用四种：

- **已机检**：正文主定理全部在 Lean 中编译通过，公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- **部分条件**：主定理依赖一个具名未证假设，其余部分均已机检，假设在文件里可 `grep` 到。
- **评估文档**：以审计、评估、负结果为主，不主张新定理。
- **投稿候选**：内容已成形、可对外投递，但尚未经历同行评审，且正文明确标出未覆盖的边界（如 p9 的宽 >2、非交替门型）。

| 编号 | 文件 | 标题 | 一句话定位 | 状态 | PDF | 页数 | References | 送审状态 | 归类 |
|---|---|---|---|---|---|---|---|---|---|
| p1 | `p1_collapse.md` | An Unconditional Collapse Chain and Four Exact Printers | 三个 oracle 世界之间的坍缩链，加四个精确打印器与一个解码器 | 部分条件（缺口 `UpspaceSliceGap`） | 有 `out/p1.pdf` | 6 | 5 条 | 未投（引用闭合） | 已知结果重做（BGS 型）加新 artifact（精确打印器） |
| p2 | `p2_barriers.md` | Three Barriers, Checked for Non-Vacuity | 相对化、自然证明、代数化三道屏障的非空真核查 | 部分条件（代数化一支为条件式） | 有 `out/p2.pdf` | 7 | 9 条 | 未投（引用闭合） | 已知结果重做加新 artifact（空真反例） |
| p3 | `p3_proofcomplexity.md` | Machine-Checked Building Blocks for Proof Complexity | 证明复杂度的可复用构件库，不含新下界 | 已机检 | 有 `out/p3.pdf` | 7 | 8 条 | 未投（引用闭合） | 已知结果重做 |
| p4 | `p4_machine.md` | Constructive Boundaries of a Fixed-State Universal Simulator | 固定状态通用模拟器的构造边界，一条编码负定理已机检 | 部分条件（42 状态模拟器只给规格） | 有 `out/p4.pdf` | 6 | 2 条 | 未投（引用闭合） | 新的 artifact |
| p5 | `p5_parity_dnf.md` | A Machine-Checked DNF Lower Bound for PARITY | 一般 n 的 DNF 半边 PARITY 下界 `2^(n-1)` | 已机检 | 有 `out/p5.pdf` | 4 | 2 条 | 未投（引用闭合） | 已知结果重做 |
| p6 | `p6_depth2_complete.md` | Depth Two, Both Halves | 深度 2 全部门形状的 PARITY 下界 `2^(n-1)`，两半都证 | 已机检 | 有 `out/p6.pdf` | 8 | 2 条 | 未投（引用闭合） | 已知结果重做加新 artifact（反例、双证明、n=3 锐值） |
| p7 | `p7_depth3.md` | Depth Three, Width Two | 深度 3 宽 2 的构造与精确项数 `2^(⌈n/2⌉-1)` | 已机检（DNF 半边一般 n；CNF 半边一般 n 为纸面对偶，n=4 机检） | 有 `out/p7.pdf` | 7 | 2 条 | 未投（引用闭合） | 新的 artifact（精确计数） |
| p8 | `p8_barrier_skeleton.md` | A Machine-Checked Skeleton of the Natural Proofs Barrier | 自然证明屏障的逻辑骨架，唯一未证假设 `PRFExists` | 部分条件（`PRFExists`） | 有 `out/p8.pdf` | 6 | 2 条 | 未投（引用闭合） | 新的 artifact（含错路记录） |
| p9 | `p9_two_rungs.md` | Two Rungs of a Ladder: Machine-Checked PARITY Lower Bounds at Depth Two and Depth Three | 深度 2 与深度 3 两级 PARITY 下界的机检重做，加深度 3 的精确项数 | 投稿候选（深度 3 宽 3 / 非交替门型未覆盖） | 有 `out/p9.pdf` | 11 | 7 条 | 未投（投稿候选） | 已知结果重做加新 artifact（深度 3 精确计数） |

口径：

- **PDF**：9 篇全部有 `paper/out/pN.pdf`，页数取自 `pdfinfo`（2026-12-04 深夜）。
- **References**：按文末 `## References` 段逐条计数；p1–p5 共 5+9+8+2+2 = 26 条，p6–p9 共 2+2+2+7 = 13 条，全库 39 条。
- **送审状态**：指是否已对外投递。本目录 9 篇**均未投**；引用与格式层面 9 篇全部闭合（悬空 0，见 `CITATIONS.md`）。

## 非论文文档（内部文档，不送审）

| 文件 | 性质 | 说明 |
|---|---|---|
| `ASSESSMENT_DEPTH4.md` | **评估文档，非论文**（114 行） | ACC⁰ / Williams 路线可行性评估；未写 Lean、未跑 build、未改论文；结论含多处 `[需核实]` |
| `COHERENCE_NOTES.md` | 内部诊断，不送审（128 行） | 逐篇一致性笔记与修改建议 |
| `LANGUAGE_NOTES.md` | 内部诊断，不送审（333 行） | 语言与记号问题清单（含字号/斜体/公式排版建议） |
| `ATTRIBUTION_NOTES.md` | 内部诊断，不送审（137 行） | 归属与措辞审计 |
| `CITATIONS.md` | 内部台账，不送审（引用核验表） | 只读核验记录，不是论文 |

以上五份均为内部文档，不进入送审包；`ASSESSMENT_DEPTH4.md` 的评估结论不等于机检结论。

## 口径说明

1. p1 的坍缩是「某个 oracle 世界里的等式」，不是无相对化结论；p8 的屏障是有限层骨架，不是 Razborov 与 Rudich 的完整渐近定理。
2. p6 的 `2^(n-1)` 是一般 n 的机检结论，但并非锐界；锐界 `n * 2^(n-1)` 只在 n = 3 由枚举机检（`cnf_bound_sharp_n3`、`minDnfSize3_eq_12`），正文明确交代了这个因子 n 的差距。
3. p7 的下界 `depth3_lower_sharp` 对 DNF 形一般 n 无条件；CNF 形一般 n 目前只有对偶论证（纸面），机检仅到 n = 4。台账 `LADDER.md` 与此一致。
4. p8 的 `Sparse` 只是规模代理（每层至多 `2^n` 个函数），不是多项式时间稀疏，也不是复杂度类陈述。
5. 「已知结果重做」指数学内容属经典结论，「新的 artifact」指形式化本身或新的机检对象（反例、精确常数、错路记录）。两类可以同时成立。

## 本次台账同步（2026-12-04 深夜，VV1）

- **p1–p5 补齐 References**（commit `fd154eb`，RR1）：26 条全部逐字取自 `references.md` 台账，0 条编造、0 条新查网；正文未动。
- **p1–p4 新出 PDF、p5 重出**（commit `d9557f9` 及 RR1）：pandoc → LaTeX → tectonic，页数见上表。
- **p2 / p3 / p5 数学记号修复**（commit `d9557f9`，TT1）：把散文里的 `2^(...)` 改为真数学，p2 修 3 处、p3 修 1 处、p5 修 11 处；复查 `2^(` 计数 p2=0、p3=0、p5=1。
- **p5 保留 1 处**：L30 围栏代码块内的 Lean 原句 `2^(n-1) <= size D` **刻意保留**，用于逐字对照仓库源码；不在散文里，不是排版遗漏。
- **p6–p9 References 统一**：四篇条目格式字节一致（全作者名、会议/期刊全名、页码、DOI）；条数分别为 p6=2、p7=2、p8=2、p9=7。

## 本次一致性核查（2026-12-04 晚，S7 之后）

- 三篇正文与台账里出现的具名定理、定义、结构，逐条比对 `PvsNP/` 声明：**0 个不存在**。
- 数值：p6 全部一致；p7 的 n = 2 到 8 表与旧条件式的 2 到 4 差异均对；p8 的文件行数表与 `wc -l` 全部一致。
- 已知两处小偏差：p7 在 n = 0 处 `2^(blk 0)/2 = 0` 与文中 `2^(⌈n/2⌉-1) = 1` 因自然数截断减法不同；p8 第 3 节说密度 15/16，而 `parity_large_not_useful` 机检到的是 `Large ... (1/2)`，15/16 只在注释里。
- 禁令词 `first`、`priority`、`we prove P≠NP` 与破折号在四份文件中均为 0 次。
