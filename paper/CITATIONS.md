# CITATIONS · 全库引用核验表（最新状态）

更新：2026-12-04 深夜（子线 VV1）。只读核验 + 台账同步；未改论文正文（除 RR1/TT1 已提交的 References 与记号修复）、未改任何 `.lean`、未跑 build。
基线台账：`paper/references.md`（已核对 15 条，含 AW08/AW09、Wi11/Wi14 两个双版本）。

## 当前结论

| 指标 | 数值 |
|---|---|
| 悬空引用标签 | **0** |
| 无台账条目的引用 | **0** |
| 没有 References 段的论文 | **0**（p1–p9 全部有 `## References`） |
| 文末条目总数 | **39**（p1–p5 共 26 + p6–p9 共 13） |
| 是否新增/编造条目 | **0**（全部逐字取自 `references.md`） |

## 逐篇状态

| 论文 | 正文标签（去重） | References 段 | 条目数 | 台账有这条 | 悬空 |
| --- | --- | --- | --- | --- | --- |
| p1_collapse.md | BGS75, AW08, AW09, dM21, Mathlib20（5） | ✅ L163 | 5 | 5/5 ✔ | 0 |
| p2_barriers.md | ABM23, AW08, AW09, BGS75, dM21, Mathlib20, RR97, Wi11, Wi14（9） | ✅ L157 | 9 | 9/9 ✔ | 0 |
| p3_proofcomplexity.md | ABM23, BW01, Co71, Ha85, IKW02, dM21, Mathlib20, Ts70（8） | ✅ L139 | 8 | 8/8 ✔ | 0 |
| p4_machine.md | dM21, Mathlib20（2） | ✅ L144 | 2 | 2/2 ✔ | 0 |
| p5_parity_dnf.md | dM21, Mathlib20（2） | ✅ L81 | 2 | 2/2 ✔ | 0 |
| p6_depth2_complete.md | dM21, Mathlib20（2） | ✅ L122 | 2 | 2/2 ✔ | 0 |
| p7_depth3.md | dM21, Mathlib20（2） | ✅ L141 | 2 | 2/2 ✔ | 0 |
| p8_barrier_skeleton.md | dM21, Mathlib20（2） | ✅ L112 | 2 | 2/2 ✔ | 0 |
| p9_two_rungs.md | BW01, Co71, Ha85, dM21, Mathlib20, Sh49, Ts70（7） | ✅ L155 | 7 | 7/7 ✔ | 0 |

## 修复历史（保留可追溯）

1. **2026-12-04 首次审计（PP1）**：p1–p5 无 References 段，悬空 26 个标签（p1 5、p2 9、p3 8、p4 2、p5 2）；p6–p9 已闭合。当时按纪律未代抄条目。
2. **commit `fd154eb`（RR1）**：p1–p5 补齐 References，26 条全部从 `references.md` 台账逐字复制，0 条新增、0 条编造，正文未动。
3. **commit `d9557f9`（TT1）**：p2/p3/p5 散文中的 `2^(...)` 改为真数学记法（p2 3 处、p3 1 处、p5 11 处）；复查 `grep -c '2^('`：p2=0、p3=0、p5=1。
4. **commit `9f5f310`（OO1）与同日批次**：p6/p7/p8/p9 的条目格式统一（全作者名、会议/期刊全名、页码、DOI），四篇条目格式字节一致。

## 特别说明：p5 L30 的 `2^(n-1) <= size D`

p5 是唯一 `2^(` 计数不为 0 的论文（1 处）。该处在 **L30 的围栏代码块内**，是 Lean 原句：

```text
0 < n -> (forall x, dnfEval x D = true <-> psum x = 1) -> 2^(n-1) <= size D
```

**这是刻意保留**，用于让读者逐字对照仓库源码；它不在散文里，不是 TT1 漏改，也不应改成 `$2^{n-1}$`（那会破坏「逐字等于 Lean」这一条）。

## 提取规则（沿用 PP1，供复核）

1. 任务书正则 `grep -o '\[[A-Za-z][A-Za-z0-9-]*[0-9][0-9]\]'` 只认单标签方括号，会漏合并写法 `[AW08, AW09]`（p1 ×1、p2 ×2）与 `[Wi11, Wi14]`（p2 ×1），共 6 个标签；实际统计用 `grep -o '\[[^]]*\]' | grep -E '^\[[A-Za-z]'` 再人工拆逗号。
2. 已排除的非引用方括号：p1 的 `[X]`（占位变量）、p9 的 `[or [lit 0 true, lit 1 false]`（代码片段）。
3. 可能漏的写法（本库未出现）：`(BGS 1975)` 圆括号、`\cite{...}`、纯文字 “Williams (2011) 证明…”。
4. 只以 `paper/references.md` 为准；本表不补条目、不查网。

## 判断

- **引用层面全部可送审：p1–p9**（9/9 标签有文末条目、条目完整、台账可查、零悬空）。
- 是否实际投递属另一维度：本目录 9 篇**均未投**（见 `INDEX.md` 的「送审状态」列）。
