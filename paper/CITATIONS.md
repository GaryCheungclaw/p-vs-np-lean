# CITATIONS · 全库引用核验表

生成：2026-12-04（子线 PP1）。只读核验，未改任何论文、未改任何 `.lean`、未跑 build。
基线台账：`paper/references.md`（已核对 15 条，含 AW08/AW09、Wi11/Wi14 两个双版本）。

## 提取规则（判死条件：格式不统一，如实说明）

1. 任务书正则：`grep -o '\[[A-Za-z][A-Za-z0-9-]*[0-9][0-9]\]'` → **只认单标签方括号**。
2. 该正则**漏掉合并写法**：`[AW08, AW09]`（p1 ×1、p2 ×2）、`[Wi11, Wi14]`（p2 ×1），共 6 个标签。
   实际提取用 `grep -o '\[[^]]*\]' | grep -E '^\[[A-Za-z]'` 再人工拆逗号，故下表数目为正则结果的 26 而非 20。
3. 已排除的非引用方括号：p1 的 `[X]`（占位变量）、p9 的 `[or [lit 0 true, lit 1 false]`（代码片段）。
4. 可能仍漏的写法（本库未出现，仅存档）：`(BGS 1975)` 圆括号、`\cite{...}`、纯文字 “Williams (2011) 证明…”。p2 §5 有一处 “parallel formalization” 提及，无标签，未计。
5. 只以 `paper/references.md` 为准；“台账没有”才记 `⚠️ 无台账条目`，本表**不补条目、不查网**。

## 核验表

| 论文 | 正文标签（去重） | 文末有对应条目 | 条目完整（作者/标题/年份/出处/DOI） | 台账有这条 | 问题 |
| --- | --- | --- | --- | --- | --- |
| p1_collapse.md | BGS75, AW08, AW09, dM21, Mathlib20（5） | ❌ 无 References 段 | — | 5/5 ✔ | 全文无参考文献表；`[AW08, AW09]` 合并写法 |
| p2_barriers.md | ABM23, AW08, AW09, BGS75, dM21, Mathlib20, RR97, Wi11, Wi14（9） | ❌ 无 References 段 | — | 9/9 ✔ | 悬空最多；3 处合并括号（AW08/09 ×2、Wi11/14 ×1）；§5 提并行工作无条目 |
| p3_proofcomplexity.md | ABM23, BW01, Co71, Ha85, IKW02, dM21, Mathlib20, Ts70（8） | ❌ 无 References 段 | — | 8/8 ✔ | §5 一段话引 7 篇古典文献，全悬空 |
| p4_machine.md | dM21, Mathlib20（2） | ❌ 无 References 段 | — | 2/2 ✔ | 只引两篇，仍缺表 |
| p5_parity_dnf.md | dM21, Mathlib20（2） | ❌ 无 References 段 | — | 2/2 ✔ | 只有 7 节，连 Related work 也没有 |
| p6_depth2_complete.md | dM21, Mathlib20（2） | ✅ `## References`（L122） | ✔ 五项齐全 | 2/2 ✔ | 无（仅年份排在页码后，与台账体例略异） |
| p7_depth3.md | dM21, Mathlib20（2） | ✅ `## References`（L141） | ✔ 五项齐全 | 2/2 ✔ | 同上体例微差 |
| p8_barrier_skeleton.md | dM21, Mathlib20（2） | ✅ `## References`（L112） | ✔ 五项齐全 | 2/2 ✔ | 同上体例微差 |
| p9_two_rungs.md | BW01, Co71, Ha85, dM21, Mathlib20, Sh49, Ts70（7） | ✅ `## References`（L155） | ✔ 七条五项齐全 | 7/7 ✔ | 无 |

## 汇总

1. **悬空标签总数：26**（论文内去重后逐篇相加：5+9+8+2+2+0+0+0+0）。
   若严格只用任务书正则则记 **20**，差额 6 个是合并括号里的 AW08/AW09/Wi11/Wi14。
2. **无台账条目的引用总数：0**。15 个不同标签在 `references.md` 里全部有已核对条目，无一处 `⚠️ 无台账条目`。
3. **完全没有 References 段的论文：5 篇** —— p1、p2、p3、p4、p5（p1–p5 全文 `grep -i referen` 零命中）。

## 判断（只就引用闭合度，不评价内容）

- **可以直接送审（引用层面）：p6、p7、p8、p9**。四篇标签全部有文末条目、条目五项齐全、台账可查，零悬空。
- **不能送审：p1、p2、p3、p4、p5**。五篇一条 References 都没有，全部 26 个悬空标签。
  其中 p2（9 条）、p3（8 条）最重，且都在 Related work 里指名道姓引了古典结果，缺表等于让审稿人自己查。
- 补充：五篇缺表篇的标签**全部能**在 `references.md` 里直接抄到完整条目 —— 补齐是抄写工作，不是查证工作；但按纪律本表未代抄。
