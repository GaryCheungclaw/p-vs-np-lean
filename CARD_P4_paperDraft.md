# CARD P4 — 论文英文初稿 `paper_v1.md`

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
产出：`paper_v1.md`（**只许新建这一个文件**；一个 `.lean` 都不许改）

## 依据
`PAPER_OUTLINE.md`（commit `1dd06fe`，598 行）已经把所有章节、定理、行号、数字总表、缺口清单写全。这张卡把骨架变成能读的英文正文。

## 硬要求
1. **必须只用库里真有的定理**，每条 cite 写成 `File.lean:line`（行号 grep 现查）
2. **任何还没证出来的东西**，写成 `[TODO: 见 open problem]` 并单列进 §Limitations，**不许写成已证**
3. 统计口径照 `PAPER_OUTLINE.md`：96 条已证 / 50 条带前提（若与当前库不一致，以 grep 现数为准并报出差异）
4. 三屏障那一节照 `BARRIER_CLOSEOUT.md` 的三档措辞（已证 / 条件式 / 未证）
5. 全文禁止出现「we prove P ≠ NP」类表述；允许的只有「BGS 方向的塌缩定理（一端无条件）」+「三屏障中两道无条件、一道条件式」
6. 不要编参考文献页码卷期；只写已知名的经典（Baker–Gill–Solovay 1975、Razborov–Rudich 1997、Aaronson–Wigderson 2009、Savitch 1970、Cook 1971），不带卷期页；拿不准的不写

## 结构（照这个顺序）
1. Abstract（≤180 词，必须写清：形式化了什么、什么无条件、什么是条件式、什么是 open）
2. Introduction（问题、为什么机器可检验有价值、本文边界）
3. Formal setup（机器模型、带、局部规则、DAG 模型）
4. Collapse theorem（步骤 1 收口：`pspace_subset_OracleP_unconditional_final`，以及 `UpspaceSliceGap` 这个具名前提）
5. Savitch machine line（块、相位、天花板、端点圈、`2^w−2` 与 `2^w−1` 两条界、4/5 位线与 `Q24 ≠ Q18` 的诚实说明）
6. DAG line（`dag_end_to_end`，`318t²`，逐格对齐）
7. Barriers（三档：相对化无条件、自然证明、代数化条件式）
8. Limitations and open problems（至少：`ReadsWithin` 假设、端点圈回卷无闭式、`alg_collapse_world_exists` 及其结构化反例、`Q24` vs `Q18` 未统一）
9. Reproducibility（`lake build` 命令、Lean 版本、公理表检查命令）
10. §Appendix A 数字总表（照着 PAPER_OUTLINE 的 13 个数，每个带出处）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`；只读文件不要改
- 只 `git add paper_v1.md`
- 篇幅目标 2500–4000 词，宁短不虚
- 不许写「显著提升」「重要突破」这类评价词
- commit message：`P4 论文英文初稿: 10节+附录数字表; <已证条数>≠<旧53>; 未改任何lean`

## 报告（≤9 行）
字数｜几节｜cite 了多少条定理｜有没有把未证的写成已证（自查结论）｜数字条数｜commit｜有没有编参考文献｜口径守住没有
