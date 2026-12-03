# CARD P1 — 把 13 张卡拼成论文骨架

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
产出：`PAPER_OUTLINE.md`（唯一可写文件，仓库根目录）

## 输入（只读，不许改）
卡片：`CARD_A25_relativizationBarrier.md`、`CARD_A34_naturalProofsPackage.md`、`CARD_A37_twoRoutesAgree.md`、`CARD_A38_cellDagFamily.md`、`CARD_A39_gateCountBound.md`、`CARD_A40_generalLocalRule.md`、`CARD_A41_spaceTimeDagGen.md`、`CARD_A42_dagGenEval.md`、`CARD_L15h_zeroBlock.md`、`CARD_L15i_anyK.md`、`CARD_L15m_phaseGap.md`(若有)、`CARD_L15n_blockWidthBound.md`、`CARD_L15o_bandPrecondition.md`、`CARD_L15p_capstone.md`、`CARD_L15q_bandSuffices.md`、`CARD_L15r_k14.md`
Lean 文件：`PvsNP/` 下对应模块（只 `grep` 定理名，不许整文件读）

## 产出格式（`PAPER_OUTLINE.md`）
1. **一句话主张**：这篇能说什么、不能说什么（照 MEMORY 铁律：只能说「形式化验证了一个 BGS 方向塌缩定理 + 三道屏障中的相对化已形式化」，绝不能说证明了 P≠NP）
2. **章节表**：每节 → 引用的定理（文件名:行号 + 定理名）→ 该定理是「已证」还是「带前提」
3. **依赖图**：ASCII 箭头图，标出哪条是根（`pspace_subset_OracleP_unconditional_final`）
4. **前提清单**：把所有 `UpspaceSliceGap` 之类具名条件列出来，逐条说明「为什么要它 / 去掉它会掉什么」
5. **未闭合缺口**：三条（任意 c 写回、任意带长读集上界、溢出归零）现状
6. **可复现命令**：逐条 `lake env lean xxx` / `lake build` / `#print axioms` 清单，别人照抄能验

## 硬规矩
- 只写 `PAPER_OUTLINE.md`，**一个 .lean 文件都不许改**，不许 git add 任何 lean 文件
- 提交只 `git add PAPER_OUTLINE.md`
- commit message：`P1 论文骨架: 章节表+依赖图+前提清单+缺口; 数字<卡数>≠<节数>; 未改任何lean`
- 所有定理名必须真实存在（用 `grep` 核，不许凭卡面文字编）

## 报告（≤8 行）
几个章节｜引用多少条定理（其中带前提几条）｜根定理是哪条｜三条缺口写清没有｜commit｜行数｜有没有编造定理名（必须答没有）
