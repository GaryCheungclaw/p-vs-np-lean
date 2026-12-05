# FILES.md — p9 投稿包里放什么、不放什么

基准：`paper/p9_two_rungs.md` → `paper/out/p9.tex` → `paper/out/p9.pdf`。
所有路径相对仓库根 `p-vs-np-lean/`。

---

## A. 要包含（随投稿走）

| 文件 | 角色 | 必需性 | 备注 |
|---|---|---|---|
| `paper/out/p9.pdf` | 主文 PDF，11 页 | **必需** | 68,944 字节，2026-12-05 13:11 由 `p9.tex` 经 tectonic（XeTeX）编出；无 Missing character、无 overfull > 20pt |
| `paper/out/p9.tex` | LaTeX 源 | arXiv 强烈建议；会议必需 | **自足**：无 `\input`、无 `\includegraphics`、无 `\bibliography`；仅用标准宏包（amsmath、amssymb、longtable、booktabs、unicode-math 等） |
| `paper/SUBMIT/abstract.txt` | 摘要纯文本，248 词 / 1,385 字符 | **必需** | 从 md 的 `## Abstract` 段逐字抽出；仅去掉 markdown 反引号与 `$` 定界符，词一个未改 |
| `paper/REPRO.md` | 复现说明（六步：装工具链 → 取 Mathlib 缓存 → 逐模块 build p6–p8 → 全量复核 23 个源文件 → 查公理脚注 → 复核 p9 的 5 个模块） | 建议附（作为 artifact 附录或补充材料链接） | 内含 pinned `lean-toolchain`（`leanprover/lean4:v4.35.0`）与 Mathlib rev |
| 作者 / 单位 | 正文作者与所属机构 | **必需（唯一硬缺口）** | `p9.tex` 的 `\author{}` 为空，PDF 标题后无作者行；投稿前必须填真实姓名与单位（不代填、不编造） |
| 仓库 URL `https://github.com/neardws/p-vs-np-lean` | 代码仓库 | 建议在正文脚注/致谢或投稿系统备注里给 | 只给链接，**不要把整个仓库打包塞进投稿附件** |
| `paper/p9_two_rungs.md` | 源 Markdown | 可选 | 只有目标平台接受 md 时才给；一般不用 |

### 关于"图"
p9 **没有任何图**：`p9.tex` 里 `\includegraphics` 计数为 0，无外部图片依赖。所以"图"这一项**不需要准备**。

### 关于参考文献
7 条（dM21、Mathlib20、Sh49、Ts70、Ha85、BW01、Co71）以**纯文本段落**形式写在文末 `References` 小节里，不是 BibTeX/`\cite`。好处：不需要 `.bib` 文件、不会有编译期缺引用。坏处：投稿系统若要求 BibTeX，需要手工补一份 `.bib`。

---

## B. 不要包含（内部文档 / 不进送审包）

| 文件 | 为什么不放 |
|---|---|
| `paper/ASSESSMENT_DEPTH4.md` | **评估文档，非论文**（114 行）；满是 `[需核实]` 与路线可行性判断，属内部决策材料 |
| `paper/AC0_ASSESSMENT.md` | 评估类笔记，不主张定理 |
| `paper/WIDTH_ASSESSMENT.md` | 宽度方向的内部评估 |
| `paper/COHERENCE_NOTES.md` | 内部一致性诊断（逐篇修改建议） |
| `paper/LANGUAGE_NOTES.md` | 内部语言/记号问题清单（333 行，含排版建议） |
| `paper/ATTRIBUTION_NOTES.md` | 归属与措辞审计，内部 |
| `paper/CITATIONS.md` | 内部引用核验台账，不是论文 |
| `paper/CLAIMS.md`、`paper/VERIFIED.md` | 内部主张/验证台账 |
| `paper/LADDER.md` | 内部阶梯进度表 |
| `paper/PLAN.md`、`paper/INDEX.md` | 内部计划与目录索引 |
| 仓库根下任何 `*_ASSESSMENT*`、`AUDIT*.md`、`NOTES_*.md`、`RESULT_*.md`、`CARD_*.md`、`HANDOFF_*.md`、`STATUS_*.md` | 全部是内部工作记录、审计、交接卡，**不送审** |
| `projects/frontier/p-vs-np-lean` 下的 `*.log`、`probe*.lean`、`*_ax.lean` 等实验残留 | 探索过程产物，不是 artifact 的正式部分 |
| `/tmp/pnp3/RESULT_AC.md` 及任何 `RESULT_*.md` | 内部子任务回调记录，绝不外发 |

> 判据：**只有 `INDEX.md` 里状态标"已机检/投稿候选"的 `pN.md` 与其 PDF 属于对外材料**；标"评估文档"的一律内部。
> p9 本身在 `INDEX.md` 里标的是「投稿候选」，可以对外；其余 p1–p8 是"未投（引用闭合）"，属另一批，不在本包范围。

---

## C. 一个容易踩的坑

`paper/out/` 目录里还有 `draft_v1.*`、`draft_v2.*` 和 p1–p8 的 tex/pdf。**投稿时只取 p9 那三个文件**，不要整个 `out/` 打包——否则会把早期草稿和别的论文一起发出去。
