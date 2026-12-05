# README_SUBMIT — p9 投稿包（只准备，未提交）

对象：`paper/p9_two_rungs.md`
标题：*Two Rungs of a Ladder: Machine-Checked PARITY Lower Bounds at Depth Two and Depth Three*
规模：全文 4,569 词（正文 4,410 + References 159；`wc -w`），PDF 11 页（`pdfinfo out/p9.pdf`），文末 References 7 条，`\cite` 0 处（引用为文末纯文本条目）。
状态：**未投**。本目录只做投稿准备，不含任何已发出动作。

---

## 1. 建议投稿目标（3 个候选）

### 候选 A：arXiv（primary `cs.CC`，cross-list `cs.LO`）— 首选
- **定位**：预印本，不做同行评审，先占时间戳；`cs.CC`（计算复杂性）与 `cs.LO`（逻辑）都贴题。
- **是否需要 endorsement**：**可能需要**。arXiv 对首次在该分类提交的作者常要求 endorsement（由该分类已有的作者背书）。是否已具备，`[需核实]`：登录 arXiv 后看 `cs.CC` 分类页的 "endorsement" 提示即可确认。
- **是否要 LaTeX 源**：PDF 可以直接交，但 `cs` 类**强烈建议交 LaTeX 源**（arXiv 自行编译，读者可取源码）。本包的 `out/p9.tex` 已自足，可直接上传。
- **是否要分类号**：arXiv 分类号必填（`cs.CC` primary + `cs.LO` cross-list）；ACM/MSC 分类号**可选**，不填也能过。
- **摘要**：纯文本，单段，有长度上限（约 1,920 字符）。`abstract.txt` 为 1,385 字符，安全。
- **许可**：提交时选一个 license（默认 arXiv 非独占许可；也可选 CC BY 4.0）。**这一步是必选，不能跳过**。
- 备注：数学/CS 预印本通常不排除后续投会议/期刊（具体以目标刊物政策为准，`[需核实]`）。

### 候选 B：Cryptology ePrint Archive（IACR）
- **定位**：密码学预印本库，免费、无需费用、moderator 过一遍形式即上线。
- **契合度**：`[需核实]` —— 本文是电路复杂性下界（PARITY、De Morgan 电路），不是密码学构造，**主题偏边缘**；如果编辑认为不属于密码学范畴可能被拒收。仅作为"想要快速公开 + 拿到稳定 URL"的备选。
- **是否需要 endorsement**：不需要（ePrint 无 endorsement 机制）。
- **是否要 LaTeX 源**：**只收 PDF**，不要求也不接收 LaTeX 源。
- **是否要分类号**：无分类号要求。
- **许可**：IACR ePrint 要求以 CC BY 4.0 发布（`[需核实]` 当前条款文字）。

### 候选 C：ITP 或 CPP（形式化 / 机器检验方向会议）
- **定位**：ITP = International Conference on Interactive Theorem Proving（Springer LNCS）；CPP = ACM SIGPLAN Conference on Certified Programs and Proofs。两者都**确实存在**，且都以"机器检验的数学/软件正确性"为主题，本文的卖点（Lean 4 机检、无 sorry、仅三条默认公理）正对口。
- **是否需要 endorsement**：不需要（会议投稿走 EasyChair/HotCRP）。
- **是否要 LaTeX 源**：**要**。两个会议都要求用其官方 LaTeX 模板（ITP 用 `lipics`/`llncs` 系，CPP 用 ACM `acmart`，`[需核实]` 当届模板），需要把 `p9.tex` 改套模板。
- **是否要分类号**：不要分类号；要 **keywords**（3–5 个，如 "circuit lower bounds", "PARITY", "Lean 4", "formal verification"）。
- **其他**：有**固定截稿日期**（`[需核实]` 下一届 deadline）与页数上限（通常正文 12–16 页，`[需核实]`）；需要匿名或双盲（`[需核实]` 当届政策）。本文 11 页在多数上限之内。
- 备注：会议论文与 arXiv 预印本可并存（多数会议允许预印本先行，`[需核实]` 当届规定）。

> **不建议**：投任何具体期刊。本文自述"深度 2 是已知结果重做、深度 3 精确计数是 artifact、不是分离结果"，投期刊的期望值低，且期刊名不经核实不宜写死。

---

## 2. 提交所需材料清单

| # | 材料 | 本包是否已有 | 位置 / 说明 |
|---|---|---|---|
| 1 | 主文 PDF | ✅ 有 | `paper/out/p9.pdf`（11 页，61,289 字节，2026-12-04 22:16 生成） |
| 2 | LaTeX 源 | ✅ 有且自足 | `paper/out/p9.tex`（33,603 字节；无 `\input` / `\includegraphics` / `\bibliography`） |
| 3 | 摘要纯文本 | ✅ 有 | `paper/SUBMIT/abstract.txt`（248 词 / 1,385 字符） |
| 4 | 作者信息 | ❌ **缺** | `p9.tex` 里是 `\author{}`（空）、`\date{}`（空），标题也只是 `\section{}`。**`[需补：作者与单位]`**——不编造。 |
| 5 | 分类号 | ⚠️ 待定 | arXiv 需 `cs.CC` + `cs.LO`；会议不需要分类号，需要 keywords |
| 6 | 许可协议 | ⚠️ 待选 | 提交时勾选；arXiv 默认非独占许可或 CC BY 4.0 |
| 7 | 代码/artifact 说明 | ✅ 有素材 | `paper/REPRO.md`（六步复现）+ 仓库 `https://github.com/neardws/p-vs-np-lean` |

---

## 3. 提交前必须补的三件事

1. **作者与单位**：现在 `\author{}` 是空的。要写什么名、什么单位、要不要邮箱，由 Gary 定。**我不代填、不编造。**
2. **标题层级**：`p9.tex` 是 pandoc 生成的，标题被塞进了 `\section{...}`，`\title{}` 是空的。arXiv 提交时会单独让你填 title，问题不大；但如果改投 ITP/CPP，**必须把标题挪进 `\title{}` 并套模板**。
3. **页码/页数口径**：本文 PDF 是 **11 页**（不是 8 页）。若目标会议有 12–16 页上限，仍够；若上限更紧，需确认。

---

## 4. 一句话判断

PDF + LaTeX 源 + 摘要文本**都齐了，可以随时交 arXiv**；唯一硬缺口是**作者信息**。投会议则还差"套模板"和"截稿日期核实"。
