# CARD P6 — 照审计修稿，出 `paper_v2.md`

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
产出：`paper_v2.md`（新文件；`paper_v1.md` 与所有 `.lean` 不许改）

## 输入
1. `AUDIT_paper_v1.md`（commit `6b3f079`）：致命 6、重要 11、次要 12
2. `paper_v1.md`（commit `77aaf4d`）

## 要做
**逐条处理致命 6 条**（审计原文点名了位置，照它改）：
- 3 条引用在 `3a66e0a` 不存在 → 换成现 HEAD 上真实存在的定理行号，或删掉该句
- `d ≥ 3` 归错定理 → 改挂正确的定理，或降级成「未证」
- `Q18` 的 `w4_normal_laps` 给 `Q24` capstone 背书 → 拆开，不许跨国背书
- `k ≤ 2^w−2` 与 `penultimate_general` 自相矛盾 → 统一口径（写清哪条是 `2^w−2`、哪条是 `2^w−1`）
- 417 的「上界/实际」方向反了 → 改成正确方向（424 是严格上界，417 是实测）
- 「∃B 分离」被说成相对化屏障 → 改回准确表述（那是分离见证，屏障要的是「无法相对化证明」）

**重要 11 条全改**，其中必须有：
- `lake build` 现在的真实状态写对（我已修仓库完整性，现 HEAD 是 4432 jobs 绿；稿子里任何「全库绿」的说法必须带 job 数与 commit）
- §8 两条跑不通的命令改对
- A45 只到「位向量 + 块读数 + 状态码」粒度，**不许写 cell-by-cell**
- 4 处前提漏写补齐（`ReadsWithin`、`HSpace`、`lap_closed` 的 `k+1 < 2^w−1`、`UpspaceSliceGap`）
- 6 个 `Algebrizing` 谓词要有定义或明确标「未定义/未证」
- 421、96/50/149、65280、非空性这些数：有出处就挂，没有就删

**顺手把两处新事实写进去**（今晚新出的）：
- `Q24`/`Q18` 差 `21 + 22k`（`Q24Extra22.lean`，commit `09f673d`），不是「每圈 22」
- 4 位线与 5 位线同主表同公式、不同机器（`Q24VsQ18.lean`，commit `e814a82`）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只新建 `paper_v2.md`；只 `git add paper_v2.md`
- 一条 `.lean` 都不许改；不许改 `paper_v1.md`
- 引用行号一律 grep 现查；查不到就不写
- 时限 **25 分钟**：到点不论改完没改完，先把已完成部分提交，报告里说清还剩几条
- commit message：`P6 paper_v2: 修致命<数量>+重要<数量>; 数字<改后条数>≠<原>; 未改lean`

## 报告（≤9 行）
致命改了几条、剩几条｜重要改了几条、剩几条｜新增两处事实写进去没｜字数｜commit｜行数｜有没有编行号｜口径守住没有
