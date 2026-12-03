# CARD L6j · 今日收口笔记（不写 Lean，只出文档）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- 🔴 不写 `.lean`、不跑 build、不 commit 代码
- 🔴 只用 `git log --oneline -40`、`grep -nE '^(def|theorem|structure|inductive|abbrev)'`、`ls PvsNP/`
- 产出：`NOTES_SESSION_20261202.md`（≤ 150 行）

## 1. 要写的六节

### 1.1 今天新增的模块（按提交顺序）
表格：文件 | 行数 | 一句话作用 | 状态类型（有限/无限）| 是否满足 `Fintype`

### 1.2 表示决策（最重要，后面所有人都会踩）
- 布局 v1（`TapeL5g`，头标记与头符号分居）→ **弃用**，理由：挪头要 Θ(n)
- 布局 v2（`TapeV2`，`hd n` 就地标记）→ 采用
- 表 v1（`TableLayout`，一项一格、载荷不进带子）→ 机器读不了
- 表 v3（`TableV3`，五字段定长 k 位块）→ 采用
- 状态区：`st n` 单个 → `stateBlock k n`（`StateBlock`），k=1 时两者一致

### 1.3 已知的正确性陷阱（逐条）
- `δ` 在当前格执行，读下一格要多一步 ⇒ `d+2` 不是 `d+1`（L5i/L5l/L6c）
- `Fin (k+2)` 里 accept/reject 槽位要单独数，`k+1` accept 放不下（L6e/L6g）
- 状态里塞 `List` = 控制无限，不能用于空间论证（L5y → L6b 重做）
- 固定 accept 态下「state = n 且 accept」不可能，要拆成 run k / run k+1（L6d）
- `++` 左结合，别乱用 `append_assoc` 正常化（L6a）

### 1.4 成本记录
按线列：label、runtime、token（从今天报告里能查到的）。标出最贵三条。

### 1.5 还缺什么（对齐 `SPEC_MATCH.md` 与 `PLAN_UNIV.md`）
按依赖顺序列剩余机器，每台一句话。

### 1.6 明天开工建议（3 条，每条一句话）

## 2. 判据
- 引用的文件名/定理名必须真实存在（grep 过）
- 不确定的写「待核」，不要编

## 3. 报告（≤ 10 行）
模块数、最贵三条、明天建议三条各一行。
