# CARD L5x · 表项匹配机：先出设计，不写证明

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- 🔴 本卡**不写 `.lean`**，不跑 build（`lake env lean` 也不要），不 commit 代码
- 🔴 只允许 `grep -nE '^(def|theorem|structure|inductive)'`、`sed -n` 看签名与前 40 行
- 🔴 不碰 `WriteStateTM.lean`（别人未收口）
- 产出：`SPEC_MATCH.md`（≤ 120 行）

## 1. 要看的东西（只看签名 + 文件头注释）
`TableLayout.lean`、`Unary.lean`、`Code.lean`、`CmpStateTM.lean`、`TapeV2.lean`、`MachineLayout.lean`

## 2. 要回答的问题（按顺序，每节结论先行）

### 2.1 表现状
现在表项在带子上长什么样？（`TSym.e q a q' a' d`，五个自然数是**裸数字**，不是一元串）
→ **结论**：机器能不能直接比两个裸数字？不能的话，绕法是什么？

### 2.2 三条绕法，各自代价
- A：把 `TableLayout` 改成字段写成一元串（`un q ++ [sep] ++ …`），重证往返（估行数）
- B：不改表，另造一台「把裸数字展开成一元串」的机器（估行数 + 步数）
- C：不改表，用「数字 → 定长码 `code`」并在表里存定长块（估行数）
每条给：改动文件数、预估行数、对下游（`MachineLayout`/`SpaceBudget`）的影响

### 2.3 推荐方案 + 理由（一句话）
### 2.4 匹配机的精确规格（按推荐方案写）
- `def matchEntTM : TM …` 建议签名
- 状态列表（每个状态一句话职责）
- 不变量（扫描到第几条、当前字段、已比对到哪）
- 步数公式（用 `表项数 × 字段宽` 表达）
- 需要哪几条已有机检引理支撑（逐条列定理名，必须真实存在）
- 明确哪些是**做不到**的（例如「一台机器里同时做加法」）

## 3. 判据
- 每节结论先行，不写空话
- 引用的定理名必须来自 grep 实际输出，不许编

## 4. 报告（≤ 12 行）
推荐方案一句、预估行数、规格里最不确定的一点。
