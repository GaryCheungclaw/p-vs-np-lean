# CARD L5q · 施工图与接口审计（不写 Lean 证明，只出文档）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- 🔴 **本卡不写任何 `.lean` 文件**，不 commit 代码；只产出 `PLAN_UNIV.md`
- 🔴 只允许 `git log`、`grep`、`sed -n` 看**签名/定理名**，不许通读全文，不许跑 build

## 1. 要看的文件（只看头部与 `theorem`/`def` 行）
`SimStep.lean`、`SimStepExact.lean`、`XCfgSize.lean`、`TapeL5g.lean`、`LayoutInv.lean`、
`FindHeadTM.lean`、`SeekTM.lean`、`WriteTM.lean`、`CmpStateTM.lean`、`WriteStateTM.lean`、
`TableLayout.lean`、`MachineLayout.lean`、`SeqTM.lean`、`EnumTM.lean`、`TableLookup.lean`

（不存在的就跳过；用 `grep -nE '^(def|theorem|structure|inductive|abbrev) '` 抓签名）

## 2. 产出 `PLAN_UNIV.md`（≤ 200 行）
1. **依赖图**：谁依赖谁（mermaid 或缩进列表）
2. **能力清单**：现在已有机检的机器有哪些，各支持什么前提、步数界、空间界，一条一行
3. **装配缺口**：要造「一步模拟机」，还缺哪几台，按依赖顺序列出，每台给出**建议签名**（`def xxx : TM …`）
4. **布局风险**：现在的编码 `markL · 左带 · markH · 头符号 · markR · 右带 · markS · 状态区`，
   模拟一步要「把头往左/右挪一格」，需要交换记号。**明确判断**：这个布局能不能在不搬整段带子的前提下完成移位？如果不能，给出替代布局方案（含代价）
5. **下一步建议**：按「最便宜且解锁最多」排序，给 3 条，每条一句话理由
6. **风险清单**：`Pigeonhole.encode` 抢名、`TapeLayout.lean` 被占、`git commit -a` 事故、L5i/L5l 的 `d+2` 步差异 —— 都记下来，供后续卡引用

## 3. 判据
- 文档存在、≤ 200 行、第 4 节必须有**明确结论**（能 / 不能 / 需要改布局）
- 不许编造定理名，全部来自 grep 输出

## 4. 报告（≤ 15 行）
依赖图层数、缺口台数、第 4 节结论一句话、建议的三条各一行。
