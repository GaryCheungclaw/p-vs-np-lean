# CARD S2-N119 · 深夜总核验（不埋隐患的最后一关）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`5cf5a5f`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 任务：核验，不改逻辑

这一夜新增/改动了很多文件。**唯一目标**：确认明早交给 Gary 的东西没有一个假的。

按顺序做，每步都记录原文输出：

### ① 全库构建
```
lake build 2>&1 | tail -25
```
记录 job 数、EXIT、耗时。有红就报前 3 条错误，**不许改源码换绿**。

### ② 全库 sorry 普查
```
grep -rn ":= sorry\|:= by sorry\|admit\b" PvsNP/*.lean *.lean
```
期望：只有 `PvsNP/Main.lean` 的 `P_ne_NP`（故意占位）。多出一条就报。

### ③ 今夜新增文件逐个核
这批文件（存在才核）：

```
PvsNP/ReadSymbolTM.lean
PvsNP/InterpCost.lean
PvsNP/SimStepBridge.lean
PvsNP/CarryTradeoffSharp.lean
PvsNP/SliceGapProbe.lean
PvsNP/NaturalMinimal.lean
PvsNP/AlgWorldSeparation.lean
PvsNP/AlgBarrierConditional.lean
PvsNP/AlgOracleSpace.lean
PvsNP/MobiusInversion.lean
PvsNP/SavitchCore.lean
PvsNP/NondetTM.lean
PvsNP/CfgCode.lean
PvsNP/SecondStepLedger.lean
PvsNP/SecondStepLedger.lean
```

对每个文件：
- `wc -l`
- `lake env lean <file>` 退出码
- 文件里所有 `theorem` 的 `#print axioms` 是否 ⊆ `{propext, Classical.choice, Quot.sound}`（抽 3 条即可，不要全跑）

### ④ `check_docs.py`
原样贴输出。必须 `OK`；报出问题只准改**文档**（注释/表格），不许放宽检查器、不许加白名单。

### ⑤ 虚假声称普查（这条最重要）
在这批文件里搜这些词，逐个看上下文是否夸大：

```
grep -rn "证明了\|已证\|无条件\|多项式\|O(" 上述文件
```

判定标准：
- 「无条件」只能出现在确实是零前提的定理旁
- 「多项式」不能用来描述**总时间**（只能是每步/位宽）
- 「O(...)」必须是显式常数界，不能是手挥

发现夸大 → 改注释（只改注释），并在汇报里列出来。

### ⑥ git 状态
```
git status --short
git log --oneline -20
```
要求：工作树干净（没有未提交的 `.lean`）。有未提交就报，不要擅自提交别人的文件。

## 2. 硬约束

- **只准改注释/文档**；不许改任何定理陈述或证明体
- 不许 `git add` 别人的未跟踪文件；不许 `git stash`、`git checkout`、`git reset`
- 发现的逻辑问题**只记录不修**（留给对应线）
- 单独一次 commit（若改了注释）

## 3. 汇报格式

1. `lake build`：job 数 / EXIT / 耗时 / 错误（如有）
2. sorry 普查结果（几条，在哪）
3. ③ 的表格：文件 / 行数 / exit / 公理
4. `check_docs.py` 原文
5. ⑤ 发现的夸大：几条，逐条（文件:行 / 原话 / 改成什么）
6. `git status` 是否干净
7. 一句话：**明早能对外说的 / 不能说的**各一句
