# CARD S2-N124 · 把「还差什么」写成可机检的账（`OpenGaps`）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`4686c61`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 目标

今晚做了很多，缺口散落在各文件注释里。要有一份**单一事实来源**：
每一条未完成的缺口，写成 `def … : Prop`（**只登记，不断言**，沿用库里
`Algebrizing_not_impl_relativizing` 的惯例），并注明它挡住哪条结论。

## 2. 产出 A：`PvsNP/OpenGaps.lean`（150–250 行）

只放 `def`、`abbrev`、`#check`、以及**零前提的平凡引理**（比如「某缺口 ⇒ 某结论」如果本来就成立）。
**不许**出现任何声称已解决的定理。

要登记的缺口（按实际已机检的结论写，名字可调）：

```lean
/-- ① 相对化：坍缩方向的唯一缺口（= Savitch 核心） -/
def SliceGapOpen : Prop := SliceGapFor codeOracle2

/-- ① 的 Savitch 抬升还差的三段 -/
def SavitchStackMachineOpen : Prop := …      -- 递归栈 + 逐格局空间账还没写
def SavitchSpaceAccountingOpen : Prop := …   -- Cfg.space 与 doublingSpace 的桥

/-- ③ 代数化：缺口 1（求值机）、缺口 2（查询下界） -/
def AlgOracleEvaluatorOpen : Prop := …       -- foldSum 还没实现成 SpaceDecider
def AlgQueryLowerBoundOpen : Prop := …       -- 只有平凡界 ≥1

/-- ③ 的语义前提（软版定义偏弱导致） -/
def AlgCollapseWorldOpen : Prop := AlgCollapseWitness …    -- 只登记
```

每条都要配一行注释：**它挡住哪条对外结论**（例如「挡住：`∃A, P^A=NP^A` 的无条件化」）。

再写一组「账本定理」（真证，但都是同义反复级别的桥）：
```lean
theorem rel_gap_blocks_unconditional_collapse :
    ¬ SliceGapOpen → ¬ (∃ A, OracleP A = OracleNP A)   -- 若真有这条逆否就写；证不出就别写
```
⚠️ 这种桥**只许写能真证的**。证不出就只留 `def` 和注释。

## 3. 产出 B：`OPEN_GAPS.md`（100–200 行）

一张表，每行：缺口名 / 挡住什么 / 现在到哪一步（已机检的部分）/ 估计工作量 / 是否需要新数学。

最后一节「**明早能对外说的 / 不能说的**」各三条，必须与代码一致。

## 4. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`
- 只新建这两个文件；不改任何已存在文件（N119 正在核验、N123 正在改 `CfgCode.lean`）
- 单独一次 commit，只含这两个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/OpenGaps.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 引用已有定理名一律先 `grep` 确认；**写错名字就是编译失败**

## 5. 汇报格式

1. commit + 行数
2. 登记了几条缺口，逐条一句话
3. 有没有真证的桥定理（列出来）；没有就写「零」
4. lean 退出码
5. `OPEN_GAPS.md` 的「不能说的三条」原文
