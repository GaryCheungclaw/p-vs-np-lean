# CARD P2c · 三道屏障总账 `BarrierSummary.lean`（一条 import，三个定理并列）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，这条本来就短
- 新文件 `PvsNP/BarrierSummary.lean`

## 1. 目的
把三道屏障的**当前真实状态**收在一个文件里，每条一个具名定理、一句话说明、公理逐个 `#print axioms` 核对。
给 Gary 一份能一眼看完的东西，也给以后写论文当引用锚点。

## 2. 已知锚点（自己核实，别照抄）
- **相对化**：`Verifier.lean:75` `bgs_separation : ∃ B, OracleP B ≠ OracleNP B`；底层 `QueryDiag.lean:237` `exists_oracle_diag`
- **自然证明**：`NaturalFix.lean` `headline_dedevacuated`（`cdc6b17`）—— 已去空化，`hsize` 真用了；旧的 26 条空定理在 `NaturalBarrier.lean` / `NaturalNoGo.lean`，证否在 `SecureDagUnsat.lean`
- **代数化**：`AlgOracleSpace.lean`、`AlgQueryLower.lean`、`AlgCollapseWitness.lean`、`Möbius` 反演（自己 grep 确认名字与结论）

## 3. 任务（120–200 行）

```lean
-- 每条：一个 alias theorem + docstring 写清「它到底证了什么 / 没证什么」
theorem barrier_relativization : ∃ B, OracleP B ≠ OracleNP B := bgs_separation
theorem barrier_natural (前提照抄) : … := headline_dedevacuated
theorem barrier_algebrization … := …（按实际最强的现成结论）
```
- **docstring 必须诚实**：写清每条是「完整形式化」「部分」「只有平凡界」
- 末尾加一节 `-- 公理审计`，把每个 import 的主定理 `#print axioms` 结果抄成注释
- 如果某条根本没有可用的现成结论，**在文件里用注释写明缺口，不要造定理**

## 4. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不要把空定理当成果写进去

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.BarrierSummary` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 15 行）
首句：三条各自的实际状态（一句话一条）。
然后：哪些是 alias、哪些有缺口、commit、行数、EXIT、公理表。
