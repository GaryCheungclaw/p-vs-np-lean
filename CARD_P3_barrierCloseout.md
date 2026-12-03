# CARD P3 — 一页收口文档 `BARRIER_CLOSEOUT.md`

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
产出：`BARRIER_CLOSEOUT.md`（**只许新建这一个 md**）

## 要求
一页，能直接贴进论文附录或发给导师看。不写废话，不写「我们努力了」这类。

## 结构（严格照这个顺序）

### 1. 一句话结论
格式：「三屏障中，两道无条件机器可检验、一道条件式、一条 open problem。」
然后用一句说清这个库**不能**声称什么（不能声称证明了 P ≠ NP）。

### 2. 主表（一行一道屏障）
| 屏障 | 定理（文件:行号） | 状态 | 前提 | 去掉前提会掉什么 |
|---|---|---|---|---|
| 相对化 | 现查 | 已证（无条件） | 无 | — |
| 自然证明 | 现查 | 已证 | 现查（密度类前提） | 现查 / 写清 |
| 代数化 | 现查 | **条件式** | `∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A` | 现查 |

行号全部 `grep -n` 现查，不许照抄卡片。

### 3. 三条附注（各 1–3 行）
- 为什么第三道必须谈代数化而不是相对化（引 `barrier_collapse_not_relativizing`，给行号）
- 自然证明那条为什么不是空对空（引 `barrier_natural_not_vacuous`，给行号）
- 代数化那条约定的诚实登记在哪（`AlgBarrierConditional.lean` §8，给行号）

### 4. open problem（写死，不许含糊）
- 名字：`alg_collapse_world_exists`
- 一句话：现有坍缩见证落不进 `algOracleBit` 的像，因此逆否引擎只能作用于代数见证
- 现状三连：库里**不假设**它、**不把它写成定理**、**不塞 axiom**
- 如果它被证成会发生什么：`barrier_algebrization` 从条件式变无条件

### 5. 复现命令（照抄能跑）
```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/BarrierSummary.lean
lake env lean PvsNP/AlgBarrierConditional.lean
lake build PvsNP.BarrierSummary
# 公理检查
grep -n "#print axioms" PvsNP/BarrierSummary.lean
```

### 6. 对外一句话（英文版也写一条）
中文：「本工作用 Lean 4 形式化验证了一个 BGS 方向的复杂度塌缩定理（一端无条件），并把三道已知屏障中的相对化、自然证明形式化为定理、代数化形式化为条件式。」
英文同义。

## 硬规矩
- 🔴 一个 `.lean` 都不许改；只新建 `BARRIER_CLOSEOUT.md`
- 只 `git add BARRIER_CLOSEOUT.md`
- 不要 `ls` 仓库；定理名一律 grep
- 全文不许出现「证明了 P ≠ NP」（除否定句）
- 篇幅控制在一页（≈80 行内）
- commit message：`P3 三屏障一页收口: 2无条件+1条件式+1openProblem; 数字3≠2; 未改任何lean`

## 报告（≤8 行）
几行｜表格三行状态各是什么｜open problem 写清没有｜有没有编造行号｜commit｜行数｜口径守住没有
