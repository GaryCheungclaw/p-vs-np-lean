# 夜班总结 2026-12-04（02:00 - 现在）

Gary 02:07 下令：一直做，直到他叫停。09:45 汇报已删。这份是随时可看的底账。

## 一、第二步：完工（四个检查器，5 个模块）

| 模块 | con-leche | con-ron | lean4lean | leanchecker |
|---|---|---|---|---|
| CollapseExactD0Final | 397,993 | 397,993 | 18 条 | RC=0 |
| AlgCollapseUncond | 390,142 | 390,142 | 9 条 | — |
| SavitchCore | 389,429 | 389,429 | 78 条 | — |
| ExactPrinter | 396,396 | 396,396 | 18 条 | — |
| SpaceSim | 389,845 | 389,845 | 109 条 | — |

- 两个独立 K 内核（con-leche / con-ron）条数**逐字相等**，这是核心证据。
- ⚠️ lean4lean 不是独立内核（olean 级重放，只查本模块声明），口径已写进 VERIFY.md。
- ⚠️ nanoda 放弃：全量导出峰值 17.7GB，无检查点，kill 等于全废。
- 一键复现：`bash scripts/reproduce.sh`。

## 二、第三步：三条线都出东西，但不是"证明"

### 真东西
- **BGS 侧**：`RouteBGS.lean` 把 BGS 拆成两条义务；`BGSStage.lean` 用仓库既有的 `QueryDiag` / `Verifier` 把两条都点亮，零假设。
- **"容易一半"变成机器**：`TestLangInNP.lean`，验证机 `|y|+2` 步停机。
- **屏障见证**：分离方向无条件（`bgsOracle`），坍缩方向压在 `SliceGapFor codeOracle2`（没有无条件版，我原先的判断是错的）。
- **自然证明计数内核**：`large + useful ⇒ 至少一半真值表无小电路`；附带发现仓库 `Natural.Large` 与内核 `Large` 不是同一个量。
- **代数化工具层**：多线性扩展（一致/次数≤1/唯一）、代数化 oracle 第一层、Schwartz–Zippel 三形态、自校正引理（坏 z ≤ (d+1)·#B）、全随机版失败概率 ≤ (d+1)/|F| + (d+1)ε。
- **PSPACE ⊆ DSPACEStrict 的攻坚**：时钟层全部证完（整点停机、空间 C+A+3、∃d' 算术），但判定层被一条**不可能性定理**挡住：状态不携带符号时映射非单射，任何单射编码都做不到"一趟=一步"。

### 三处"看着像进展、其实是空真"的东西（红队 + 车道自己抓出来的）
1. `PayloadStepGap` 被证明**不可满足**（`payloadStepGap_false`），所以 `pspace_subset_dspaceStrict_of_payloadGap` 是真空条件式。
2. `RouteWilliams.lean` 的 `EasyWitness` 直接定义成结论需要的蕴含，主定理是一句三段论。
3. `barrier_pair` 的坍缩半边需要 `SliceGapFor codeOracle2`，不是无条件。

活缺口现在是 `BlockLapGap`（已证非空，有具体实例 `exDec_blockLapGap`）。

## 三、文档

- `CLAIMS.md`：主张分档，C1-C8 + K1-K3，每条带 Lean 名
- `REDTEAM.md`：红队逐条攻击，5 ✅ / 3 ⚠️ / 0 ❌
- `SEMANTIC_BRIDGE.md`：我们证的类与教科书差多少，对外口径与禁止措辞
- `AUDIT.md` + `AUDIT_REVIEW.md`：40 条定义 + 语义审计（两条高风险口径）
- `PAPER_DRAFT.md`：英文技术报告，约 8300 词
- `VERIFY.md` + `VERIFY_RUNS.md`：检查器实测
- `README.md`：三十秒版本

## 四、我今晚犯的错（都记了）

1. 任务书里写"用 P⊆NP⊆PSPACE 夹出等号"，错（需要 SliceGapFor）。
2. 写"至少一半 ⇒ 补集非空"，错（P=univ 反例）。
3. 写 `log2(configCount)` 的界，差 1（(13,30,2) 就是反例）。
4. 设计的 `StepTrace` 接口与计数器不相容（f 与 t 无关）。
5. `PayloadStepGap` 接口要求全 Cfg 单射，本身不可满足。

→ 已写进 AGENTS.md 第 5 条：**写进任务书的数学前提必须先代具体数字验一遍**。

## 五、正在跑

N33：把 `blkStep` 装成真 TM 的常数步一趟，攻 `BlockLapGap`。有结果会记在这里。
