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

## 五、04:40 状态

`PSPACE ⊆ DSPACEStrict` 这条线今晚从"抽象接口"走到了**一台真机器**：

- `PvsNP/ScannerBlock.lean`：单块 3 步、m 块 3m 步（闭式 + `#eval`）
- `PvsNP/ScannerStep.lean`：任意 δ 驱动 5 格一步，`run 9`，8 步不停（紧）
- `PvsNP/WindowBridge.lean`：块↔窗双向往返、6 格窗 `run 11`、定位机 `|pre|+1`
- `PvsNP/LapMachine.lean`：三相位串联成真机器 `N`，**`lap_run_closed`：一趟 = `2n+14` 步，逐字等式，且 `2n+13` 未停机**
- 实测：6 格 26 步、9 格 32 步，各少一步都停不了

布局层试了三种，每种都被 Lean 证明了一个不同的障碍：

| 布局 | 每趟成本 | 带长 | 死在谁手里 |
|---|---|---|---|
| 原地（LapMachine） | `2n+14` 等式、双侧紧 | 每趟 **+1** | `lap_space_succ` |
| 滑窗（SlideWindow） | `17` 常数步 | **严格不变** | 每趟**吃 1 格**，T 趟要垫 T 格 |
| 指针（PointerLayout） | `4n+14` | `2n+3` **严格不变** | 编码接口本身 |

最后一击：`PtrData.lean` 证了 `not_forall_lapTMData` —— `encOf` 把状态编码成 accept/reject 标签，这标签在 `step` 下是不动点，于是编码格局**恒停**，`hlap` 逼出「磁带冻住」。反例 `flipDec`。

⇒ `PSPACE ⊆ DSPACEStrict` 今晚没拿到，而且不是"再补几条引理"的问题：这套编码接口必须重做（独立 halt tag），或者换整个模拟方案。

**后续（06:00-06:15）**：编码修好了（`HaltTag.lean` 三值 tag，`encH_step` 逐字，`pickDec_contrast` 证同一个判定器 `¬LapTMData ∧ StepData`），但 `StepData` 的字段只谈 `s.M` 自己的停机 ⇒ 对永不停机的判定器仍被证否（`not_forall_stepData`）。正路是给**新机器 N** 记停机账：计数器机器已全证（`CounterSim.lean`：`(n+1)(2B+3)` 步内必停，判定真/假两条 iff）。

**06:47 最后装配的结果**：`spM` 不能当 `StepTracePoly` 的 `N`，而且是证否不是没证 — `spM.inp` 把输入抹成空白（`spM_init_length_only`），指针布局初始化 8 步就到 `rej`，而 `lapCost ≥ 18`，第一趟都走不完（`ofSM_init_rej`）。垫片交换、退化接受支、`StepTracePoly ⟺ StepLap` 三条都补上了。需要的是一台 `inp` 保输入、第一趟内建定宽带面的机器（N50 在做）。

**07:00 收工状态（诚实版）**

`PSPACE ⊆ DSPACEStrict` **无条件没拿到**。到现在位置：

- 计数器层：全证（`CounterSim.lean`，`(n+1)(2B+3)` 步内必停，判定真/假两条 iff）
- 空间计数器层：全证（`SpaceCounter.lean`，`usedSpace = Cfg.space`，溢出即拒，预算内逐趟一致）
- 编码层：修好了（`HaltTag.lean` 三值 tag），并证了 `StepData` 只谈 `s.M` 自己 ⇒ 全称假（`not_forall_stepData`）
- 装配层：`StepTracePoly ⟺ StepLap` 双向等价已证
- 剩下的是"三机复合"：布局趟（已证单带必须右→左处理、代价 `Θ(n²)`，`c` 要升到 `max d 2`）+ 模拟一步 + 计数器自停，几千行工程量，不是补引理

**四条障碍都是机器可检验的**：空真接口（`payloadStepGap_false`）、非单射（`lapTM_accept_eq_reject`）、每趟增长（`lap_space_succ`）、编码恒停（`not_forall_lapTMData`）。

另外收编了三份外部产物：`ACC0Syntax.lean`（ACC⁰ 的可判定语法层，1008 行）、`ACC0ToWilliams3.lean`、`ProofSystemReal.lean`。

## 六、重复派卡问题

今晚有 4 次两条线做了同一张卡（restriction_generic 两次、lap 两次、Williams 三次）。产物都放 `archive/duplicate_20261204/`。
原因：我在收到车道报告前就重派。以后派卡前先 `ls PvsNP | grep -i 关键词`。
