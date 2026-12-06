# 死文件清点（C29 · 2026-12-07）

**方法**：`scripts/deadfiles.py`，纯静态。三类：清单内（`verify_all.sh` 的 152 条）／被依赖（不在清单但被 `import PvsNP.X`）／孤儿（两者都不是）。

**一句话结论**：1696 个 `.lean` 里，**1234 个是被依赖的活文件**（必须留），**310 个孤儿共 4.5 MB**（候选归档），清单只覆盖 152 个。

## 判据与建议（**不执行，只建议**）

1. **孤儿 ≠ 死**：这 310 个里很多是「一次性实验」或「子线交卷后没接线」的成果（例如 `PrepClose`、`CollapseDecodeMark5` 这类大文件，头部写着具体卡号，明显是完成过的工作）。**归档前必须逐个看头部**，不许批量移。
2. 建议分两批：
   - 批 A（低风险）：孤儿 + 最后改动早于 2026-11-25 + 字节 < 5 KB → 约百余个，可移 `archive/orphans_20261207/`。
   - 批 B（需人眼）：孤儿 + 体积 > 30 KB（如 `PrepClose` 84 KB）→ 逐个确认是否该接线进清单或删。
3. **`Haken*` / `Resolution*` 的孤儿不进建议**（另一条线在管，避免撞车）。
4. 这份报告**不动任何文件**；真要归档时用 `git mv`，可回退。

## 明细

总 .lean 文件 1696
清单内 152
被依赖（不在清单） 1234
孤儿 310，共 4.5 MB

| 文件 | 字节 | 头部 | 最后改动 |
|---|---|---|---|
| `PrepClose` | 84015 | # P15 `PrepClose`：`stepHTM` 出口 → 下一回合入口（Cards 1） | 2026-11-29 |
| `CollapseDecodeMark5` | 71026 | # L283 · 解码机升到 5 符号字母表（`Fin 5`）：数据位 `false` 与终止符分离 | 2026-12-01 |
| `PolyNTIMECombineAlphaFree` | 60307 | # E33：拆掉 `CompatPair` 的字母表限制 —— 任意两台机器的并 | 2026-12-04 |
| `HeadTM2` | 59645 | # G5c：头部解析机 `headTM2`（读 `S, n, z, k, m` 五段） | 2026-11-27 |
| `CheckCompiled` | 57366 | # E19：把 `assignCheck` 的长度相 + 揭相（揭晓相）真的建成有限转移表 | 2026-12-04 |
| `StepLeftLoop` | 56429 | # T3 左向 · 把一整趟套成循环（`leftStep` 接自己） | 2026-11-26 |
| `EvalPolyFin` | 54756 | # L34 · `evalPolyTM` 有限状态化：重写 `phReemit` 相 | 2026-11-30 |
| `WriteStateTM` | 53684 | # L5o · 状态区改写机 `writeSt`（定宽，仅覆盖） | 2026-12-02 |
| `T9Loop11` | 50350 | # T9 · 第十一批：收口机（`closeFixTM`） | 2026-11-27 |
| `TabFromH` | 48122 | # `TabFromH`：值驱动的表格展开机 `tabFromTM`（段数从带上的一元块读） | 2026-11-29 |
| `UnaryArithTM` | 47776 | # S2-I118 · 一元算术带机（add / le / mul） | 2026-12-02 |
| `StepBAssemble` | 40665 | # T3 · `dirStep`：按方向分叉的写状态机（`tail3` / `tail3L` 两支） | 2026-11-26 |
| `PolyNTIMECombineInstance` | 39860 | # E28：`MachineOrCombine` 的**真实例** —— 两台具体机器之并（无条件） | 2026-12-04 |
| `LogCycle` | 38508 | # 对数机器的循环证明（brick 4 上半） | 2026-11-24 |
| `EasyWitnessDag` | 36356 | # R1c · easy witness 引理：DAG 口径（P/poly 的正确口径） | 2026-12-04 |
| `LadnerMachines` | 35383 | # E1'-2 · Ladner 的机器层：口径缺陷、修正口径、真机器 | 2026-12-04 |
| `LayRunMain` | 35032 | # `PvsNP/LayRunMain.lean` — `layM` 的全称 `run` 等式（相位拼接收口） | 2026-12-04 |
| `ACC0SATAlgebra` | 34690 | PvsNP/ACC0SATAlgebra.lean  —  E16 | 2026-12-04 |
| `LayoutInputTM` | 34176 | # L1 · 布局输入机 `layoutInput`：从裸输入 `x` 数系数表、铺代码区与 `1 + g·W` 空白骨 | 2026-11-29 |
| `LookupCorrect` | 33895 | # M2g — 查表电路（`circuit_of_truthTable`）的语义正确性 | 2026-12-04 |
| `NaturalWitness` | 32691 | # 非空性见证（S2-N4-witness）：`Large ∧ UsefulAgainstPPoly` 有具体模型 | 2026-12-01 |
| `CtrCount` | 31930 | # P33 C13：真计数机 `cntTM`（扫 `hw` 段数出块数 `q` → 吐 `o^(q+1)`） | 2026-11-29 |
| `NaturalHeart` | 31306 | # 步骤二 · 组装层：单 seed 生成器与混合论证（S2-N8） | 2026-12-01 |
| `CleanVerifierTwoTape` | 30704 | # L32 · 复带方案（受保护区 / 第二条带）的判定：单带内**不可能**，最小放宽是「空间参数」 | 2026-11-29 |
| `GuessSolveNTM` | 29807 | PvsNP/GuessSolveNTM.lean — M1b：把 `hGuess`（「猜 + 判定」⇒ NTIME）从假 | 2026-12-04 |
| `RazborovDeep` | 29777 | # Razborov 逼近方法 · 深水区（逐门测度归纳 + 花瓣引理 · 弱形式） | 2026-12-04 |
| `LayoutBridge` | 29201 | # N39 布局桥：`Cell` 带面 ↔ 块编码 / `NAlpha` 带面，宽度账与末态对齐的逐字结论 | 2026-12-04 |
| `EnumQuot` | 28863 | # T7 收口（乙路线）：右端尾随空白等价 + 商空间判定 + 端到端总装 | 2026-11-26 |
| `PrefixClassK` | 28102 | # T40 · 把「首格族」推广到「固定有限前缀类」`s.take k = p` | 2026-11-29 |
| `EnumTM` | 27758 | # L5c：穷举外壳 ① — 二进制进位机 `incTM` | 2026-12-02 |
| `SeamGuard2` | 27574 | # 接缝守卫 2（SeamGuard2）：把「只盘点、没修」的三处修掉 | 2026-11-26 |
| `InterpBCompact8Fix` | 27267 | # L267 · `compact8TM` 修正：`fix8TM`（保**前 4** + 合法判停） | 2026-11-30 |
| `FiniteLay` | 27048 | # N53 有限状态布局：标尺机、有限状态搬运、字母表桥 | 2026-12-04 |
| `UnpadTM` | 26905 | # E1'-5 · 定长删除机 `unpadTMConst c`：把 `x ++ 1^c` 变回 `x` | 2026-12-04 |
| `SavitchControlEdgesLedger` | 26611 | # L10i · 五条控制边总账（**同一台** `realTM13`，`Fin 108`） | 2026-12-03 |
| `BandW5` | 26073 | # L15af · 5 位块那条线的**带长前提**（BandOK）+ 任意带长整圈/多圈 | 2026-12-03 |
| `VerifierSlot` | 26011 | # 内层槽位参数化：把 `chainDecider` 的 `Bpar` 换成一个参数 | 2026-11-26 |
| `FinalStateDock` | 25803 | # FinalStateDock · 精确拆解 + 三族最小情形（**未全证**） | 2026-12-07 |
| `GradedCodec` | 25196 | # T38 · 具体 `M` 上的 codec：`simx` / `hstep` / `hpre`（+ `hacc`）真 | 2026-11-29 |
| `NaturalBarrierUniverse` | 23876 | PvsNP/NaturalBarrierUniverse.lean — 「四类成员齐备」判据是否随论域大小稳定？ | 2026-12-07 |

被依赖但不在清单（前 20，按被依赖数）：
  TuringMachine: 被 32 个 import（AlphabetEmbed, CfgCode, CfgNormalize）
  SeqTM: 被 29 个 import（CmpBlkTM, CmpStateTM, FindHeadTM）
  Seq: 被 25 个 import（AskSingle, Branch, ClosedSafe）
  TapeV3: 被 20 个 import（AlphabetEmbed, EntryWidth, HornerLemmas）
  SpaceSim: 被 19 个 import（AcceptBridge, AskDevice, Budget）
  SavitchDriverBackFix: 被 16 个 import（SavitchAscendAlign, SavitchAscendRun, SavitchBaseAlign）
  CodeOracleRoute: 被 14 个 import（AnsMachine, CodeEmit, CodeOracleStrict）
  NaturalProofs: 被 13 个 import（CircuitSim, DagBridge, EasyWitness）
  TapeL5g: 被 13 个 import（AlphabetEmbed, CmpBlkTM, CmpStateTM）
  SpaceBoundTM: 被 12 个 import（AcceptBridge, CertEnum, CertSearchAssemble）
  RunSafe: 被 11 个 import（ApplyTMSafe, Chain2, EnumLoop）
  EnumLoop: 被 10 个 import（AlphaBridge, CertEnum, CollapseFinal）
  Reindex: 被 10 个 import（AskDecider, AskLoop, BridgeClosed）
  Search5Run: 被 10 个 import（BackSeg, BackSegGt, Carry）
  ACC0Concrete: 被 9 个 import（AndLowerBound, CountingBound, FanInTradeoff）
  ChkStateH: 被 9 个 import（BudgetLoopH2, CarrierH, CntRefillH）
  EvalPolyTM: 被 9 个 import（CertEnumTM, EvalPolyFin, EvalPolyMachine）
  Relativization: 被 9 个 import（AlgModel, AlgQueryBound, AlphaBridge）
  SavitchBackMerge: 被 9 个 import（OpenGapsRefresh, SavitchBackOpenReadParent, SavitchDeltaReconcile）
  SavitchEnc13Shapes: 被 9 个 import（SavitchAscendAlign, SavitchAscendRepair, SavitchBaseAlign）
