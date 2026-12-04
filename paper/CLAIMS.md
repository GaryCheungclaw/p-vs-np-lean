# CLAIMS.md · 论文主张台账

规则：**每条主张必须能指到一个文件、一个定理名、一次 RC=0。**
复核状态三档：`✅ 主控亲跑` / `🟡 子线报 RC=0` / `⬜ 待复核`

---

## A. 五条被证伪的接口假设（论文核心贡献）

| # | 定理 | 文件 | commit | 内容 | 复核 |
|---|---|---|---|---|---|
| A1 | `univtm_encodeCfg_no_decoder` | `PvsNP/StepSimulator.lean` | `4e762d8` | 原格局编码**不存在任何解码器**；反例 `⟨0,[1],0,[]⟩` 与 `⟨0,[],1,[0]⟩` 同码 | ✅ 主控亲跑 |
| A2 | `univtm_encodeCfg_not_injective` | 同上 | 同上 | 编码非单射 | ✅ 主控亲跑 |
| A3 | `lookup_correct_counterexample` | `PvsNP/LookupCorrect.lean` | `7c59245` | 全称版查表正确性**在 n=1 时假**（`andChain` 对单元素返回空，末门退化成 `notG 0`） | ✅ 主控亲跑 |
| A4 | `naive_general_lemma_false` | `PvsNP/WidthGeneral.lean` | `e783dcc` | 「宽≥2 且无互补单元句 ⇒ 无宽 1 反驳」**是假的**；3 步反例 | ✅ 主控亲跑 |
| A5 | `old_refute_insufficient_false` | 见 `RESULT_E3.md` 检索 | — | 旧 refute 接口不足以刻画 | ✅ 主控亲跑（文件列有误，实为 `RefuteHardened.lean`） |
| A6 | `w_hGuess` | `PvsNP/WilliamsHardened.lean:395` | — | 猜测步接口可被退化实例满足（接口过弱） | ✅ 主控亲跑（RC=0）；核验线误报"不存在"，实存于 WilliamsHardened.lean |

## B. 参数分界与量化结果

| # | 定理 | 文件 | commit | 内容 | 复核 |
|---|---|---|---|---|---|
| B1 | `ChainRuns` 闭式 | `PvsNP/BreakpointScan.lean` | — | `ChainRuns d k c ⟺ 1≤k ∧ c=1 ∧ 3≤d` | ✅ 主控亲跑（实名 `breakpoint_characterization`） |
| B2 | `saving_decay` | `PvsNP/SavingDecay.lean` | `ced3587` | 底层 `k+t` 档 ⇒ 叠 t 层后剩 `k` 档（一般 t） | ✅ 主控亲跑 |
| B3 | `towerCost_mono` / `optimal_depth_is_zero` | `PvsNP/OptimalDepth.lean` | `951ed37` | 复合永不变便宜，`t* = 0` | ✅ 主控亲跑 |
| B4 | `three_walls` | `PvsNP/TC0Requirements.lean` | `5ce5796` | `WallBrute ∧ WallDepth ∧ WallComposition` | ✅ 主控亲跑 |

## C. 计数法（仓库第一条真下界，但只到指数规模）

| # | 定理 | 文件 | commit | 内容 | 复核 |
|---|---|---|---|---|---|
| C1 | `exists_hard_function` | `PvsNP/CountingBound.lean` | `6a434c0` | **无条件**：存在函数不能被 `size ≤ s` 电路算 | ✅ 主控亲跑（前提为计数不等式） |
| C2 | `card_GC` | 同上 | 同上 | 计数**精确等式** `K = (s+6)(n+s+1)²` | ✅ 主控亲跑 |
| C3 | `counting_blind_to_depth` | `PvsNP/DepthCounting.lean` | `988288d` | 同一不等式对**所有深度 d** 成立（否定结论） | ✅ 主控亲跑 |
| C4 | `layerEval_eq_flatEval` | 同上 | 同上 | 分层码坍缩到扁平码且**不改变所算函数** | ✅ 主控亲跑 |
| C5 | `gate_infinite` / `gate_no_fintype` | `PvsNP/ACC0Counting.lean` | `8b0f1cb` | `Gate n d` 是**无限类型**（`modG m` 无界） | ✅ 主控亲跑 |
| C6 | `card_wfGate` / `wf_circuit_count` | `PvsNP/WellFormed.lean` | `4d8a9e3` | 合法电路精确计数 | ✅ 主控亲跑 |
| C7 | `firstHardFun_canonical` | `PvsNP/FirstHardFun.lean` | `722baf7` | 规范见证：按编号序**第一个**算不出的函数 | ✅ 主控亲跑 |
| C8 | `andN_needs_gates` / `andN_no_n_minus_one` | `PvsNP/AndLowerBound.lean` | `8e5a288` | AND_n 需 `size ≥ n`；`n-1` 门**机检不可能** | ✅ 主控亲跑 |

## D. 证明复杂度

| # | 定理 | 文件 | commit | 内容 | 复核 |
|---|---|---|---|---|---|
| D1 | `deriv_of_legal` / `unsat_split` | `PvsNP/ResolutionComplete.lean` | `16c029d` | 完备性骨架（带无空子句前提） | ✅ 主控亲跑 |
| D2 | `extract_correct` | `PvsNP/WitnessExtraction.lean` | `92fd897` | 从反驳提取赋值 | ✅ 主控亲跑 |
| D3 | `extract_php2_none` | `PvsNP/ExtractInstance.lean` | `741d092` | `php 2` 有反驳 ⇒ 提取返回 `none`（具体见证） | ✅ 主控亲跑 |
| D4 | `propagateCost_php2` | `PvsNP/ExtractInstance.lean:91` | `741d092` | `propagateCost (php 2) = 191`（定理，非 #eval） | ✅ 主控亲跑（RC=0）；核验线按 ExtractCost.lean 找错了文件 |
| D5 | `php_needs_width_general` | `PvsNP/WidthGeneral.lean` | `e783dcc` | 对所有 `n ≥ 2`，`proofWidth ≥ 2` | ✅ 主控亲跑 |
| D6 | `derivationCode_injective` | `PvsNP/ProofEncoding.lean` | `9d71006` | 反驳编码单射 + 短反驳有限 | ✅ 主控亲跑 |
| D7 | `prune_isRefutation` | `PvsNP/Normalize.lean` | `38b433f` | 去重后仍是反驳，规模不增 | ✅ 主控亲跑 |

## E. 工程性发现（可复现，不是数学）

| # | 发现 | 证据 |
|---|---|---|
| E1 | **`lake build` 只报一行，实际遮住 369 个不可编译文件** | `AUDIT_BROKEN.md` + `scripts/audit_all.sh` |
| E2 | 修复单一 hub（`EmitOTM`）后 369 个文件一次性解封 | 复审：1452 审 1451 过 |
| E3 | 全库现状：**1452 个文件 / 1451 通过 / 0 超时** | `AUDIT_V2.md`（`603a5aa`） |

---

## 起草时必须遵守

1. 只引用 `✅` 或 `🟡`；`⬜` 一律不写进正文
2. 每条主张在正文里写清**它不是什么**（尤其是计数法：不是多项式下界）
3. 不出现 `∀ A` 形式的分离陈述
4. `PPoly` 一律写 `PPolyDag`（公式树实为 NC¹）
5. 不写「首次」「新数学」
