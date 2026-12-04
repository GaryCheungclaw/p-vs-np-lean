# VERIFIED.md · 投稿前独立核验（主控亲跑）

日期：2026-12-04 · 执行：PAPER-verify-claims 子线（主控亲自跑，不采信任何子线自报）
仓库：`projects/frontier/p-vs-np-lean`

## 方法

- 从 `paper/CLAIMS.md` 抽出去重文件清单：**20 个**（台账列出的全部 Lean 文件）+ 1 个补查（A5 的实际所在文件 `RefuteHardened.lean`，台账写的是不存在的 `RESULT_E3.md`）。
- 每个文件单独一次 `lake env lean <file>`：**严格串行**、`timeout 150`s、独立进程组，超时用 `killpg` 连 `lake`/`lean` 一起杀。未编译 `PvsNP/ReadsWithinTheorem.lean`，未 build 全库。
- sorry 计数：`grep -cE "^\s*(sorry|admit)\b"`。
- 定理存在性：`/tmp/claimcheck/<模块>.lean` 里 `import PvsNP.<模块>` + `#check @<全名>`（临时文件只在 /tmp，已不留在仓库）。
- Lean `v4.35.0`（`lean-toolchain`）。

## 一、文件级结果（21 个，全部 rc=0）

| 文件 | RC | 错误 | sorry | olean 状态 | 编译耗时 |
|---|---|---|---|---|---|
| `PvsNP/StepSimulator.lean` | 0 | 无 | 0 | ⚠️ 原本不存在 → 已 `lake build` | 2.7s |
| `PvsNP/LookupCorrect.lean` | 0 | 无 | 0 | ⚠️ 原本过期 → 已 `lake build` | 2.2s |
| `PvsNP/WidthGeneral.lean` | 0 | 无 | 0 | ⚠️ 原本不存在 → 已 `lake build` | 2.3s |
| `PvsNP/GuessSolveNTM.lean` | 0 | 无 | 0 | 新 | 2.1s |
| `PvsNP/BreakpointScan.lean` | 0 | 无 | 0 | 新 | 2.2s |
| `PvsNP/SavingDecay.lean` | 0 | 无 | 0 | 新 | 2.6s |
| `PvsNP/OptimalDepth.lean` | 0 | 无 | 0 | 新 | 2.1s |
| `PvsNP/TC0Requirements.lean` | 0 | 无 | 0 | 新 | 2.2s |
| `PvsNP/CountingBound.lean` | 0 | 无 | 0 | 新 | 2.2s |
| `PvsNP/DepthCounting.lean` | 0 | 无 | 0 | 新 | 2.2s |
| `PvsNP/ACC0Counting.lean` | 0 | 无 | 0 | 新 | 2.3s |
| `PvsNP/WellFormed.lean` | 0 | 无 | 0 | 新 | 2.7s |
| `PvsNP/FirstHardFun.lean` | 0 | 无 | 0 | ⚠️ 原本过期 → 已 `lake build` | 2.2s |
| `PvsNP/AndLowerBound.lean` | 0 | 无 | 0 | 新 | 2.3s |
| `PvsNP/ResolutionComplete.lean` | 0 | 无 | 0 | 新 | 2.1s |
| `PvsNP/WitnessExtraction.lean` | 0 | 无 | 0 | 新 | 2.1s |
| `PvsNP/ExtractInstance.lean` | 0 | 无 | 0 | ⚠️ 原本不存在 → 已 `lake build` | 2.1s |
| `PvsNP/ExtractCost.lean` | 0 | 无 | 0 | 新 | 2.1s |
| `PvsNP/ProofEncoding.lean` | 0 | 无 | 0 | ⚠️ 原本不存在 → 已 `lake build` | 2.1s |
| `PvsNP/Normalize.lean` | 0 | 无 | 0 | ⚠️ 原本不存在 → 已 `lake build` | 2.1s |
| `PvsNP/RefuteHardened.lean`（A5 补查） | 0 | 无 | 0 | 新 | 2.1s |

**文件级结论：21/21 rc=0，0 错误，0 sorry，0 超时。**
共 55 条 warning（`unusedSimpArgs` 等 linter），分布在 `AndLowerBound`(13)、`GuessSolveNTM`(12)、`ResolutionComplete`(12)、`WellFormed`(8)、`LookupCorrect`(5)、`ExtractCost`(4)、`DepthCounting`(1)，不构成错误。

> ⚠️ **工程发现（重要）**：20 个台账文件里有 **7 个的 `.olean` 根本不存在或已过期**（StepSimulator / WidthGeneral / ExtractInstance / ProofEncoding / Normalize 无 olean；LookupCorrect / FirstHardFun 过期）。也就是说这些文件此前**从未被 `lake build` 过**，只被单独 `lean` 过——任何 `import PvsNP.xxx` 的消费者拿到的都不是当前源码。本轮已全部 `lake build` 补上（各 2.7–3.7s）。

## 二、主张级结果（逐条对 `#check` 输出）

| # | 主张 | 文件 | RC | sorry | 定理存在 | 结论 |
|---|---|---|---|---|---|---|
| A1 | `univtm_encodeCfg_no_decoder`：`¬∃ d, ∀ c, d (encodeCfg c) = some c` | StepSimulator | 0 | 0 | ✅ `PvsNP.StepSim.univtm_encodeCfg_no_decoder` | ✅ 通过 |
| A2 | `univtm_encodeCfg_not_injective`：`∃ a b, a ≠ b ∧ encodeCfg a = encodeCfg b` | StepSimulator | 0 | 0 | ✅ | ✅ 通过 |
| A3 | `lookup_correct_counterexample`：`truthTable (circuit_of_truthTable 1 [false,true]) ≠ [false,true]` | LookupCorrect | 0 | 0 | ✅ | ✅ 通过 |
| A4 | `naive_general_lemma_false`：存在宽≥2、无互补单元句、却宽<2 的反驳 | WidthGeneral | 0 | 0 | ✅ | ✅ 通过 |
| A5 | `old_refute_insufficient_false`：`¬∃ R, ∀ P, P.refute ≠ R.refute` | **台账写 `RESULT_E3.md`（不存在）**，实为 RefuteHardened | 0 | 0 | ✅ `PvsNP.RefuteHardened.old_refute_insufficient_false` | ✅ 通过（文件列填错） |
| A6 | `w_hGuess` | GuessSolveNTM | 0 | 0 | ❌ 全库无 `w_hGuess` | ❌ **台账记错名**（实为 `guessAndSolveFix_NTIME` / `guessAndSolve_NTIME_false`） |
| B1 | `ChainRuns` 闭式 `⟺ 1≤k ∧ c=1 ∧ 3≤d` | BreakpointScan | 0 | 0 | ✅ 实名 `PvsNP.BreakpointScan.breakpoint_characterization`（签名逐字一致） | ✅ 通过（台账"定理"列写的是描述不是名字） |
| B2 | `saving_decay` | SavingDecay | 0 | 0 | ✅ `PvsNP.SavingDecay.Tower.saving_decay` | ✅ 通过 |
| B3 | `towerCost_mono` / `optimal_depth_is_zero` | OptimalDepth | 0 | 0 | ✅ 两个都在 | ✅ 通过 |
| B4 | `three_walls` | TC0Requirements | 0 | 0 | ✅（三个 Wall 均为非平凡 Prop，非 `True`） | ✅ 通过 |
| C1 | `exists_hard_function` | CountingBound | 0 | 0 | ✅ | ✅ 通过（注意：签名带**计数不等式前提**，并非逻辑上无条件） |
| C2 | `card_GC` 精确等式 | CountingBound | 0 | 0 | ✅ `card (GC n s) = GK n s`，且 `GK = (s+6)(n+s+1)²`（定义核对：`5a²+(s+1)a²`） | ✅ 通过 |
| C3 | `counting_blind_to_depth` | DepthCounting | 0 | 0 | ✅ 结论带 `∀ d` | ✅ 通过 |
| C4 | `layerEval_eq_flatEval` | DepthCounting | 0 | 0 | ✅ `layerEval x Ls = flatEval x Ls.flatten` | ✅ 通过 |
| C5 | `gate_infinite` / `gate_no_fintype` | ACC0Counting | 0 | 0 | ✅ `Infinite (Gate n d)` / `¬Nonempty (Fintype …)` | ✅ 通过 |
| C6 | `card_wfGate` / `wf_circuit_count` | WellFormed | 0 | 0 | ✅ `PvsNP.ACC0WellFormed.*` 两个都在 | ✅ 通过（`wf_circuit_count` 是 `≤`，精确等号只在 `card_wfGate`） |
| C7 | `firstHardFun_canonical` | FirstHardFun | 0 | 0 | ✅ | ✅ 通过 |
| C8 | `andN_needs_gates` / `andN_no_n_minus_one` | AndLowerBound | 0 | 0 | ✅ 两个都在 | ✅ 通过 |
| D1 | `deriv_of_legal` / `unsat_split` | ResolutionComplete | 0 | 0 | ✅ 两个都在 | ✅ 通过（`deriv_of_legal` 签名里未见"无空子句前提"，该前提可能在别处） |
| D2 | `extract_correct` | WitnessExtraction | 0 | 0 | ✅ `extractPartial φ π = none ∧ Unsatisfiable φ` | ✅ 通过 |
| D3 | `extract_php2_none` | ExtractInstance | 0 | 0 | ✅ `extractPartial (php 2) … = none` | ✅ 通过 |
| D4 | `propagateCost = 2\|φ\|²+3\|φ\|+2`；`propagateCost (php 2) = 191` | ExtractCost | 0 | 0 | ❌ **无定理**：`propagateCost` 是 `def`，`191` 只有 `#eval` | ❌ **无定理**（`#eval` 亲测输出 `191`，9 子句 → `2·81+27+2=191`；但这是求值不是机检命题） |
| D5 | `php_needs_width_general` | WidthGeneral | 0 | 0 | ✅ `2 ≤ n → 2 ≤ proofWidth π` | ✅ 通过 |
| D6 | `derivationCode_injective` | ProofEncoding | 0 | 0 | ✅ `Function.Injective derivationCode` | ✅ 通过 |
| D7 | `prune_isRefutation` | Normalize | 0 | 0 | ✅ | ✅ 通过 |
| E1 | `lake build` 只报一行遮住 369 个坏文件 | `AUDIT_BROKEN.md` + `scripts/audit_all.sh` | — | — | 脚本存在（13KB）；**`AUDIT_BROKEN.md` 不存在** | 🟡 文档主张，未机检 |
| E2 | 修 `EmitOTM` 后 369 个解封 | — | — | — | 无独立工件 | 🟡 文档主张，未机检 |
| E3 | 1452 文件 / 1451 通过 / 0 超时 | `AUDIT_V2.md`（`603a5aa`） | — | — | **`AUDIT_V2.md` 不存在**；数字只在 `docs/PROGRESS_2026-12-04_EN.md:95` 有记述 | 🟡 文档主张，未机检 |

**主张级结论：25 条 Lean 主张中 23 条 ✅、2 条 ❌（A6、D4）；E1–E3 为文档性主张，未机检。**

## 三、必须处理的问题（投稿前）

1. **A6 的定理名 `w_hGuess` 在全库不存在**（`grep -rn w_hGuess` 零命中）。文件里实际是 `guessAndSolveFix_NTIME`（条件式）与 `guessAndSolve_NTIME_false`（`¬GuessAndSolve NTIME oneClass (fun x => 0)`）。台账须改名。
2. **D4 的 `191` 没有定理**，只有源码里的 `#eval`。若要当主张引用，需补一条 `theorem propagateCost_php2 : propagateCost (php 2) = 191 := by decide`（或 `native_decide`）。公式 `2|φ|²+3|φ|+2` 本身是 `def`，恒真。
3. **A5 的文件列指向不存在的 `RESULT_E3.md`**，实际文件是 `PvsNP/RefuteHardened.lean`（已亲跑 rc=0）。
4. **7 个模块的 olean 缺失/过期**：论文若声称"RC=0 的机检产物存在"，这 7 个此前没有 olean，只算"源码可通过"。本轮已补 `lake build`。
5. **E1 / E3 的证据文件不存在**（`AUDIT_BROKEN.md`、`AUDIT_V2.md`），E3 的核心数字只在 `docs/PROGRESS_2026-12-04_EN.md` 有转述，不是审计工件。

## 四、附带说明

- C1 的 `exists_hard_function` 逻辑形式是 `计数不等式 → ∃ f, ¬Computable n s f`，属于"无条件（不依赖未证猜想）"，但**不是**无前提的闭式陈述，正文措辞需与此一致。
- `wf_circuit_count` 是上界 `≤`，精确等式由 `card_wfGate` 承担；台账 C6 两件事要分开写。
- 所有 `#check` 输出（含完整签名）留在 `/tmp/claimcheck/logs/CHK_*.log`，未入库；如需作为投稿附件，可再造一份进 `paper/artifacts/`。
