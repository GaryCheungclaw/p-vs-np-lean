# L264 · 路③施工：精确预算打印机的**真实**剩余缺口（不是「改一行 padLen」）

> 2026-11-30 · 新文件 `PvsNP/CollapsePrinterExact.lean`（gate **EXIT=0**，零 error、零 sorry，
> 公理 ⊆ `{propext, Classical.choice, Quot.sound}`，commit `4ef049f`）。**未改任何既有 `.lean`**。
> 只读 `NOTES_L261_SPACEHALTING.md` §「路③」+ `ExactPrinter.lean` / `ExactBlockOdo.lean` / `ExactBlockD1.lean` 的接口。

## 0 一句话（给 A 路线拍板）

**路③ 的机器早就造好了七成，缺口不是「把吐预算那段从 `padLen` 收窄」那种小改 ——
它是三条**具体、可列举**的工程义务**（`d=0`、`d=2`、`|x|≤1` 的派发）。
本轮把这三条钉成命名义务 `ExactGapSmallD` / `ExactGapBigD`，并证「这两条 ⇒ `PSPACE ⊆ P^{codeOracle2}` 无条件」。

## 1 ⚠️ 勘误：本轮查清的事（比交接卡重要）

交接卡说「只需把吐预算那段从 `padLen` 收窄到 `|x|^d+d`」。实际仓库里：

| 口径 | 状态 | 出处 |
|---|---|---|
| `PrintsExactQueryAt`（要义，逐字 `codeQuery s x (g|x|)`） | 定义已定死 | `ExactPrinter.lean:84` |
| `prints ⇒ ODecidesInTime`（打印完走一步按 oracle 落 accept/reject） | ✅ 已证 | `ExactPrinter.lean:105` `exactQueryPrinterAt_of_prints` |
| `∀s. PrintsExactQuery s ⇒ PSPACE ⊆ OracleP codeOracle2` | ✅ 已证 | `ExactPrinter.lean:179` |
| **`d = 1` 的打印机** | ✅ **已证（1084 行整机）** | `ExactBlockD1.lean:1124` `printsExactQuery_of_one` |
| **`d ≥ 3`、`|x| ≥ 2` 的打印机**（里程表机 `odoTM d`） | ✅ **已证（5315 行整机）** | `ExactBlockOdo.lean:5228` `printsExactQueryAt_odo` |
| `d ≥ 3` 的步数多项式 | ✅ 已证 | `OdoPolyBound.lean:298` `odoTotalSteps_polyStep` |
| `ExactBlockDn.emitPowTM`（L17 那台）| ❌ **有语义缺陷，别用** | `NOTES_L17_BLOCKDN_SIMREVIEW.md`：实测只发 `n+d-1` 个记号 |

⇒ **路③ 不是没开工，是已经完成 `d=1` 与「`d≥3` 且长输入」两块**。剩下三小块，全是接线工程。

## 2 本轮交付（全真定理）

| 定理 / 定义 | 内容 |
|---|---|
| `printer_exact_run` | `d≥3`、`|x|≥2`：`odoTM s.d ○ codeEmitOTM (codeTail s)` 跑 **`odoTotalSteps s.d |x| + 1 + |codeTail s|`** 步，停在 `ask`，缓冲逐字 `codeQuery s x (|x|^s.d + s.d)` |
| `printer_exact_steps_poly` | 上面步数 ≤ `(500(d+1)^3 + 1+|tail|)·(|x|+1)^(d+3)` ⇒ 多项式 |
| `ExactGapSmallD` | 义务 A：`s.d ∈ {0,2}` ⇒ `PrintsExactQuery s`（**未证，需造机器**） |
| `ExactGapBigD` | 义务 B：`3 ≤ s.d` ⇒ `PrintsExactQuery s`（`odo` 只差 **`|x| ≤ 1` 派发**） |
| `ExactGapD1` | `s.d = 1` ⇒ `PrintsExactQuery s`（别名 `printsExactQuery_of_one`，**已闭合**） |
| **`pspace_subset_OracleP_unconditional`** | **A ∧ B ⇒ `PSPACE ⊆ P^{codeOracle2}`，无条件**（无停机、无 robust、无 `HaltsInSpace`） |

`d` 的来源已核：`s.d` 是 `SpaceDecider.d`（`SpaceSim.lean:77`），预算 = `x.length ^ s.d + s.d`
（与 `deciderLang` 的定义 `CollapseReductionPlan.lean:30` **逐字同一个表达式**）。

## 3 剩余缺口精确清单（下一轮直接照做）

### 缺口①（C 级，最便宜）`|x| ≤ 1` 的派发分支 —— 只为义务 B

`PrintsExactQueryAt` 量化 **`∀ x`**；`printsExactQueryAt_odo` 要求 `2 ≤ x.length`。
`|x| ≤ 1` 只有 3 个输入（`[]`、`[false]`、`[true]`），预算分别是 `d`、`1+d`、`1+d`，
查询串是**常数**（长度 `O(d)`，仍对 `n≤1` 多项式）。

* 造法：抄 `codePrinterOTM` 的空串守卫（`CodeOracleStrict.codePrinterOTM_guard_empty`）——
  先判「头是 blank 且左邻 blank」= 空串，`[b]` 用「非 blank 但右邻 blank」判；
  三支各接 `codeEmitOTM (codeQuery s [] d)` / `(codeEmitOTM (codeQuery s [b] (1+d)))`。
* `codeEmit_run`（`CodeEmit.lean:108`）已给「发常数串」的 run + 步数（`|C|` 步），
  三支都吃它。⇒ 约 **150–250 行**，不需要新算法，全是守卫 + `oseq`。

### 缺口②（B 级）`d = 0`：预算恒为 `1`

buf 必须是 `unary |x| ++ x ++ unary 1 ++ codeTail s` = `1^{n+1} ++ x ++ [true,true] ++ tail`。

* **现成骨架**：`chain_emit_bits`（`Chain1.lean:173`）恰好吐 `1^{|ys|} ++ [false] ++ ys.map bitOf`
  且步数 `≤ 3|ys|+8` ⇒ **前半截 `unary n ++ x` 已经证明好了**（`ys` = 输入带上的非空白块）。
* 只需 `oseq` 一个 `codeEmitOTM ([true] ++ codeTail s)`（`codeEmit_run` 已证，`|C|` 步）。
  即 buf = `(1^n ++ [false]) ++ x ++ (true ++ tail)`——注意 `unary 1 = [true,false]`
  ⇒ 还要发 `[false] ++ [true] ++ [false]`？**先核对 `unary` 定义**：`CodeOracle.lean:50`
  `unary n = replicate n true ++ [false]`，故 `unary 1 = [true,false]` ⇒ 尾巴应是 `[true,false] ++ tail`。
* ⇒ 约 **200–300 行**（`chain_emit_bits` 的复合 + 空输入守卫 + `Fintype.equivFin` 重标定）。

### 缺口③（A 级，最贵）`d = 2`：预算 `|x|^2 + 2`

* 两条路：(i) 把 `odoTM d` 的 `3 ≤ d` 放开（`copySeg_run`/`odo_run` 的 `hd : 3 ≤ d` 是预算块索引
  引理的副产物，`d=2` 时预算块只有 `1^{d-1} = [1]`，需单独走 `d-1=1` 的边界）——
  估 **300–500 行**，风险中；(ii) 另写一台平方机（`MulVarPadExact` / `ArithTM` 里有乘法骨架可抄）。
* **省钱路线**：先做 (i) 的边界特例；`odo_run` 的 `d≥3` 只在「预算链消耗 `d-1` 格」处用到，
  `d=2` 时那段退化成 1 步，多半能直接套 `copySeg_run_two`（`ExactBlockOdo.lean:4938` 已有 `n` 的 2 段特例）。

### 收口（拿到 ①②③ 后零成本）

```lean
theorem unconditional : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_unconditional hA hB
```

## 4 结论（给 A 路线的预算）

| 缺口 | 估行 | 风险 | 备注 |
|---|---|---|---|
| `|x| ≤ 1` 派发 | 150–250 | 低（纯接线，模式已有） | 先做这条：它让义务 B 立刻闭合 |
| `d = 0` | 200–300 | 低（`chain_emit_bits` 骨架已证） | 第二条做 |
| `d = 2` | 300–500 | 中（`d≥3` 边界放开） | 最后做 |
| **合计** | **≈ 700–1000 行** | — | 拿到即 **A 路线零假设** |

**不存在数学障碍**（L261 的裁决仍然成立）；本轮只是把「工程缺口」从「一句话」变成「三张工单」。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
