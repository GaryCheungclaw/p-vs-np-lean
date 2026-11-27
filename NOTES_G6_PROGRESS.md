# NOTES G6 — `DSPACEStrict ⊆ OracleP codeOracle2`

分支 `g6_261127`（起点 `c753e62`）。**本轮没有产出编译通过的 Lean 证明**：
勘察全部完成、路线收窄到「照抄 `Chain6.satTagOTM_halts` 的五步套路」，
但 15 轮工具预算用尽（勘查占 13 轮），没来得及写正文 + 迭代编译。

## 交付物

- `PvsNP/CodeOracleStrict.lean.draft` —— 未编译草稿：完整的任务分解、每一条要用的现成引理
  （文件:行号）、预算算术的具体取法、以及 §2 的骨架代码。**没有 import 进 `PvsNP.lean`，
  因此不影响 `lake build PvsNP` / `tools/gate.sh`**（gate 仍应全绿）。
- `DSPACEStrict_subset_OracleP_codeOracle2` **尚未证出**。

## 事实清单（下一轮直接用，不必重新勘察）

| 需要的东西 | 在哪 |
|---|---|
| `OracleP` / `ODecidesInTime` | `Relativization.lean` |
| `DSPACEStrict` / `InSpaceStrictly` | `ClockStrict.lean:28,39` |
| `spaceDecider` 见证 / `HaltsInSpace` | `Clock.lean:53` |
| `codeOracle2_codeQuery`（点值等式） | `CodeOracleRoute.lean:110` |
| `codePrinterOTM` / `codePrinterInner` | `CodePrinter.lean:56,66` |
| `codePrinterOTM_orun_inr`（右半轨迹） | `CodePrinter.lean:160` |
| `codePrinterInner_run`（链+尾，停 ask） | `CodePrinter.lean:190` |
| 守卫（空/非空）一步 | `CodePrinter.lean:300,315` |
| **模板：假 oracle 跑 → Good → 搬 oracle → 答一步** | `Chain6.lean:117-175`（`satTagOTM_halts`） |
| `OTM.orun_congr_of_good` | `Chain6.lean:29` |
| `OTM.good_of_endpoint_ask` | `RunSafe.lean:90` |
| `satTagOTM_ostep_ask`（通用 O 的答一步） | `Chain6.lean:109` |
| `map_bitOf_blkOf` / `blkOf_length` / `start9_oinit` | `Chain6.lean:47,80,59` |
| **`acceptsInSpace` 双边单调**（关键件） | `SpaceMono2.acceptsInSpace_eq_of_le_of_halts` |
| 预算算术 `|x|^d + d ≤ padLen (d+1) |x|` | `SpaceMono2.pow_add_le_padLen_succ` |
| `chainBudgetPoly = C A * (X+1)^(2d+4)`、`chainBudget_le_poly` | `CountedChain.lean:579,584` |
| `Fintype.equivFin` + `ODecidesInTime.reindex` 搬运 | `CountedChainFin.lean:112-145` |

## 下一步（唯一的坑，别踩第二次）

**必须自己复制一份 `codePrinterInner_run`，多返回 `blkL.length = padLen (s.d+1) |ys|`。**
原引理只给 `|ys|^(d+1) ≤ blkL.length`；`|x| = 1` 时 `1^(d+1) = 1 < 1 + d`，
接不上 `hs` 要求的预算 `|x|^d + d`，也接不上 `pow_add_le_padLen_succ`。原证明里
`chain_to_query_bounded` 的六元组本来就有这条（`blkL.length = padLen d ys.length`），
只是 `refine` 时没带出来 —— 改 `refine` 的返回元组即可，不需要重证。
