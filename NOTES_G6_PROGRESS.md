# NOTES G6 — `DSPACEStrict ⊆ OracleP codeOracle2`

分支 `g6_261127`。**本轮证出并全绿。**

## 交付

- `PvsNP/CodeOracleStrict.lean` —— **零 sorry / 零 admit**，公理只
  `propext / Classical.choice / Quot.sound`。
- 主定理：`PvsNP.DSPACEStrict_subset_OracleP_codeOracle2 : DSPACEStrict ⊆ OracleP codeOracle2`
- `PvsNP.lean` 追加 `import PvsNP.CodeOracleStrict`；`Audit.lean` 追加 `#print axioms`。
- `bash tools/gate.sh` 全绿（构建 3351 jobs / 512 条定理公理干净 / 文档核对 OK）。

## 结构（谁在证明里干了什么）

| 引理 | 内容 |
|---|---|
| `codePrinterInner_ask_ne_accept/reject`、`accept_ne_reject` | 内层机询问态/接受态/拒绝态互不相等（`congrArg Fin.val` + `omega`） |
| `codePrinterOTM_accept/reject` | `(codePrinterOTM s).accept = Sum.inr (codePrinterInner s).accept`（`rfl`）；**这个投影等式是必须的** —— 外层停机态是 `Sum.inr` 包的，不能和 `CodePrinter` 里 `satTagOTM` 那样直接 rfl |
| `codePrinterInner_run_pad` | `CodePrinter.codePrinterInner_run` 的复制，多返回一条 `blkL.length = padLen (s.d+1) |ys|`（`ChainProof.chain_to_query_bounded` 的返回元组里本来就有） |
| `codePrinterOTM_guard_to_inner` | 守卫 1 步后正好是 `cfgInr (inner.oinit)`（`OTM.orun 0` 要 `simp only [OTM.orun]` 才降；末尾 `simp only [cfgInr, OTM.oinit, TM.init, codePrinterInner, OTM.oseq]`） |
| `codePrinterOTM_halts_cons` | 非空输入：守卫 1 + 内层 `K0+1` 步停机，接受 ⟺ `acceptsInSpace s.M x blkL.length = true`，且 `|x|^d + d ≤ blkL.length` |
| `codePrinterPoly` / `_eval_zero` / `_eval_ge` / `chainQueryBudget_le_codePrinterPoly` | 时间界 `((chainBudgetPoly (d+1) 0) + C (2|tail|+4)) * (X+1) + C 1` |
| `codePrinterOTM_decidesInTime` | `cases x`：nil 走守卫空分支（`acceptsInSpace s.M [] (0^d+d)`）；cons 走上面 + `codeOracle2_codeQuery` + `acceptsInSpace_eq_of_le_of_halts`（预算 `|x|^d+d ≤ padLen (d+1) |x|` 正是 `pow_add_le_padLen_succ`，不需要 `|x|^(d+1)` 那一条，所以 `|x|=1` 不再是坑） |
| `DSPACEStrict_subset_OracleP_codeOracle2` | `Fintype.equivFin (QP s)` + `ODecidesInTime.reindex`（照 `satTagGuard_oracleP_fin`） |

## 踩过的坑（下一轮别再踩）

1. `CodeOracleRoute` **不** import `CodePrinter`；`chainBudgetPoly` / `chainBudget_le_poly` 在
   `namespace ChainProof` 里（要写 `ChainProof.chainBudgetPoly`）；`padLen` / `chainBudget` /
   `chainQueryBudget` 在 `PvsNP` 里。
2. `1 + (K0+1)` **不是**定义上等于 `K0+2`（`Nat.add` 递归在第二个参数上），`from rfl` 会失败，要用 `from by omega`。
3. `OTM.orun_of_halted` 的 `M` 是显式参数，`rw [OTM.orun_of_halted _ hhalt]` 会把 `_` 填成 `M`；必须写 `(M := ...) (O := ...)`。
4. `rw [h]` 收尾不做 defeq 关闭；两侧只是 defeq 相等时要么给出显式投影引理（见 `codePrinterOTM_accept`），要么让 `simp only [TM.halted, ...]` 一起化简。
