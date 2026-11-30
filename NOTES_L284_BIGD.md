# L284 · `ExactGapBigD` 的 `|x| ≤ 1` 派发守卫

目标：`ExactGapBigD_uncond : ∀ s : SpaceDecider, 3 ≤ s.d → PrintsExactQuery s`。

路线：一台**按输入长度分派的机器** `bigOTM s`（状态 `Fin 5 ⊕ (QS s ⊕ QC s)`）：

| 输入 | 守卫 | 交给 | 步数 |
|---|---|---|---|
| `[]`  | `g0` 见空白，1 步 | `smallOTM`（`CollapseExactSmallRun`） | `1 + (sqL0+2) + 1` |
| `[b]` | `g0` 右移、见空白、左移回格 1，2 步 | `smallOTM` | `2 + (sqL1+2) + 1` |
| `\|x\| ≥ 2` | 同上但第二格非空白 | `odoTM s.d ▸ codeEmitOTM (codeTail s)` | `2 + T_odo + 1` |

每段到询问态后再走一步落进统一询问态 `gAsk`。

## 新增通用件

* `orun_ask_no_early`：终点在询问态 ⇒ 之前既不早停、也不早问（用 `yes = accept`、`no = reject`、`ask ≠ accept/reject`）。
* `stay_ostep_head` / `stay_run_head` / `stay_ostep_retape` / `stay_run_retape`：
  「写回原符号 + 头不动」的机器，轨迹与带子两端无关（用于 `smallOTM` 守卫回卷后「右边多一格空白」）。

## 状态

- §1 通用件已机检通过。
- §3 派发机零件（类型 / 守卫 / 转移表 / 字段）已机检通过。
