# CARD S2-N108 · 全库收口：build 全绿 + 新定理入册 + 假声称体检

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`9654a79`（`lake` 在 `~/.elan/bin/lake`，PATH 里没有）

⚠️ 这条线**要跑全库构建**，别的线不许跑。慢是预期的，耐心等。

## 1. 任务

### ① 全库构建
```
export PATH="$HOME/.elan/bin:$PATH"
lake build 2>&1 | tail -40
```
记录：总 job 数、是否 EXIT=0、耗时。**不许**为了让它绿而改源码；有红就报红，附前 3 条错误。

### ② 收集新定理
把最近这批新增文件里的主定理入册：

| 文件 | 主定理 |
|---|---|
| `PvsNP/StateMoveTM.lean` | `moveM` / `setStateM` 的 run 定理 |
| `PvsNP/WalkTM.lean` | `rewindM_run` / `walkToMarkM_run` |
| `PvsNP/InterpStepTM.lean` | `chain5_run_right/left`、`chain5_steps`、`chain5_tape_*` |
| `PvsNP/SimStepBridge.lean` | `simStep_mirror_right/left`、`simStep_right_bridge_iff`、`simStep_left_bridge_iff` |
| `PvsNP/InterpCost.lean` | `stepCost_eq_chain5`、`totalBudget_closed`、`no_unconditional_polynomial` |
| `PvsNP/CarryTradeoffSharp.lean` | `tradeoff_states`、`tradeoff_steps`、`no_constant_exchange`、`blockWidth_spec` |

做法：对每条跑 `#print axioms`，把「定理名 / 文件 / 公理集」写进 `Audit.lean`（**只追加，不改已有条目**）。

### ③ 假声称体检
```
python3 tools/check_docs.py
```
必须仍然 `OK`。如果报出新问题，**不许放宽检查**，改文档。

### ④ 一致性抽查（只读）
在本批文件里随机抽 10 条主定理，核对 docstring 的说法与定理实际强度是否一致。
发现「注释比定理强」就记下来（**只记录，不改别人的文件**，让对应线自己改）。

## 2. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`
- **只准改 `Audit.lean`**（追加条目）；别的一律只读
- `tools/check_docs.py` 不许改
- 单独一次 commit，只含 `Audit.lean`
- 看到 `materializing` / `fetching` 别慌，等；但如果卡住超过 20 分钟没有任何输出，记下最后一行然后停手回报

## 3. 汇报格式

1. `lake build` 结果：job 数 / EXIT / 耗时 / 若有错，前 3 条
2. `Audit.lean` 新增条目数
3. `check_docs.py` 输出原文
4. 一致性抽查的 10 条结论（一致 / 夸大 / 可疑）
5. commit hash
