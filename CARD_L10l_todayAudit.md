# CARD L10l · 今日八件套总装审计（一个文件导入全部，机检不打架）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/TodayAudit.lean`｜**20 分钟**
- 🔴 不读实现，只 import + `#check`

## 任务（80–130 行）
把今天新出的模块**全部导入一个文件**，证明它们能共存（无重名、无循环、无公理污染），
顺带把关键数字再机检一遍。

1. **导入**（存在才导，缺的记下来）：
   `PvsNP.SavitchHSpaceInput`、`PvsNP.SavitchBackMerge`、`PvsNP.SavitchSpaceBudgetMono`、
   `PvsNP.SavitchBackOpenReadParent`、`PvsNP.SavitchRound96Reconcile`、
   `PvsNP.SavitchGapHSpaceInpReal`、`PvsNP.SavitchHSpaceInpSample`、
   `PvsNP.SavitchRunActions`、`PvsNP.SavitchLayeredBound`
2. **`#check` 每条核心定理**（按真名，先 `grep -n "theorem"` 再写；约 12–18 条）：
   `hspaceInp_of_layers`、`gapHSpaceReal_false_len1000`、`spaceBudget_mono`、`GapHSpaceReal.toInp`、
   `edge_back_merge`、`edge_backOpen_readParent13`、`space_run_le`、`realTM11_no_left`、
   `rightMoves_le_of_layered`、`space_run_le_layered`、`delta_agree_except_pushRd_blank`
3. **数字机检**（全部 `decide` 或 `rfl`）：
   - `spaceBudget 1000 = 374`
   - `W 1000 = 11`
   - `frameWidth 4 = 13`
   - `spaceBudget 4 = 52`
   - `readParentSteps 4 = 11`（真名先 grep）
4. **公理审计**：对上面每条 `#print axioms`（输出在构建日志里，不用断言）
5. **文件头写**：这是审计文件，不产生新数学；哪条 import 失败/名字对不上，明确列出来

## 硬要求
- 不改任何已有文件
- 零 `sorry` / `admit` / 新 `axiom`
- 导入失败就删掉那行并在报告里点名，不许留红

## 判据
`lake env lean PvsNP/TodayAudit.lean` 与 `lake build PvsNP.TodayAudit` 均 EXIT=0；
零 error / 零 warning

## 报告（≤ 12 行）
导入成功几个模块（首句）｜`#check` 几条｜数字五连是否全对｜哪条名字/导入对不上｜commit｜行数｜EXIT｜卡点
