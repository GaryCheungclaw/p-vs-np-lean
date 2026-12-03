# CARD L12r · 单圈拼装：把三段 run 串成一条总 run

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapRun.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapRun.lean`｜**22 分钟**
- 背景：三段 run 各自成立（`clear_stack_run` / `loop_body_run` / `ascend_run`），
  但没人把它们**串起来**。本卡出一条「单圈总 run」定理：入口带面 → 走完一圈 → 落回可继续的状态，
  并给总步数闭式。这是「整机 run」的前置件。

## 只读这几个
- `PvsNP/SavitchClearStackRun.lean`（`clear_stack_run`，4 步 20→107）
- `PvsNP/SavitchLoopBodyRun.lean`（`loop_body_run`，总 k+4 / 扫格 k+6）
- `PvsNP/SavitchAscendRun.lean`（`ascend_run`，d+3 到 pushRd）
- `PvsNP/SavitchSegAudit.lean`（若已交：段挂哪台机器的结论；没交就自己 `grep -c "realTM15p"` 判一下）

## 任务（110–160 行）

1. **串联方式**：按「出口带面 = 下段入口带面」串。若三段挂**不同机器**（15 vs 15p），
   就明确写「本卡拼装统一在 XX 上，另一台的偏差另记」，**不许假装同一台**。
2. **单圈总定理（验收 1）**：
   ```lean
   theorem lap_run (k d : ℕ) :
       -- 从某入口 Cfg 出发，经 clear_stack → loop_body → ascend，
       -- 落点 = 指定 Cfg，步数 = 闭式
   ```
   形态按三段实际签名定；步数给出闭式（如 `4 + (k+4) + (d+3)`），并化简。
3. **步数账（验收 2）**：给 `#eval` 具体值（k=2, d=3 时总步数），并证一个 `≠`
   （如总步数 `≠` 任一段步数）。
4. **数字**：`#eval`：三段步数各一个、总步数一个；证 `(13:ℕ) ≠ 4`（按实测数改）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个段文件（+ 需要时 SegAudit）
- 不改任何已有文件；**串不起来就如实说卡在哪一段的带面对不上，给具体差项**

## 判据
两条命令 EXIT=0；`lap_run`（或如实报卡点）；总步数闭式

## 报告（≤ 9 行）
单圈串成没成（首句）｜卡在哪/差什么｜三段步数 + 总数｜机器版本口径｜数字｜
commit｜行数｜EXIT｜公理表
