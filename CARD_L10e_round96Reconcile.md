# CARD L10e · `SavitchRound96` 与 `SavitchPushExit` 两份并存收口

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchRound96Reconcile.lean`｜**40 分钟**
- 🔴 只读下面 3 个

## 只读这三个
- `PvsNP/SavitchRound96.lean`（旧机 `realTM10 : TM (Fin 96)`；`pushRd` 空白支 → `halt`；`round_never_test`）
- `PvsNP/SavitchPushExit.lean`（新机 `realTM11 : TM (Fin 100)`；`pushRd` 空白 → `postPush` → `test`；`push_then_test`）
- `PvsNP/SavitchRealControl.lean`（`enc` 的形状与相位命名，只查需要的）

## 问题
两份文件并存：旧 `realTM10` 的 `pushRd` 空白支指 `halt`（死点），新 `realTM11` 修成
`postPush → test`。下游如果误用旧定理，会把「到不了 test」当成真的。本卡把两份的差异**机检钉死**。

## 任务（200–280 行）
1. **`delta_agree_except_pushRd_blank`**：对 `q : Fin 96`、`g : Alph`，
   若 `¬ (phOf10 q = .pushRd ∧ g = blankA)`，则
   `delta11 (liftQ q) g = lift3 (delta10 q g)`
   （`liftQ` / `lift3` 用 `SavitchPushExit` 里现成的；逐相 `cases`，`pushRd` 非空白单独一支）
2. **`delta_disagree_pushRd_blank`**：具体给出
   `delta11 (liftQ (st10 .pushRd c)) blankA` 的下一相是 `postPush`，
   而 `delta10 (st10 .pushRd c) blankA` 的下一相是 `halt`；两个状态字**具体数不同**（写出来）
3. **`old_halt_stuck`**：`realTM10.run t (halt 入口) = halt 入口`（引用 `SavitchRound96` 已有的
   `halt_run_stuck`，不重证），并说明 `round_never_test` 的适用范围是 `realTM10`
4. **`new_reaches_test`**：引用 `SavitchPushExit.push_then_test`，写清 `realTM11` 从 `pushRd`
   入口 `2|L|+2` 步到 `test`；给一条具体 `L` 的 `#eval` 或 `example` 数字
5. **`downstream_must_use_11`**：一条注释级结论（不用定理形式硬造）：凡是用到
   「压完帧去 `test`」的下游，必须用 `realTM11`；用 `realTM10` 得到的是死点

## 硬要求
- 不许改两份原文件；只在新文件里做差分校验
- 第 1、2 条是验收，必须有具体状态字数
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchRound96Reconcile.lean` 与
`lake build PvsNP.SavitchRound96Reconcile` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
差异钉死没（首句）｜两个状态字数｜`delta_agree` 覆盖多少相｜`≠` 证据｜commit｜行数｜EXIT｜公理表｜卡点
