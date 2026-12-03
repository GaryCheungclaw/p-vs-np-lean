# CARD L13v · 写零段推广：三种入口分支都铺 `W n` 个 0

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPadAll.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchPadAll.lean`｜**25 分钟**
- 背景：L13t 的写零段只对 `x = [false]` 成立。它如实报了三种入口分支：
  多符号输入不在 `popRd z0`；单符号 `true` 走 `z1` 臂；`x = []` 走空白分支。本卡把三条都铺上。

## 只读这几个
- `PvsNP/SavitchScratchPad.lean`（`realTM15v` / `padQ = init z0` / 前缀写零 / `W n` 步）
- `PvsNP/SavitchEntrySeam.lean`（入口三条臂的落点）
- `PvsNP/SavitchScratchW.lean`（`scratchW` / `readScratchW`）

## 任务（120–170 行）

1. **三臂铺零**：新机 `realTM15w` = `realTM15v`，在三条入口臂的出口各接一段「写 `W n` 个 0」。
   若三条臂能共用同一段（先汇合到 `padQ` 再写），就汇合，**更省**；不能共用就分三段并说明原因。
2. **旧边不变（验收 1）**：`delta15w_elsewhere` + 差异格数（实测）。
3. **三例（验收 2、3、4）**：
   ```lean
   theorem pad_false (n) : … (init15 [false]) …
   theorem pad_true  (n) : … (init15 [true])  …
   theorem pad_empty (n) : … (init15 [])      …
   ```
   每条都要 `readScratchW … (W n) = some 0`。
4. **多符号（验收 5）**：若多符号输入真进不了同一入口，**如实报它走哪条路、要不要单独一张卡**，不要假装覆盖。
5. **数字**：`#eval`：三种输入的新入口步数；证 `(16:ℕ) ≠ 12`、`(0:ℕ) ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`realTM15v` 原封不动
- 编译一过立刻 commit
- 覆盖不到的分支必须点名，不许含糊过去

## 判据
两条命令 EXIT=0；三例里至少两例真证 + 第三例如实说明；`16 ≠ 12`

## 报告（≤ 9 行）
铺了几条臂（首句）｜共用还是分段｜多符号怎么办｜数字｜
commit｜行数｜EXIT｜公理表
