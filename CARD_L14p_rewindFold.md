# CARD L14p · 剩下两条边：`130` 归位 + `137` rewind（都是「走回字段头」）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchRewindFold.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchRewindFold.lean`｜**25 分钟**
- 背景：L14n 把 `129` 进位链折叠证完了（`carry_step` + `carry_fold` 对 `j` 归纳，步数与 `trailOnesW` 逐点对上）。
  五条依赖边现在剩 `130`（归位）、`134`（判满）、`137`（rewind）。本卡做其中两条：
  **`130` 与 `137` 都是「走回字段头」，技巧可共用**；`134` 留给下一张。

## 只读这几个
- `PvsNP/SavitchCarryFold.lean`（`carry_step` / `carry_fold` 的归纳手法，直接照抄结构）
- `PvsNP/SavitchRewind.lean`（rewind 4 步实测 / 「必须停 `blankA`」那条教训）
- `PvsNP/SavitchParamWidth.lean`（依赖表：`130` = 进位链穿 `z0` 格数、`137` = 字段格数 `w`）

## 任务（110–160 行）

1. **`130` 归位（验收 1）**：`theorem back_fold (w j) (hj : j ≤ w) : …` ——
   对 `j` 归纳，走 `j` 步回到字段首格前；步数 = 进位链长度（与 `carry_fold` 配同一条公式更好）。
2. **`137` rewind（验收 2）**：`theorem rewind_fold (w) : …` —— 迭代次数**恰 = `w`**（A14/L14k 钉死的那条），
   终点必须是 `blankA`（L14e 的教训：停字段首格会被守卫打回）。
3. **两条合起来（验收 3）**：给「进位 + 归位 + rewind」串起来的复合引理，步数写成
   `trailOnesW w k + trailOnesW w k + w` 之类的显式式，**对不上就报差多少**。
4. **数字**：`#eval`：`w=5` 时三者步数、合计；证 `(5:ℕ) ≠ 4`、`(10:ℕ) ≠ 8`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 只做 `130` 与 `137`，`134` 明确不碰

## 判据
两条命令 EXIT=0；`back_fold` + `rewind_fold` 真证；`5 ≠ 4`

## 报告（≤ 9 行）
两条边成没成（首句）｜复合步数式｜数字｜
commit｜行数｜EXIT｜公理表
