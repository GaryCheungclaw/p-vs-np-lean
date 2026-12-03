# CARD L14n · 进位链折叠引理：`qAdd` 自环跨 `j` 位的符号化

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchCarryFold.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchCarryFold.lean`｜**25 分钟**
- 背景：L14m 五条依赖边小引理只成 2 条（入口两段），
  剩下三条里**最难也最关键的是 `129` 进位链**（要跨多位折叠）。本卡只做这一条。

## 只读这几个
- `PvsNP/SavitchLapSymbolic.lean`（`startKw` / 两条已成的入口引理 / 三条未做清单）
- `PvsNP/SavitchIncrW.lean`（`incrW` 的进位逻辑 + `trailOnes`）
- `PvsNP/SavitchParamWidth.lean`（L14k 的依赖表：`129` 的迭代次数 = `trailOnesW w k`）

## 任务（100–150 行）

1. **折叠引理（验收 1、2）**：
   ```lean
   theorem carry_fold (w j : ℕ) (hj : j ≤ w) :
       run 若干步 (进位起点 w j) = (进位终点 w)   -- 走完 j 位进位，四字段写清
   ```
   关键是**对 `j` 归纳**（每一步把一位 `z1` 变 `z0`、遇到 `z0` 就停）。
   给两件：`carry_step`（一位）+ `carry_fold`（`j` 位，归纳）。
2. **与 `trailOnesW` 对上（验收 3）**：`theorem carry_len (w k) : 步数 = trailOnesW w k`。
   对不上就报「实测 vs 公式」差多少，别改公式凑。
3. **数字**：`#eval`：`w = 5` 时 `k = 0..5` 的进位位数与步数；证 `(5:ℕ) ≠ 4`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 只做 `129` 这一条边；`130` / `134` / `137` 明确留给后续卡，别摊大

## 判据
两条命令 EXIT=0；`carry_fold` 真证；`5 ≠ 4`

## 报告（≤ 9 行）
进位折叠成了没（首句）｜步数公式对上没｜数字｜
commit｜行数｜EXIT｜公理表
