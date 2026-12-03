# CARD L14k · 参数化宽度：把 4 位硬编码的机器改成 `W n` 位

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchParamWidth.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchParamWidth.lean`｜**25 分钟**
- 背景：L14j 把算术层推到任意 `n`，但机器层只能 `n ∈ {4,5,6}` —— 因为 `realTM18b` 的
  计数器宽度**写死 4 位**（`W 4 = 4`，而 `W 1..3 = 2,2,3` 对不上）。
  本卡就攻这个硬编码：让机器在不同 `n` 下用不同的 `W n` 位宽。

## 只读这几个
- `PvsNP/SavitchLapGeneral.lean`（`lapCostW` / `W_eq_four` / 机器层只到 `n∈{4,5,6}` 的原因）
- `PvsNP/SavitchCombined.lean`（`realTM18` 的 δ 表，看哪几条边依赖 4 位）
- `PvsNP/SavitchScratchW.lean`（`W` / `scratchW` 的定义）

## 任务（110–160 行）

1. **数清依赖（第一步）**：把 δ 表里**依赖 4 位**的边枚举出来（几条、在哪几个状态），写进文件头。
   这一项本身就是本卡一半价值。
2. **两条路线，选一条**：
   - **(A) 族参数化**：定义 `deltaGen (w : ℕ)`，对任意位宽 `w` 给出同一张表（位的遍历用「重复」而非硬编码）；
     证 `deltaGen 4 = delta18b`（逐字相等）。这是最强的，也最难。
   - **(B) 分 n 实例**：对 `n = 1..6` 各造一台（`W n` 位），证每台 `one_lap`/`multi_lap`，并把结论列成表。
3. **验收 1、2、3**：按选的路给真定理；选 (A) 就给 `deltaGen_spec` + `deltaGen_four_eq`；
   选 (B) 就给 6 台机的 `multi_lap` 表，**每台都 `decide` 覆盖到位宽上限**。
4. **数字**：`#eval`：`W 0..6 = [2,2,3,3,4,4,4]`、各台的 `2^(W n)`；证 `(3:ℕ) ≠ 4`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 走 (B) 必须写清「这是有限个 n，不是任意 n」，不许含糊

## 判据
两条命令 EXIT=0；(A) 或 (B) 一条真证；`3 ≠ 4`

## 报告（≤ 9 行）
选哪条（首句）｜依赖 4 位的边几条｜覆盖到哪｜数字｜
commit｜行数｜EXIT｜公理表
