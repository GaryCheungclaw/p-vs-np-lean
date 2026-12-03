# CARD L15i · 任意 k 圈的总账（归纳，不是逐点）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLedgerGeneral.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLedgerGeneral.lean`｜**25 分钟**

## 背景（L15h 刚把基数修好）
- `realTM24`：入口 200 + 清零 21，`k=1..3` 实测总步数 `255 / 289 / 325`，块读回 `1/2/3`。
- 全部是**逐点 `decide`**。论文要的是任意 `k`：审稿人不会接受「我查了三个点」。
- 已有工具：`lapCostW 4 k`（单圈）、`prefixCost 4 k`（累计）、`lap_closed`（单圈闭合，前提 `k+1 < 15`）。

## 只读这几个
- `PvsNP/SavitchBlockReset.lean`（`realTM24` / `resetConstant` / `k=1..3` 三列）
- `PvsNP/SavitchLapLedgerWB.lean`（`newCost` / `realTM23`）
- `PvsNP/SavitchLapClosed.lean`（`lap_closed` 的前提形式）

## 任务（110–150 行）

1. **单圈步数（验收 1）**：
   ```lean
   theorem lap24_cost (k) (hk : k+1 < 15) : 跑 (lapCostW 4 k + 22) 步回到 127
   ```
   写回 22 步是 L15f 的实名结果，直接引用。
2. **归纳总账（验收 2，核心）**：
   ```lean
   theorem total_general (k) (hk : k+1 < 15) :
     run (200 + 21 + prefixCost 4 k + 22*k) (init) = 状态 127 且 块 = some (k+1)
   ```
   对 `k` 归纳；每步用 `lap24_cost` 推进，块值用「写回加一」那条。
3. **对账（验收 3）**：把 `k=1..3` 的公式值与 L15h 实测 `255/289/325` 逐点相等写出来（`decide`），证明归纳结论和实测一致。
4. **数字**：`#eval`：`k=1..5` 的公式总步数（应 `255 289 325 361 397`）；证 `(255:ℕ) ≠ 234`、`(21:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 归纳做不动就报「卡在单圈步数引用还是块值传递」，**不许只交 `k=1..3`**
- 🔴 前提 `k+1 < 15` 不许偷偷放宽成 `k < 15` 或去掉

## 判据
两条命令 EXIT=0；`total_general`（任意 `k`）+ `k=1..3` 对账；`255 ≠ 234`

## 报告（≤ 9 行）
归纳成没成（首句）｜单圈引用的是哪条｜前提｜`k=1..5` 公式值｜对账三列｜
commit｜行数｜EXIT｜公理表
