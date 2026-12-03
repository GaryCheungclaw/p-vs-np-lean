# CARD L14r · `bl → z0` 归并扫：把 padTM 的空白标记换成真零

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPadMerge.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchPadMerge.lean`｜**20 分钟**
- 背景：L14o 把计数块做出来了（`padLoop` 三个定理全真证，`padTM` Fin 11 在 `n=4` 跑 **54 步**，
  **步数是机器自己数的**，不是把 `W 4` 递进去）。
  唯一差的一步：机器写的是 `bl`（跟计数位可分辨，这正是 L14i 说的死因），
  纯函数层写的是 `z0`，中间缺一段 `bl → z0` 归并扫（1 态 + 2 类边）。

## 只读这几个
- `PvsNP/SavitchPadLoop.lean`（`padTM` / `54` 步 / 差态说明 / `padLoop_*` 三定理）
- `PvsNP/SavitchScratchDone.lean`（`readScratchW`：归并后要能读回 `some 0`）

## 任务（90–140 行）

1. **归并态**：在 `padTM` 上加 1 个态 `qMerge`（Fin 12），从 `qDone` → `qMerge`，
   扫过刚写的 `W n` 格：`bl → z0`，遇计数位或空白即停 → 回原出口。
2. **验收 1、2**：
   ```lean
   theorem merge_run (n) : ∃ N, run N (padTM_end n) = padTM_merged n
   theorem merged_reads_zero (n) : readScratchW (padTM_merged n).right (W n) = some 0
   ```
   至少给 `n = 4` 的实例 + 一般 `n` 的陈述（推不动就只给实例，写清）。
3. **总步数（验收 3）**：`padTM` 54 步 + 归并步数 = ?，**`#eval` 实测**，不许估。
4. **数字**：`#eval`：归并步数、总步数、读回值；证 `(54:ℕ) ≠ 0`、`(4:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面两个模块；不改任何已有文件（`padTM` 原封不动，新建 `padTM2`）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 归并步数必须实测；推不动一般 `n` 就只交实例

## 判据
两条命令 EXIT=0；`merged_reads_zero`（实例即可）；`54 ≠ 0`

## 报告（≤ 9 行）
归并成没成（首句）｜归并/总步数｜读回值｜数字｜
commit｜行数｜EXIT｜公理表
