# CARD L14s · 把计数块接进底座：`107` 处右带从 0 长补到 `1 + 4·W n`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBaseUnify.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBaseUnify.lean`｜**25 分钟**

## 背景（这是结构债第一项）
- `padTM2`（L14r，commit `1c9f723`）现在**真能自己写 `W n` 个 `z0`**：54 步写、11 步归并、总 65 步、`readScratchW = some 0`，步数是 `decide` 从 δ 上跑出来的。
- `realTM15w` / `realTM19` 的问题：跑到 `107` 时右带 **`[]`**，需要 `1 + 4·W n = 17`（`n=4`），**差 17 格**（L14d 记的）。`padQ` 只写 1 格（L14g）。
- 本卡：把 `padTM2` 当「写零子程序」接进底座入口，让 `107` 处右带长度对上。

## 只读这几个
- `PvsNP/SavitchPadMerge.lean`（`padTM2` / 65 步 / `merged_reads_zero4`）
- `PvsNP/SavitchBase.lean` 或 `realTM15w` / `realTM19` 定义所在文件（先 `ls` 找）
- L14d / L14g 的结论：`1+4W n`、差 17 格、`padQ` 只写 1 格

## 任务（120–170 行）

1. **子程序化（验收 1）**：把 `padTM2` 包成「入口状态 + 出口状态 + 步数」三件套，
   给 `theorem pad_sub (n) : ∃ N, run N (padEntry n) = padExit n ∧ (padExit n).right.length = 1 + 4*n`。
   至少 `n = 4` 实例（17 格）；一般 `n` 推不动就只给实例并写明。
2. **接进底座（验收 2）**：在 `realTM19`（**新建 `realTM20`，原机不动**）上把入口改走 `padEntry`，
   给 `theorem entry_reaches_107 (n) : ∃ N, run N (init n) = 到达 107 的配置 ∧ 右带长度 = 1 + 4*n`，
   实测 `N`（`#eval`），并与旧机对比：**旧 = 0 格，新 = 17 格，差 17**。
3. **不只对齐一格（验收 3）**：给 `theorem right_len_107 (n) : (at107 n).right.length = 1 + 4*n`，
   并证 `(1 + 4*(4:ℕ)) ≠ 0`（即「不是 0 格了」）。
4. **数字**：`#eval`：`padEntry` 到 `padExit` 的步数、`init → 107` 的步数、107 处右带长度；
   另证 `(17:ℕ) ≠ 0`、`(65:ℕ) ≠ 54`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（`realTM19` / `realTM15w` 原封不动，新建 `realTM20`）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 接不上就报「卡在哪一段、差几格」，不许把「子程序做出来了」写成「接进去了」

## 判据
两条命令 EXIT=0；`right_len_107` 或精确差项；`17 ≠ 0`

## 报告（≤ 9 行）
接进去没有（首句）｜107 处右带长度实测｜步数｜差几格｜数字｜
commit｜行数｜EXIT｜公理表
