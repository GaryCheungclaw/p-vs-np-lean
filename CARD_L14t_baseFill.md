# CARD L14t · 连跑写零子程序，把 `107` 处右带从 8 格补到 17 格

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBaseFill.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBaseFill.lean`｜**25 分钟**

## 背景（L14s 的精确卡点）
- `padTM2` 一次只产 **2·W n** 格（W n 个零 + W n 位计数器）。`n=4` → 8 格。
- 目标 `1 + 4·W n = 17`，**差 9 格 = 1 + 2·W n**。
- 所以不是接口接错，是**产出量不够**：需要 4 个 W n 宽字段 + 1 格。

## 只读这几个
- `PvsNP/SavitchBaseUnify.lean`（`realTM20` / `padEntry` / `padExit` / `gap9` / 66 步）
- `PvsNP/SavitchPadMerge.lean`（`padTM2` / 65 步 / 出口态）

## 任务（120–170 行）

1. **连跑两次（验收 1）**：
   ```lean
   theorem pad_twice (n) : ∃ N, run N (padEntry n) = padExitTwice n ∧ (padExitTwice n).right.length = 4*W n
   ```
   `n = 4` 实例即可（16 格）；步数 `#eval` 实测（两次各 65 + 接口步，给准确值）。
2. **补最后一格（验收 2）**：加 1 步写第 17 格，得 `right.length = 1 + 4*W n`。
3. **接回 107（验收 3）**：
   ```lean
   theorem right_len_107_full (n) : (at107 n).right.length = 1 + 4*W n
   ```
   `n = 4` 时实测 **17**；与 L14s 的 8 格对比，证 `(17:ℕ) ≠ 8`、`(9:ℕ) ≠ 0`。
4. **数字**：`#eval`：两次连跑步数、到 107 总步数、右带长度；另证 `(130:ℕ) ≠ 65`（或实测的对数）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（新建 `realTM21`，`realTM20` 原封不动）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 还是不够就报「现在几格、还差几格、差在哪个字段」，不许说「基本接上」

## 判据
两条命令 EXIT=0；`right_len_107_full`（n=4 → 17）；`17 ≠ 8`

## 报告（≤ 9 行）
17 格到没到（首句）｜实测右带长度｜两次连跑步数｜还差几格｜数字｜
commit｜行数｜EXIT｜公理表
