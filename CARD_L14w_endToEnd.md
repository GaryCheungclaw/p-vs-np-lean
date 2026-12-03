# CARD L14w · 端到端合机：补齐的底座 + 真跑一圈 + 读回

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchEndToEnd.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchEndToEnd.lean`｜**25 分钟**

## 背景（两边都齐了，第一次真拼）
- 底座：`realTM21`（L14t，commit `3ff59b4`）跑 **199 步**落 `107`，右带 **17 格 = 1 + 4·W 4**。
- 多圈：`lap_closed`（L14q）+ `lap_edge`（L14u）+ `full_ledger`（L14v 在跑）。
- 结构债还剩一条：`realTM18/19` 的 lap 链和 `realTM21` 的入口**从来没拼过一台机**。

## 只读这几个
- `PvsNP/SavitchBaseFill.lean`（`realTM21` / 199 步 / `right_len_107_full`）
- `PvsNP/SavitchLapClosed.lean`（`lap_closed` / `startKw`）
- `PvsNP/SavitchRewindFold.lean`（`rewind_fold`，两圈靠它接上）

## 任务（120–170 行）

1. **合机（验收 1）**：新建 `realTM22` = `realTM21` 的入口段 + lap 链（`127..137` 那段语法原样复用）。
   给 `theorem entry_to_lap (n) : ∃ N, run N (init n) = (到 127 的配置 ∧ 右带 = 1 + 4·W n)`，
   实测 `N`（`#eval`），与 199 步对照。
2. **真跑一圈（验收 2，核心）**：
   ```lean
   theorem one_lap_e2e (n) : ∃ N, run N (init n) = (回 127 的配置) ∧ readScratchW ... = some 1
   ```
   `n = 4` 实例子，端到端一条链跑通（不是分段各证）。
3. **不许打折（验收 3）**：给 `N_min` 的最小性（`N−1` 步读回 `≠ some 1`），或如实写「未做最小性」。
4. **数字**：`#eval`：端到端总步数、读回值；证 `(17:ℕ) ≠ 8`、总步数 `≠ 199`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（新建 `realTM22`）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 拼不上就报「在哪一步断了、带长多少、头在哪」，不许把「入口到 127 成功」写成「跑完一圈」

## 判据
两条命令 EXIT=0；`one_lap_e2e`（读回 `some 1`）或精确断点；`17 ≠ 8`

## 报告（≤ 9 行）
端到端跑通没有（首句）｜读回值｜总步数｜断在哪（若没通）｜数字｜
commit｜行数｜EXIT｜公理表
