# CARD L14v · 把整本账跑完：从 `k=0` 连跑到交账口

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchFullLedger.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchFullLedger.lean`｜**25 分钟**

## 背景（三段都齐了，本卡只管拼）
- `lap_closed`（L14q）：单圈 `k → k+1` 对任意 `w` 成立，前提 `k+1 < 2^w − 1`
- `lap_edge`（L14u）：端点 `k = 2^w − 2` 那圈 **13 步**落 `116`，不回 `127`
- 本卡：从 `k = 0` 一直跑到交账口，给出总步数闭式 + 终点态，`w = 5` 必须实测对上。

## 只读这几个
- `PvsNP/SavitchLapClosed.lean`（`lap_closed` / `lapCostW` / `multi_lap_all`）
- `PvsNP/SavitchLapEdge.lean`（`lap_edge` / 13 步 / `exit_differs`）

## 任务（100–150 行）

1. **整本账（验收 1）**：
   ```lean
   theorem full_ledger (w) : ∃ N, run N (startKw w 0) = 交账态 w
     ∧ N = (∑ k in range (2^w - 2), lapCostW w k) + 13
   ```
   `w = 5` 实例必须实测（`#eval` 出 `N`）；一般 `w` 用 `multi_lap_all` + `lap_edge` 折叠（推不动只交实例并写清）。
2. **最小性（验收 2）**：给 `N−1` 步到不了交账态（端点那 13 步的最小性可复用 L14u）。
3. **读回（验收 3）**：到交账态时把计数块读回（`readScratchW` 或对应读取器），值应为满值或 `2^w − 1`，**如实写实际值**。
4. **数字**：`#eval`：`w=5` 总步数、`Σ lapCostW 5 k`、13；证 `(13:ℕ) ≠ 20`、总步数 `≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 拼不上就报「到第几圈断、差几步」，不许把「单圈+端点各自成立」写成「整本账成立」

## 判据
两条命令 EXIT=0；`full_ledger`（w=5 实测）或精确差项；`13 ≠ 20`

## 报告（≤ 9 行）
整本账跑通没有（首句）｜实测总步数｜和闭式差多少｜读回值｜数字｜
commit｜行数｜EXIT｜公理表
