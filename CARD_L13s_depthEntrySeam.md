# CARD L13s · 接上 `bkJoin z1 → descend`：让深度分支真被走到

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthEntrySeam.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthEntrySeam.lean`｜**25 分钟**
- 背景：L13p 断了 —— 圈体出口 `107,[3,3,2],blank,[]` 与扫描入口 `18,[],z0,cField` 四字段全不同，
  而且 δ 里 `bkJoin z1` 只 `→ base`，**没有 `→ descend`**，所以深度分支从没被真机走到。
  本卡补这条边：`bkJoin z1 → descend`（`bkJoin z0` 仍 `→ base`），然后把链路串一遍。

## 只读这几个
- `PvsNP/SavitchMachineK0.lean`（`break_point` / `realTM16w` / 24 步落 44）
- `PvsNP/SavitchDescendScan.lean`（`delta16v` / `descend_enters_scan`）
- `PvsNP/SavitchAscendEntry.lean`（`bkJoin` 相 107 / 出口）

## 任务（110–170 行）

1. **新机 `delta16x`**：在 `delta16v` 上把 `bkJoin z0` 保留 `→ base`，另加 `bkJoin z1 → descend`（相 16）。
   带面：`descend` 期望的入口形状（`z0` + `cField`）与 `bkJoin` 出口（`blankA` + 空）不同 ——
   **要么加一步搬运，要么如实报「还差一次带面重排」**，不许跳过。
2. **差异格数（验收 1）**：`delta16x_elsewhere`，差异格按实测（`bkJoin z1` × 5 字母？）。
3. **串通（验收 2、3）**：
   ```lean
   theorem lap_to_scan (…) : ∃ n, (run delta16x n 圈体出口).state.val ∈ {108, 110}   -- 按实测
   theorem full_to_base (…) : ∃ N, (run … N (init …)).state.val = 44                    -- 若真能串
   ```
   串不通就只证第一段 + 钉死断点（新断点的四字段差项）。
4. **数字**：`#eval`：107 / 16 / 108；证 `(107:ℕ) ≠ 16`、`(108:ℕ) ≠ 44`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`delta16v` 原封不动
- 编译一过立刻 commit
- 带面不匹配就如实报「还差一次重排」，不许静默跳过

## 判据
两条命令 EXIT=0；`bkJoin z1 → descend` 真加上；`107 ≠ 16`

## 报告（≤ 9 行）
这条边接上没成（首句）｜带面重排要了几步/差什么｜串到哪｜数字｜
commit｜行数｜EXIT｜公理表
