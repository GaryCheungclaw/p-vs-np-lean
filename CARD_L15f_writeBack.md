# CARD L15f · 根因治法：加一步「写回」

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchWriteBack.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchWriteBack.lean`｜**25 分钟**

## 背景（L15c 找到了真根因）
- 状态位和头位置整整 12 步逐步相等（同一张 δ 表），**差的只有 4 位计数器块**。
- 真机跑 24 步（2 圈）那块**一格没动**（`some 4`）；模型在 `130` 臂把整块字段重写（`4 → 5`）。
- 真机只把标记位 `z0 → z1`——**底座机器根本没有累加逻辑，累加逻辑全在 lap 链里**。
- 所以：不是剪带不对，是**两台机器分工不同**。要让它们成为一台，必须补一步把 lap 链算出的计数器**写回 17 格布局**。

## 只读这几个
- `PvsNP/SavitchSimRel.lean`（`R` / `R_step_stay` / `laps_agree_fails`）
- `PvsNP/SavitchLapEndToEnd.lean`（`realTM22` / `127` / 17 格布局）
- `PvsNP/SavitchAlignTrial.lean`（17 格逐格内容 / 块偏移）

## 任务（120–170 行）

1. **写回步骤（验收 1，核心）**：定义 `wbTM`（在 `realTM22` 上加新态 `qWB`），把 lap 链终点处的 4 位值写回偏移 6 的计数器块，然后回 `127`。
   ```lean
   theorem wb_spec (k) : run 若干步 (lap 终点 k) = (127 处 · 块值 = k+1)
   ```
   `N` 必须实测（`decide`），不许写「若干步」。
2. **写回后 `R` 成立（验收 2）**：
   ```lean
   theorem R_after_wb (k) : R (wb 之后真机) (lap 之后模型) (k+1)
   ```
   这条过了，才算两台机器接成一台。
3. **两圈验证（验收 3）**：跑两圈，证两块值 `some 5`（不是 `some 4`），并给 `laps_agree_two`。
4. **数字**：`#eval`：写回步数、`some 5`、`some 4`；证 `(4:ℕ) ≠ 5`、`(5:ℕ) ≠ 4`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（新态新机都建在新文件里）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 写回不成就报「写回后哪一格不对、期望什么值、实际什么值」
- 🔴 不许把「写回后读回值对」写成「`R` 保持」，两件事分开证

## 判据
两条命令 EXIT=0；`wb_spec`（实测步数）+ `R_after_wb`；`4 ≠ 5`

## 报告（≤ 9 行）
写回成没成（首句）｜写回步数｜`R` 写回后保不保持｜两圈块值｜数字｜
commit｜行数｜EXIT｜公理表
