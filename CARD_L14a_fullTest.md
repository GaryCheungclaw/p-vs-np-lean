# CARD L14a · 环终止判据：`w` 满不满（全 `z1` 测试）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchFullTest.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchFullTest.lean`｜**22 分钟**
- 背景：`w` 计数器能读（L13x）、能加一（L13y，`incrW_spec` + 独立进位机 3/5 步）。
  多圈还差最后一个判据：**什么时候停**。最省的做法是「`w` 全 `z1` 即最后一圈」，不用减法。

## 只读这几个
- `PvsNP/SavitchIncrW.lean`（`incrW` / `incrW_spec` / `incrW_overflow` / 原值保持）
- `PvsNP/SavitchDepthScan.lean`（`scanIsZero` / `scan_run_carry`，**照这个结构做「全 1」版**）
- `PvsNP/SavitchScratchDone.lean`（`readScratchW` / 四例 `some 0`）

## 任务（100–150 行）

1. **纯函数层（验收 1、2）**：
   ```lean
   def isFull (l : List Alph) (w : ℕ) : Bool          -- 前 w 位是否全 z1
   theorem isFull_spec (w k) (hk : k < 2^w) :
       isFull (scratchW w k ++ rest) w = true ↔ k + 1 = 2^w
   theorem isFull_zero (w) (hw : w > 0) : isFull (scratchW w 0 ++ rest) w = false
   ```
2. **与递增配合（验收 3）**：`isFull` 在 `incrW` 之后的变化 ——
   `theorem isFull_after_incr`：`isFull (incrW …) = true ↔ k + 2 = 2^w`（即差一满时加一就满）。
3. **机器段（验收 4）**：仿 `scanIsZero` 的扫描机写一台「全 1 扫描机」（Fin 5 或类似小机器即可），
   跑两个实例（不满 / 满），**如实报没接进 `realTM15w` 的话**（Fin 108 无空态，L13y 已报过同样的墙）。
4. **数字**：`#eval`：`w=4` 时 `k=14 → false`、`k=15 → true`；证 `(15:ℕ) ≠ 14`、`(16:ℕ) ≠ 15`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 边界：`w = 0`（空字段）必须显式处理并说明（`isFull_zero` 那条就是）

## 判据
两条命令 EXIT=0；`isFull_spec` + `isFull_after_incr` 真证；`15 ≠ 14`

## 报告（≤ 9 行）
判据成没成（首句）｜w=0 怎么处理｜机器段做到哪｜数字｜
commit｜行数｜EXIT｜公理表
