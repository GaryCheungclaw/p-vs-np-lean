# CARD L13i · 深度语义最后一步：`descend → depthTst` 进 δ

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDescendScan.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDescendScan.lean`｜**25 分钟**
- 背景：`depthBr` 已能按进位二选一（L13e，`delta16u`：114→base、115→pushRd，差 10 格）。
  但**没人走到 `depthTst`** —— `descend` 仍然直接落 `pushRd`。本卡把这条入口接上，深度语义才闭环。

## 只读这几个
- `PvsNP/SavitchDepthDecide.lean`（`delta16u` / `depth_zero_chain`）
- `PvsNP/SavitchDepthBranch.lean`（`descend` 相号 16、`depthTst` 108..111）
- `PvsNP/SavitchDepthScan.lean`（`scan_run_carry`）

## 任务（110–170 行）

1. **新机**：`delta16v` = `delta16u`，把 `descend` 的出口从 `pushRd` 改成 `depthTst`（保持 carry 位语义）。
2. **旧边不变（验收 1）**：`delta16v_elsewhere` + 差异格数（1 状态 × 5 字母 = 5？按实测写）。
3. **两条路（验收 2、3）**：
   ```lean
   theorem descend_enters_scan (…) : (delta16v ⟨16, _⟩ g).1.val = 108
   theorem k0_goes_base (…) : k = 0 → ∃ n, (run delta16v n 起点).state.val = 44
   theorem kpos_goes_pushRd (…) : k > 0 → ∃ n, (run delta16v n 起点).state.val = 8
   ```
   第二、三条要真跑（用 `scan_run_carry` 的结果接 `delta16u` 的二选一），跑不动就只证第一条 + 如实报卡在哪。
4. **数字**：`#eval`：16 / 108 / 44 / 8；证 `(108:ℕ) ≠ 8`、`(16:ℕ) ≠ 108`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`delta16u` 原封不动
- 编译一过立刻 commit
- 不许把「只证第一条」写成「三条全绿」

## 判据
两条命令 EXIT=0；`descend_enters_scan` 真证；`108 ≠ 8`

## 报告（≤ 9 行）
闭环几条（首句）｜k=0/k>0 两条路成没成｜差异格数｜数字｜
commit｜行数｜EXIT｜公理表
