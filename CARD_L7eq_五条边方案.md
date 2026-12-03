# CARD L7eq · 最后一刀：把 5 条「单带一步做不到」的边给出具体方案

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `c62c77e`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchEdgePlan.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`c62c77e`，423 行）
- ✅ **起点动起来了**：`start_moves`（`run 1 start ≠ start`），动到 `st7 .test .bl`，**带面一格未动**；`start_three` 三步落 `pushRd`
- ✅ `step_eq_ctrl`：全 16 相位逐字；跨相位真边 11 条
- 🔴 **5 条边单带一步做不到**（已写进边界）：
  1. `back→merge*`（头在进位格，要移到 scratch 区，**≥2 相**）
  2. `backOpen→readParent`（头要移到 `parentAccOffset = 2W+2`，**≥2W+3 相**）
  3. `popRd→base` 空栈分支（真 δ 的 `popRd` 无测空分支，**需再插 1 相**）
  4. `depthInc→pushRd`（真 δ 直接收在 `back`，**差 1 相**）
  5. `merge*→depthDec`（同上，**差 1 相**）

## 任务（200–280 行）
1. **每条边给方案**：需要新增哪几个相位、每个相位做什么、头怎么移动（用现成的 `peekN`/`walkA` 这类走格器）
2. **状态数增长算准**：现在 64，加完变多少，**字面写**
3. **至少落地 3 条**：优先 `popRd→base`（最简单）、`depthInc→pushRd`、`merge*→depthDec`（各差 1 相）
4. **`plan_table`**：5 条边各需要几相，形式化成一条定理或表（能用 `rfl` 就用）

### 硬要求
- **第 4 条是验收**：5 条边各需要几相，给数字
- 第 3 条落地的边要 `step_eq` 逐字
- 做不完按 3→4 顺序交，剩下的写清方案

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchEdgePlan` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
落地了几条（首句，逐个列）、剩几条方案、新状态数、每条要几相、commit、行数、EXIT、公理表。
