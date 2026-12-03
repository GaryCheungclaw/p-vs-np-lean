# CARD L12v · 把判零扫描接进 δ：`depthTst` 逐位扫帧 c 段

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthScan.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthScan.lean`｜**25 分钟**
- 背景：L12s 定义了 `realTM16`（116 状态）+ `depthTst` 的**单步**边，但扫描本身没实现：
  现在只有「读到 z0 继续、读到 z1 分叉」两条边，没有「扫完 W 位后带着结果去 `depthBr`」的收尾。
  本卡补扫描机：`depthTst` 逐位右移读 c 段，用进位位记「见过 z1」，扫满 W 位后落 `depthBr`。

## 只读这几个
- `PvsNP/SavitchDepthBranch.lean`（`realTM16` / `delta16g` / 相号 108/112）
- `PvsNP/SavitchDepthZero.lean`（`scanIsZero` / `cField`）
- `PvsNP/SavitchCounterAudit.lean`（`frameC` 在带上的偏移，供扫描起点用）

## 任务（120–180 行）

1. **扫描机**：在 `delta16g` 上再补两条收尾边（新文件里定义 `delta16s`）：
   - 扫到帧 c 段末尾（按 `frameC` 偏移算满 W 位）→ 落 `depthBr`，进位位保留「是否见过 z1」
   - 其余情况：右移一格，若读到 z1 就把进位位置 z1
2. **正确性（验收 1、2）**：
   ```lean
   theorem scan_run_carry (n k : ℕ) (hk : k < 2 ^ W n) :
       -- 从 depthTst 起点跑 W n 步后，落 depthBr，且进位 = (if k = 0 then z0 else z1)
   ```
   形态按源码定；**如果扫描起点/带面差一格，就如实报差项并只证「进位读法正确」这一半**。
3. **与 spec 对上（验收 3）**：写一条把两者接起来的定理（或注释）：
   `carry = z1 ↔ scanIsZero (cField …) = false`。
4. **数字（必须有 `≠`）**：`#eval`：`W 4 = 4`（按实测）、`108`、`112`；
   证 `(112:ℕ) ≠ 108`、`(4:ℕ) ≠ 3`；至少一个具体 k 的扫描后状态字。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDepthBranch` + `PvsNP.SavitchDepthZero`（+ `SavitchCounterAudit`）
- 不改任何已有文件；带面对不上就如实报，不许硬凑
- 文件头写明：本机是**候选**，`descend→depthTst` 仍未进 `delta16`（沿用 L12s 的分机策略）

## 判据
两条命令 EXIT=0；`scan_run_carry`（或如实半证）；`carry↔scanIsZero` 接口；`112 ≠ 108`

## 报告（≤ 9 行）
扫描机成没成（首句）｜半证/全证｜带面差项｜与 spec 接口｜数字｜
commit｜行数｜EXIT｜公理表
