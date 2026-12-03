# CARD A33 · 补 A30 缺的那条归纳步（层不变式）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeLayerInv.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeLayerInv.lean`｜**25 分钟**

## 背景（A30 明确留下的缺口）
- A30 成了：`fullDag_size = 9t(2t+1) = spaceTimeSize t`（逐字相等），全图零 const，边真指向前一层。
- **缺口**：整行求值只做到 `t=1`（3 格）和 `t=2`（5 格）的 `decide`，**任意 `t` 的层不变式没证**。
- 它自己说清楚卡在哪：「每层 9(2t+1) 门输出恰为 `cellAt (ℓ+1)` 该行」要证每个重编号 9 门块求值 = `cellDag` 值，再串 `t` 层。

## 只读这几个
- `PvsNP/SpaceTimeDagFull.lean`（`fullDag` / 层的编号方式 / `fullDag_size`）
- `PvsNP/CellDag.lean`（`cellDag_value`：单块 9 门给 `cellAt (τ+1) p`）
- `PvsNP/DagCompile.lean`（`compile_value`：`Src.var` 展开后值不变）

## 任务（120–170 行）

1. **单块不变（验收 1，基础）**：
   ```lean
   theorem block_eval (τ p i) : 求值 (fullDag 里 (τ,p) 那 9 门) = cellAt (τ+1) p
   ```
   直接复用 `cellDag_value` + `compile_value`，**不要重证 9 门**。
2. **层不变式（验收 2，核心）**：
   ```lean
   theorem layer_inv : ∀ ℓ ≤ t, 第 ℓ 层输出 = (fun j => cellAt ℓ (-t + j))
   ```
   对 `ℓ` 归纳，每步用 `block_eval` 逐 `j` 组装。**这是这张卡的全部价值所在**。
3. **一般整行（验收 3，收口）**：
   ```lean
   theorem row_general (t) (j) : 投影 (eval (fullDag t) 输入) j = cellAt t (-t + j)
   ```
   由 `layer_inv` 取 `ℓ = t`。
4. **数字**：`#eval`：`t=1..3` 门数与行值；证 `(27:ℕ) ≠ 9`、`(90:ℕ) ≠ 27`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 归纳做不动就**精确报卡在哪一步**（是「块求值搬不过去」还是「层拼接的下标算术」），不许退回到再补两个具体点就交
- 🔴 不许把 `layer_inv` 写成只对 `t ≤ 2` 成立还叫「一般」

## 判据
两条命令 EXIT=0；`block_eval` + `layer_inv`（任意 `t`）+ `row_general`

## 报告（≤ 9 行）
归纳步补上没有（首句）｜`block_eval` 复用了什么｜`layer_inv` 是任意 `t` 还是有限｜
卡住的确切位置（若失败）｜数字｜commit｜行数｜EXIT｜公理表
