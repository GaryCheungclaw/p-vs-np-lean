# CARD A30 · 整张时空图 DAG（不是单格）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeDagFull.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeDagFull.lean`｜**25 分钟**

## 背景（A24/A26 已把单格接通）
- A24：`cellDag` 单格 9 门、零 const、`cellDag_value` 任意 `t,p`
- A26：`compile` 把 `Src.var` 展开成常值输入门，`compile_size = 9+3 = 12`，求值 13 步
- **缺口**：论文要的是「整张时空图」——所有时刻 × 所有格，喂进去就能读出第 `t` 行。现在只有一格。

## 只读这几个
- `PvsNP/CellDag.lean`（`cellDag` / `cellDag_value`）
- `PvsNP/DagCompile.lean`（`compile` / `compile_size` / `compile_value`）
- `PvsNP/SpaceTime.lean`（`cellAt` / `headAt` / `windowCount`）

## 任务（120–170 行）

1. **整图构造（验收 1，核心）**：
   ```lean
   def fullDag (M) (c) (t : ℕ) : DagModel.Dag
   ```
   对每个 `τ < t` 和每个位置 `p ∈ [-t, t]` 放一张 9 门子图，连线按「`(τ,p)` 的输出接到 `(τ+1,p)` 的三个输入」接。
   位置集合用 `List.range (2*t+1)` 映射到 `-t + i`，**不要用 `Finset`**（可判定性麻烦）。
2. **规模（验收 2，核心）**：
   ```lean
   theorem fullDag_size (t) : (fullDag M c t).gates.length = 9 * t * (2*t+1)
   ```
   与 A20 的 `spaceTimeSize t` 对齐：`fullDag_size_eq : … = spaceTimeSize t`。
3. **整行求值（验收 3，核心）**：
   ```lean
   theorem fullDag_row (t) (j) : 某个投影 (DagModel.eval (fullDag M c t) 输入) = cellAt M c t (-t + j)
   ```
   至少证 `t = 1` 和 `t = 2` 两个具体点；任意 `t` 证不动就报「卡在哪个归纳步」，**不许只写 `t=1`** 冒充一般。
4. **数字**：`#eval`：`t=1,2,3` 的门数（应 `27/90/189`）、`9·t·(2t+1)`；证 `(27:ℕ) ≠ 9`、`(189:ℕ) ≠ 90`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 门数必须**算出来**并和 `spaceTimeSize` 对上，不许写「约」
- 🔴 布线必须真接（`Src.gate` 指向前一层），**不许用常值门把 `cellAt` 塞进去**（A23 的教训）

## 判据
两条命令 EXIT=0；`fullDag_size = 9t(2t+1)` + 至少两个具体点整行求值；`27 ≠ 9`

## 报告（≤ 9 行）
整图成没成（首句）｜规模式｜整行求值证到哪（`t=1,2` / 任意）｜卡住的归纳步（若有）｜数字｜
commit｜行数｜EXIT｜公理表
