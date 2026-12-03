# CARD A36 · `fullDag` 对任意 `t` 良构（边全指向更早下标）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/DagWellFormed.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/DagWellFormed.lean`｜**20 分钟**

## 背景（A35 明确点出的边界）
- A35 原文：「全 `t` 良构未证，仓库只有 `t=1,2` 的 `dagEdgesOK` 机检」。
- 这是**整条 DAG 路线唯一还没对任意 `t` 证的规模性前提**：如果某条边指向前方，求值会读到脏值，`PolySpaceTimeDag` 里那些常数就白搭。
- 结构是规则的（第 ℓ 层第 `i` 格第 `j` 门的输入 = 第 `ℓ-1` 层第 `i` 格第 `j` 门，或本块内更早的门），所以能一般证。

## 只读这几个
- `PvsNP/SpaceTimeDagFull.lean`（门编号公式 `.gate ((ℓ-1)(2t+1)9+9i+8)` / `dagEdgesOK`）
- `PvsNP/CellDag.lean`（单块 9 门的边结构）

## 任务（100–140 行）

1. **块内良构（验收 1）**：
   ```lean
   theorem block_edges_ok (i j) : 单块内第 j 门的输入都 < j
   ```
   用 A24 已证的 `j < 自身下标`（`decide` 那条）推广到重编号后的块。
2. **跨层良构（验收 2，核心）**：
   ```lean
   theorem layer_edges_ok (ℓ i j) : 本层第 i 格第 j 门的跨层输入 < 自身全局下标
   ```
   核心是下标算术：`(ℓ-1)(2t+1)9 + 9i + j' < ℓ(2t+1)9 + 9i + j`，对 `j' < 9` 恒成立。
3. **整图（验收 3，收口）**：
   ```lean
   theorem fullDag_wellformed (t) : dagEdgesOK (fullDag t)
   ```
   由前两条对层的 `List` 归纳拼起来。
4. **数字**：`#eval`：`t=1..3` 的 `dagEdgesOK` 布尔值（应全 true）；证 `(27:ℕ) ≠ 0`、`(189:ℕ) ≠ 90`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 归纳做不动就报「卡在块内还是跨层的下标算术」，**不许只保留 `t=1,2` 的机检**
- 🔴 不许把 `dagEdgesOK` 的定义放松（比如允许越界读）来让结论成立

## 判据
两条命令 EXIT=0；`fullDag_wellformed` 任意 `t`；`27 ≠ 0`

## 报告（≤ 9 行）
任意 t 良构成没成（首句）｜块内用什么｜跨层下标怎么证的｜卡住位置（若失败）｜数字｜
commit｜行数｜EXIT｜公理表
