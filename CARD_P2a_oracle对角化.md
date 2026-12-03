# CARD P2a · 步骤 2 第一件：oracle 图灵机 + 对角化（∃A, P^A ≠ NP^A）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条立刻验证 + commit；15 分钟硬时限，到点停手交已完成部分
- 新文件 `PvsNP/OracleDiag.lean`

## 1. 这是路线图第 2 步的真东西
步骤 1 已收口，本条不碰它。目标是 Baker–Gill–Solovay 的**前半**：
**存在 oracle A 使 P^A ≠ NP^A**（对角化方向）。后半（P^A = NP^A 用 TQBF）不在本条范围。

## 2. 第一步：先查重（不许自造）
grep 这些名字，报告里必须写清哪些已存在、能不能直接用：
`OracleP` `codeOracle2` `OracleInline` `P^A` `NP^A` `OracleTM` `query`
- 已有定义就用，**不要新建第二套**
- 若已有定义与你需要的形状不符，**先报告**，不要硬套

## 3. 任务（250–400 行）

### 3.1 oracle 图灵机（若无现成）
最小定义即可：普通 TM + 一个询问带，δ 加「询问」动作，回答由集合 A 决定。
**允许简化**：不必实现询问带的物理移动，可以是「δ 在询问态直接查 A」，只要写清这是简化模型且语义等价。

### 3.2 对角化语言
```lean
def diagSet : Set (ℕ)   -- 或 Set (List Bool) / Set String，按仓库现有编码取
```
经典造法：枚举所有多项式时间 oracle 机 `M_i`，令 `x_i` 为长度合适的输入，
`x_i ∈ A ↔ M_i^A 在 |x_i|^i 步内拒绝 x_i`。自指要处理「M_i 询问 A 关于 x_i」。

### 3.3 主定理
1. `diag_not_in_P`：`diagSet ∉ P^A`（即不存在多项式 oracle 机判定它）
2. `diag_in_NP`：`diagSet ∈ NP^A`（猜见证 + 一次询问，或按你选的语言定义）
3. 合起来 `oracle_separation : P^A ≠ NP^A`

### 3.4 若做不到全量
**优先保证 3.1 + 3.2 的定义层 + `diag_not_in_P` 的陈述与部分证明**。
做不完就写明缺哪一条引理，**不许 sorry**。

## 4. 禁止
不引新 axiom；不用 `native_decide`；不许 `sorry`/`admit`；不改任何已有文件

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.OracleDiag` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 20 行）
首句：仓库里有哪些 oracle 定义可复用（grep 结论）。
然后：oracle TM 建没建、`diagSet` 定义、`diag_not_in_P` / `diag_in_NP` 各自成没成、commit、行数、EXIT、公理表、缺口。
