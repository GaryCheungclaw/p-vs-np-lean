# CARD L7dc · 步骤二开锤第一刀：带 oracle 的机器 `OracleTM` 骨架

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/OracleTM.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 为什么要这个
步骤一要的是「固定 oracle 的塌缩」（`OracleP codeOracle2`）。步骤二要的是**变 oracle**：`∃A, P^A ≠ NP^A`。
现有的机器模型没有「一步问外部黑箱」这个动作，**必须先造这个动作**。

## 任务（180–280 行）
1. **`OracleTM`**：在现有 TM 结构上加一个「问 oracle」的转移。
   - 建议：机器带一个 `ask : Γ → Bool` 的动作（写问号 + 进问询态 + 下一态由 `A` 决定）
   - 若现有 TM 结构不好改，**另起一个并列结构**，别动老的
2. **`oracleRun`**：给定 `A : Set (List Bool)`（或 `ℕ → Bool`）跑 n 步
3. **`POracle A`**：存在多项式时间机器判定它（用你现有的步数/时间界）
4. **`NPOracle A`**：存在多项式时间验证机
5. 证一条最小的：`POracle A ⊆ NPOracle A`（对任意 A）

### 硬要求
- **第 5 条是验收核心**：连包含关系都证不出，就说明定义写坏了
- oracle 的编码方式（`Set (List Bool)` 还是 `ℕ → Bool`）**选一个说清理由**，别两套并存
- 不碰 `OracleP` / `codeOracle2` 那套已收口的东西

## 判据
单文件 `lake env lean` + `lake build PvsNP.OracleTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
第 5 条成没成（首句）、oracle 编码选了哪种及理由、`ask` 怎么加进转移、commit、行数、EXIT、公理表。
