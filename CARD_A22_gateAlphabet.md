# CARD A22 · 门字母表与描述长度

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/GateAlphabet.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/GateAlphabet.lean`｜**20 分钟**

## 背景
- A15/A16：每格 9 门，`totalGatesClosed t m = 9tm + 0`。
- A20：`spaceTimeSize t = 9t(2t+1)`；A21 在做求值机。
- 自然证明那条屏障还缺**构造性**：门类型必须来自**有限字母表**，否则「描述长度」无意义、DAG 可以编码任意信息作弊。

## 只读这几个
- `PvsNP/SpaceTimeBridge.lean`（`stepGate` / 每格 9 门的两级选择器结构）
- `PvsNP/SpaceTimeCompact.lean`（`spaceTimeSize`）

## 任务（100–140 行）

1. **门字母表（验收 1，核心）**：把 `stepGate` 里用到的门类型显式列成归纳类型
   ```lean
   inductive GateTy | konst | not | and | or | sel2 | …
   ```
   并证 `Fintype GateTy`、`Fintype.card GateTy = 具体数`（**必须是真数字，不许 `≤`**）。
2. **每格 9 门用的门型不超过字母表（验收 2）**：
   ```lean
   theorem gate_uses_alphabet (i : Fin 9) : 第 i 个门的类型 ∈ GateTy
   ```
   逐门列出（9 门结构是 1 个 not + 两级 2:1 选择器）。
3. **描述长度（验收 3）**：
   ```lean
   theorem desc_length (t) : 描述比特数 ≤ spaceTimeSize t * log2 (card GateTy) + 常数
   ```
   给具体常数（拓扑序本身不用存，因为下标递增；边要存：每门 `arity` ≤ 2 ⇒ 每门 2 条边 × `log2(9t(2t+1))` 位）。**算清楚，给数字**。
4. **数字**：`#eval`：`card GateTy`、`spaceTimeSize 1 = 27`；证 `(27:ℕ) ≠ 9`、`(9:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 描述长度算不清就给「门数 × 每门位数」的显式和式，**不许写「某个常数」**
- 🔴 门数不许悄悄从 9 变多；变了就报「第几门多出来、为什么」

## 判据
两条命令 EXIT=0；`Fintype.card GateTy` 具体值 + 描述长度显式式；`27 ≠ 9`

## 报告（≤ 9 行）
字母表大小（首句）｜9 门逐门核对结果｜描述长度式与常数｜数字｜
commit｜行数｜EXIT｜公理表
