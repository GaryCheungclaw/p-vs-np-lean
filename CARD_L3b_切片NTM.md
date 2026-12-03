# CARD L3b · 把 `acceptScan` 语义变成真 `NTM`（Savitch 接线的下一步）

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：接 L3 的 `aa8d9cc`（先 `git log --oneline -3` 核准）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件；新文件 `PvsNP/SliceNTM.lean`

## 1. 前情（已机检，别重做）

L3 已交 `PvsNP/SavitchLift.lean`（328 行，EXIT=0）：
- `reachDecide` / `ReachabilityDecider` / `reachabilityDecider`
- `acceptScan_iff_naccepts`、`acceptScan_iff_exists_reachable`
- 空间界 `≤ 5(log₂n+2)²`
- 缺口登记：`SavitchLiftMachineOpen adj encode`

同库已有真非确定机模型：`PvsNP/NondetTM.lean`，`Cfg Q Γ`、`NStep`、`NRun`、`NAccepts`、
`naccepts_iff_reachable`（非确定接受 ⟺ 格局图可达）。**不要重造**。

## 2. 任务（新文件 `PvsNP/SliceNTM.lean`，目标 350–600 行）

把切片语言的语义 `∃ y, |y| = q|x| ∧ d.M 接受 y` 做成一台**真 `NondetTM`**：

### 2.1 猜测机
先做「写 `|y| = q n` 个猜测位」的非确定机 `guessTM`：状态数有限、每步二分支（0/1），
给出 `space` 与 `steps` 的精确/上界（写常数），并证「接受 ⟺ 带上正好 q n 个猜测位」。

### 2.2 复合机
把它与「在 oracle 下模拟 d.M」串起来。⚠️ 若库里没有现成的 oracle-机器组合子，
**只在语义层做**：给出 `sliceNTM` 的定义 + 定理
`sliceNTM_NAccepts_iff : sliceNTM.NAccepts x t ↔ (∃ y, |y| = q(|x|) ∧ …)`，
把「跑 d.M」这一环写成**具名前提** `RunOracleUnderTM`（照 `OpenGaps` 惯例），不要假装做了。

### 2.3 空间账
给 `sliceNTM` 的空间上界（含常数），并证明它 ≤ `5(log₂n+2)² + O(q n)`（按实际需要的写法）。

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning
- 零 sorry / admit / 新 axiom / native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 🔴 不许用恒接受机/退化图凑实例

## 4. 节奏
- 每 12 分钟 commit；`git add` 只加新文件
- 先交 2.1（能单独机检），再做 2.2/2.3

## 5. 报告（≤ 25 行）
commit、行数、定理名、精确步数/空间账、EXIT、公理表、具名前提清单。
