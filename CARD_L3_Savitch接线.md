# CARD L3 · Savitch 接线：把 `SliceGapFor codeOracle2` 打掉（最高价值）

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`e5f3549`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean PvsNP/<文件>.lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库
- 🔴 不改已存在文件；新文件 → `PvsNP/SavitchLift.lean`

## 1. 前情（已机检）

- `SliceGapFor A` 定义在 `TqbfRoute.lean:130`；`SliceGapProbe.sliceGapFor_iff_forall_slice_mem_pspace`
  已机检等价于「每个切片语言都在 PSPACE」。
- 主格 = `NP^PSPACE ⊆ PSPACE`，也就是 **Savitch**。
- 已经绿的零件（全部 EXIT=0，零 sorry）：
  `NondetTM.lean`（非确定机模型 + `naccepts_iff_reachable`）、`CfgCode.lean`、
  `DblLoop.lean`/`DblEval.lean`/`DblStack.lean`/`DblBridge.lean`（二分求值/递归栈）、
  `SavitchCore.lean`、`SavitchBudget.lean`、`SpaceGrowth.lean`/`SpaceAccounting.lean`、
  `OpenGaps.lean`（缺口清单：`SliceGapOpen`、Savitch 抬升那两条）
- `OpenGaps.lean` 里已写明还差：邻接 `adj` + 编码 `encode` → 一台判定 `Reachable adj u v` 的 `SpaceDecider`。

## 2. 任务（先侦察 5 分钟，再动手）

### 2.1 侦察（不许跳）
只 grep 这七个文件，确认：
1. `DblEval` 里「二分判定 Reachable」的主定理**到底叫什么、贡献是什么**；
2. 有没有已经写好的 `SpaceDecider` 包装（`def … : SpaceDecider`）；
3. `SliceGapFor` 需要的每个切片语言长什么样（`oracleSliceLang A j q`）。

### 2.2 主交付：`ReachabilityDecider`
在 `SavitchLift.lean` 里给出判定 `Reachable adj u v` 的 `SpaceDecider` 实例
（直接复用 `DblEval` 的二分算法；如果它已给了「步数 ≤ 多项式」，把包装写薄）。
要求：**空间界写出来**，形如 `space ≤ (log n)^2 * const`，常数明确。

### 2.3 次交付（做得到才做）
把这个判定器接到「切片语言 ∈ PSPACE」上，逐步逼近 `sliceGapFor_codeOracle2`。
⚠️ **做不到就明确交回**：把剩余缺口写成一条 `def … : Prop`（照 `OpenGaps` 的惯例），
并在报告里写清「还差哪一步、为什么」，绝不留一个假定理。

## 3. 判据
- `lake env lean PvsNP/SavitchLift.lean` EXIT=0，零 error / 零 warning
- 零 `sorry`/`admit`/新 `axiom`/`native_decide`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 🔴 **不许用 `axiom` 假装打通**

## 4. 节奏
- **每 12 分钟 commit**（20–22 分钟会被截断）
- `git add` 只加新文件
- 2.2 必须先落地，再谈 2.3

## 5. 报告（≤ 30 行）
侦察结论三条、commit、行数、定理名、空间界、EXIT、公理表、剩余缺口。
