# CARD L3d · 切片语言 ∈ PSPACE（在具名前提下）

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：先 `git log --oneline -3`（应在 `44d995d` 附近）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/SliceInPSPACE.lean`

## 1. 前情（已机检）

- `PvsNP/SliceNTM.lean`（560 行）：`guessTM_accepts_iff`（精确 N+1 步）、
  `sliceNTM_NAccepts_iff`、`sliceNTM_accepts_iff_slice`、
  `sliceNTM_space_le_budget : ≤ 5(log₂|x|+2)² + |x| + q.eval|x| + 2`
  唯一未证一环：`RunOracleUnderTM`（结构字段，不冒充定理）。
- `PvsNP/SavitchLift.lean`：`acceptScan_iff_naccepts`、`ReachabilityDecider`。
- 目标侧：`oracleSliceLang A j q`（`TqbfRoute.lean` 附近），`SliceGapFor` 需要「每切片 ∈ PSPACE」。

## 2. 任务（新文件，300–500 行）

### 2.1 先认清 PSPACE 的口径
grep `PSPACE` / `SpaceDecider` / `InPSPACE` 在库里的**真定义**（`PspaceOracle.lean`、`NPOracleInPSPACE.lean`）。
别自造类；用库里已有的。

### 2.2 主交付
```lean
theorem sliceLang_mem_pspace (hRun : RunOracleUnderTM S.dAccepts) (j q) :
    oracleSliceLang codeOracle2 j q ∈ PSPACE
```
（名字以库里实际口径为准；若 PSPACE 是 `Set (List Bool) → Prop` 之类，按实际写。）

要点：
- 空间账直接用 `sliceNTM_space_le_budget`，但要注意它里面带了 `|x|` 这一项，
  所以必须论证 `|x| + q.eval|x|` 相对 `|x|` 是多项式（q 是多项式时间界，取它的多项式上界）。
- 时间不设界（PSPACE 只看空间），别自己加时间约束。

### 2.3 明确不做
- 🔴 不去证 `RunOracleUnderTM`（那是 OTM→TM 编译器，另算）
- 🔴 不声称 `NP ⊆ PSPACE` 或 Savitch 已机检
- 🔴 不用 axiom 补洞

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 12 分钟 commit；只 add 自己的新文件
- 若 PSPACE 口径和预期差太远（比如库里根本没有类定义），**立刻停手并在 10 分钟内回报告**，不要硬造

## 5. 报告（≤ 25 行）
PSPACE 的真口径是什么、commit、行数、定理名、空间界怎么转成多项式、EXIT、公理表、剩余缺口。
