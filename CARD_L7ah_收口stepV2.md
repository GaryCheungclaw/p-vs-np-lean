# CARD L7ah · 收口：`stepV2_run` 无假设端到端（k=1、单项表、d=0）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交（每串 3 段 commit 一次）
- 新文件 `PvsNP/StepFinal.lean`

## 1. 缺口应该已经全填了（逐条核，缺了立刻报）
- `phase_run`（`a324b65`）：相位推进
- `writeHeadV3_run_cfg`（三件套）+ `writeHeadV3_not_halted_before`（`1781192`）
- `writeStateV3_run_check / run_cfg / not_halted_before`（`1781192`）
- `readHeadV3_not_halted_before` / `readStateV3_not_halted_before`（`bb11935`）
- `cfg_normalize` / `run_eq_walkLeft`（`1c3abdf`）
- 三连左右（`3e0d4ee` / `6902f6c`）
- `stepV2` 九相位 + `SameTape`/`Leg`/`Chain`（`a324b65` / `2fa2ed5`）

## 2. 任务（250–400 行）
把 `StepTMV2Run.lean` 里那八段假设**逐个用上面的引理消掉**，得到一条**无假设**的 `stepV2_run`。

范围照旧：`k = 1`、单项表、`d = 0`。

### 2.1 定理
1. `stepV2_run`：给定初始带面（写清形状）⇒ 恰 N 步后带面 = 「头值 a'、状态 q'」的编码，accept
2. `stepV2_cells_eq`：由 `SpaceLedgerV3.tapeLen_step_eq` 接一句
3. `decide` 小测：k=1 端到端（真跑，不是假设）
4. 步数：`N = 1 + Σ(段步数)`，每段用对应的精确公式

### 2.2 若某段消不掉
写明**是哪条假设、还缺哪条引理、缺的东西长什么样**。
没有 `sorry`。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改任何已有文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.StepFinal` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
首句：`stepV2_run` 有没有做到**无假设**。
然后：八段假设消掉几个、步数 N 的公式、还缺什么、commit、行数、EXIT、公理表。
