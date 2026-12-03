# CARD L7q · 补 `stepV0_run`（归一化已就位，这次能串了）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（含 `StepTMV0.lean`，只 import）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/StepTMV0Run.lean`

## 1. 上次卡点已解决（`1c3abdf`，`CfgNormalize.lean`）
- `cfg_normalize`：任意配置左走 `left.length` 步 ⇒ `left = []`，带面守恒
- `walkLeft_spec` / `walkRight_spec`：走带过程中的精确形状
- **`run_eq_walkLeft`**：δ 恒 `(s,a,left)` 且不停机 ⇒ `run n = walkLeft n`
- ⇒ 不必逐段手搬格，串接时只需说明「相位在搬」

## 2. 任务（250–400 行）

复用 `StepTMV0.stepV0`（只 import），补：
1. `stepV0_run`：主定理。给定初始带面（照机器实际前提）、命中、`d=0` ⇒
   恰/至多 N 步后带面 = 「头值 a'、状态 q'」的编码，accept，**格数不变**
2. 每段的「离开 home → 回 home」用 `run_eq_walkLeft` + `cfg_normalize` 处理，**不要逐段重证搬运**
3. 步数：允许只给上界（Σ各段 + 段间），但要把公式写清
4. `decide` 小测：k=1 端到端

### 2.1 若仍串不通
写明卡在第几段、缺哪条桥，**不许 sorry、不许假定理**。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `StepTMV0.lean` / `CfgNormalize.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.StepTMV0Run` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 18 行）
`stepV0_run` 成没成（首句必答）、用了归一化省掉几段、步数公式、commit、行数、EXIT、公理表、卡点。
