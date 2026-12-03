# CARD L7dr · 三件接成一台：编码机 → 回环机 → 解释器，端到端跑 T 轮

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 20 分钟额度｜新文件 `PvsNP/UniversalLoop.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 三件已齐
1. **编码机**：`eTailSel`（`3343462`）出口带面**逐字等于 `emitFrame`**；`emit_full_run`（`ffe09f8`）六段 `16k+26` 步
2. **回环机**：`stepV2Loop`（`702f1f2`）真 `TM`，`feedBack_round`：跑 `m` 步首停 ⇒ 回环机 `m+3` 步回起点、带面逐字不动；`feedBack_iterate`：`T` 轮 = `T*(m+3)`
3. **解释器**：`stepV2_run_general_fully_closed`（`ec76cfa`）无前提、`12k+36` 步；`TStepFullCfg` / `TStepFullRun` 完整构型三件套

## 任务（150–250 行）
1. **接口对齐**：把 `emitFrame` 的带面形状，与回环机/解释器的入口带面形状**逐字比一次**，列出所有不匹配处（很可能有，别假设能拼）
2. **`universal_run`**：若接口能对齐，证「编码 T 轮 = 一条 `TM.run` 定理」（不是 Chain 拆开）
3. **若接口对不齐**：写清差在哪几格，给出「需要哪种适配机」的一句话方案
4. 顺手核：`stepV2Loop` 的 `hsafeR`（首停）假设，在解释器这条路上能不能被 `TStepFull*` 的结果**实例化**掉

### 硬要求
- **第 1 条先做**，接口不对齐就别硬拼第 2 条
- 不许用 Chain/`run_add` 把「分段跑」包装成「一台机器跑」
- 做不完交第 1 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.UniversalLoop` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
接口对齐没（首句 + 差在哪）、`universal_run` 成没成、`hsafeR` 能不能消、commit、行数、EXIT、公理表。
