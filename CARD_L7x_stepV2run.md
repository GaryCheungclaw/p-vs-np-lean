# CARD L7x · `stepV2_run` 串接（用 `phase_run` 反复套，收装配）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`StepTMV2.lean`、`CfgNormalize.lean` 只 import）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 **分段提交**：每串通 2–3 段就 commit 一次
- 新文件 `PvsNP/StepTMV2Run.lean`

## 1. 现有弹药（`a324b65`）
- **`phase_run`**：子机跑 `m+1` 步恰 accept ⇒ 整机 `m+1` 步落到 `(next p, start)`，带面 = 子机终局带面
- `phase_run_aux`：跑中相位不变
- `stepV2`：9 相位 `rew1→readH→rew2→readS→rew3→writeH→rew4→writeS→rew5`，状态 `P ⊕ Σ p, Q p`，`blank_consistent` 已证
- 缺口原文：「各原语 run 定理都从自己的 `initCfg`/`preList` 出发，需要逐段把带面搬进 `phase_run` 的前提」

## 2. 任务（250–350 行）
把九段串起来：
- 每段只需给**两条桥**：① 当前带面 = 该原语的入口形态 ② 原语终局带面 = 下一段的入口形态
- **允许把桥写成假设**（`h₁ : …`），但最后必须有一条**无假设**的主定理（哪怕只能在具体初始带面上成立）
- 优先顺序：`rew1→readH→rew2` 先串通（3 段），出一份可编译的中间结论

### 2.1 定理
1. `stepV2_prefix`：前 3 段串通（带面 + 步数）
2. `stepV2_run`：全链，给定初始带面 ⇒ 恰 N 步后带面 = 「头值 a'、状态 q'」编码、accept、格数不变
3. `decide` 小测：k=1 端到端

### 2.2 若时间不够
交前 3 段 + 缺口清单（缺哪条桥、桥的两端各是什么）。**不许 sorry 不许假定理。**

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `StepTMV2.lean` / `CfgNormalize.lean` / `StepTMV0*.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.StepTMV2Run` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 18 行）
首句：`stepV2_run` 成没成（成 / 只到前 3 段）。
然后：串到第几段、步数公式、缺哪些桥、commit、行数、EXIT、公理表。
