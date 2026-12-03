# CARD L7cq · 通用 k 硬骨头：把 `legH` 做成 `∀ k` 的模板（只做一条 leg）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/LegGeneral.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`face784` 里一并提交的 `StepTMV2General.lean`，80 行）
- ✅ `Qph k` / `Mph k v s'` / `stepV2 k v s'` 已通用（`Mph_one` 证 k=1 退化为旧机）
- 🔴 下游 8 文件 80+ 处 k=1 特化：`StepFinal.legH`(m=7)、`StepFinal2` 七段 m=(7,1,10,4,2,3,6)、`StepV2Compose` 三处、`StepDispatch.seg0/exit0`、`StepV2Dirs`、`TapeMirror` 四处

## 任务（200–300 行）
**只做一条 leg 的通用版**，当模板用：
1. 挑最简单的一段（建议 `StepFinal.legH`，8 假设那种）
2. 写 `legH_general (k : ℕ) (hk : 0 < k) …`：入口/出口/步数全带 `k`
3. 若 `m=7` 是相位下标（跟 k 无关），说明它为什么不受影响
4. 给出「其余六段照此推广要改什么」的清单（3–5 条）

### 硬要求
- **只做一条**，做完给出模板
- `m=7` 这类数字要分类：**相位下标**（与 k 无关）vs **块宽**（随 k 变）
- 若发现某条 leg 的前提里藏着 `k=1` 的实质内容，**明说**

## 判据
单文件 `lake env lean` + `lake build PvsNP.LegGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
哪条 leg（首句）、成没成、`m=7` 是下标还是块宽、其余六段的推广清单、commit、行数、EXIT、公理表。
