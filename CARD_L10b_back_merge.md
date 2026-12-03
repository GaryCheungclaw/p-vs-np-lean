# CARD L10b · 补 `back → merge*` 两相（`bkShift` + `bkJoin`），真 δ 落地

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchBackMerge.lean`｜**45 分钟**｜**20 分钟没实质进展就提交已成的部分 + 报告卡点**
- 🔴 只读下面 4 个

## 只读这四个
- `PvsNP/SavitchEdgePlan.lean`（**先读文件头 1–60 行：这条边的方案就写在那里**）
- `PvsNP/SavitchPushExit.lean`（`realTM11` 的写法：相位枚举 / `st11` 状态字 / `delta11` / 出边定理的模板）
- `PvsNP/SavitchRound96.lean`（`tail_run`：`back → bkShift → bkJoin → mergeAll → postMerge → depthDec → back` 的**期望轨迹**，以及 `back` 入口面带形状）
- `PvsNP/SavitchNoPend.lean`（`SG` / `carryIdx` / `symOf` / `frameWidth` 这些基础）

## 任务（250–350 行）
在**新机器** `realTM13 : TM (Fin 108) Alph` 上落地这一条边（27 相 × 4 = 108，字面）：

1. 相位表 = 现有 25 相 + `bkShift` + `bkJoin`（共 27 相，`phaseList13_length = 27`，`stateCount13 = 108`）
2. δ 两条边（按 `SavitchEdgePlan.lean` 头的方案）：
   - `back`（头在进位格）→ `bkShift`：写回进位符、`Dir.right`，头落到 scratch 头
   - `bkShift` → `bkJoin`：读 scratch 头，把进位格并入栈/草稿（写回）
   - `bkJoin` → `mergeAll` 或 `mergeAny`：按并入的位选合并相（真分支，不是常数）
3. **唯一验收 `edge_back_merge`**：从 `back` 入口面带起，**恰好 2 步**落到 `mergeAll`/`mergeAny` 入口面，带面**逐字**给出（左带 / 头 / 右带三个字段都写出来）
4. **`≠` 证据（必须有）**：① 步数是 2 不是 1（`run 1` 的构型 ≠ `run 2`）② `mergeAll` 与 `mergeAny` 的状态字不同（写出具体数：`12*4+cid` vs `13*4+cid`，`cid` 取具体值举例）
5. **诚实边界**：如果 2 步不够（例如 `bkJoin` 还要再移一格），**不要硬凑**。把实测需要几步、卡在哪、要几个相写进报告和文件头注释，并把已证的半边（`back → bkShift`）作为定理交付

## 硬要求
- 新相位**不改带面**，只改状态字（除非方案本身要求移动一格）
- 不许把「按参数重写 / 把值塞进初始草稿」当机器（这是今天的红线）
- 每个定理后面跟一句注释写清「哪里 ≠」
- 不许 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchBackMerge.lean` 与 `lake build PvsNP.SavitchBackMerge` 均 EXIT=0；
零 error / 零 warning；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 14 行）
`edge_back_merge` 成了没（首句）｜2 步还是几步｜`≠` 的两个数｜commit｜行数｜EXIT｜公理表｜没成的卡点（具体到相/格）
