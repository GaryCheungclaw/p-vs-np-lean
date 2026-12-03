# CARD L7bm · 「吃掉左带首格空白」桥（统一两路的出口配置）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/EatBlank.lean`

## 缺口（`34c94a7` 原文）
> 左带不一致——右路回卷天然留下 `[none]`（miss_q 是 `[]`），差恰好一格 blank，
> 带语义等价但字面非同一配置；要逐字接下一轮需补一条「吃掉左带首格 blank」的桥（未做）

## 任务（120–200 行）
做一台最小机（或纯引理，**先看哪个便宜**）：
- 入口：`⟨haltS, none :: l, sep, R⟩`（左带首格是空白）
- 出口：`⟨haltS, l, sep, R⟩`（左带首格被吃）
- 步数常数（估计 1–2 步）

### 定理
1. `eatBlank_run`：步数 + 出口配置
2. `roundFull_exit_unified`：把 `RoundFullMissQ.roundFull_miss_q` 与 `RoundFullMissA.roundFull_miss_a` 的出口**统一成同一配置**
3. 若这台机必须动读头（比如要求读头不能在 sep 上），**明说**并给出替代：是否可用带等价关系（`SameTape` 那种）代替逐字相等

### 硬要求
- **先判断该不该做**：如果「带等价即可」在下一轮归纳里够用，那就不必造机，只证等价关系保持。这比造机便宜。先判，再动手。

## 判据
单文件 `lake env lean` + `lake build PvsNP.EatBlank` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
该不该造机（首句 + 理由）、成没成、步数、commit、行数、EXIT、公理表。
