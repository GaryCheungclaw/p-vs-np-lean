# CARD L7bq · 用 `IsRoundExit` 把 m 轮归纳走完（表循环收口）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/ScanLoopDone.lean`

## 弹药（全在）
- `RoundFullMissQ.roundFull_miss_q`（`81f3cfc`）+ `RoundFullMissA.roundFull_miss_a`（`34c94a7`）
- `EatBlank.IsRoundExit` + `exit_q_isRoundExit` / `exit_a_isRoundExit` + `TapeBlankEq`（`e77aed9`）
- `ScanLoopFull.scanLoop_round` / `scanLoop_miss_all`（`131ef70`）

## 任务（150–250 行）
用 `IsRoundExit` 作为**轮次接口**，把归纳接上：
1. `round_step`：`IsRoundExit` 态跑一轮 ⇒ 仍是 `IsRoundExit` 态（计数 +1）
2. `scanLoopDone`：m 轮全不符 ⇒ 表机 reject，步数按 m 累加（`m * 一轮步数`）
3. 若 `IsRoundExit` 不含计数，就明说「需要把计数并进去」或「计数在外面记」

### 硬要求
- **先做第 1 条**（接口闭合才是关键），第 2 条是体力活
- 如果发现 `IsRoundExit` 不含计数导致归纳接不上，**明说**，别硬凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.ScanLoopDone` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`round_step` 成没成（首句）、计数在哪、`scanLoopDone` 成没成、commit、行数、EXIT、公理表。
