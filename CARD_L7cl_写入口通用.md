# CARD L7cl · 通用 k 第五刀：`WriteEntryFull`（审计最后一项「易」档）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/WriteEntryGeneral.lean`

## 依据
`AUDIT_K_GENERAL.md` 顺序：SpaceLedger ✅ → 原语组 ✅ 4/4 → 扫描组 ✅ 6/6 → 读机组 ✅ 5/5 → **WriteEntryFull** → StepFinal 系谱。
已完成四刀全是「已通用零重证」。

## 任务（150–250 行）
`WriteEntryFull.lean`（327 行，`f899b4c`/`033b331`/`f6c6b71`）三条：
1. audit `writeEntryV3_run` 签名：`(N+1)+1+(k+1)` 里 `N` 是不是 `5(k+1)` 写死？还是自由的？
2. 通用化：给 `writeEntryV3_run_general`，步数显式含 `k` 与 `N`（若 `N` 必须 `5(k+1)`，说明为什么）
3. `fieldTape_setAt` 三段式若也受 k 影响，一并给通用版
4. `W ++ blkΓ k o` 形态的通用性确认

### 硬要求
- 先 audit 再动手，**已通用就直接引用**
- 若 `N` 被钉成 `5(k+1)`，判断这是**语义必需**还是**可以放开**，写清理由
- 做不完交第 1、2 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.WriteEntryGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`N` 自不自由（首句 + 理由）、通用版成没成、步数式、commit、行数、EXIT、公理表。
