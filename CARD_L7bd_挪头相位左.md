# CARD L7bd · 左向挪头相位（对称版）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2ShiftL.lean`

## 模板
`StepV2Shift.lean`（`f6bbe3c`，199 行）就是右向版，199 行照抄，只把最后那个子机换成 `ShiftLeftV3TM.tm`。
- `PhS = base Ph + phShift`，`nextS: rew5 ↦ phShift` 不变
- `accP/badP = phShift` 照抄
- 挪头步数改用左向公式 `|L|(k+1)+4k+5`（`L=[]`, `k=1` 时 = 9？按实算）

## 任务（180–250 行）
1. `stepV2ShiftL_run`：k=1，从 48 步出口态起跑，落 `⟨phShift, go⟩`，带面头左移一格
2. `shiftL_run` 子机层面到 `.done`
3. 若 `L=[]` 边界有 reject 分支，明说

### 硬要求
- 只做左向，别碰右向文件
- 做不完交子机层 + 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2ShiftL` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`stepV2ShiftL_run` 成没成（首句）、步数、commit、行数、EXIT、公理表。
