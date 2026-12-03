# CARD L7ck · 发带机段 C（`eFwd`+`eFwdWrite`，附上一线的预研数字）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`EmitTM.lean` / `EmitRun.lean` 只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/EmitRunC.lean`

## 现状（`caa6067`，308 行，段 B 全绿）
- ✅ `eBack_run` 恰 `3(k+1)` 步；`eBackWrite_run` 1 步；累计 `3(k+1)+1`
- ✅ `eBackWrite_flat` 逐字 = `start :: cellm na ++ cellm nq' ++ cellm na' ++ cellm nd`（`cellm = blk.map some ++ [sep]`）
- ✅ 辅助：`walkLeft_state` / `walkLeft_fields_congr` / `walkLeft_add`
- ⬜ 段 C 未动

## 上一线的预研（未过 Lean，当假设用，**证不出来就推翻它**）
- `eFwd` 应恰 `3(k+1)` 步，出口 `⟨eFwdWrite,0,0⟩`，`left = reverse (start :: cellm na ++ cellm nq' ++ blk na')`，头=项尾 `sep`
- `eFwdWrite` 手工核 `5k+8`（mode0 `k+2` + 移位 `4(k+1)` + 收尾 2 步）
- 出口带面应 = `start :: cellm na ++ cellm nq' ++ cellm na' ++ hd :: cellm nd`，头在 `hd` 后一格（`cellm nd` 首格）
- k=0/2 手算一致

## 任务（200–300 行）
1. `eFwd_run`：右走到项尾 `sep`
2. `eFwdWrite_run`：带符号右移 + 块首写 `hd`
3. 各给：步数、出口相位、出口带面（逐字 `blk` 分解）

### 硬要求
- **先 `eFwd`，通了再 `eFwdWrite`**
- 预研数字与实际不符 → **写实际值 + 原因**，别硬凑
- `eFwd` 若也要「数步」而非「探空」，说明为什么

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitRunC` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
段到第几（首句）、实际步数 vs 预研（5k+8 对不对）、出口带面、commit、行数、EXIT、公理表。
