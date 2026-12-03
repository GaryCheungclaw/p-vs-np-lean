# CARD L7ag · 命中后连读三字段 `read3FieldsTM`（q'、a'、d 搬进状态）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/Read3Fields.lean`

## 1. 谁提供零件
- `readBlkOutTM k`（`bc3f87f`）：读完 k 位，**停在值态**（`state = 值`），步数 `k+1`
- `SkipN.skipTM N`（`8e6eb2b`）：跳 N 格，步数 `N+1`

流水线需要：从第 3 格（`q'`）开始，连读 `q'`、`a'`、`d`，三个值都要带在状态里走到最后。

## 2. 任务（200–300 行）

状态编码建议：`((q', a') , d)` 打包成
```lean
Fin (2^k * 2^k * 3 + 2)   -- 或按实际格宽定；d ≤ 2 只占 2 位，但表里若存 k 位就按 k 位
```
**先 grep 实际 d 的存储宽度**（`TableV3`/`entTape` 里第 5 格存法），按实际来，别照抄我的猜测。

### 2.1 分三段（每段一条定理）
1. `read3_q`：读 `q'` 进状态
2. `read3_qa`：读 `a'`，与 `q'` 一起带在状态里
3. `read3_full`：读 `d`，三个值齐全，带面不变

### 2.2 硬要求
- 段间跳格位置要靠 `skipTM` 的精确步数算，不许「假设跳对了」
- 若状态装不下三个值（宽度爆掉），**立即报告**，给出现有预算下最多能搬几个

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.Read3Fields` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
d 实际存储宽度（首句必答）、能搬几个值、状态数、段到第几、commit、行数、EXIT、公理表。
