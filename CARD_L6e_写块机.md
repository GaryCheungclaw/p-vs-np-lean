# CARD L6e · 写块机 `writeBlkTM`（把定长块写到带上，Q 有限）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/WriteBlkTM.lean`

## 1. 背景
`StateBlock.lean`：`stateBlock k n`（低位在前，长度 k）。
`OverwriteFin.lean`（L6b，可能仍在跑）：`owFin (w)` 覆盖固定串，状态 `Fin (|w|+2)`。
本卡要的是：**把 `stateBlock k n` 写到带上，n 是机器参数（编译期常量）**，状态有限。

## 2. 任务（180–260 行）

```lean
def writeBlkTM (k n : ℕ) : TM (Fin (k + 2)) (Option LSym)
```
- 状态 `0` = 起点，`i+1` = 已写 i 位，`k+1` = accept
- 逐格写 `stateBlock k n` 的第 i 位（低位在前），写完右移一格
- **带子总长不变**：写的是已有格，不新增（若写区不足则 reject，写清）

### 2.1 定理
1. `writeBlk_run`：起点右带 ≥ k 格 ⇒ 恰 `k` 步后这 k 格 = `stateBlock k n`，读头停在第 k+1 格，accept
2. `writeBlk_tape_len`：cells 不变（写已有的格）
3. `writeBlk_reject`：右带不足 k 格 ⇒ reject，已写前缀保留（部分写）
4. `writeBlk_wf`：`SeqTM.WF`
5. `decide` 小测：k=3, n=5 ⇒ 写成 `[st 1, st 0, st 1]`

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态里不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteBlkTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
状态类型、`writeBlk_run` 前提、部分写语义、commit、行数、EXIT、公理表。
