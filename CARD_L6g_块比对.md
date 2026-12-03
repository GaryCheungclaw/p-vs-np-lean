# CARD L6g · 块比对机 `cmpBlkTM`（读 k 格并与常量比）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/CmpBlkTM.lean`

## 1. 背景
`TableV3.lean`：表项 = `sep` + 五个定长 k 位块。
匹配相位要做的第一件事：**「这一块是不是值 n」**。
`ReadBlockTM.lean`（L6d）可能仍在跑，别依赖它；本卡自己逐位比，不读进状态再比。

## 2. 任务（180–280 行）

```lean
def cmpBlkTM (k n : ℕ) : TM (Fin (k + 2)) (Option LSym)
```
- 状态 `0` = 起点，`i+1` = 已比 i 位且全对，`k+1` = accept（也可再拆 reject，写清）
- 逐格：读第 i 格，与 `stateBlock k n` 的第 i 位比；不等 → reject；全等 → accept
- **带子一字不改**（只动读头）；读完读头停在第 k 格之后

### 2.1 定理
1. `cmpBlk_accept`：该处恰为 `stateBlock k n` ⇒ 恰 `k+1` 步后 accept
2. `cmpBlk_reject`：某位不同 ⇒ 恰 `i+1` 步后 reject（`i` = 第一个不同的位置）
3. `cmpBlk_tape_eq`：左右带逐字不变
4. `cmpBlk_wf`：`SeqTM.WF`
5. `decide` 小测：k=3 比 5 与 `[1,0,1]` ⇒ accept；比 5 与 `[1,1,1]` ⇒ reject

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态里不许塞 List（用 `Fin (k+2)`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.CmpBlkTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
状态类型、accept 步数、reject 步数与位置关系、commit、行数、EXIT、公理表。
