# CARD L6v · 跳项机 `skipEntryTM`（右移固定格数，小活）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/SkipEntryTM.lean`

## 1. 用途
`TableV3` 表项 = `sep` + 5 个 k 位格，每格宽 `k+1`（k 位 + sep）。
匹配失败后要**跳到下一项**，就是右移固定 `5*(k+1)` 格。这是 `stepTM` 里最常用的小动作。

## 2. 任务（120–200 行）

```lean
def skipEntryTM (k : ℕ) : TM (Fin (2*(k+1) + 2)) (Option LSym)
```
- `0` = 起点（右移并计数），`1..N` 已跳格数，`N+1` accept，`N+2` reject
- 右移 `5*(k+1)` 格；中途撞空白/`endT` ⇒ reject（读头停在该格）
- 带子一字不改

### 2.1 定理
1. `skipEntry_run`：右侧足够长 ⇒ 恰 `5*(k+1) + 1` 步 accept，读头位置精确
2. `skipEntry_tape_eq`
3. `skipEntry_reject`：提前撞终止符 ⇒ reject，步数精确
4. `skipEntry_wf`
5. `decide` 小测 k=1（每格 2 格宽，共 10 格）

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.SkipEntryTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 12 行）
步数、状态数、commit、行数、EXIT、公理表。
