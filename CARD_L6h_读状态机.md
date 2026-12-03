# CARD L6h · 读状态机 `readStateTM`（扫到 `endCfg` 再读 k 位块）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；单文件控制在 15 分钟内
- 新文件 `PvsNP/ReadStateTM.lean`

## 1. 背景
`TapeV2.lean` 布局：`start · 左带(d) · hd head · 右带(d) · endCfg · 状态块 · endSt`
`StateBlock.lean`：`stateBlock k n`，长度 k，低位在前。
目标：一台机器「找到 `endCfg`，读出紧跟的 k 位块，把值放进状态」。

## 2. 任务（220–320 行）

```lean
def readStateTM (k : ℕ) : TM (Fin (2^k + 2)) (Option V2Sym)
```
- `0` = 起点（右扫找 `endCfg`），读到 `endCfg` 后进「读块」相位
- 读块相位用 `i` 索引（`i < k`），低位在前累加：`acc ← acc + b·2^i`
- 全读到 → accept，状态值 = 块的数
- 撞 `none`/`endSt` 提前结束 → reject
- 带子一字不改

### 2.1 定理
1. `readState_find`：从当前位置右扫 `d` 格到 `endCfg`，`d+1` 步后进读块相位（步数口径照 `SeekTM` 的 `(d+1)+1` 写清）
2. `readState_run`：完整前提（带子 = `… endCfg :: stateBlock k n ++ [endSt] …`、`n < 2^k`）⇒ 总步数后 accept 且状态 = n
3. `readState_tape_eq`：左右带逐字不变
4. `readState_reject`：缺 `endCfg` / 块畸形 ⇒ reject
5. `readState_wf`：`SeqTM.WF`
6. `decide` 小测：k=3，状态块 5 ⇒ accept 得 5

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态里不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadStateTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
状态类型、总步数公式、commit、行数、EXIT、公理表、卡点。
