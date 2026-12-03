# CARD L6d · 读块机 `readBlockTM`（Q 严格有限，值放状态）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/ReadBlockTM.lean`

## 1. 背景
`TableV3.lean`（`b36578f`，已机检）把表项存成 5 个定长 k 位块。
机器要「读出一个块的值」，而状态必须有限 —— 值域只有 `2^k` 个，所以状态用 `Fin (2^k + 2)` 就够。

## 2. 任务（200–300 行）

```lean
def readBlockTM (k : ℕ) : TM (Fin (2^k + 2)) (Option LSym)
```
- 起点状态 `0`，accept `2^k`，reject `2^k + 1`
- 逐格读 k 格，按低位在前累加：`acc ← acc + b·2^i`（与 `Code.code` / `stateBlock` 位序一致）
- 读满 k 格 → accept，**状态值 = 块的值**
- 中途遇非 `st 0/st 1` 或空白 → reject
- **带子一字不改**（只动读头）；读完读头停在块后第一格（写清）

### 2.1 定理
1. `readBlock_fintype`：状态有限（`#check @readBlockTM` 贴出来）
2. `readBlock_run`：带子该处恰为 `stateBlock k n`（`n < 2^k`）⇒ 恰 `k+1` 步后状态 = `⟨n, _⟩` 且 accept
3. `readBlock_bad`：块内出现 `st 2`/`data _`/空白 ⇒ reject
4. `readBlock_tape_eq`：左右带逐字不变
5. `readBlock_wf`：`SeqTM.WF`
6. `decide` 小测：k=3 时读 `stateBlock 3 5` → 状态 5（值写进小测断言）

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态里不许出现 `List`/`ℕ` 以外的无界数据

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadBlockTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
**额外**：报告里贴 `#check @readBlockTM` 一行，状态类型须为 `Fin _`

## 4. 报告（≤ 20 行）
状态类型、累加方式与位序对齐证明、读头终位、commit 列表、行数、EXIT、公理表。
