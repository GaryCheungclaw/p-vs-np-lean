# CARD L7af · 带值出口的读块机 `readBlkOutTM`（accept 态本身就装值）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/ReadBlkOut.lean`

## 1. 为什么要再做一个（`4698d53` 报告原文）
> `readBlkCntTM` 的 accept 是**固定状态**，终点状态不可能等于第 j 格值；
> 值只能通过读段 Horner 轨迹表达，卡片的「状态=值」与 L7w 编码冲突，判为**口径问题而非证明缺口**。

后续流水线需要「读出来的值直接交给下一台机」。所以要么改口径（值走带面），
要么做一台**出口态自带值**的机器。本卡做后者。

## 2. 任务（200–300 行）

```lean
def readBlkOutTM (k : ℕ) : TM (Fin (2^k + 2)) (Option V3Sym)
```
- 起点：某格最右 `sep`
- 左走读 k 位，`acc ← acc*2 + b`
- 读完 k 位 ⇒ **进状态 `acc`（`acc < 2^k`）**，这就是终态，不再有单独的 accept
- 停机判定：`2^k` 用作 bad（坏符号时进），`2^k+1` 备用
- 带面不变；步数恰 `k+1`

### 2.1 定理
1. `readBlkOut_run`：恰 `k+1` 步后 `state = n % 2^k`（即格值），带面不变
2. `readBlkOut_bad`：坏符号 ⇒ 进 `2^k`
3. `readBlkOut_tape_eq`
4. `decide` 小测：k=2, n=1（非回文）

### 2.2 关键点
- **停机 = 停在「值状态」上**（不是单个 accept），读它的人按状态读值
- 头注写清：本机与 `readBlkCntTM` 的口径差异（那台有固定 accept，这台没有）

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadBlkOut` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 10 行）
`run` 成没成（首句必答）、状态编码、步数、commit、行数、EXIT、公理表。
