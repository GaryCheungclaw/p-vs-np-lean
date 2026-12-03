# CARD L7w · 读字段的「读相位」（带计数器，别复用 readState）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 **分段提交**：读完相位（含 run）就 commit 一次，再收 reject/胶水；15 分钟一检，超时交已完成
- 新文件 `PvsNP/ReadFieldRead.lean`

## 1. 上一轮结论（`8e6eb2b`）
- ✅ `SkipN.skipTM N` 已证：恰 `N+1` 步、落点右 `N` 格、带面不变、提前撞 `endSt`/空白 1 步拒
- ❌ 卡里「复用 `ReadBlockTM`/`ReadStateV3TM` 读法」**不成立**：`readStateδ` 撞 `sep` 是清零左移，
  只撞 `endCfg` 才 accept；项内第 j 格左边紧邻第 j-1 格的 `sep` ⇒ 会一直左读上一格，停不下来
- ✅ 已给正解：**读相位自带计数器**，状态编码 `(cnt, acc) ↦ cnt*2^k + acc`，`cnt ≤ k`、`acc < 2^k`；
  `cnt = k` 时 accept 且状态即字段值

## 2. 任务（220–300 行）

```lean
def readBlkCntTM (k : ℕ) : TM (Fin (k * 2^k + 2)) (Option V3Sym)
```
- 起点：某格**最右的 `sep`**（跳段落点）
- 左走：每步读一位 `b i`，`acc ← b*2^cnt + acc`（低位在前 ⇒ 先读到的是最高位？**按实际方向定，写进头注**）
  实操：左走时先读到格内最右位 = 第 k-1 位，`acc ← acc*2 + b` 即可得正确值（**先 decide 验一个非回文 k=2,n=1**）
- `cnt = k` ⇒ accept，状态 = `acc`
- 撞 `hd` / `start` / `endCfg` 提前 ⇒ reject
- 带子一字不改

### 2.1 定理（按此顺序，每成一条 commit）
1. `cnt_step`：单步对 `(cnt, acc)` 的作用
2. `cnt_run`：`k` 步后 `acc` = 字段值（用 `HornerLemmas` 里现成的位值引理，**贴哪条写清**）
3. `readBlkCnt_run`：步数精确 + accept
4. `readBlkCnt_tape_eq`
5. `readBlkCnt_reject`
6. `decide` 小测：k=2，值 n=1（非回文），起点在格尾 `sep`

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态里不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadFieldRead` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
位序方向定成哪个（首句必答）、状态类型、`cnt_run` 成没成、`readBlkCnt_run` 步数、commit、行数、EXIT、公理表、缺口。
