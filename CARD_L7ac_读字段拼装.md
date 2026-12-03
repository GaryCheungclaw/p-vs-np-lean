# CARD L7ac · 把读字段拼起来：`skipTM` + `readBlkCntTM` → `readFieldV3_run`

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/ReadFieldFull.lean`

## 1. 两块零件都在了
- `SkipN.skipTM N`（`8e6eb2b`）：恰 `N+1` 步、落点右 `N` 格、带面不变
- `ReadFieldRead.readBlkCntTM k`（`2e349dc`）：恰 `k+1` 步、读值、落格前一格

拼成一台：**从项首跳到第 j 格尾，再读该格值。**

## 2. 任务（200–300 行）

```lean
def readFieldV3TM (k j : ℕ) : ℕ → TM …  -- 按 V3 状态编码取具体形式
```
- `N = j*(k+1) + k`（跳 j 格 + 格内 k 位到格尾 `sep`）
- 先 `seqTM skipTM readBlkCntTM`，逐条核四条前提
- **已知坑**：`seqTM.inp` 取自第二台，端到端要用显式配置，别走 `init`

### 2.1 定理
1. `readFieldV3_run`：从项首出发 ⇒ 恰 `N+1+1+(k+1)` 步后 accept，状态 = 第 j 格值，带面不变
2. `readFieldV3_reject`（撞表尾）
3. `readFieldV3_tape_eq`
4. `decide` 小测：k=2, j=2（读 q'），值取非回文

### 2.2 若串不上
写清接不上的原因（入口/出口形态差在哪）+ 缺哪条桥。**不许 sorry 假完。**

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改那两个源文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadFieldFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
串上没有（首句必答）、步数、commit、行数、EXIT、公理表、缺口。
