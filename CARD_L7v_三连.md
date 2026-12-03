# CARD L7v · 三连 `writeRewindShift`（写头 → 回首页 → 右挪头）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteRewindShift.lean`

## 1. 上一轮结论（`7d4c203`，L7r）
- 写头机停机时读头压在**头值格后的 `sep`**，右挪头机入口却在**带子最左 `start`** ⇒ 二连不成立（已 decide 反例）
- 中间插 `rewindV3TM` 正好：它的入口要求 `xs ++ start :: M`，出口是 `mkCfg .go`（右挪头机入口）
- 步数：`t₁ + 1 + (|xs|+2) + 1 + (|L|(k+1)+4k+5)`

## 2. 任务（180–280 行）

```lean
def writeRewindShift (k v : ℕ) :=
  seqTM (seqTM (writeHeadV3TM k v) rewindV3TM) (shiftRightV3TM k)
```
- 逐条核 `seqTM` 前提（两层各四条），逐条写结论
- **已知坑**：`seqTM.inp = M₂.inp`，三连的 `init` 接不上全 none 带 ⇒ 端到端要用显式配置陈述，**别走 `init`**

### 2.1 定理
1. `writeRewindShift_run`：从写头机入口配置出发 ⇒ 恰 `t₁+1+(|xs|+2)+1+(|L|(k+1)+4k+5)` 步后 accept，带面 = 「头值 v + 头位右移一格」的编码
2. `writeRewindShift_cells_eq`：格数不变
3. `decide` 小测：k=1, v=1 端到端

### 2.2 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteRewindShift` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
两条 `seqTM` 前提结论、`run` 成没成、步数、commit、行数、EXIT、公理表、卡点。
