# CARD L7al · `rewindV3_not_halted_before`（一步解锁四段）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限
- 新文件 `PvsNP/RewindNotHalted.lean`

## 1. 为什么这一条值四条（`c868095` 原文）
> `rew2/rew3/rew4/rew5` 四段：`rewindV3_run` 已给精确落点与步数，**只缺**
> 「回首页机 accept 前不撞停机态」引理（要对 `i ≤ xs.length+1` 有 `run i` 状态恒 `.go`；
> 现有 `rewindV3_reach` 只给终点、`rewindV3_not_accept` 只给最后一步）

## 2. 任务（120–200 行）

```lean
theorem rewindV3_not_halted_before (xs : List V3Sym) (a : Option V3Sym) (R : List (Option V3Sym))
    (i : ℕ) (hi : i ≤ xs.length + 1) :
    (TM.run i (rewind_entry …)).state = .go
```
- 形式按 `RewindV3TM.lean` 实际 API 调整
- 顺带给出 `rewindV3_run_go`（任意 i 的精确配置，不只是终点）

### 2.1 关键技巧（提示，不是定论）
回首页机的每个相位都是「先看符号再决定」，唯一进 `.done` 的是踩到 `start` 的那一步。
所以要么按 `.go/.scan/...` 分段归纳，要么用「状态集合单调」型不变量。

### 2.2 判据
- `decide` 小测：`xs` 长 3 时，前 3 步 `.go`，第 4 步 `.done`
- 不许 sorry；做不完交部分 + 卡点

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `RewindV3TM.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.RewindNotHalted` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 10 行）
成没成（首句必答）、用的什么技巧、commit、行数、EXIT、公理表。
