# CARD L7o · `stepTM` v0（MVP：只支持一个表项、只 d=0，整条流水线跑通一次）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/StepTMV0.lean`

## 1. 目标（`DESIGN_STEP_TM.md` 的 MVP 范围）
**只做最小一条流水线，不追求通用性。** 允许硬铺 δ，允许 §5 里砍掉的东西都砍掉。
目标不是「能用」，是**证明这条路能走通一次**。

## 2. 范围（写死在卡上，别扩大）
- `k = 1`（1 位块，每格 2 格宽）
- 表只有一项
- 只支持 `d = 0`（不动头）
- 输入带子形状预先约定好（写进定理前提，不要做初始化机）

## 3. 任务（300–450 行）

```lean
def stepV0 : TM St (Option V3Sym)
```
至少做这几个相位（能合并就合并）：
1. 回带首（直接调 `rewindV3TM`，或内联 δ）
2. 扫到 `hd` 读头值（`ReadHeadV3TM`，k=1）
3. 扫到 `endCfg` 读状态（`ReadStateV3TM`，k=1）
4. 与唯一表项比对（`MatchScanTM` k=1，或用简化逻辑）
5. 命中后写新头值（`WriteHeadV3TM` k=1）
6. 写新状态（`WriteStateV3TM` k=1）
7. 回带首收尾

### 3.1 定理（只要一条主定理）
`stepV0_run`：给定初始带面（写清形状）、命中、`d=0` ⇒
恰 N 步后带面 = 「头值改成 a'、状态改成 q'」的编码，accept，且**格数不变**。

### 3.2 允许的简化（明确记录）
- 可以不证每段的精确步数，只给「≤ 某上界」（但仍需无 sorry）
- 可以内联 δ 而不调子机
- 断言失败情形一律 reject，不细化

## 4. 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件；不许 `sorry`

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.StepTMV0` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 20 行）
到底跑通了没有（首句必答）、`stepV0_run` 成没成、砍了哪些、步数上界、commit、行数、EXIT、公理表、剩余缺口。
