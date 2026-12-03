# CARD L7c · 用 `liftTM` 把 LSym 机器搬进 V3（批量，低风险）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/LiftToV3.lean`

## 1. 背景（L6z，`28da878`）
`AlphabetEmbed.liftTM` 已证：**同输入同步数，带子只差 `mapCfg f`，状态不动。**
⇒ LSym 上的机器（`SkipEntryTM`、`CmpBlkTM`、`MatchKeyFull`、`ReadBlockTM`、`WriteBlkTM`）可以零成本搬进 V3 符号空间。
这正是解决「三套字母表接不起来」的最便宜一条路：**不去重写机器，只换符号层。**

## 2. 任务（150–250 行，全部是「套用 + 转述」）

对以下机器，各给一条 V3 版与非 V3 版的一一对应：
```lean
def skipEntryV3 (k) : TM (Fin (5*(k+1)+3)) (Option V3Sym) := liftTM (SkipEntryTM.skipEntryTM k)
```
（类型参数按各机器真实的 `Fin` 写法写，别照抄我这里的数字）

### 2.1 每台至少两条定理
1. `xxxV3_run`：步数与 LSym 版**完全相同**（直接引 `relabel_run`）
2. `xxxV3_tape`：带子 = LSym 版的 `mapCfg embLSym`

机器清单（按顺序，能做完几台交几台）：
1. `skipEntryTM`（跳项）
2. `cmpBlkTM`（块比对）
3. `matchKeyTM`（键匹配，用 `MatchKeyFull` 的强版本）
4. `readBlockTM`、`writeBlkTM`（有余力）

### 2.2 必须写清的边界
- `mapCfg embLSym` 之后，带子上的 `b(2n)` / `b(2n+1)` 是否会被 V3 布局机器误读（例如当成位块）——**这一条要明确回答**，别让下游踩坑
- 若 `embLSym` 的奇偶打包与 V3 的 `cell`（`b 0/b 1`）语义冲突，**说出来**，不要装作兼容

### 2.3 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.LiftToV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
搬成几台、是否全部步数相同、**奇偶打包与 V3 位块语义是否冲突（必答）**、commit、行数、EXIT、公理表。
