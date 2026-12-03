# CARD L6z · 字母表统一：embed/lift 机（三套符号接不起来）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/AlphabetEmbed.lean`

## 1. 问题（L6x 审计）
同时存在三套字母表，`seqTM` 要求两台机器 `Γ` 完全一致，所以拼不起来：
- `Option V2Sym`：`RewindTM`、`ReadStateTM`、`WriteStateTM2`
- `Option V3Sym`：`ReadHeadV3TM`、`WriteHeadV3TM`
- `Option LSym`：`MatchKeyTM`、`ReadBlockTM`、`WriteBlkTM`、`SkipEntryTM`
- `V2Sym` 有裸 `ℕ` 载荷（读不了）；`V3Sym` 是扁平位块；`LSym` 是 `data/st/mark*`

## 2. 任务（180–280 行，纯函数 + 一台提升机）

### 2.1 符号嵌入（纯函数）
```lean
def embLSym : LSym → V3Sym        -- data n → b …, st n → b …, mark* → 各自标记
def embV2Sym : V2Sym → Option V3Sym -- 裸载荷无法嵌入 ⇒ 这是关键：证明它不可逆或不存在的部分
```
- 要求：`V3Sym` 必须能容纳 `LSym` 的所有信息（否则说明为什么不能，并给最小扩充建议）
- 定理：`embLSym_injective`、`embLSym_encode`（嵌入后块/表编码逐字一致，如可证）

### 2.2 提升机（TM）
```lean
def liftTM (M : TM Q (Option LSym)) : TM Q (Option V3Sym)  -- 逐格重写?
```
**注意**：真正的「字母表提升」不是逐格改写（那要改带子），而是 `δ` 的重标记。
所以更可能是：
```lean
def relabel (f : LSym → V3Sym) (M : TM Q (Option LSym)) : TM Q (Option V3Sym)
```
`δ` 逐项套 `f`，**带子不动、状态不动、步数不变**。
- 定理：`relabel_run`（同输入同步数，带子只差 `f`）、`relabel_wf`
- 边界：`f` 必须单射且 `none ↦ none`，否则信息丢失 ⇒ 写清前提

### 2.3 若 V3 容不下 LSym
明确写出缺口（比如 `V3Sym` 没有区分 `data`/`st` 的记号），并给最小扩充方案（加两个标记符号），不要硬凑。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.AlphabetEmbed` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
V3 能否容纳 LSym（首句必答）、推荐接法、`relabel_run` 通没通、commit、行数、EXIT、公理表。
