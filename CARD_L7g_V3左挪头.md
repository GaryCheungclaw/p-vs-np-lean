# CARD L7g · V3 上的左挪头机 `shiftLeftV3TM`（v1 只做左移）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/ShiftLeftV3TM.lean`

## 1. 背景
`TapeV3` 布局：`… 左带格 · hd · 头值格 · 右带格 …`，每格宽 `k+1`，低位在前。
纯函数版 `shiftLeftV3` 已证（`TapeV3.lean`，`d86ecc3`）：把 `hd` 与左邻整格互换，长度不变。
本卡把它在机器上实现：**只做左移**。

## 2. 核心难点（先想清再写）
δ 一次只读写一格，要互换「`hd` + 头值格（k+1 格）」与「左邻整格（k+1 格）」，
必须把其中一段**暂存进状态**。状态里要放 `k+1` 个符号 ⇒ 用有限编码：
```lean
-- 建议：状态 = Fin (2 * (k+1) + 4) 之类，内部用 pair 编码「已缓冲位数 + 缓冲值」
```
**若你觉得状态装不下，先报告再动手，不要硬来。**

## 3. 任务（250–350 行）

```lean
def shiftLeftV3TM (k : ℕ) : TM Q (Option V3Sym)
```
- 起点：读头在 `hd` 上
- 左移成功：`hd` 与其左邻整格互换，带子长度不变
- 左端（`start` 紧邻 `hd`，无左邻）⇒ reject，带子不变
- 头注声明位序与状态编码方式

### 3.1 定理
1. `shiftLeftV3_run`：成功路径总步数 + 带面 = `shiftLeftV3` 的结果（对齐纯函数版）
2. `shiftLeftV3_cells_eq`：长度不变
3. `shiftLeftV3_reject`：无左邻 ⇒ reject，带面逐字不变
4. `shiftLeftV3_wf`
5. `decide` 小测：**k=1**，带子 `[start, b0, sep, hd, b1, sep, endCfg, …]` 左移一次

### 3.2 禁止
不引新 axiom；不用 `native_decide`；状态不许塞 List

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ShiftLeftV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 18 行）
状态编码方式（必答）、总步数、是否对齐 `shiftLeftV3`、commit、行数、EXIT、公理表、卡点。
