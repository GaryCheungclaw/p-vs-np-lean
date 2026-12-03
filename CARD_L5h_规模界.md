# CARD L5h · 模拟器配置的规模界（为空间/时间界铺路）

## 0. 交接卡

- 目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`b5fcd04`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`；缺 olean 用单模块 `lake build PvsNP.xxx`
- 🔴 不许跑全库；🔴 不许通读仓库；🔴 不改已存在文件；🔴 只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件：`PvsNP/XCfgSize.lean`

## 1. 目标（250–400 行，纯算术 + 列表长度）

`SimStepExact.lean`（已机检）里有 `XCfg{left,head,right,st}`、`XTM{table,blank}`、`xstep`、`xrun`、`xstep_encodes`（无 Safe 前提）、`encCfgX`。

本卡只做**规模界**，不造新机器。

### 1.1 定义
```lean
def XCfg.cells (c : XCfg) : ℕ := c.left.length + 1 + c.right.length
def XCfg.size  (c : XCfg) : ℕ := c.left.length + c.right.length   -- 数据格数
```

### 1.2 定理
- `xstep_cells_le`：`xstep T c = some c' → c'.cells ≤ c.cells + 1`
  （左/右越界才 +1，其余不变；逐分支证，别用一条暴力 `omega` 糊）
- `xstep_cells_ge`：`xstep T c = some c' → c'.cells ≥ c.cells`（不缩）
- `xrun_cells_le`：`xrun t c = some c' → c'.cells ≤ c.cells + t`
- `encCfgX_cells`：`(encCfgX c).cells = c.left.length + 1 + c.right.length`
- `xstep_stable`（可选）：头部符号变化不影响 `size`

### 1.3 与编码对齐
`encCfgX_size_le_cells`、以及「`encTM M` 的表长度不随配置变」引理（`(encTM M).length` 常量）。

### 1.4 不做
- 🔴 不造机器、不碰 TapeLayout
- 🔴 不引新 axiom；不用 `native_decide`

## 2. 判据
- 单文件 `lake env lean` + `lake build PvsNP.XCfgSize` 均 EXIT=0，零 error / 零 warning
- 零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 3. 节奏
- 每 10 分钟 commit（只 add 自己的文件）

## 4. 报告（≤ 25 行）
定义、定理名、越界 +1 的两个分支怎么证、commit、行数、EXIT、公理表。
