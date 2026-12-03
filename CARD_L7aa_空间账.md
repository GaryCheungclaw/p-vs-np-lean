# CARD L7aa · 空间账（V3 一条模拟步的带面长度上界）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限
- 新文件 `PvsNP/SpaceLedgerV3.lean`

## 1. 目的
今天所有机器都证了「格数不变」，但**没人把总数算成 k、|T|、n 的公式**。
这一条补上。这是对外的数字：**模拟器到底要用多少格**。

## 2. 已知长度引理（自己 grep 核实名字）
- `TapeV3.encodeV3_length`：`4 + (|left|+|right|+2)*(k+1)`
- `TableOnTape.tableTape_length = |T|*5*(k+1)`
- `TableOnTape.entTape_length = 5*(k+1)`
- `EntryWidth` 里那组 `table_entry_width` / `tape_entry_width`

## 3. 任务（150–250 行）

定义一条模拟步开始时的**整带长度**：
```lean
def tapeLen (k numEntries n : ℕ) : ℕ := ...   -- 表区 + 配置区 + 工作区
```
并证：
1. `tapeLen_closed`：`tapeLen k numEntries n = 表区 + 配置区` 的显式展开（把各项算成一个不含「+」套娃的多项式形式）
2. `tapeLen_mono_config`：配置区长度只依赖 `n` 与 `k`，**与表规模无关地**给出界
3. `tapeLen_bound`：`tapeLen k m n ≤ C * (m*k + n*k + k + 1)` 形式的上界（C 写成具体常数，越紧越好）
4. 若能做到：给**每步之后长度不变**的引用（今天各机器的 `*_cells_eq`）串一句总账

### 3.1 硬要求
- 常数必须具体，不许写「存在某个 C」
- 多项式性要说清是对什么变量多项式（`m`=表项数，`k`=块宽，`n`=输入长）

## 4. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.SpaceLedgerV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 12 行）
`tapeLen` 的闭式（首句必答）、常数 C 取到多少、成没成、commit、行数、EXIT、公理表。
