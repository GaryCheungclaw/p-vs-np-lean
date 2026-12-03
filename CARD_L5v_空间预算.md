# CARD L5v · 整机空间预算（把表 + 带 + 状态区的长度账算死）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（**`WriteStateTM.lean` 是别人未收口的，绝对不碰**）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 新文件 `PvsNP/SpaceBudget.lean`

## 1. 依赖
`MachineLayout.lean`（`encodeUniv`、`encodeUniv_length`）、`XCfgSize.lean`（`encTM_length_le`）、`Code.lean`（`code_length`）、`Unary.lean`（`un_length`）

## 2. 任务（200–350 行，纯算术）

模拟一台 TM 一步，需要读表、读配置、写状态。本卡把「带子要占多少格」算成闭式上界。

### 2.1 定义
```lean
def univTapeLen (T : List TableEntry) (c : XCfg) : ℕ := (encodeUniv T c).length
def budget (cardQ cardΓ : ℕ) (tapeCells : ℕ) (k : ℕ) : ℕ := …  -- 你的公式
```

### 2.2 定理
- `univTapeLen_le`：`univTapeLen T c ≤ 2 * cardQ * cardΓ + c.cells + 常数`
  （用 `encTM_length_le` 把表长换成 `card Q * card Γ`）
- `budget_le_of`：给定 `c.cells ≤ n`、`cardQ ≤ q`、`cardΓ ≤ g`，给出 `≤ f(q,g,n)` 的显式 `f`
- **空间线性性**：模拟一步后 `cells` 最多 +1（引 `xstep_cells_le`），所以 `t` 步后 `≤ 起点 + t`
- 常量都写出来的版本：`univTapeLen_explicit`

### 2.3 禁止
不造机器；不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.SpaceBudget` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
`budget` 公式、`f(q,g,n)` 长什么样、常数是多少、commit、行数、EXIT、公理表。
