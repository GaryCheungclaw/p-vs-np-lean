# CARD L9e · 空间界（正确的条件式）：右移次数 ≤ 层数 × 帧宽

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchSpaceCount.lean`｜**40 分钟**｜**12 分钟没进展先提交**
- 🔴 只读下面三个文件

## 只读这三个
- `PvsNP/SavitchGapBridge2.lean`（281 行，`spaceBudget n = W n*(3W n+1)`）
- `PvsNP/SavitchSpaceBridge.lean`（149 行，`Cfg.space = left.len+1+right.len`）
- `PvsNP/SavitchNoPend.lean`（312 行，`frameWidth = 3W+1`、`frame_on_tape_in_budget`）

## 已经确证的事实（别推翻）
- `realTM11` 的 25 相里**只有 8 相会右移**（`rightPhases`），其余 17 相恒 `stay` 或 `depthInc/depthDec` 的条件右移
- **空间单调不减**（`realTM11_space_mono`），且每步最多涨 1
- 🔴 **`space ≤ spaceBudget n` 无条件为假**：`back` 相恒右移，跑久了无界
- ⇒ 正确的命题必须带「**执行序列受栈纪律约束**」这个前提

## 任务（200–280 行）
1. **`rightMoves`**：把一个执行序列里「右移步数」定义清楚
2. **`space_eq_init_add`**：`space = 起始空间 + 右移数 − 左移数`（因无左移，就是 `+ 右移数`）
3. **`space_le_of_depth`（唯一验收）**：`深度 ≤ d` 且每层至多一次整帧右移 ⇒ `space ≤ 1 + d * (3W+1) + 常数`，**常数写准**
4. **`budget_from_depth`**：`d ≤ log₂ n + 1` ⇒ 该界 `≤ spaceBudget n`（或指出差几个因子）
5. **反例（必须有）**：不设深度界时给一条具体无限右移路径，证 `space` 超过 `spaceBudget`

## 硬要求
- **第 3 条是唯一验收**，常数必须写准，不许「约」
- **第 5 条必须有**：今天栽过「命题本身是假的」这个坑
- 不许把结论写成假设

## 判据
`lake env lean` + `lake build PvsNP.SavitchSpaceCount` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
条件式界成了没（首句）、常数、接到 budget 差几个因子、反例、commit、行数、EXIT、公理表。
