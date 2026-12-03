# CARD L9d · 深度界：二分下去最多 `log₂ n` 层

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchDepthBound.lean`｜**35 分钟**｜**12 分钟没进展先提交**
- 🔴 只读下面两个文件，别通读

## 只读这两个
- `PvsNP/SavitchStack.lean`（375 行，`Counter`、`depthLoop_*`、`at_log_depth`）
- `PvsNP/SavitchGapBridge2.lean`（281 行，`W n = log₂ n + 2`、`spaceBudget`）

## 为什么做这条
**今天验证了一件事：`space ≤ spaceBudget n` 无条件为假。** `back` 相永远右移，跑得越久带子越长，空间无界。
所以真正的空间界必须靠「**递归深度有上界** + 每层只占 `3W+1` 格」。

## 任务（150–220 行）
1. **区间模型**：当前判的子问题区间长度 `len`
2. **`descend_halves`**：每次下潜 `len` 严格减半（`len' ≤ len / 2`）
3. **`depth_le_log`（唯一验收）**：从 `n` 起下潜 `d` 层后 `len ≥ 1` ⇒ `d ≤ log₂ n + 1`（或你证的精确式，写清）
4. **`depth_bound_strict`**：给具体数字，`n = 1024` 时 `d ≤ 11`（自己算准，别信我这行）
5. 一条 `≠`：`d` 不能是 `n`（给反例 `n=4, d=5` 不成立）

## 硬要求
- **第 3 条是唯一验收**，必须是「减半 ⇒ 层数 ≤ log」
- 第 4 条的数字自己算，**算完写 `decide` 或 `norm_num` 机检**
- 不许把结论写成假设

## 判据
`lake env lean` + `lake build PvsNP.SavitchDepthBound` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
层数界成了没（首句）、精确式子、n=1024 的具体值、反例、commit、行数、EXIT、公理表。
