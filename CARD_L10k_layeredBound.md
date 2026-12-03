# CARD L10k · 层化接口：`rightMoves ≤ d·frameWidth` ⇒ 空间界

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchLayeredBound.lean`｜**25 分钟**
- 🔴 只读下面 2 个

## 只读这两个
- `PvsNP/SavitchRunActions.lean`（`actionsOfRun` / `space_run_le` / `rightMoves_le_length`）
- `PvsNP/SavitchHSpaceInput.lean`（`Move` / `rightMoves` / `frameWidth` / `spaceBudget` / `W`）

## 任务（120–180 行）
把 L10h 的「动作序列」与 L10a 的「层迹」接起来，**纯列表算术，不碰真机 δ**。

1. **`IsLayered (d fw : ℕ) (acts : List Move) : Prop`**：
   `∃ layers, layers.length ≤ d ∧ (∀ L ∈ layers, rightMoves L ≤ fw) ∧ acts = layers.flatten`
2. **`rightMoves_flatten_le`**：`(∀ L ∈ layers, rightMoves L ≤ fw) → rightMoves layers.flatten ≤ layers.length * fw`
   - 对 `layers` 归纳 + `rightMoves_append`；`omega`
3. **`rightMoves_le_of_layered`（验收 1）**：`IsLayered d fw acts → rightMoves acts ≤ d * fw`
4. **`space_run_le_layered`（验收 2）**：
   `IsLayered d (frameWidth n) (actionsOfRun M t c) →`
   `(M.run t c).space ≤ c.space + d * frameWidth n`
   - 由 `space_run_le` + 第 3 条 + `omega`
5. **`spaceBudget_eq`**：`(Nat.log2 n + 1) * frameWidth n = spaceBudget n`（按定义展开，`rfl` 或 `simp [spaceBudget, W]`）
6. **推论 `space_run_le_budget`**：
   `IsLayered (Nat.log2 n + 1) (frameWidth n) (actionsOfRun M t c) →`
   `(M.run t c).space ≤ c.space + spaceBudget n`
7. **非空转 + `≠`**：具体 `d=2, fw=13, acts = replicate 13 right ++ replicate 13 right`，
   `rightMoves = 26`、界 `2*13 = 26`，且 `26 ≠ 13`；再给 `d=1` 时 13 ≤ 13
8. 文件头注明：这是「层迹 ⇒ 空间」的接口；**「真机轨迹 ⇒ 层迹」（每层右移 ≤ frameWidth）仍是缺口**

## 硬要求
- 第 3、4 条必须真证
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchLayeredBound.lean` 与
`lake build PvsNP.SavitchLayeredBound` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`space_run_le_layered` 成了没（首句）｜`spaceBudget_eq` 怎么证｜26≠13 的数｜commit｜行数｜EXIT｜公理表｜卡点
