# CARD L10h · 真机轨迹 → 动作序列：`space ≤ 起始 + 右移数`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchRunActions.lean`｜**35 分钟**
- 🔴 只读下面 3 个

## 只读这三个
- `PvsNP/TuringMachine.lean`（`TM` / `Cfg` / `step` / `run` / `move` / `init`）
- `PvsNP/SavitchHSpaceInput.lean`（`Move` / `rightMoves` / `space_tapeStep_le` 的思路）
- `PvsNP/SpaceSim.lean`（`Cfg.space` 定义）

## 任务（180–260 行）
把「真机跑 t 步」变成「动作序列」，并给空间上界。**这是把抽象层迹接回真机轨迹的第一块砖。**

1. **`moveOfDir`**：`Dir → Move`，`stay ↦ .stay`、`left ↦ .left`、`right ↦ .right`
2. **`actionAt M c : Move`**：若 `M.halted c` 则 `.stay`，否则 `moveOfDir (M.δ c.state c.head).2.2`
3. **`actionsOfRun M t c : List Move`**：递归 `t` 步，每步取 `actionAt`，然后 `M.step c`
4. **`space_step_le`（核心）**：
   `(M.step c).space ≤ c.space + (if actionAt M c = Move.right then 1 else 0)`
   - 分 `halted` / 非 halted，再分 `Dir` 三支
   - `TM.move` 的 `right` 在 `right = []` 时 +1，否则不变；`left` 只减不增
   - 用 `Cfg.space` 定义展开 + `omega`
5. **`space_run_le`（验收）**：
   `(M.run t c).space ≤ c.space + rightMoves (actionsOfRun M t c)`
   - 对 `t` 归纳，用第 4 条 + `rightMoves_append` 或直接 `omega`
6. **`realTM11_no_left`**：`∀ q g, (delta11 q g).2.2 ≠ Dir.left`
   - `decide` 或 `cases` 全枚举（27 相 × 5 字母）
7. **`space_realTM11_run_le`**：`(realTM11.run t c).space ≤ c.space + t`
   - 由第 5 条 + `rightMoves ≤ length`（自己写 `rightMoves_le_length`）+ 第 6 条
8. **`≠` 证据**：`realTM11` 在 `back` 入口一步空间 `1 → 2`（复用 `SavitchSpaceUnbounded.realTM11_back_grows`），
   说明第 7 条在 `t=1, c.space=1` 时正好取到 `2`，不是松的

## 硬要求
- 第 4、5 条必须真证，不许把结论写成假设
- 第 7 条只对 `realTM11`（不要求通用无左移）
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchRunActions.lean` 与
`lake build PvsNP.SavitchRunActions` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`space_run_le` 成了没（首句）｜`actionsOfRun` 定义形态｜`realTM11_no_left` 怎么证｜第 8 条的数｜commit｜行数｜EXIT｜公理表｜卡点
