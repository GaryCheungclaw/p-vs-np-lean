# CARD L11h · `realTM15` 的空间账：入口段恰 `|x| + 1`（无左移 ⇒ 通用界可套）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpaceEntry15.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpaceEntry15.lean`｜**20 分钟**

## 只读这几个
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15` / `entry_run15`）
- `PvsNP/SavitchRunActions.lean`（`space_run_le` 通用定理 / `rightMoves_le_length` / `actionAt_ne_left_of_no_left`，120–160 行）
- `PvsNP/SavitchFinalLoop.lean`（`Cfg.space` 在哪定义：`grep -n "def space" PvsNP/*.lean` 先找，大概率 `SavitchNoPend.lean:113` 的 `spaceOfK` 不算，要用机器版 `Cfg.space`）

## 任务（90–140 行）

1. **无左移**：`delta15_no_left_all : ∀ (q : Fin 108) (g : Alph), (delta15 q g).2.2 ≠ Dir.left := by decide`
   （540 格全枚举；慢就 `native_decide` 并标注）
2. **通用界实例**：
   `space_run15_le : (realTM15.run t c).space ≤ c.space + t`
   （由 `space_run_le` + `delta15_no_left_all` + `rightMoves_le_length` 收）
3. **入口精确值（验收 1）**：
   `space_entry15_exact : (realTM15.run (2 * x.length + 5) (realTM15.init x)).space = x.length + 1`
   （用 `entry_run15` 的终点构型 + `Cfg.space` 定义：左带长度 = |x|、右带 = `[]`、头 1 格。）
4. **起始值**：`space_init15 : (realTM15.init x).space = max 1 x.length`（具体写清 `[]` 与 `b::bs` 两案）
5. **数字（必须有 `≠`）**：
   - `#eval`：x=[] → 1；x=[T] → 2；x=[T,F,T] → 4
   - 定理：`space_entry15_exact_nil : … = 1`、`…_three : … = 4`
   - `≠`：`space_entry15_exact_three` 与 `space_entry15_exact_nil` 结合给 `4 ≠ 1`；
     另证 `x.length + 1 ≠ x.length`（`omega`）

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchRunActions`
- 不跑 `#print axioms` 在 `decide` 大定理上（可能慢），只对关键定理打

## 判据
两条命令 EXIT=0；`space_entry15_exact` 真证；`4 ≠ 1`

## 报告（≤ 8 行）
精确值成没成（首句）｜`delta15_no_left_all` 用的 decide 还是 native_decide｜数字 1/2/4｜
commit｜行数｜EXIT｜公理表｜发现
