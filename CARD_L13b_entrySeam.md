# CARD L13b · 入口→圈体接缝：右带首格 `blankA(4)` vs `symOf z0(2)`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchEntrySeam.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchEntrySeam.lean`｜**20 分钟**
- 背景：L12y 串到断点 —— 入口出口与圈体入口**状态/左带/头格全同，只差右带首格**
  `blankA = 4 ≠ symOf z0 = 2`（`entry_eq_lap_except_right`）。本卡只修这一个接缝。

## 只读这几个
- `PvsNP/SavitchBusRun.lean`（`bus_run` / `entry_eq_lap_except_right` / `entry_ne_lap_entry`）
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15p`，入口出口相位 `popRd`）

## 任务（100–150 行）

1. **两种修法，先判后做**（文件头写清选了哪个、为什么）：
   - (a) 入口侧：`popRd` 落点右带首格写 `symOf z0` 而非 `blankA` → 新机 `realTM15t`
   - (b) 圈体侧：让圈体入口接受 `blankA`（改 `postPush` 或 `popTst` 的首读）
   选**不破坏旧段**的那一个；若两个都会破，就说明并给最小代价方案。
2. **接缝相等（验收 1）**：
   ```lean
   theorem entry_eq_lap_full (…) : <入口出口 Cfg> = <圈体入口 Cfg>   -- 四字段逐字，含 right
   ```
3. **串联（验收 2）**：
   ```lean
   theorem bus_run_full (x : List Alph) (k : ℕ) : -- 从 init15 x 一步不间断到 peekGo，步数闭式
   ```
   步数按实测（原 `k+14` 会变，因为改了入口步数或圈体一步）。
4. **数字**：`#eval`：`4 ≠ 2`；接缝前后右带首格值（4 → 2）；总步数（如 `k+15`）；证 `(4:ℕ) ≠ 2`、总步数 `≠ k+14`（若变了）。
5. **口径**：每段挂哪台机写清楚，改了哪台、哪条边。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchBusRun` + `PvsNP.SavitchPopAlignFix`
- 不改任何已有文件；新机另起；`realTM15p`/`realTM15q` 原封不动
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`entry_eq_lap_full`（或如实报还差什么）；`4 ≠ 2`

## 报告（≤ 9 行）
接缝接上没有（首句）｜选了 (a) 还是 (b) 及理由｜步数变化｜数字｜
commit｜行数｜EXIT｜公理表
