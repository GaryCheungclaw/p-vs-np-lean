# CARD L12y · 整机总线（一）：`entry → 圈体 → 上升` 拼成一条定理

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBusRun.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBusRun.lean`｜**25 分钟**
- 背景：段都有（入口 / 单圈 `lap_run` / 上升 / `bkJoin→base` 补边），但**没有一条从入口一路走到能回流的总定理**。
  本卡把已有定理按顺序串成一条 `run n`，n 用闭式，落点明确。

## 只读这几个
- `PvsNP/SavitchEntryAligned.lean`（`entry_popRd` / `entry_empty_base`）
- `PvsNP/SavitchLapRun.lean`（`lap_run`，`run (k+11)`）
- `PvsNP/SavitchAscendEntry.lean`（`bkJoin_to_base` / `ascend_reachable`，链 107→44→32→84）
- `PvsNP/SavitchRegression.lean`（15 vs 15p 分歧点，判断要不要分机）

## 任务（110–160 行）

1. **串法**：`entry（2|x|+6 步）` → `lap（k+11 步）` → `bkJoin→base（1 步）` → `base→backOpen→peekGo（2 步）`。
   总步数写成闭式，**逐段对得上带面才算串通**；对不上就在报告写清哪一段的带面接不住。
2. **主定理（验收 1）**：
   ```lean
   theorem bus_run (x : List Alph) (k : ℕ) :
       -- 从 init15 x 出发，总步数 N = 闭式，落点 = 指定 Cfg
   ```
3. **步数账（验收 2）**：`#eval` 具体值（如 `|x|=1, k=2` 时的 N 与落点状态字）；
   证「N ≠ 单圈步数」（`(13:ℕ) ≠ 4` 之类，按实测改）。
4. **分机口径（验收 3）**：若某段只能在 15 或 15p 上成立，**主定理就钉在那一台上并写明**，不许混。
5. **数字**：`#eval` 至少 3 个值（步数、落点状态字、左带长）；一个 `≠`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面四个模块；不改任何已有文件
- 串不通就**只证到断点为止**并如实报（禁假定理）
- 编译一过立刻 commit（别拖）

## 判据
两条命令 EXIT=0；`bus_run`（或到断点为止）；一个 `≠`

## 报告（≤ 9 行）
串到哪（首句）｜断点/差项（如有）｜总步数闭式｜机器口径｜数字｜
commit｜行数｜EXIT｜公理表
