# CARD L13z · 整机全链：`init → 圈体 → 重排 → 扫描 → base / pushRd`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchFullChain.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchFullChain.lean`｜**25 分钟**
- 背景：零件齐了 —— 入口 12+W n（L13v）、圈体 k+11（`lap_run`）、重排 8 步（L13u）、
  新相 1 步进扫描（L13w，`delta17`，Fin 128，落 110）、扫描 `W n + 4`、`depthBr` 二选一 → `base`(44) / `pushRd`(8)。
  本卡把这些拼成**一条** `TM.run`。

## 只读这几个
- `PvsNP/SavitchScanEntrySeam.lean`（`delta17` / `123 → 116 → 110` / `lap_to_scan` 9 步）
- `PvsNP/SavitchDescendScan.lean`（`k0_goes_base` / `kpos_goes_pushRd`）
- `PvsNP/SavitchPadAll.lean`（入口 12+W n）

## 任务（130–180 行）

1. **术语先行（文件头）**：写清这条链哪段挂哪台机（`delta15w` / `delta15t` / `delta16y` / `delta17`），
   跨机时必须用抬号引理（`run_lift` 之类）逐步抬，**不许混着当一台**。
2. **主定理（验收 1、2）**：
   ```lean
   theorem full_k0 (n) (x) : ∃ N, (run 全链 N (init x)).state.val = 44      -- k=0 落 base
   theorem full_kpos (n k) (hk : k > 0) (x) : ∃ N, (run 全链 N …).state.val = 8
   ```
   N 给闭式（如 `12 + W n + (k+11) + 8 + 1 + W n + 4` 之类，按实测）。
3. **串不通怎么办**：只证到断点，**钉死断点的四字段差项**，并说明差哪一步。
4. **回归（验收 3）**：与 `SavitchRegression` 的基准对照，一致写「一致」，不一致写第一处分歧步数。
5. **数字**：`#eval`：总步数、终值 44 / 8；证 `(44:ℕ) ≠ 8`、`(12:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 部分成功就只报部分，不许四舍五入成「全通」

## 判据
两条命令 EXIT=0；`full_k0`（或到断点）；`44 ≠ 8`

## 报告（≤ 9 行）
全链通没通（首句）｜断点（如有）｜总步数闭式｜回归对照｜数字｜
commit｜行数｜EXIT｜公理表
