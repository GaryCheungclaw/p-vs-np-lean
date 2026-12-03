# CARD L13p · 整机重拼（带深度分支）：`init → … → k=0 落 base`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchMachineK0.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchMachineK0.lean`｜**25 分钟**
- 背景：深度语义闭环了（L13i：`descend → depthTst → depthBr → base/pushRd`，δ 层 `delta16v` 实测与 `delta16u` 逐格相等）。
  现在可以重拼整机：从入口跑到 **k=0 落 `base`**，这是「递归到底」的第一步真正机检过的样子。

## 只读这几个
- `PvsNP/SavitchDescendScan.lean`（`delta16v` / `k0_goes_base` / `t = W n + 4`）
- `PvsNP/SavitchEntrySeam.lean`（`realTM15t` / 入口 12 步 / 全链 26 步）
- `PvsNP/SavitchLapRun.lean`（`lap_run`）
- `PvsNP/SavitchRegression.lean`（回归表，改完必须对得上）

## 任务（120–180 行）

1. **拼装**：入口（`realTM15t` 12 步）→ 圈体（`lap_run` k+11）→ `bkJoin`（→ base 或 → scan）
   → 扫描（`W n + 4`）→ 落 `base`。**逐段写清挂哪台机**，混机就明说。
2. **主定理（验收 1）**：
   ```lean
   theorem init_to_base (x : List Alph) : ∃ N, (run … N (init x)).state.val = 44
   ```
   N 给闭式或具体值，按实测。
3. **回归对照（验收 2）**：把新链的步数与 `SavitchRegression` 的三个基准值对照，
   一致就写「一致」，不一致就写第一处分歧步数。
4. **k>0 分支（验收 3）**：给 `init → … → pushRd(8)` 的一条实例（具体 k，跑通即可）。
5. **数字**：`#eval`：总步数、落点 44 / 8；证 `(44:ℕ) ≠ 8`、`(26:ℕ) ≠ 12`（按实测改）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面四个模块；不改任何已有文件
- 编译一过立刻 commit
- 串不通就只证到断点，如实写断在哪、差什么

## 判据
两条命令 EXIT=0；`init_to_base`（或到断点）；`44 ≠ 8`

## 报告（≤ 9 行）
k=0 落 base 成没成（首句）｜断点（如有）｜回归对照结果｜k>0 分支｜数字｜
commit｜行数｜EXIT｜公理表
