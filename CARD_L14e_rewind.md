# CARD L14e · 回圈前 rewind：让第二圈不再死

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchRewind.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchRewind.lean`｜**20 分钟**
- 背景：L14c 的 `realTM18` 单圈通了（9 步，`k=0→1`，`isFull=false`），
  但第二圈 2 步就死：`136→127` 回来后头停在 `z0` 非空白，`128` 入口守卫不过 —— **缺 rewind 段**（`second_lap_dead` 已证）。
  本卡就补这一段：回圈前把头拖回空白位置。

## 只读这几个
- `PvsNP/SavitchCombined.lean`（`realTM18` / `136→127` / `128` 入口守卫 / `137..159` 备用恒等）
- `PvsNP/SavitchEntrySeam.lean`（入口对带头的要求）
- 需要时 `PvsNP/SavitchLapLoop.lean`（圈体回 `popRd z0` 时的带头位置）

## 任务（90–140 行）

1. **rewind 段**：在 `realTM18` 上把 `136→127` 改成 `136→137`（新 rewind 相），
   段职责：头当前在 `z0`（非空白）→ 一路左移到 `blankA` 再右移一格，落到入口要求的起点 → `127`。
   用已有的 `137..159` 备用号，**不扩状态空间**（Fin 160 够）。
2. **入口守卫过（验收 1、2）**：
   ```lean
   theorem rewind_ok : (run delta18' 若干步 ⟨136, 带头在 z0…⟩).head = blankA
   theorem second_lap_live (n) : ∃ N, (run delta18' N (init18 x)).state.val ≠ 132
   ```
   第二条是关键：第二圈**不再死**。
3. **两圈实例（验收 3）**：给一个 `k=0 → 加一 → 不满 → 回圈 → 第二圈跑完` 的实例，
   终值读回 `some 2`。跑不完就报停在哪一步、差什么。
4. **旧边不变（验收 4）**：`delta18b_elsewhere` + 差异格数（实测）。
5. **数字**：`#eval`：rewind 步数、两圈总步数、读回值；证 `(2:ℕ) ≠ 1`、`(137:ℕ) ≠ 127`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 第二圈还死就如实报「仍死在 X 步」，不许说「基本通了」

## 判据
两条命令 EXIT=0；`rewind_ok` 真证；`2 ≠ 1`

## 报告（≤ 9 行）
第二圈活没活（首句）｜rewind 几步｜两圈终点｜数字｜
commit｜行数｜EXIT｜公理表
