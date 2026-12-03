# CARD L10d · 第五条边：`backOpen → readParent`（realTM13 上走通）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchBackOpenReadParent.lean`｜**45 分钟**
- 🔴 只读下面 4 个（别的按名字 grep）

## 只读这四个
- `PvsNP/SavitchEdgePlan.lean`（**文件头第 2 条边**：`backOpen → readParent`，`parentAccOffset n = 2W+2`，方案写的是 `2W+3` 相）
- `PvsNP/SavitchRealControl.lean`（`realTM8` 的 `backOpen` 入口面带形状、`readParent` 入口面）
- `PvsNP/SavitchFinalLoop.lean`（`Ph10` 里已有 `peekGo` / `eval1` / `eval2` 三相；先核对它们是不是就是走格器）
- `PvsNP/SavitchBackMerge.lean`（最新机器 `realTM13 : TM (Fin 108)`，27 相；本卡在它上面做）

## 任务（250–350 行）
1. **先核对**：`Ph10` 的 `peekGo/eval1/eval2` 是否已经是「走 `parentAccOffset n` 格到父累加格」的循环。
   若是，`realTM13` 里应已有这条边的腿，只差 `backOpen → peekGo` 与 `eval2 → readParent` 两条转接；
   若否，按 `SavitchEdgePlan` 的方案补相（新相不改带面，只改状态字）。
2. **唯一验收 `edge_backOpen_readParent`**：从 `backOpen` 入口面带起，跑到 `readParent` 入口面，
   **三个字段（left / head / right）逐字写出来**，并给出**精确步数**（含 `W n` 的闭式；
   若走格器是 3 相循环，步数形如 `a*W n + b`，把 `a,b` 算死）。
3. **`≠` 证据**：① 步数不是 1（`run 1` 的状态字 ≠ `run k` 的 `readParent` 状态字）；
   ② `backOpen` 入口状态字与 `readParent` 入口状态字的具体数不同（写出两个数）。
4. **诚实边界**：如果固定相位数根本做不到（例如 `2W+3` 随 n 变、而状态集必须固定），
   **不要硬凑**：把「为什么固定状态机做不到 / 需要把计数放带上」写进文件头和报告，
   并交付已证的半边（`backOpen → peekGo` 或等价转接）。

## 硬要求
- 新相位只改状态字，不改带面（除非方案本身要求移动）
- 不许「按参数重写 / 把值塞进初始草稿」作弊；机器实例内容无关
- 每个定理后一句注释写「哪里 ≠」
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchBackOpenReadParent.lean` 与
`lake build PvsNP.SavitchBackOpenReadParent` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 14 行）
`edge_backOpen_readParent` 成了没（首句）｜步数闭式｜带面三字段｜`≠` 的两个数｜commit｜行数｜EXIT｜公理表｜卡点（具体到相/格）
