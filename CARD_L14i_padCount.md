# CARD L14i · 写 `W n` 个零：计数器从哪来（机制 + 不可能性说明）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPadCount.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchPadCount.lean`｜**25 分钟**
- 背景：L14g 给 `padQ` 加了出口，但写零只写了 **1 格**（106 时右带长 4，需要 17，差 13 格）。
  根子是个老问题：**要写 `W n` 个零，得先能数到 `W n`，而计数器本身还没造出来**。

## 只读这几个
- `PvsNP/SavitchPadExit.lean`（`padQ → padOut → 106`，一步一零）
- `PvsNP/SavitchUnifiedBase.lean`（底座表 §0，看哪些号段可用）
- `PvsNP/SavitchScratchDone.lean`（`readScratchW`：判断「够了没」的现成读法）

## 任务（120–170 行）

1. **先给机制（可选方案，挑一个，写清为什么）**：
   - **(A) 左带刻度**：入口把输入往左推到某处，用「左带空白边界」当尺，写零时同步挪边界，边界重合即停。
   - **(B) 先写后校验**：不管数，只管写，直到 `readScratchW … (W n) = some 0` 成立（需要机器能「读到第 W n 位」，等价于要有尺）。
   - **(C) 不可能证明**：若在现有 `Cfg`（state/left/head/right）上，没有计数器的机器**无法写恰好 `W n` 格**，就证这条不可能性并给出精确理由。
2. **实现或证否（验收 1、2）**：按选中方案给出 Lean 定义 + 一条真定理（写够 `W n` 格，或它的否定）。
3. **接回主链（验收 3）**：若 (A)/(B) 成，给 `at106_has_w`；若 (C) 成，写清「必须给 `Cfg` 加字段」这种结构性结论。
4. **数字**：`#eval`：写零步数、右带终长；证 `(17:ℕ) ≠ 4`、`(13:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 走 (C) 也算成功交付 —— 只要把「为什么不行」钉成定理，**比硬凑一个假机制有价值**

## 判据
两条命令 EXIT=0；(A)/(B) 的真定理 或 (C) 的不可能性定理，二者必有其一；`17 ≠ 4`

## 报告（≤ 9 行）
选哪条（首句）｜机制/不可能性结论｜106 时右带长度｜数字｜
commit｜行数｜EXIT｜公理表
