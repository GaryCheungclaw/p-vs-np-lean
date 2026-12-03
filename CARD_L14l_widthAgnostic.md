# CARD L14l · 顺着 L14k 的发现：δ 文本与位宽无关 ⇒ 一台机器跨所有宽度

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchWidthAgnostic.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchWidthAgnostic.lean`｜**25 分钟**
- 背景（L14k 的硬发现，本卡直接吃它）：
  - **δ 的文本里 0 条边写死了 4** —— 同一张 δ 表对任意字段宽度都成立
  - 宽度只体现在**迭代次数/位置**：4 条自环 + 1 条守卫，其中恰 1 条（`137→137` rewind）的迭代次数**就是** `w`
  - 所以 `realTM18b` 只能配 `W n = 4` 不是因为 δ，是因为**跑程长度按 4 写的**
  本卡：把这个观察变成定理，让一台机器覆盖所有宽度。

## 只读这几个
- `PvsNP/SavitchParamWidth.lean`（依赖表 §0 / `one_lap_n` / `multi_lap_n` / `Wn_cases`）
- `PvsNP/SavitchCombined.lean`（`realTM18` 的 δ）
- `PvsNP/SavitchLapGeneral.lean`（`lapCost n k` 符号式）

## 任务（100–150 行）

1. **δ 宽度无关（验收 1）**：
   ```lean
   theorem delta_ignores_width (w w' : ℕ) : deltaOf w = deltaOf w'   -- 或 delta18b 与宽度参数无关
   ```
   如果 δ 本来就不带宽度参数，就写一条更直接的：`delta_w_eq : deltaOf w = delta18b`（对所有 `w`）。
   **名字按源码定，别硬套。**
2. **跑程长度参数化（验收 2）**：
   ```lean
   theorem lap_steps_param (w k) : ∃ N, N = lapCostW w k ∧ …
   ```
   关键是 `N` 真的随 `w` 变，且 `w = 2/3/4` 时与 L14k 的实测逐项相等。
3. **统一陈述（验收 3）**：写出一条「同一张 δ、不同的跑程长度 ⇒ 覆盖所有宽度」的定理，
   并明确**它还差什么才算「任意 n」**（例如字段本身怎么按 `n` 生成）。
4. **数字**：`#eval`：`lapCostW` 在 `w = 2,3,4` 的值；证 `(4:ℕ) ≠ 3`、`(16:ℕ) ≠ 14`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 只覆盖 `w ∈ {2,3,4}` 就写清「有限个宽度」，不许说「所有宽度」除非真证了

## 判据
两条命令 EXIT=0；`delta_w_eq`（或等价陈述）真证；`16 ≠ 14`

## 报告（≤ 9 行）
宽度无关证了没（首句）｜跑程参数化｜还差什么｜数字｜
commit｜行数｜EXIT｜公理表
