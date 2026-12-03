# CARD L12l · 规格层的代价账：递归调用数上界 `T(k) ≤ (2n+1)^k`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpecCost.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpecCost.lean`｜**18 分钟**
- 背景：规格层正确性齐了（L12j），下一步要谈「省空间」就必须有**代价账**。
  Savitch 每层枚举 n 个中点、每个中点两次子调用：`T(k) = 1 + 2n·T(k-1)`。
  本卡把它的上界机检下来（纯算术，不碰机器）。

## 只读这几个
- `PvsNP/SavitchSpecGeneral.lean`（`reachZ` 的形状：`.any` over `finRange n`，每项两次 `reachZ k`）

## 任务（90–130 行）

1. **计数定义**：
   ```lean
   def calls : ℕ → ℕ → ℕ
     | n, 0 => 1
     | n, k+1 => 1 + 2 * n * calls n k
   ```
2. **上界（验收 1）**：
   ```lean
   theorem calls_le_pow (n k : ℕ) : calls n k ≤ (2 * n + 1) ^ k
   ```
   （归纳 + `Nat.pow_succ` + `nlinarith`/`omega`；若 `nlinarith` 不可用，手动展开 `(2n+1)^k * (2n+1) ≥ ...`。）
3. **具体数（验收 2）**：`#eval`：
   - `calls 3 0 = 1`、`calls 3 1 = 7`、`calls 3 2 = 43`、`calls 3 3 = 259`
   - 定理：`calls_three_two : calls 3 2 = 43`、`calls_three_two_le : 43 ≤ 7^2`（`decide`）
   给 `≠`：`43 ≠ 49`（界不紧）、`43 ≠ 1`。
4. **与空间的关系（文字结论，不证）**：文件头写一句「Savitch 的空间省在**深度优先 + 复用**，
   调用数 ÷ 深度才是空间；本卡的 T 只是时间侧上界」，防止被误读。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchSpecGeneral`（可只 `#check`）
- 不改任何已有文件

## 判据
两条命令 EXIT=0；`calls_le_pow` 真证；`calls 3 2 = 43`

## 报告（≤ 8 行）
上界成没成（首句）｜四个具体值｜界紧不紧（43 vs 49）｜数字｜
commit｜行数｜EXIT｜公理表
