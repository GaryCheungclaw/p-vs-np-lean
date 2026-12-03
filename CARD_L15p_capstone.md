# CARD L15p · Savitch 圈链的收口定理（宽 + 带 + 步数，一次说全）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchCapstone.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchCapstone.lean`｜**20 分钟**

## 背景（五张卡的东西现在散着）
- L15h/L15i：任意 `k` 圈总账，块 = `some k`，前提 `k+1 < 15`。
- L15m：`15 → 0` 绕回，`16` 与 `0` 分不出。
- L15n：`w` 位最多 `2^w − 1` 圈，要更多圈按 `log2` 加宽。
- L15o：写回要求带面 ≥ 11 格非空白（卡片可能还在跑，若文件不存在就按卡面描述引用，并报一句）。
- 论文需要**一句话**把这些拼起来，否则读者得自己拼。

## 只读这几个
- `PvsNP/SavitchLedgerGeneral.lean`（`total_general`）
- `PvsNP/BlockWidthBound.lean`（`counts_iff_le_max` / `bits_needed_lower`）
- `PvsNP/BandPrecondition.lean`（`BandOK`，不存在就跳过并报一句）
- `PvsNP/SavitchSimR24Phase.lean`（`R24p` 整圈保持）

## 任务（100–140 行）

1. **收口定理（验收 1，核心）**：
   ```lean
   theorem savitch_capstone
     (w k : ℕ) (hw : 0 < w) (hk : k + 1 < 2^w) (hband : 带面 ≥ 11 格非空白) :
     模拟跑完 k 圈后 状态 = 127 ∧ 块 = some k ∧ 总步数 = 具体公式
   ```
   前提全部显式列出来，**一条都不许隐式假设**。
2. **三条推论（验收 2）**：
   ```lean
   corollary no_overflow  : 块不会绕回
   corollary steps_poly   : 总步数 ≤ 具体常数 * k^2   -- 或更紧的，按实测算
   corollary width_scales : 要 k 圈则 w ≥ log2 k + 1
   ```
3. **特化到 w=4（验收 3）**：给出 `k ≤ 14` 的具体版本，数字写死。
4. **数字**：`#eval`：`k=1..5` 的总步数、`w=4` 的上限 14；证 `(15:ℕ) ≠ 16`、`(255:ℕ) ≠ 234`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 前提里哪一条引不进来，**如实报是哪条、缺什么**，不许把它悄悄删掉让定理看起来更强
- 🔴 `steps_poly` 的常数必须算出来写死

## 判据
两条命令 EXIT=0；`savitch_capstone` 前提三条齐全 + 三条推论 + `w=4` 特化

## 报告（≤ 9 行）
收口成没成（首句）｜三条前提各自引用状态｜三条推论｜数字｜
commit｜行数｜EXIT｜公理表
