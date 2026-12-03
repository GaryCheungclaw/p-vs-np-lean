# CARD L15n · 块宽与圈数的定量关系（`w` 位能数多少圈）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/BlockWidthBound.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/BlockWidthBound.lean`｜**15 分钟**

## 背景（L15m 的实测结论）
- L15m 实测：`13→14 / 14→15 / 15→0`（进位冲出第 4 位就丢，不饱和），`k=16` 与 `k=0` 分不出来。
- 所以 `k+1 < 15` 不是美学选择，是**位宽决定的硬边界**。
- 论文需要一句话把这件事说成一般规律：**`w` 位的块最多数到 `2^w - 1` 圈**，要更多圈就加宽。
- 这张卡只做算术和计数，不碰真机。

## 只读这几个
- `PvsNP/SavitchBlockCapacity.lean`（15→0 的实测、`block_holds`）
- `PvsNP/SavitchLedgerGeneral.lean`（`total_general` 的前提形状）

## 任务（80–110 行）

1. **一般界（验收 1，核心）**：
   ```lean
   theorem w_bits_counts (w k : ℕ) (hk : k < 2^w) : 能用 w 位表示 k
   theorem w_bits_limit (w k : ℕ) (hk : 2^w ≤ k) : 用 w 位表示 k 会绕回
   ```
   第二条要写成「写回后读到的值 = `k % 2^w`」，并证 `k % 2^w ≠ k`。
2. **特化到 4 位（验收 2）**：
   ```lean
   theorem four_bits_max : 2^4 - 1 = 15
   theorem four_bits_wrap : 16 % 2^4 = 0
   ```
   把 L15m 的实测接成一般公式的特例。
3. **反推需要几位（验收 3）**：
   ```lean
   theorem bits_needed (k : ℕ) (hk : 0 < k) : ∃ w, k < 2^w
   theorem bits_needed_min (k w : ℕ) (hk : 2^(w-1) ≤ k) : w 位不够
   ```
   把「要 `k` 圈需要 `w ≥ log2(k+1) + 1` 位」写成能证的形式（用 `Nat.log2`）。
4. **数字**：`#eval`：`w=3..5` 各能数到几圈、`16 % 16`、`15 % 16`；证 `(15:ℕ) ≠ 16`、`(16:ℕ) ≠ 0`（注意后者要写清是「模 16 意义下」）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 这条卡**纯算术**，不许引真机、不许重跑模拟
- 🔴 别把 `16 % 16 = 0` 写成「16 ≠ 0」当成定理（那是废话或假命题），要写清取模语境

## 判据
两条命令 EXIT=0；`w_bits_counts` + `four_bits_wrap` + `bits_needed_min`

## 报告（≤ 9 行）
一般界成没成（首句）｜4 位特化｜反推位数怎么写的｜数字｜
commit｜行数｜EXIT｜公理表
