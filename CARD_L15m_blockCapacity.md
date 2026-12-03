# CARD L15m · 4 位块够不够：前提 `k+1 < 15` 的含义

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBlockCapacity.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBlockCapacity.lean`｜**15 分钟**

## 背景（L15i 收尾后剩下的最后一问）
- L15i：`total_general`（任意 `k`，前提 `k+1 < 15`）成立，块值 = `some k`。
- 但论文里会有人问：**为什么前提是 15？** 因为块只有 4 位，最大 15；`k = 15` 就写不下了。
- 现在没有任何一条定理说「`k+1 < 15` 时块不会溢出」，这个前提看起来像凭空加的。

## 只读这几个
- `PvsNP/SavitchLedgerGeneral.lean`（`total_general` / 块值 = `some k`）
- `PvsNP/SavitchWriteBack.lean`（4 位块的写回与进位）

## 任务（80–110 行）

1. **容量（验收 1）**：
   ```lean
   theorem block_capacity (k) (hk : k+1 < 15) : k ≤ 14
   theorem block_holds (k) (hk : k+1 < 15) : 4 位能表示 k
   ```
   第二句用 `Nat.digits` 或 `k < 2^4` 的形态，按能证的写。
2. **溢出反例（验收 2，核心）**：
   ```lean
   theorem block_overflows_at_15 : 把 15 再写一次进位会丢掉（或明确说明第 16 圈无法表示）
   ```
   给出**具体行为**：跑到 `k = 15` 那一圈，写回后块值是多少（是 `0` 还是饱和在 `15`），用 `#eval` 或短证明给出，**不许只说「会溢出」**。
3. **前提必要性（验收 3）**：证「去掉前提 `total_general` 就不成立」——给一个小反例（例如 `k = 15` 时块值与 `some 15` 不符，或与 `some 0` 相符）。
4. **数字**：`#eval`：`k=13,14,15` 三档的块值；证 `(14:ℕ) ≠ 15`、`(15:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 15 那一圈的行为**必须实测**（`#eval` 或短证明），不许描写成「大概会丢」
- 🔴 结论只许说「4 位块在 `k+1 < 15` 内足够」，不许说「前提是最优的」（没证最优）

## 判据
两条命令 EXIT=0；`block_capacity` + 15 那一圈的具体行为 + 前提必要性

## 报告（≤ 9 行）
容量证了没有（首句）｜15 那一圈实际块值｜前提必要性怎么证的｜数字｜
commit｜行数｜EXIT｜公理表
