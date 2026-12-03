# CARD L14f · 多圈推广：`k` 圈跑完读回 `some k`（到判满为止）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchMultiLap.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchMultiLap.lean`｜**22 分钟**
- 背景：L14e 两圈已活（`127` 起 24 步回 `127`，读回 `some 2`，rewind 4 步）。
  本卡推一般情形：**跑满 `k` 圈**（`k = 1, 2, 3, …` 直到 `isFull` 或指定圈数），读回 `some k`。

## 只读这几个
- `PvsNP/SavitchRewind.lean`（`realTM18'` / rewind 4 步 / 两圈 24 步 / 落点四字段）
- `PvsNP/SavitchCombined.lean`（`127→128→131→133→(135|136)` 的边）
- `PvsNP/SavitchFullTest.lean`（`isFull_spec`，判满条件）

## 任务（110–160 行）

1. **单圈引理（验收 1）**：
   ```lean
   theorem one_lap_step (k) (hk : k+1 < 2^w) :
       ∃ N, (run delta18' N 起点(k)) = 起点(k+1)      -- 一圈把 k 变 k+1，四字段回原形
   ```
   关键是**四字段完全复原**（除了 `w` 字段 +1），这样归纳才接得上。
2. **多圈（验收 2）**：
   ```lean
   theorem multi_lap (m) (hm : m < 2^W n) : ∃ N, (run delta18' N (start 0)).state.val = 127 ∧ 读回 = some m
   ```
   归纳步用 1；若归纳卡在「四字段复原」上，**如实报是哪一字段没复原**。
3. **到判满停（验收 3）**：给 `m = 2^W n - 1`（全 `z1`）那个实例：最后一圈后走 `135→116`，不再回圈。
4. **数字**：`#eval`：`m = 1, 2, 3` 的步数与读回值；证 `(3:ℕ) ≠ 2`、`(24:ℕ) ≠ 12`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 归纳证不动就只给 `m = 3` 实例 + 精确差项，不许把实例写成一般定理

## 判据
两条命令 EXIT=0；`one_lap_step` 真证；`3 ≠ 2`

## 报告（≤ 9 行）
多圈成没成（首句）｜一圈四字段复原没｜判满停住没｜数字｜
commit｜行数｜EXIT｜公理表
