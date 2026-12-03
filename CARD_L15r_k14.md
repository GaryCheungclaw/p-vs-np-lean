# CARD L15r · 把圈数上限从 13 推到 14（`k=14` 到底成不成）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchK14.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchK14.lean`｜**20 分钟**

## 背景（L15p 暴露的缺口）
- L15p 的 `savitch_capstone` 只证到 `k ≤ 13`，因为前提写成了 `k+1 < 2^w − 1 = 15`，而 `k=14` 会让 `k+1 = 15` 撞上这个条件。
- 但 L15m **实测 `k=14` 那圈是闭合的**（`14→15` 写回成功，块 = `some 15`）。
- 也就是说：**`k ≤ 14` 大概也对**，只是没人证过。差这一圈，论文的上界就得写 13 而不是 14。

## 只读这几个
- `PvsNP/SavitchCapstone.lean`（`savitch_capstone` 的前提形状、`305` 这个常数）
- `PvsNP/SavitchBlockCapacity.lean`（`k=14` 那圈的实测）
- `PvsNP/SavitchLedgerGeneral.lean`（`total_general` 的前提 `k+1 < 15`）

## 任务（90–130 行）

1. **单点（验收 1，核心）**：
   ```lean
   theorem k14_lap_closes : 跑完第 14 圈 状态 = 127 ∧ 块 = some 14
   ```
   与 L15m 的 `14→15` 实测对齐（注意块记法差一位，照实测写）。
2. **前提放宽（验收 2）**：
   ```lean
   theorem capstone_k_le_14 : savitch_capstone 在 k ≤ 14 时成立
   ```
   若 `2^w − 1` 那个前提挡路，就证「`k ≤ 14` 时该前提成立」（即 `k+1 < 15` 足以推出所需条件），**不许直接把前提改成更弱的假设**。
3. **上界收紧（验收 3）**：
   ```lean
   theorem steps_bound_14 : total24 14 ≤ 具体数（算出来）
   ```
4. **数字**：`#eval`：`total24 14`、`305 * 14^2`、块值；证 `(13:ℕ) ≠ 14`、`(15:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 `k=14` 证不出来就如实报「卡在哪条引理、缺什么前提」，**不许谎称已推到 14**
- 🔴 不许把 L15p 的前提改宽来「顺便」让 14 成立

## 判据
两条命令 EXIT=0；`k14_lap_closes` + `capstone_k_le_14`（或明确报卡点）

## 报告（≤ 9 行）
14 成了没有（首句）｜卡点（若失败）｜前提怎么放宽的｜数字｜
commit｜行数｜EXIT｜公理表
