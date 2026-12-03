# CARD L15d · 整本账闭式：累计到 `k` 圈的总步数

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapLedgerClosed.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapLedgerClosed.lean`｜**25 分钟**

## 背景（L15b 已经把单圈闭合了）
- `lapCostW w k = 12 + 2·v₂(k/2 + 1)`（`w≥1`，`k/2+1 ≤ 2^(w-1)`）；分奇偶还有 `10 + 2·t(k+1)` / `10 + 2·t(k)`。
- 实测 14 点逐点相等；机器实测 5 圈增量也对上。
- 现在缺**累计**：从入口跑到第 `k` 圈的总步数，要能直接算出 `417`（`w=5` 到交账口）和 `212`（`w=4` 一圈端到端）。

## 只读这几个
- `PvsNP/SavitchLapCostFormula.lean`（`lapCostW_eq` / `lapCostW_eq_v2` / `trailOnesW_eq_v2`）
- `PvsNP/SavitchFullLedger.lean`（`prefixCost` / `full_ledger` / 417 步）
- `PvsNP/SavitchLapEndToEnd.lean`（212 步 / 200 入口）

## 任务（110–160 行）

1. **累计闭式（验收 1，核心）**：
   ```lean
   theorem ledger_closed (w k) : prefixCost w k = 12*k + 2 * (Σ_{i<k} v2(i/2+1))
   ```
   或直接给 `prefixCost w k = 12*k + 2*(k - popcount(k) ... )` 这类化简，**能化到多简就多简**；化不动就给和式形态 + 前 6 个值。
2. **对账 417（验收 2）**：`prefixCost 5 30 = 404`（417 = 404 + 13 端点），逐点 `decide` 核。
3. **对账 212（验收 3）**：`200 + lapCostW 4 0 = 212`，逐点核。
4. **数字**：`#eval`：`w=5` 的 `k=0..7` 累计值；证 `(417:ℕ) ≠ 404`、`(212:ℕ) ≠ 200`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 化简式证不出来就给和式 + 数值表，**不许把「前几个值对」写成「闭式成立」**

## 判据
两条命令 EXIT=0；`ledger_closed`（任意 `w,k`）或和式 + 六点表；`417 ≠ 404`

## 报告（≤ 9 行）
累计闭式成没成（首句）｜化简到什么形态｜417 / 212 对账结果｜数字｜
commit｜行数｜EXIT｜公理表
