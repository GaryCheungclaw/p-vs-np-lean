# CARD L14z · 两种对齐各试一遍，报哪个真通

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAlignTrial.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAlignTrial.lean`｜**25 分钟**

## 背景（L14x 的对账结果）
- 底座 `realTM21`（`at107 4`）：`1 + 4·W 4 = 17` 格 = 1 个标记 + 1 零块 + **3 块计数器，每块宽 4、值 4**。
- lap 链读的是 `drop 1` 后前 **5** 格、宽度 **5**（`some 31`）。
- `drop 1` 之后前 5 格：底座 `z0×5`（读 `some 0`）vs lap `z1×5`（读 `some 31`），**5 位全不一致**。
- L14x 给了两条路，**不替 Gary 拍板**，本卡把两条都跑一遍，报哪个真通。

## 只读这几个
- `PvsNP/SavitchLayoutAudit.lean`（17 格逐格内容 / `layout_disagrees` / 两条建议）
- `PvsNP/SavitchLapEndToEnd.lean`（`realTM22` / 212 步 / 读回 `some 1` 的口径）
- `PvsNP/SavitchLapClosed.lean`（`lap_closed`）

## 任务（120–170 行）

1. **方案 (a)：底座加宽（验收 1）**：把字段宽做成 5（`1 + 4·5 = 21` 格），标记不进读窗口。
   `n=4` 实例：跑到 `107` 后右带 **21 格**，`drop 1` 后前 5 格 = 计数器块。
   给 `theorem align_a (n) : ∃ N, run N (init n) = 到 107 且 读回 = some 4`（或实测值）。
2. **方案 (b)：lap 读窄（验收 2）**：保持 17 格，把读起点改成 `drop 5`（跳过标记 + 零块），宽度改 4。
   给 `theorem align_b (n) : 读回 = some 4`（`at107 4` 直接算，不必跑机器）。
3. **哪个真通（验收 3）**：把两条各自的读回值列出来，**说清哪条能接上 `lap_closed` 的前提 `startKw w k`**（字段布局是否逐字相等）。
   两条都不通就报「差在哪个字段、差几格」。
4. **数字**：`#eval`：17 格 vs 21 格、`some 4`、`2^4-1 = 15`；证 `(17:ℕ) ≠ 21`、`(15:ℕ) ≠ 31`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（两条方案都在新文件里各建一套，别动 `realTM21`/`realTM22`）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不许为了让某条「通」去改读数定义；两条都不通就如实报

## 判据
两条命令 EXIT=0；`align_a` 或 `align_b` 至少一条给出 `some 4`；`17 ≠ 21`

## 报告（≤ 9 行）
哪条通（首句）｜两条各自读回值｜能不能接 lap_closed 的前提｜差几格｜数字｜
commit｜行数｜EXIT｜公理表
