# CARD L14x · 字段布局对账：底座铺的 17 格 vs lap 链读的那几位

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLayoutAudit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLayoutAudit.lean`｜**20 分钟**

## 背景（这是 L14w 拼机之前必须先过的关）
- 底座 `realTM21`（L14t）在 `107` 处铺 **17 格 = 1 + 4·W 4**。
- lap 链（L14v）读回用的是 `drop 1` 后取前 5 格：`readScratchW (tape.drop 1) 5 = some 31`。
- 两边都自洽，但**字段位置从没对过账**。不对账就拼机，必然出现「跑起来但不读同一个字段」。

## 只读这几个
- `PvsNP/SavitchBaseFill.lean`（`realTM21` / 17 格 / 第 199 步）
- `PvsNP/SavitchFullLedger.lean`（`cfg116w5` / `readScratchW ... 5 = some 31`）
- `PvsNP/SavitchPadMerge.lean`（铺格顺序：零在前还是计数器在前）

## 任务（90–140 行）

1. **铺格顺序（验收 1）**：把 `realTM21` 在 107 处那 17 格**逐格列出来**（`#eval` 打印），
   写明第几格是 c、第几格是 w、第几格是 k、还剩哪格。
2. **读位对账（验收 2，核心）**：
   ```lean
   theorem layout_agrees (n) : (底座第 i 格的内容) = (lap 链读的第 i 位)   -- 对 i 在共同定义域内
   ```
   共同定义域**算出来**；不一致就给 `layout_disagrees : ∃ i, ...` + 具体 `i` 和两种取值。
3. **结论落地（验收 3）**：一致 → 给拼机时的字段映射函数（谁对谁）；
   不一致 → 报「差在第几格、底座铺的是什么、lap 读的是什么」，并说明要改哪边（不改，只报）。
4. **数字**：`#eval`：17 格内容、`2^4-1 = 15`、`2^5-1 = 31`；证 `(15:ℕ) ≠ 31`、`(17:ℕ) ≠ 5`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（只读 + 新建审计文件）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不一致就是不一致，**不许为了「对上」去改读数口径**

## 判据
两条命令 EXIT=0；`layout_agrees` 或 `layout_disagrees` + 具体格号；`15 ≠ 31`

## 报告（≤ 9 行）
对得上没有（首句）｜17 格逐格内容｜差在第几格（若不一致）｜数字｜
commit｜行数｜EXIT｜公理表
