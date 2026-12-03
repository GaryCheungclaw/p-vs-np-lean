# CARD L15k · 给 `R24` 加写回相内部态，把保持区间推到整圈

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSimR24Phase.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSimR24Phase.lean`｜**22 分钟**

## 背景（L15j 的精确断点）
- `R24` 保持 `0..7` 三步全等；**第 8 步断在块值**：真机写回中间态 `some 0`，模型 `some 1`。
- 这不是错，是**粒度问题**：写回是「先归零、再逐位加一、再回扫」，中间必然经过一个块暂态。当前 `R24` 只描述「写回完成后」的样子。
- 正确做法：给 `R24` 加一个相位参数（`phase : ℕ`），写回相内部用**弱一点的等价**（块允许暂态），出相后回到强等价。

## 只读这几个
- `PvsNP/SavitchSimR24.lean`（`R24` / 断点第 8 步 / `R24_lap1_is_L15h`）
- `PvsNP/SavitchWriteBack.lean`（写回五段结构：1 接口 + 6 扫描 + 4 块内 + 11 回扫）
- `PvsNP/SavitchBlockReset.lean`（`realTM24` 的状态码）

## 任务（110–160 行）

1. **相位关系（验收 1，核心）**：
   ```lean
   inductive Phase | scan | inBlock | rescan | done
   def R24p (ph : Phase) (cM cT : Cfg) : Prop
   ```
   `scan/rescan` 要求块值不变；`inBlock` 只要求「状态位与头位置对上」；`done` 退回强 `R24`。
2. **逐步保持（验收 2，核心）**：
   ```lean
   theorem R24p_step : ∀ 相邻两态, R24p 当前相位 → R24p 下一相位
   ```
   至少证 `scan → inBlock → rescan → done` 这条链上的每一步；**目标是把保持区间从 7 步推到 34 步（整圈）**。
3. **整圈收口（验收 3）**：
   ```lean
   theorem R24p_full_lap (k) : 跑完一圈 34+22 步后 R24p done
   ```
   与 L15j 的 `255/289/325` 对上。
4. **数字**：`#eval`：直接保持的步数（原 7）、加相位后的步数（目标 34）、断点是否还存在；证 `(7:ℕ) ≠ 34`、`(1:ℕ) ≠ 4`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 相位划分**不许**做成「每个状态一个相位」的作弊（那等于把状态机抄一遍）；相位必须是 δ 的**结构分段**，且同段内多条转移共用一个 `R24p`
- 🔴 推不到整圈就如实报「推到第几步、剩下断在哪个字段」

## 判据
两条命令 EXIT=0；`R24p` 相位定义 + 至少 `scan→inBlock` 一步保持 + 保持步数比 7 大（写具体数）

## 报告（≤ 9 行）
相位加没加（首句）｜保持步数从 7 推到几｜断点还在不在、断在哪个字段｜相位是不是结构分段｜数字｜
commit｜行数｜EXIT｜公理表
