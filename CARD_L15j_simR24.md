# CARD L15j · 在 `realTM24` 上重验模拟关系 `R`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSimR24.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSimR24.lean`｜**22 分钟**

## 背景
- L15c 的模拟关系 `R` 是在旧基数（块从 4 起）上写的，断点在 `130` 归位臂。
- L15h 把基数改成 0 起（`realTM24`，块读回 `1/2/3`），**R 里那 4 位计数器块的断言现在全部过时**。
- 要做的是把 `R` 搬到 `realTM24` 上、把块断言改成 `k+1`，再看它到底还在哪一步断。

## 只读这几个
- `PvsNP/SavitchSimulation.lean`（旧 `R` 的定义与 `R_127/R_128/R_129` 三条保持）
- `PvsNP/SavitchBlockReset.lean`（`realTM24` / 块 = `1/2/3`）
- `PvsNP/SavitchLedgerGeneral.lean`（若已存在，引用它的总步数；不存在就跳过）

## 任务（100–140 行）

1. **搬 `R`（验收 1）**：定义 `R24`：状态位、头位置、以及**块值 = `k+1`**（不再是 `k+4`）。
2. **保持到哪（验收 2，核心）**：
   ```lean
   theorem R24_step1 : R24 c0 c1
   theorem R24_step2 : R24 c1 c2
   theorem R24_breaks_at : ¬ R24 c2 c3   -- 或保持到的最后一步
   ```
   沿用 L15c 的逐步对照表（12 步同表），**逐字段报哪一步先散**：状态位 / 头位置 / 块值，三选一。
3. **一圈结束（验收 3）**：
   ```lean
   theorem R24_after_lap : 跑完一圈后 块 = some (k+1) 且 状态 = 127
   ```
   引用 L15h 的实测三列。
4. **数字**：`#eval`：`k=1..3` 的块值、断点步号；证 `(1:ℕ) ≠ 4`、`(255:ℕ) ≠ 234`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 断点如果和 L15c 不一样（比如从 `130` 变成别的），**如实报新位置**，不许硬套旧结论
- 🔴 不许为了让 `R24` 保持就把断言改弱（比如删掉块值那一项）

## 判据
两条命令 EXIT=0；`R24` 定义 + 至少两步保持 + 精确断点 + 一圈结束块值

## 报告（≤ 9 行）
搬成没成（首句）｜保持到第几步｜断在哪个字段｜断点是否仍在 130 臂｜数字｜
commit｜行数｜EXIT｜公理表
