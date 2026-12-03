# CARD L15o · 5 格模型为什么不行：写回的前提是「带面 ≥ 11 格非空白」

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/BandPrecondition.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/BandPrecondition.lean`｜**18 分钟**

## 背景（L15l 的判决）
- L15l 证明了：把头位置换成相对偏移**也没用**，`∀ ph, ¬R24p' ph` 在第 13 点成立——**分叉在控制流，不在坐标系**。
- 真因：回扫靠「撞空白」停。11 格前缀里偏移 10 是 `some 2`（非空白），走 11 步；5 格玩具同位置是 `blankA`，只走 1 步，于是进圈链的时间和真机差开。
- **所以 5 格模型根本不是这台机器的合法输入**——写回要求「块起点右侧 11 格都非空白」。这个前提从来没写下来过。

## 只读这几个
- `PvsNP/SavitchBandShort.lean`（`toy_head_diverges` / `∀ ph, ¬R24p' ph` / 回扫 11 vs 1）
- `PvsNP/SavitchWriteBack.lean`（回扫段的具体写法）
- `PvsNP/SavitchSimR24Phase.lean`（前缀模型 `sPad` 的 11 格布局）

## 任务（90–120 行）

1. **前提写下来（验收 1，核心）**：
   ```lean
   def BandOK (c : Cfg) : Prop :=   -- 块起点右侧 11 格全非空白（按实际偏移写死）
   theorem band_precondition_needed : ¬ BandOK toyCfg
   theorem prefix_band_ok : BandOK prefixCfg
   ```
2. **充分性（验收 2）**：
   ```lean
   theorem band_ok_implies_hold (c) (h : BandOK c) : R24p' 各相位保持到整圈
   ```
   如果这条要的引理太多证不动，就退一步证：`BandOK c → 回扫步数 = 11`（把因果链坐实），**并报清楚退到哪**。
3. **最小带长（验收 3）**：
   ```lean
   theorem min_band_width : 块起点到带右端至少 11 格
   theorem five_cells_too_short : 5 < 11
   ```
4. **数字**：`#eval`：两种带的回扫步数 `11` vs `1`、两种带长 `11` vs `5`；证 `(11:ℕ) ≠ 1`、`(5:ℕ) ≠ 11`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不许把 5 格模型「改成能过」（比如给它补空白格）来消灭断点——**这张卡的目的就是把断点解释成前提不成立**
- 🔴 结论只许写「5 格模型不满足写回前提」，不许写「5 格模型是错的机器」

## 判据
两条命令 EXIT=0；`BandOK` 定义 + 两种配置一真一假 + `five_cells_too_short`

## 报告（≤ 9 行）
前提写清没有（首句）｜两种配置判定｜充分性证到哪一步｜数字｜
commit｜行数｜EXIT｜公理表
