# CARD A5 · `UpspaceSliceGap` 到底是什么：它等不等价于 Savitch 的相对化？

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/UpspaceGapShape.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/UpspaceGapShape.lean`｜**22 分钟**
- 背景：A4 查明 `bgs_collapse` 的前提就是 `UpspaceSliceGap`（`sliceLang ∈ OracleP upspaceOracle`，即 NP^PSPACE ⊆ PSPACE）。
  经典数学上，那正是 **Savitch 定理相对化到 PSPACE oracle** 给的结论。
  若成立，两条线就并成一条：Savitch 机器形式化 ⟹ 第三道屏障去条件。

## 只读这几个（按顺序）
- `PvsNP/AlgCollapseUncond.lean`（`world_exists_iff_slice_subset` / `upspace_collapse_of_sliceGap` / `UpspaceSliceGap` 的精确陈述）
- `PvsNP/BarrierSummary.lean`（第三道屏障现在的口径，**只读不改**）
- `PvsNP/SavitchSpecSpace.lean` 或 `SavitchDecideCost.lean`（规格侧 Savitch 结论的形状，**只读**）

## 任务（100–150 行）

1. **抄陈述（第一步，写进文件头）**：`UpspaceSliceGap` 的定义原文 + 它展开后是个什么包含式。
2. **建立对照（验收 1）**：写一组 `def`/`theorem` 陈述「Savitch 相对化版」的形态：
   ```lean
   def SavitchRel : Prop := ∀ A, OracleNP A ⊆ OracleP A     -- 形态按本仓库定义改
   theorem gap_of_savitch_rel (h : SavitchRel) : UpspaceSliceGap   -- 能一层推就推
   ```
   注意：`OracleNP/OracleP` 的具体定义以源码为准，不许自己发明。
3. **能不能反推（验收 2）**：`UpspaceSliceGap → SavitchRel`？大概率不行（只一个 oracle），
   **如实说明**为什么，并给一个「差在哪」的精确陈述。
4. **两条桥（验收 3）**：把 A4 的 `upspace_collapse_of_sliceGap` 与这条挂上，写出
   「若 `SavitchRel` 成立 ⟹ 第三道屏障无条件」的**条件式链条**（只搭骨架，不假装证了 `SavitchRel`）。
5. **数字**：`#eval`/`decide`：某个具体 oracle 上 NP/P 的包含在有限实例上的表现；证至少一个 `≠`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；**不改任何已有文件**
- 编译一过立刻 commit
- 🔴 口径：本卡最多证明「条件链条」，不许说第三道屏障已无条件

## 判据
两条命令 EXIT=0；`gap_of_savitch_rel`（或如实说明为何推不动）；至少一个 `≠`

## 报告（≤ 9 行）
`UpspaceSliceGap` 是什么（首句）｜与 Savitch 相对化的关系｜哪边推得动｜数字｜
commit｜行数｜EXIT｜公理表
