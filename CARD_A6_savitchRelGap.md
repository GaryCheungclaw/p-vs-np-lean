# CARD A6 · 补 A5 的两个缺口：`SliceMemInNP` 与 `OraclePSpaceWitness`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchRelGap.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchRelGap.lean`｜**25 分钟**
- 背景：A5 查明 `UpspaceSliceGap ⟹ SavitchRel` 一层就通，**反推缺两块**：
  ① `SliceMemInNP`（`enumDecider` 没有停机承诺）
  ② `OraclePSpaceWitness`（库里只有 `PSPACE ⊆ OracleP` 的**反向**）
  本卡就补这两块。补上，第三道屏障就从条件式变无条件（前提只剩这些块真能证）。

## 只读这几个
- `PvsNP/UpspaceGapShape.lean`（`SavitchRel` / `upspaceSliceGap_of_savitchRel_plus` / 两块缺口的精确陈述）
- `PvsNP/AlgCollapseUncond.lean`（`sliceGap_imp_slice_subset`）
- 需要时 `PvsNP/SavitchSpecSpace.lean`（`specSpace_le_budget`，Savitch 规格侧已有结论）

## 任务（110–170 行）

1. **块①`SliceMemInNP`**：它要的是「枚举验证器有停机承诺」。两条路：
   - 直接证：在现有 `enumDecider` 定义上加「枚举有界」的引理（`enumDecider_halt`）。
   - 证不了就**精确写出它等价于什么**（如「等价于某个有界枚举假设」），如实标未证。
2. **块②`OraclePSpaceWitness`**：要 `PSPACE ⊆ OracleP upspaceOracle` 的正向（库里只有反向）。
   试着用规格侧 Savitch（`specSpace_le_budget` 那条线）造出来；造不动就写清差哪条引理。
3. **拼装（验收 1、2）**：两块都到手就给
   ```lean
   theorem upspaceSliceGap_uncond : UpspaceSliceGap    -- 若两块都成
   -- 否则
   theorem upspaceSliceGap_of_blocks (h1 : …) (h2 : …) : UpspaceSliceGap
   ```
4. **数字**：`#eval`：两块涉及的具体实例（如枚举深度、空间预算）；证至少一个 `≠`。
5. **口径（必须写）**：文件头写清「若只补一块，第三道屏障**仍是条件式**；对外不许说已无条件」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面模块；不改任何已有文件（尤其 `BarrierSummary`）
- 编译一过立刻 commit
- 🔴 不许把「假设两块」写成「已证两块」

## 判据
两条命令 EXIT=0；至少补上一块（或两块都如实说明缺什么）；至少一个 `≠`

## 报告（≤ 9 行）
两块各补到什么程度（首句）｜还差什么｜第三道屏障口径（无条件/仍条件式）｜数字｜
commit｜行数｜EXIT｜公理表
