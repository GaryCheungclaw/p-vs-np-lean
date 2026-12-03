# CARD A10 · 换族到底合不合法：两个方向的屏障强度

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/CapVsUpspace.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/CapVsUpspace.lean`｜**25 分钟**
- 背景：A9 说换族版塌缩成立但多一口前提，且「屏障强度是否等价」**不知道，两个方向库里都没有**。
  本卡就是把这两个方向各试一次。这是「能不能换族」的唯一硬依据。

## 只读这几个
- `PvsNP/CapOracleCollapse.lean`（`cap_collapse_witness` / `capSliceGap_iff_slices_mem_pspace` / `cap_vs_upspace_cost_gap`）
- `PvsNP/AlgCollapseUncond.lean`（`UpspaceSliceGap` / `upspace_pspace_subset_uncond`）
- `PvsNP/BarrierSummary.lean`（**只读**，看第三道屏障对外怎么写的）

## 任务（110–160 行）

1. **方向一（验收 1）**：`capSliceGap D → UpspaceSliceGap`？
   能证就证；证不动就给**反例或精确障碍**（例如：cap 族只约束 `n ≤ D` 那几层，而 `upspaceOracle` 在长度上无界）。
2. **方向二（验收 2）**：`UpspaceSliceGap → ∃ D, capSliceGap D`？
   同样处理。若两边都证不出，给出「两者互不蕴含」的**具体证据**（一条机检的区分实例）。
3. **决策材料（验收 3）**：写一个 `def`，把「换族要额外买什么」列成结构体（代价/前提/失去的强度），
   并用 `#eval` 打印两份对比（原族 vs cap 族）。
4. **数字**：`#eval`：`D=3/4/5` 三个成本（67/260/1029，引 A9），`n=4` 原族的爆点；证 `(1029:ℕ) ≠ 67`。
5. **口径（必须写）**：文件头写「本卡只给依据，**不换族**；换不换 Gary 拍板」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 不改任何已有文件（`BarrierSummary` 只读）
- 编译一过立刻 commit
- 🔴 「不知道」可以用，但必须**附带一条机检的区分证据**，不许只写一句「未知」

## 判据
两条命令 EXIT=0；至少一个方向有明确结论（蕴含或反例）；`1029 ≠ 67`

## 报告（≤ 9 行）
两个方向各什么结论（首句）｜区分证据｜换族代价｜数字｜
commit｜行数｜EXIT｜公理表
