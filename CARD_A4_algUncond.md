# CARD A4 · 去掉 `UpspaceSliceGap`：`∃e, Collapse e` 能不能无条件

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/AlgCollapseUncond.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/AlgCollapseUncond.lean`｜**22 分钟**
- 背景：A3 把扩展版压成两条干净的等价与一个条件：
  `collapse_ext_iff : (∃e, Collapse e) ↔ ∃A, P^A = NP^A`，而塌缩版目前挂在 `UpspaceSliceGap` 上。
  本卡试一件事：`∃A, P^A = NP^A` 是不是**已经无条件可证**（`bgs_collapse` 给的就是一个塌缩世界）？
  若是，`∃e, Collapse e` 也就无条件了。

## 只读这几个
- `PvsNP/AlgOracleExt.lean`（`AlgOracleExt` / `toOracle` / `collapse_ext_iff` / `alg_collapse_world_exists_ext`）
- `bgs_collapse` 所在文件（`grep -rn "bgs_collapse" PvsNP | head`，只读那一个）
- `PvsNP/BarrierSummary.lean`（旧口径，**只读不改**）

## 任务（100–150 行）

1. **先查**：`bgs_collapse` 的精确陈述 —— 它给的是「∃ A, P^A = NP^A」还是「具体某个 A 塌缩」？
   **把陈述抄进文件头**，再决定怎么用。
2. **两条路（验收 1）**：
   - **(A)** 若 `bgs_collapse` 直接给出存在性：把它抬到 `∃A, P^A = NP^A`，经 `collapse_ext_iff` 得 `∃e, Collapse e` **无条件**。
   - **(B)** 若它只给具体见证且缺 `UpspaceSliceGap`：说明缺口正是那一步（见证 → 存在性），并试着补「把见证装进 `AlgOracleExt`」（A3 的 `ofOracle` 可能已够）。
3. **结论（验收 2、3）**：
   ```lean
   theorem collapse_ext_uncond : ∃ e : AlgOracleExt, Collapse e        -- (A) 成功
   -- 或
   theorem collapse_ext_iff_gap : (∃e, Collapse e) ↔ UpspaceSliceGap   -- (B) 如实收窄
   ```
4. **数字**：`#eval` 或 `decide`：某个具体 oracle 在两层上的真值；证至少一个 `≠`。
5. **口径（必须写）**：文件头写清「这只影响**扩定义版**；`BarrierSummary` 旧口径一字不动；对外仍不能说第三道屏障已无条件」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块 + `bgs_collapse` 那一个；不改任何已有文件
- 编译一过立刻 commit
- 🔴 若成功，报告里必须写「成功的是扩定义版，原命题仍条件式」

## 判据
两条命令 EXIT=0；(A) 或 (B) 有一条真证；至少一个 `≠`

## 报告（≤ 9 行）
走的哪条（首句）｜无条件成没成｜`bgs_collapse` 原来给的是什么｜数字｜
commit｜行数｜EXIT｜公理表
