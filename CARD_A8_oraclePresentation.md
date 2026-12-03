# CARD A8 · oracle 呈现方式：加「有界呈现」后 `P^PSPACE ⊆ PSPACE` 能不能回来

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/OraclePresentation.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/OraclePresentation.lean`｜**25 分钟**
- 背景（A7 的关键发现）：
  - 询问次数**不乘**单次成本（顺序复用，峰值 `work+cost`），机检通过
  - 真正爆的是**单次成本**：`d_i` 无界，对每个 `C` 都有询问成本 `n^{C+1}+(C+1) > |w|^C`
  - 所以 `OraclePInPSPACE` 拿不到，差的不是数学，是**oracle 怎么呈现**（无界查询、无结构）
  本卡试：给 oracle 加一个有界呈现，看这条包含式能不能回来。

## 只读这几个
- `PvsNP/OraclePInSpace.lean`（`OraclePSimObligationHalted` / `exists_query_cost_gt_every_pow` / `reuse_lt_product`）
- `PvsNP/UpspaceGapShape.lean`（`upspaceOracle` 的定义与它的无界性）
- `PvsNP/SavitchRelGap.lean`（`OraclePInPSPACE` 的精确陈述）

## 任务（110–160 行）

1. **定义有界呈现**：`BoundedPresentation := 每条询问长度 ≤ poly(|w|) 且可按长度查表`（确切形状按源码调整）。
   写清它比原生 `upspaceOracle` **强在哪**（多了一个可枚举/可查的结构）。
2. **主定理（验收 1、2）**：
   ```lean
   theorem oraclePInPSPACE_bounded (h : BoundedPresentation upspaceOracle) : OraclePInPSPACE
   -- 或如实收窄成另一条条件
   ```
   同时证 `bounded_not_free : ¬ BoundedPresentation upspaceOracle`（若真不成立），
   即**这张卡如果成功，它证明的是「必须有额外界定」**，而不是原命题。
3. **数字对照（验收 3）**：无界时单次成本 `n^{C+1}+(C+1)` vs 有界时 ≤ poly；给具体的两个值。
4. **口径（必须写）**：文件头写清「本卡若成功，结论是**换模型后的定理**；原 `OraclePInPSPACE` 仍不成立；
   要不要改模型必须 Gary 拍板，不许我擅自改仓库主口径」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 不改任何已有文件
- 编译一过立刻 commit
- 🔴 不许把「换模型后的定理」写成「第三道屏障有救了」

## 判据
两条命令 EXIT=0；`oraclePInPSPACE_bounded`（或精确条件）；至少一个 `≠`

## 报告（≤ 9 行）
有界呈现定义成没成（首句）｜包含式回来没｜无界反例还在不在｜数字｜
commit｜行数｜EXIT｜公理表
