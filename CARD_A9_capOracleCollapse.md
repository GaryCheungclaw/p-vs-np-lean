# CARD A9 · 换族实验：用 `capOracle D`（有界呈现那一族）重做塌缩，看屏障还挡不挡

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/CapOracleCollapse.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/CapOracleCollapse.lean`｜**22 分钟**
- 背景：A8 证死了 —— `∀ D, ¬ BoundedPresentation D`（`degreeDecider (D+1)` 满射），
  所以原生 `upspaceOracle` **换任何界都救不回来**，必须换 oracle **族**。A8 已经造出 `capOracle D`（机检有界）。
  本卡：拿 `capOracle D` 当见证重做塌缩，看第三道屏障**在这个族上还挡不挡**。

## 只读这几个
- `PvsNP/OraclePresentation.lean`（`capOracle` / `capOracle_bounded` / `oraclePInPSPACE_bounded_iff` / `bounded_not_free`）
- `PvsNP/AlgCollapseUncond.lean`（`upspace_collapse_of_sliceGap` / `world_exists_iff_slice_subset`）
- `PvsNP/UpspaceGapShape.lean`（`UpspaceSliceGap` 的机器形态，**只在需要时读**）

## 任务（110–160 行）

1. **代换（验收 1）**：把 `upspaceOracle` 换成 `capOracle D`，定义对应的
   `capSliceGap D`（`NP^{capOracle D} ⊆ PSPACE` 的机器形态，形状照原定义改）。
2. **塌缩（验收 2）**：
   ```lean
   theorem cap_collapse (D) (h : capSliceGap D) : ∃ A, P^A = NP^A
   -- 或直接给 capOracle D 自身
   theorem cap_collapse_witness (D) (h : capSliceGap D) : P^{capOracle D} = NP^{capOracle D}
   ```
3. **屏障还挡不挡（验收 3）**：给出「若 `capSliceGap D` 成立，则代数化分离被挡」的条件链条，
   并**明确指出它和原版的差别**（原版用无界 oracle，屏障强度是否等价，说清不知道还是不等价）。
4. **数字**：`#eval`：`D=3` 时的询问成本 67（引 A8）、`D` 增大时的成本增长；证至少一个 `≠`。
5. **口径（必须写）**：文件头写「这是**换族后的屏障版本**，原 `BarrierSummary` 口径不变；换不换族必须 Gary 拍板」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 不改任何已有文件（`BarrierSummary` 只读）
- 编译一过立刻 commit
- 🔴 不许说「第三道屏障已修好」；只许说「换族版成立/不成立」

## 判据
两条命令 EXIT=0；`cap_collapse_witness`（或精确条件）；至少一个 `≠`

## 报告（≤ 9 行）
换族塌缩成没成（首句）｜和原版差别｜屏障强度是否等价｜数字｜
commit｜行数｜EXIT｜公理表
