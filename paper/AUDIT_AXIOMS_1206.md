# 只读公理审计 — 2026-12-06（Haken 链 + FSS/AR1）

- 审计对象：12-05 新建的全部 Haken 模块 + FssAssembly + CircuitDnfBridge，共 **29 个文件**
  （27 个 `Haken*.lean`，其中 `HakenBiasedWeight` 为 12-06 新建，一并纳入）+ `FssAssembly` + `CircuitDnfBridge`。
  任务书写「19 个（Haken 17）」；按 `git log --diff-filter=A` 实际是 12-05 新建 26 个 Haken、12-06 再 1 个，故全量审计。
- 方法：`tools/axiom_audit.py` 是按 `paper/WIDTH_ASSESSMENT.md`「可背书」清单生成探针，**不按文件**，无法直接回答本任务；
  改用等价 `#print axioms`：一次性 `import` 上述 29 个模块，对文件内全部 `theorem/lemma`（含 Unicode 名，共 **556 条声明**）逐条打印公理闭包。
  Lean 4.35.0 / 基线 commit `03be7e6`；探针在 /tmp，未改动任何 `.lean`、未碰 `verify_all.sh`。
- 判定口径：`clean` = 无公理，或仅 `{propext, Classical.choice, Quot.sound}`；其余计入「非常规」。

## 总览

- **干净文件：27 / 29**
- **`sorryAx`：0 条**（556 条声明全无；源码中 `sorry` 只出现在文件头注释里）
- **非常规公理（非 native_decide）：0 条**（没有新增 `axiom` 声明，未发现 `Lean.trustCompiler` 等）
- **native_decide 依赖：2 个文件 / 13 条定理 / 135 条私有公理**（全部来自 `HakenTailBound` 的 3 处 `native_decide`，`HakenBipolarCount` 为传递依赖）

## 逐文件结果

| 文件 | 声明数 | 状态 | native 私有公理 |
|---|---:|---|---:|
| HakenAssembly | 12 | clean | 0 |
| HakenBiasedWeight (12-06) | 16 | clean | 0 |
| HakenBipolar | 10 | clean | 0 |
| HakenBipolarCount | 22 | **native 传递依赖** | 135 |
| HakenBipolarWidth | 8 | clean | 0 |
| HakenConstants | 17 | clean | 0 |
| HakenEncode | 22 | clean | 0 |
| HakenEncodeProof | 19 | clean | 0 |
| HakenIterate | 21 | clean | 0 |
| HakenMeasure | 30 | clean | 0 |
| HakenNoDropCount | 13 | clean | 0 |
| HakenOldWrapperFalse | 20 | clean | 0 |
| HakenOneShotCount | 17 | clean | 0 |
| HakenOneShotJoint | 31 | clean | 0 |
| HakenSpaceFix | 9 | clean | 0 |
| HakenSpaceV3 | 11 | clean | 0 |
| HakenSpaceV4 | 20 | clean | 0 |
| HakenStandardize | 36 | clean | 0 |
| HakenStep | 23 | clean | 0 |
| HakenSurvival | 26 | clean | 0 |
| HakenTailBound | 19 | **native_decide 源** | 135 |
| HakenTrans | 14 | clean | 0 |
| HakenVacuity | 15 | clean | 0 |
| HakenWideSetCount | 19 | clean | 0 |
| HakenWidthInjective | 15 | clean | 0 |
| HakenWidthUpgrade | 12 | clean | 0 |
| HakenWidthWFix | 21 | clean | 0 |
| FssAssembly | 24 | clean | 0 |
| CircuitDnfBridge | 34 | clean | 0 |

（另有 31 条声明完全不依赖任何公理，连 propext 都没有。）

## 依赖 native_decide 的定理（唯一一类非常规依赖）

`HakenTailBound`（源码 3 处：L186 `interval_cases … <;> native_decide`；L216、L220 `Nat.card_eq_fintype_card; native_decide`）：

- `PvsNP.HakenTailBound.perClause` — 133 条私有公理（逐区间枚举）
- `PvsNP.HakenTailBound.card_neq_none` — 1
- `PvsNP.HakenTailBound.card_RV_eq` — 1
- `PvsNP.HakenTailBound.card_fiber` — 2
- `PvsNP.HakenTailBound.card_funBad_le_tail` — 2
- `PvsNP.HakenTailBound.card_wideSet_le_tail` — 2
- `PvsNP.HakenTailBound.card_wideSet_tail` — 135
- `PvsNP.HakenTailBound.exists_all_narrow_tail` — 135

经 `HakenTailBound` 传递（本文件自身无 `native_decide`）：

- `PvsNP.HakenBipolarCount.card_good_ge` — 1
- `PvsNP.HakenBipolarCount.card_badClause_le` — 135
- `PvsNP.HakenBipolarCount.exists_good_narrow` — 135
- `PvsNP.HakenBipolarCount.threshold_forces_W_gt_k` — 135
- `PvsNP.HakenBipolarCount.threshold_empty_at_W_eq_k` — 135

## 结论

1. 12-05/12-06 这批模块**没有 `sorryAx`、没有任何手写新公理**，26 个文件是只吃标准三件套的干净证明。
2. 唯一可指摘处：`HakenTailBound` 用 `native_decide` 做有限枚举，产生 135 条 `._native.native_decide.ax_1_*` 私有公理
   （编译器求值信任，非数学公理）；`HakenBipolarCount` 的 5 条阈值结论因此间接带上同一批依赖。
   若论文要「零信任扩展」，需把这三处 `native_decide` 换成 `decide`/`norm_num`/显式枚举证明；否则应在脚注如实标注。
3. 其余 27 个文件（含 FssAssembly、CircuitDnfBridge）公理闭包干净，可作为无条件引用。
