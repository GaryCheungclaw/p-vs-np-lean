# ACC⁰∘THR 三步计划 · 接线状态（2026-12-05）

设计线文档。只接线、不改 `.lean`。基线 `c14d55f`（S1）/ `1c2e8c9`（S3）。

## 三个 brick

| 步 | 文件:行 | 主定理 | 机检 | 公理 |
|---|---|---|---|---|
| **S1** 装配（R1） | `PvsNP/ACC0NoParity.lean:125` | `acc0_no_parity_of_depth`：`(2:F)≠0 ∧ WellFormed ∧ ModTrivial ∧ 算 PARITY ⇒ n ≤ 2^depth` | ✅ EXIT=0 | propext, Classical.choice, Quot.sound |
| **S1** 推论 | `ACC0NoParity.lean:176` | `no_acc0_parity_at_1025`：`n=1025,d=10` 全封闭无假设 | ✅ | 同上 |
| **S1** 边界 | `ACC0NoParity.lean:188` | `modTrivial_excludes_mod_two`：`ModTrivial` 里没有 `MOD_2` 门 | ✅ | propext, Quot.sound |
| **S2** 扩门集 | `PvsNP/ACC0ModBinaryCircuit.lean` | `acc0_no_parity_of_depth_binMod`（二元 MOD₂，偶校验） | ✅ 2026-12-05 重编译 EXIT=0 | propext, Classical.choice, Quot.sound |
| **S2** 装配（奇校验） | `PvsNP/ACC0NoParityBinMod.lean` | `acc0_no_parity_binMod_of_depth`：`WellFormed ∧ ModBinary ∧ 算 parityBool ⇒ n ≤ 2^depth`；附非空真 witness `parityCircuit2`（n=2,d=4） | ✅ EXIT=0，0 warning | 同上 |
| **S3** 负结果 | `PvsNP/THRDegreeFail.lean:120` | `Expr.totalDegree_eval_le`：次数 ≤ `2^depth * leafMax`（即 `2^d*m`） | ✅ EXIT=0 | propext, Classical.choice, Quot.sound |
| **S3** 失效核心 | `THRDegreeFail.lean:328` | `thr_bound_depths_univ`：`n≤m` 时可行深度集合 = `univ`（连 `d=0` 都在内） | ✅ | propext, Quot.sound |
| **S3** 紧性 | `THRDegreeFail.lean:260` | `andTree_bound_tight`：`n` 元 AND 次数恰为 `n`，界不可改进 | ✅ | propext, Classical.choice, Quot.sound |

（`totalDegree_eval_le_of_leaf_bound` 在 `THRDegreeFail.lean:166`；`parity_constraint_trivial:319`、`full_fan_in_vacuous:334`。）

## 诚实边界（按这个口径引用，别越界）

- **S1 不是「PARITY ∉ AC⁰」**。假设是 `ModTrivial`：只有二元 AND/OR/NOT + `MOD_1`，
  **没有真 MOD 门**，`MOD_2` 被明确排除（`modTrivial_excludes_mod_two`）。有 `MOD_2`
  门时 PARITY 一门就够；故本定理对 `ACC⁰[2]` 一无所言。真 AC⁰ 下界是
  Furst–Saxe–Sipser / Håstad 文献，本库未收录。
- **S1 的内容实质是「读不到全部输入」**：扇入 ≤2、深度 `d` 最多读 `2^d` 个输入。
- **S3 不是 `PARITY ∉ ACC⁰∘THR`**。本库连该命题的陈述都没有；它强于 `PARITY ∉ AC⁰`，
  不能由「次数法失效」得到。S3 证的是**证明技术**的边界，不是**语言分离**。
  具体：叶子次数 `m` 可达（`n` 元 AND 就是阈值 `n` 的 THR 门，次数恰 `n`），
  故 `2^d*m` 无法改进，失效是结构性的。
- S3 §5 只把 `m=1` 退化与已机检 `ACC0Algebraize.degree_le_of_depth`（`2^d`）对齐，作回归护栏。

## verify_all 条目数

- `verify_all.sh` 固定清单：**57 → 59 条**（当时计数；2026-12-07 已增至 152 条）（新增 `ACC0NoParity`、`THRDegreeFail`，
  排在 AC⁰ 地基 `BarrierEscape` 之后、`n=8` 容量组之前）。头部计数行已同步。
- S2 已收口（2026-12-05）：`ACC0ModBinaryCircuit.lean`（74ce43d）与 `ACC0NoParityBinMod.lean`（959f999）均单文件 EXIT=0；前者可入 verify_all 清单，后者待定。
- 口径提醒：S2 的 `ModBinary` 只收**二元** `mod 2 [a,b]`（无界扇入 MOD₂ 被排除，否则一门即 PARITY）。
- 单文件实测：两文件各 `timeout 300 lake env lean` 均 **EXIT=0**（3.96s / 4.11s）。
