# CLAIMCHECK — `paper/SECTION_php_resolution.md` 定理名 / 数字核对

- 日期：2026-12-06
- 核对对象：`paper/SECTION_php_resolution.md`（624 行，2026-12-06 12:10 版）
- 代码基线：`PvsNP/*.lean`，HEAD = `891dc61`
- 方法：
  1. 抽取文件中所有反引号片段，再从中取含下划线的标识符，去重；
  2. 对每个名字在 `PvsNP/*.lean` 中匹配 `(theorem|lemma|def|abbrev|structure|inductive|instance|class)` + 名字（带词边界），记录首个声明位置；
  3. 数字项用 `verify_all.sh` 的 `FILES` 数组实测、`HakenBiasedSanity` 闭式重算、代码注释常数逐条比对。
- 本报告只读：未改论文、未改代码。

## 抽取口径

反引号内共抽出 77 个含下划线的标识符，剔除 5 个非定理名（`native_decide` 关键字、`size_lower` 名称前缀、`verify_all.sh`、`HAKEN_STATUS_1206.md`、`AUDIT_Haken_1205.md`），实核 **72 个名字**。
另补 2 个仅出现在附录 C 表格、未加反引号的名字（`numbers_n8_B1_small`、`numbers_n8_B2_value`），单独标注。

## 表一：存在（71 / 72）

| # | 名字 | 声明（文件 行） |
|---|---|---|
| 1 | `php_unsat` | PHP.lean 第101 行 |
| 2 | `mem_restrictCNF` | ResolutionRestriction.lean 第40 行 |
| 3 | `struct_width_ge_k` | HakenStructWidth.lean 第206 行 |
| 4 | `php_refutation_width_ge_n` | PHPLower.lean 第227 行 |
| 5 | `parity_dnf_lower_bound` | ParityDnf.lean 第193 行 |
| 6 | `parity_term_lower` | ParityDnfLower.lean 第264 行 |
| 7 | `parity_term_lower_attained` | ParityDnfTight.lean 第196 行 |
| 8 | `parity_size_lower_attained` | ParityDnfTight.lean 第201 行 |
| 9 | `parity_clause_lower` | ParityCnfLower.lean 第249 行 |
| 10 | `parity_size_lower` | ParityCnfLower.lean 第268 行 |
| 11 | `parityCNF_length` | ParityCnfLower.lean 第352 行 |
| 12 | `parity_cnf_sharp` | ParityCnfLower.lean 第380 行 |
| 13 | `acc0_no_parity_of_depth` | ACC0NoParity.lean 第125 行 |
| 14 | `no_acc0_parity` | ACC0NoParity.lean 第144 行 |
| 15 | `rat_no_acc0_parity` | ACC0NoParity.lean 第155 行 |
| 16 | `no_acc0_parity_at_1025` | ACC0NoParity.lean 第176 行 |
| 17 | `ModTwoDegree.modTwo_degree_lower_bound` | ModTwoDegreeLowerBound.lean 第398 行 |
| 18 | `ACC0Algebraize.degree_le_of_depth` | ACC0Algebraize.lean 第550 行 |
| 19 | `refutation_uses_pigeon` | PHPLower.lean 第196 行 |
| 20 | `php_no_narrow_refutation` | PHPLower.lean 第238 行 |
| 21 | `php_proofSize_ge_n` | PHPLower.lean 第247 行 |
| 22 | `validFrom_sound_except` | PHPLower.lean 第76 行 |
| 23 | `php_one_width_bound` | PHPLower.lean 第269 行 |
| 24 | `phpOne_uses_pigeon_witness` | PHPLower.lean 第273 行 |
| 25 | `skipMap_inj` | PHPLower.lean 第121 行 |
| 26 | `skipMap_lt` | PHPLower.lean 第115 行 |
| 27 | `php_k_embeds_structural` | HakenStructRestrict.lean 第296 行 |
| 28 | `php_k_embeds` | HakenStructRestrict.lean 第280 行 |
| 29 | `residual_allNeg_or_wide` | HakenStructWidth.lean 第162 行 |
| 30 | `family_card` | HakenStructCount.lean 第56 行 |
| 31 | `exists_narrow` | HakenStructCount.lean 第252 行 |
| 32 | `exists_width_drop` | HakenStructCount.lean 第303 行 |
| 33 | `width_transfer` | HakenWidthTransfer.lean 第291 行 |
| 34 | `width_transfer_proofWidth` | HakenWidthTransfer.lean 第409 行 |
| 35 | `numbers_n8_vacuous` | HakenWidthTransfer.lean 第449 行 |
| 36 | `numbers_n8_det_blocks` | HakenWidthTransfer.lean 第456 行 |
| 37 | `card_biUnion_le'` | HakenStructCount.lean 第240 行 |
| 38 | `no_joint_narrow` | HakenNoGo.lean 第115 行 |
| 39 | `one_shot_wall` | HakenNoGo.lean 第125 行 |
| 40 | `refutation_width_ge_k` | HakenNoGo.lean 第136 行 |
| 41 | `no_narrow_bipolar_refutation` | HakenWidthUpgrade.lean 第115 行 |
| 42 | `size_lower_of_excess` | SizeWidthConditional.lean 第111 行 |
| 43 | `php_size_lower_conditional` | HakenIterate.lean 第296 行 |
| 44 | `php_proven_width_gives_constant` | SizeWidthConditional.lean 第163 行 |
| 45 | `php_size_lower_noDrop` | HakenWidthWFix.lean 第295 行 |
| 46 | `php_size_lower_noDrop_final` | HakenSpaceV4.lean 第491 行 |
| 47 | `hB_of_clauses` | HakenSpaceV4.lean 第477 行 |
| 48 | `php_size_lower_noDrop_noWeakening` | HakenStandardize.lean 第386 行 |
| 49 | `size_lower_of_injective_family` | HakenAssembly.lean 第216 行 |
| 50 | `exists_refutation_hB_fails` | HakenStandardize.lean 第377 行 |
| 51 | `php_wrapper_hwidth_false` | HakenOldWrapperFalse.lean 第170 行 |
| 52 | `n8_not_le` | HakenOldWrapperFalse.lean 第217 行 |
| 53 | `hakenMain_iff_php` | HakenMeasure.lean 第374 行 |
| 54 | `conditional_hypotheses_inconsistent` | HakenConditionalSize.lean 第176 行 |
| 55 | `no_nonvacuous_witness` | HakenConditionalSize.lean 第184 行 |
| 56 | `struct_size_lower_conditional` | HakenConditionalSize.lean 第274 行 |
| 57 | `residual_axiomWidth_eq` | HakenConditionalSize.lean 第253 行 |
| 58 | `card_surv_gen` | HakenSurvival.lean 第116 行 |
| 59 | `card_good_ge` | HakenBipolarCount.lean 第197 行 |
| 60 | `no_good_narrow_of_W_le_k` | HakenBipolarCount.lean 第306 行 |
| 61 | `exists_all_narrow_tail` | HakenTailBound.lean 第459 行 |
| 62 | `no_family_n2_false` | HakenVacuity.lean 第106 行 |
| 63 | `no_joint_of_refutation_assembly` | HakenOneShotJoint.lean 第371 行 |
| 64 | `eighth_insufficient_n8` | HakenOneShotJoint.lean 第133 行 |
| 65 | `eighth_insufficient_n12` | HakenOneShotJoint.lean 第137 行 |
| 66 | `eighth_insufficient_n16` | HakenOneShotJoint.lean 第141 行 |
| 67 | `W4_hypothesis_impossible_n8` | HakenOneShotJoint.lean 第151 行 |
| 68 | `hs_length_add_occupied` | HakenOneShotJoint.lean 第179 行 |
| 69 | `ps_length_add_pinned` | HakenOneShotJoint.lean 第186 行 |
| 70 | `card_pinned_le_card_occupied` | HakenOneShotJoint.lean 第195 行 |
| 71 | `joint_ps_of_hs` | HakenOneShotJoint.lean 第254 行 |

> 补充（未加反引号，仅附录 C 出现）：`numbers_n8_B1_small` → `HakenWidthTransfer.lean` 第 438 行；`numbers_n8_B2_value` → 同文件第 443 行。二者均存在。
>
> 同名双声明（均存在，论文两处归属各自正确，不算冲突）：`parity_size_lower` 在 `ParityCnfLower.lean:268` 与 `ParityDnfLower.lean:319`；`php_size_lower_conditional` 在 `SizeWidthConditional.lean:136`（A33 所指）与 `HakenIterate.lean:296`（3.8.2 第 5 条所指）。

## 表二：缺失（1 / 72）

| # | 名字 | 论文位置 | PvsNP 内检索结果 | 判定 |
|---|---|---|---|---|
| 1 | `exists_of_ssubset` | 3.6 节「机检形式是 `card_biUnion_le'` 与 `exists_of_ssubset`」 | 无任何声明；实际被 `HakenStructCount.lean:288` 当 `Finset.exists_of_ssubset` 调用 | **非缺失**：Mathlib 的 `Finset.exists_of_ssubset`（`.lake/packages/mathlib/Mathlib/Order/PrimeIdeal.lean:176` 等同名用法）。论文未写命名空间，易被误读成本仓库定理。 |

结论：论文点名的仓库定理 **无一条缺失**；唯一「找不到」的是外部 Mathlib 引理。

## 表三：数字不一致（3 处）

| # | 论文位置 | 论文写的值 | 代码 / 实测值 | 判定 |
|---|---|---|---|---|
| 1 | 5.2、5.5 表、5.6、附录 D（共 4 处） | `verify_all.sh` 清单 **112 条**，并称「去重后仍是 112」 | `FILES` 数组实测 **115 条**，无重复，115 个文件全部存在 | **不一致，差 3**。多出的正是 112 之后补入的 `ACC0BinaryXor`(#53)、`ACC0UnboundedGuard`(#54)、`HakenGoodRestrict`(#104)；112+3=115 |
| 2 | 5.2 节 | 「脚本头部注释写『清单 63 条』，这是历史残留」 | 脚本头部第 10 行现为「清单：112 条（2026-12-06 校准）」 | **不一致**：63 的说法已过期，论文这句描述的是更早版本的注释 |
| 3 | 4.3 节读数表（n = 8） | e4（每鸽上限）概率 **0.99988** | 按 `M=33, V=81, K=n/4=2` 与 `tailSum` 闭式重算 = **0.999999985**（约 0.99999998） | **不一致**：约差 4 个数量级；0.99988 实为 n = 4 的读数（0.999877），疑似串行抄错。同表 e1/e2/e3 与 n = 4 四值均正确 |

`2^27`：全文检索无此数字（仅出现 `27/1820` 与编号 A27），代码中亦无 `2^27` / `134217728` 常数，无可比项，不计为不一致。

## 抽检一致的数字（供反证用）

| 论文值 | 代码 / 实测 | 位置 |
|---|---|---|
| `php 8` 子句数 297 | 9 + C(9,2)·8 = 297 | HakenStructWidth.lean:215 |
| 残余 45 条；宽 4 的 5 条；全负 40；全正 5；空句 0 | 同 | HakenStructWidth.lean:217–228 |
| 族 8820、坏集 2450、3 倍 7350、整数商 1 | 126·70=8820；70·35=2450 | HakenStructCount.lean:313–317 |
| n=12,k=6：1,585,584 / 426,888 / 1.238 | 1716·924；924·462；商 1.238 | 手算复核一致 |
| B1 = 1792·35^76；B2 = 83014470·35^77 | C(8,5)·2^5·35^76；C(8,4)·33^4·35^77 | HakenWidthTransfer.lean:437–444 |
| `35^81 ≤ 3·3·(B1+B2)` | 正是该式 | HakenWidthTransfer.lean:450 |
| 偏置 e1 0.0085 / e2 0.6245 / e3 0.99997（n=8） | 闭式重算 0.008514 / 0.624550 / 0.999971 | HakenBiasedSanity.lean §8 |
| n=4：0.062 / 0.641 / 0.996 / 0.9999 | 0.061999 / 0.640887 / 0.995703 / 0.999877 | 同上 |
| 阈值 1/4、3/28、9/220、27/1820 | 逐一代入一致 | HakenOneShotJoint.lean:131–141 |
| n=1025、d=10，2^10=1024<1025 | 同 | ACC0NoParity.lean:170–180 |
| native_decide 三处 186/216/220 | 186/216/220 | HakenTailBound.lean |
| 135 条私有公理 | 「135 条私有公理」 | paper/HAKEN_STATUS_1206.md:45 |
| 28 Lean + 1 脚本 = 29 行 | 附录 D 实为 29 行 | 本文件 |
| 42 条总表 | A1–A42 共 42 行 | 本文件 |

## 总结

论文点名的 72 个仓库定理名全部能在 `PvsNP/*.lean` 找到（唯一例外 `exists_of_ssubset` 是 Mathlib 外部引理，非缺失）；但数字有 3 处不一致，其中 `verify_all.sh` 清单实际已是 115 条而非文中反复出现的 112 条，n = 8 的 e4 概率 0.99988 应为 0.99999998。

<!-- claimcheck-end -->
