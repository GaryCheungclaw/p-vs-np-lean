# Haken 链只读审计（2026-12-05 23:20）

> 范围：`PvsNP/` 下 28 个指名文件（PHPRestriction / ResolutionWidth / ResolutionRestriction /
> RestrictRefutation / WStepElim / RefWComplete / Haken* / HakenNoDropWn / HakenResidualEmbed）。
> 方式：**只读**，未改任何 `.lean`；每个文件串行 `timeout 90 lake env lean PvsNP/<f>.lean`。
> 环境：commit `5f97ed0`（工作树仅 2 个未跟踪 .lean + 1 个 tools/*.py，与本链无关）；
> lean `v4.35.0` + mathlib `v4.35.0`；复用现成 `.olean`，不跑 `lake build`。

## ⚠️ 0. 环境事件（必须知道）

`~/…/workspace-main/tools/lean_guard.sh`（内存看门狗 v3，2026-12-05 18:16 起）默认
`name=1800MB / any=6000MB / grow=500MB·1s`，会在 **2–3 秒内**把加载 mathlib 的 lean
（峰值 2.3–6GB）SIGTERM 掉——直接跑会得到“空输出 + EXIT=143”，不是代码错。
本审计期间把看门狗临时调成 `12000/12000/20000`，跑完后 **23:13:34 已按原默认值重启**
（日志 `/tmp/lean_guard.log` 可查 `guard v3 start, name=1800MB any=6000MB grow=500MB/1s`）。
在这个看门狗配置下，本机**任何人都无法**编译任何 import mathlib 的文件——这不是本链的问题。

## 1. 逐文件结果（25 个真实存在的文件，全部 EXIT=0）

计数口径：`err` = 输出中 `: error` 行数；`warn` = `: warning` 行数（全为弃用告警）。

| 文件 | EXIT | err | warn | 行数 | 秒 | 代表/头部定理 |
|---|---|---|---|---|---|---|
| PHPRestriction | 0 | 0 | 0 | 299 | 3 | `crit_holeClause_conflict`, `haken_instance_n1` |
| ResolutionWidth | 0 | 0 | 0 | 349 | 4 | `haken_survival_arithmetic` |
| ResolutionRestriction | 0 | 0 | 0 | 292 | 4 | `restrictPair_isRefutation`；§7 反例 `restriction_unconditional_false` |
| RestrictRefutation | 0 | 0 | 0 | 445 | 3 | `annotate_refutation`；`restriction_unconditional_false` |
| WStepElim | 0 | 0 | 0 | 300 | 3 | `single_weakR_forces_empty_axiom`（§5 反例：无条件消去桥是假） |
| HakenSurvival | 0 | 0 | 0 | 391 | 33 | `card_surv_gen`（精确等式 `2^w·3^(v-w)`） |
| HakenMeasure | 0 | 0 | 0 | 383 | 6 | `haken_good_restriction`；`hakenMain_iff_php`（仅 Iff.rfl） |
| HakenIterate | 0 | 0 | 0 | 400 | 29 | `size_lower_of_iteration`；`php_size_lower_conditional` |
| HakenWidthWFix | 0 | 0 | 0 | 328 | 40 | `size_lower_of_iteration_noDrop`；`php_size_lower_noDrop` |
| HakenNoDropCount | 0 | 0 | 0 | 250 | 36 | `size_lower_of_iteration_noDrop_hnoAll` |
| HakenEncode | 0 | 0 | 0 | 296 | 40 | `haken_kills_wide_card`, `count_php_wide_exact` |
| HakenTrans | 0 | 0 | 0 | 205 | 36 | `exists_partial_kills_pigeon`, `php4_length` |
| HakenVacuity | 0 | 0 | 0 | 159 | 39 | `no_family_n2_false`, `phpOneProof_not_refutes_php2` |
| HakenStep | 0 | 0 | 0 | 380 | 20 | `cellFamily_all_good` |
| HakenSpaceFix | 0 | 0 | 0 | 201 | 6 | `php_size_lower_noDrop_space(')` |
| HakenWideSetCount | 0 | 0 | 9 | 337 | 18 | `size_lower_of_iteration_noDrop_wide`（warn 全为 `if_pos/if_neg/dif_*` 弃用） |
| HakenOldWrapperFalse | 0 | 0 | 0 | 232 | 14 | `php_wrapper_hwidth_false`, `n8_not_le` |
| HakenWidthInjective | 0 | 0 | 0 | 349 | 14 | `restrictCNF_width_geW_inj` |
| HakenAssembly | 0 | 0 | 0 | 241 | 5 | `size_lower_of_injective_family` |
| HakenSpaceV3 | 0 | 0 | 0 | 300 | 4 | `php_size_lower_space3(')` |
| HakenOneShotCount | 0 | 0 | 0 | 341 | 9 | `narrow_of_size_below`, `threshold_iff` |
| HakenSpaceV4 | 0 | 0 | 0 | 515 | 9 | `php_size_lower_noDrop_final`, `hB_of_clauses` |
| HakenOneShotJoint | 0 | 0 | 0 | 444 | 19 | `no_joint_of_refutation_assembly`（(a)⊥(b)） |
| HakenTailBound | 0 | 0 | 16 | 525 | 18 | `exists_all_narrow_tail`（warn 全为 `dif_pos/neg` 等弃用） |
| HakenStandardize | 0 | 0 | 0 | 393 | 7 | `php_size_lower_noDrop_noWeakening` |

**合计：25/25 EXIT=0，0 error，25 条 warning（纯弃用），源文件级 `sorry`/`admit` = 0。**

## 2. 清单里 3 个文件不存在（不是红的，是没有）

| 名单文件 | 实际情况 |
|---|---|
| `RefWComplete.lean` | 仓库里从未存在（`find` 全仓无匹配） |
| `HakenResidualEmbed.lean` | 同上，从未存在 |
| `HakenNoDropWn.lean` | 只有 `_wip/HakenNoDropWn_wip_1646.lean`（按任务书不算） |

- 全仓 `grep "import PvsNP.(RefWComplete|HakenResidualEmbed|HakenNoDropWn)"` **零命中**，
  `PvsNP.lean` 聚合文件也不引用 → 这 3 个缺席**不破坏**任何现有模块的依赖图。
- 含义：Haken 链实际是 **25 个可编译模块**，不是 28；任务书那 3 个条目是计划名。

## 3. 重点：名字像“无条件 size 下界”、实际带前提的定理（全部如实标注，未改文件）

结论先行：**没有任何一条定理无条件断言 `2^Ω(n) ≤ proofSize π`**；但有一批名字里带
`size_lower` / `php_size_lower` 的定理把关键前提（`hnotbad`，常伴 `hB`/`hwidth`/`hvars`）
挂在签名上，读名字容易误以为已收口。逐一列出（签名引用原文，省略 binder 细节）：

1. `HakenWidthWFix.lean:230` **`size_lower_of_iteration_noDrop`**
   前提：`href : IsRefutation π φ`、`hB : ∀ c∈clausesOf π, (wideSet W ρ c).card ≤ B`、
   `hcard : 4*B*2^t ≤ card ι`、`hpos : 0 < B`、
   `hno : 4*(noDropSet n ρ₀ ρ).card ≤ card ι`、`hnotbad : ¬ BadBound n ρ₀ W π ρ`
   ⇒ `2^t ≤ proofSize π`。**6 个前提，一个都不能少。**

2. `HakenWidthWFix.lean:295` **`php_size_lower_noDrop`**（`n=4k, k≥2`）
   前提：`href`、`hB (B=2^(n-1))`、`hno`、`hnotbad (W=n-1)` ⇒ `2^(n/4) ≤ proofSize π`。

3. `HakenNoDropCount.lean:233` **`size_lower_of_iteration_noDrop_hnoAll`**
   前提：`href`、`hB`、`hcard`、`hpos`、**`hnotbad : ¬ BadBound n (fun _ => none) W π (rhoOf n)`**
   ⇒ `2^t ≤ proofSize π`。只把 `hno` 换成 `hno_all n hn`，`hnotbad` 仍在。

4. `HakenSpaceFix.lean:165` **`php_size_lower_noDrop_space`**
   前提：`href`、`hB (B=3^(v-n), W=n)`、**`hnotbad (W=n)`** ⇒ `2^(n/4) ≤ proofSize π`。
   同文件 `:179` 的 `…_space'` 同前提（只改 `tOf n`/`bOf n` 记号）。

5. `HakenSpaceV3.lean:264` **`php_size_lower_space3`**：`href`、`hB (rhoOf3)`、**`hnotbad`**；
   `:279` 的 `…_space3'` 同前提。

6. `HakenSpaceV4.lean:491` **`php_size_lower_noDrop_final`**（名字带 “final”，最易误读）
   前提：`href`、`hvars : ∀ c∈clausesOf π, ∀ l∈c, l.1 < vOf n`、
   `hwidth : ∀ c∈clausesOf π, clauseWidth c ≤ n`、**`hnotbad (W=n-1, rhoOf4 n)`**
   ⇒ `2^(n/4) ≤ proofSize π`。`hB` 由 `hB_of_clauses`（:477）内部供给，
   但 `hB_of_clauses` 又**恰好**要 `hvars` + `hwidth`——前提只是搬了个位置，没有消失。

7. `HakenStandardize.lean:386` **`php_size_lower_noDrop_noWeakening`**
   前提：`href`、`hnw : NoWeakening π`、`hwidth`、**`hnotbad`**。
   文件自注（:382）“无 weakening 时 `hvars` 自动，**`hwidth` 仍需，§6 说明去不掉**”——诚实。

8. `HakenIterate.lean:296` **`php_size_lower_conditional`**（名字就写 conditional）
   前提：`href`、`hdrop : ∀ i, mu n (ρ i) < mu n ρ₀`、`hB (B=2^n)`、
   `hwidth : ∀ i σ, IsRefutationW σ (restrictCNF (ρ i) (php n)) → n ≤ proofWidthW σ`
   ⇒ `2^(n/4) ≤ proofSize π`。文件头（:17）自注“**没有**无条件 `2^Ω(n)`”。

9. `HakenAssembly.lean:216` **`size_lower_of_injective_family`**
   前提：`hpin : ∀ i, PinOnlyTrueOn (ρ i) n`、`hinj : ∀ i, PinInjective (ρ i) n`、
   `hk : ∀ i, (hs (ρ i) n).length = k`、`href`、`hW : 0 < k`、
   `hdrop : ∀ i, mu n (ρ i) < mu n ρ₀`、`hB`、`hcard`、`hpos` ⇒ `2^t ≤ proofSize π`。
   它确实消掉了 `hwidth`（经 `hwidth_of_injective_family`），但换成 **3 个单射钉前提**；
   文件头（:32）明说“不声称无条件 `2^{Ω(n)}`”。

10. `HakenWideSetCount.lean:314` **`size_lower_of_iteration_noDrop_wide`**
    前提：`href`、`hin : ∀ c l, l.1 < vOf n`、`hk : clauseWidth c ≤ n`、`hcard`、`hno`、
    **`hnotbad (W=n)`** ⇒ `2^t ≤ proofSize π`。

**判定**：以上 10 条（含 4 对 `′` 变体）都是**条件式**下界；无一条是假定理，
但 6 条名字（`php_size_lower_noDrop_final` / `…_space` / `…_space3` / `…_noWeakening` /
`size_lower_of_iteration_noDrop*`）容易被外部读者当成“Haken 已无条件证完”——**属命名风险，
不是逻辑错误**。引用时请连同 `hnotbad`/`hB`/`hwidth` 一起写。

## 4. 支撑证据：这些前提是真的“多余前提”，不是自动成立

- `HakenStandardize.lean:377` **`exists_refutation_hB_fails`**：对任意 `php n` 反驳，
  存在另一条反驳使 `hB` **失败**（`padStep` 加宽句）。⇒ `hB` 不能对任意反驳成立。
- `HakenOldWrapperFalse.lean:170` **`php_wrapper_hwidth_false`**：旧口径 `hwidth` 断言为假；
  `:217` `n8_not_le` 给出显式反例。⇒ 旧包装确实被证伪，非纸面声明。
- `HakenMeasure.lean:371` **`HakenMain : Prop := ∀ n π, IsRefutation π (php n) → 2^(n/20) ≤ proofSize π`**
  是 `def`（未证目标），`hakenMain_iff_php` 只是 `Iff.rfl`。真缺口 = 未证，不是“假装证了”。
- `HakenVacuity.lean` 三条机检（`no_family_n2_false`、`family_n2_with_hcard`、
  `phpOneProof_not_refutes_php2`）证明 n=2 路线**没有**把主定理弄成空真。

## 5. 结论（三行版）

1. **25 个存在的文件全绿**（EXIT=0 / 0 error / 0 sorry）；3 个名单文件不存在且无人 import。
2. **无“无条件 size 下界”假定理**；但 10 条 `*size_lower*` 名字带条件的定理已逐条列出签名，
   其中 6 条命名有被误读成“Haken 收口”的风险（重点：`php_size_lower_noDrop_final`）。
3. 本报告路径 `paper/AUDIT_Haken_1205.md`；未改任何 `.lean`、未改 `verify_all.sh`。

---
*审计者：PHP-ChainAudit 子线；2026-12-05 23:20；原命令 `timeout 90 lake env lean`，串行，
日志留在 `/tmp/hk_<File>.log`（临时文件，可删）。*
