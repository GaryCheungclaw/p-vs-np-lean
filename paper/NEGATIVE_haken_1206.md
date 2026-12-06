# 负结果笔记：Haken 线（2026-12-06）

范围：只记录仓库里已经机检的陈述，每条后面给文件与定理名，数字照抄源文件。

本次是只读任务，没有重新编译，也没有改动任何 `.lean` 文件；所引文件头均声明零 `sorry`、零新增 `axiom`。

## 一、修定义之后立起来的东西

1. 旧口径的漏洞已经机检成定理。旧 `isBadB` 只要求 `μ` 严格下降，全赋值把 `μ` 从 `n+1` 一次打到 `0` 也算“好限制”，于是条件式规模下界的前提自动成立，结论空转（`PvsNP/HakenBadBoundCore.lean`，`old_not_bad_fullAssign`）。

2. 同一文件把新口径下的全赋值判成坏限制，理由是它不满足“恰降 1”（`HakenBadBoundCore.isBadB2_fullAssign`）。

3. 新“好限制”`GoodB2` 的四条是：`μ` 恰降 1（`mu ρi + 1 = mu ρ₀`）、无同洞双真、残差嵌入 `php (n-1)`、每条子句限制后都窄于 `W`（`HakenBadBoundCore.lean`，`GoodB2`）。

4. 以空限制为基时，`GoodB2` 蕴含旧的 `GoodStep`，故新坏集正好拒掉旧口径放过的漏洞（`HakenBadBoundCore.lean`，`goodB2_imp_goodStep`、`isBadB2_of_not_goodStep`）。

5. 坏集有严格包含，并给出具体见证。`badSet ⊆ badSet2`（`HakenBadBoundCore.badSet_subset_badSet2`）；`n = 3`、`ρi = pin (crit 0 0) 1 1` 时 `μ` 从 4 掉到 2，旧口径判“不坏”，新口径判“坏”（`old_good_not_new_good`、`badSet_ssubset_witness`）。

6. 新的好限制不是空集。`n = 2`、`π = phpOneProof`、`W = 3` 时 `goodRho 2` 满足 `GoodB2`，且 `μ` 从 3 降到 2，恰降 1（`HakenBadBoundCore.lean`，`goodB2_witness`、`goodB2_goodRho`）。

7. 坏界到好限制的接口也在。`BadBound2` 推出 `BadBound`（`badBound_of_badBound2`），并且 `BadBound2` 推出存在新口径的好限制（`exists_goodB2_of_badBound2`）。诚实条款写在文件头：`BadBound2` 本身没有证，只交付谓词、坏集与取好限制的接口。

8. 恰降 1 的链是构造出来的，不是假设。`iterate_to_k` 同时给出：`μ (lvl n 0) = n+1`；对每个 `t < n-k` 有 `GoodStep2 n (lvl n t) (lvl n (t+1))`；对每个 `t ≤ n` 有 `μ (lvl n t) = n+1-t`；走 `n-k` 步后 `μ = k+1`、残差嵌入 `php k`、每层规模不增（`PvsNP/HakenInductionNew.lean`，`iterate_to_k`，条件 `2 ≤ k ≤ n`）。

9. 同一根链在 `PvsNP/HakenResidualInv.lean` 里以 `rhoChain` 重写。`chain_mu` 给第 `t` 步 `μ = n+1-t`，`walk_mu` 给 `μ + t = n+1`，`walk_embeds` 给末态嵌入 `php k`（`walk_embeds` 只需 `k ≤ n`）。

10. 结构不变量 `StructAt` 保证三件事：残差嵌入 `php k`（`embeds_of_struct`）、`μ = k+1`（`struct_mu`）、无同洞双真（`struct_noDouble`）。`ρS k` 直接满足它（`structAt_rhoS`）。

11. 一步只动“鸽子 k+1 的整行 + 留鸽在洞 k”，且是细化（`HakenResidualInv.rhoS_succ_diff`、`rhoS_succ_ext`）。这让“每步恰降 1”有了具体的句法见证，不是只靠计数。

12. 任务书里“`μ = k` 就嵌入 `php k`”的字面陈述是假的，仓库已机检这一点。`php k` 有 `k+1` 只鸽子，嵌入至少需要 `k+1` 只活鸽（`HakenResidualInv.embeds_le_mu`），所以 `μ = k` 时嵌不进（`mu_eq_not_embeds`）。

13. 该反例有具体实例：`n = 8, k = 2, ρ = ρS 1`，`μ = 2` 且无同洞双真，却嵌不进 `php 2`（`HakenResidualInv.literal_step_embeds_refuted`）。正确层级是 `μ = k+1` 对应 `php k`，`n = 8` 的链读数是 `μ = 9,8,...,1`（`chain_mu` 的 `n = 8` 实例）。

14. 结构等式是逐字相等，不是包含或同构。对 `k ≤ n`，`restrictCNF (ρS k) (php n) = php k`（`PvsNP/HakenStructureProof.lean`，`restrictCNF_ρS_eq_php`）。

15. 配套的子句计数解析式是 `2·|php n| = (n+1)(n²+2)`（`HakenStructureProof.php_length_twice`），并由此得严格单调 `k < n ⇒ |php k| < |php n|`（`php_length_lt`）。具体读数：`n = 8, k = 4` 时残差 45 条、原公式 297 条（`HakenStructureProof.lean` 的 `#eval`）。

16. 结构引理本身已证：`n ≥ 2` 时取 `ρ = ρS (n-1)`，`php n|ρ` 仍不可满足且子句数严格变小（`HakenStructureProof.HakenStructureLemma_holds`，用 `restriction_preserves_unsat (php_unsat n)` 与 `php_length_lt`）。

17. 反驳过一遍限制后的接线是无条件的：任何 `php n` 的反驳限制到 `k` 层后，仍是残差公式的 W 反驳、残差含 `php k`、限制后宽度至少 `k`、规模不超过原证明（`HakenInductionNew.restrict_to_k`，条件 `2 ≤ k ≤ n`）。

18. 链尾版本同样成立：在 `lvl n (n-k)` 处 `μ = k+1`、仍是残差的 W 反驳、宽至少 `k`、规模不增（`HakenInductionNew.restrict_to_final`）。文件头同时提醒方向：残差 ⊇ `php k`，所以这不是“`php k` 的反驳”，宽度下界是对残差直接证的。

19. 四个可用接口的真假判决是 3 真 1 假。

20. 限制引理（W 口径）真，且无条件：`π` 反驳 `φ` 则 `π|ρ` 反驳 `φ|ρ`（`PvsNP/ResolutionRestrictionLemma.lean`，`RestrictionLemma_W`）。

21. 限制保持不可满足真：`Unsatisfiable φ → Unsatisfiable (φ|ρ)`（`ResolutionRestrictionLemma.lean`，`RestrictionPreservesUnsat_holds`）；文件还给出加强版 `Satisfiable (φ|ρ) ↔ ∃ σ, Agrees ρ σ ∧ CNFSat φ σ`（`satisfiable_restrictCNF_iff`）。

22. 结构引理真（同第 16 条，`HakenStructureLemma_holds`）。

23. 生存估计假：`v = 3, w = 2`、子句 `[(0,true)]` 宽 1 时存活限制数 18，而界 `2²·3¹ = 12`，18 > 12（`PvsNP/HakenSurvivalProof.lean`，`hakenSurvivalEstimate_false`）。

24. 修正方向为 `w ≤ clauseWidth c`，修正版已证且给出精确值 `2^w·3^(v-w)`（`HakenSurvivalProof.HakenSurvivalEstimateCorrected`、`card_surv_gen`）；宽子句的存活数上界 `2^cw·3^(v-cw)` 随 `cw` 不增，机检为 `haken_survival_antitone`（配合 `survCount_le_cw`）。

25. 一个必须写明的脚注：若按 `ResolutionWidth.lean` 里登记的原名逐字清点，普通口径的 `RestrictionLemma` 也是假命题（`ResolutionRestrictionLemma.not_RestrictionLemma`，反例 `(x₀)∧(¬x₀)` 经 `ρ = {x₀↦真}` 变成 `[[]]`，而空公式没有普通反驳），那样会数成 2 真 2 假。

26. 本文的 3 真 1 假用的是真正被下游消费的 W 口径版本，另加已证的修正版生存估计。两个计数不矛盾，但引用时必须说清是哪一个 `RestrictionLemma`，以及生存估计指的是原陈述还是修正陈述。

## 二、三条机检死路

1. `W = k` 的阈值不可满足。`hB` 在鸽子公理上强迫 `B ≥ C(n,k)²`（`exists_wideSet_at_Wk_ge`），于是 `4·B·2^t ≤ |ι|` 化为 `4·2^t·(k+1) ≤ n+1`；在 `2 ≤ k ≤ n ≤ 4k`、`t ≥ 1` 下不可能（`PvsNP/HakenBadCountGap.lean`，`no_threshold_at_Wk`）。

2. 具体读数 `n = 8, k = 2`：`B ≥ C(8,2)² = 784`，`4·784·2 = 6272 > 2352 = |ι|`，所以 `t = 1` 都不行（`HakenBadCountGap.t1_fails_Wk_n8`）。

3. `W = k` 死法的原因是：反驳里必含某条鸽子公理（`exists_pigeonClause_mem_clausesOf`），而所有把该鸽子留在 `P` 里的结构限制都让它限制后宽度恰为 `k`（`pigeon_width_eq`、`wide_pigeon_at_k`），这样的限制有 `C(n,k)²` 个（`card_POf_hits`）。所以 `hB` 的下界不是可以调小的参数。

4. 结构族上 `μ` 一次降 `n-k`，`badSet2` 直接满员。`mu_drop_fam` 给 `μ (ρFam i) + (n-k) = μ empty`；当 `1 ≤ k` 且 `2 ≤ n-k` 时，每个 `i` 都不满足“恰降 1”，于是 `badSet2 = univ`（`badSet2_univ_of_drop_ge_two`）。

5. 同一条件下 `BadBound2` 恒假（`HakenBadCountGap.not_badBound2_fam`）。具体读数 `n = 8, k = 2`：`μ` 从 9 降到 3，一步降 6。

6. 结论不是计数没调好，而是 `(P,H)` 族天生不是“每层降 1”的族，不能直接当归纳链的载体。文件头把这条写成“降 ≥2 分支吞掉全族”，并说明旧口径 `badSet ⊆ noDropSet ∪ wideUnion` 在 B2 上失效的根源也在这里，不是计数能修的。

7. 族大小与单句坏集的比值差一个指数。比值恒等式是 `n(n+1)·M = k(k+1)·|ι|`，即 `|ι|/M = n(n+1)/(k(k+1))`（`HakenBadCountGap.ratio_identity`，`M = C(n,k)C(n-1,k-1)`）。

8. 配上 `B ≈ w·M/(k+1)` 得 `|ι|/B ≈ n(n+1)/(k·w)`；在 `w ≥ n`、`k ≈ n/4` 时这个比值只有约 4，与 iid 族的 `(3/2)^W` 差一个指数因子（`ratio_identity` 的注释，属纸面读数）。

9. `n = 8, k = 2` 的实例：`|ι| = C(9,3)·C(8,2) = 2352`、`M = C(8,2)·C(7,1) = 196`、`w = 8` 时 `B = (8·196)/3 = 522`，`4·522·2 = 4176 > 2352`（`HakenBadCountGap.t1_fails_n8`）。

10. `n = 12, k = 3` 的实例：`|ι| = C(13,4)·C(12,3) = 157300`、`M = C(12,3)·C(11,2) = 12100`、`B = 36300`，`4·36300·2 = 290400 > 157300`（`HakenBadCountGap.t1_fails_n12`）。

11. 任务卡记的 `2^t·w ≤ 9`（n=8,k=2）与 `2^t·w ≤ 13`（n=12,k=3）是同一组数的纸面改写。源文件明说一般步 `4·2^t ≤ (n+1)/k` 没有立成定理，只保留这两个机检实例。

12. 换阈值到 `W = k+1` 只救回两半。`hB` 有显式 `B = (maxClauseWidth π · M)/(k+1)`（`HakenBadCountGap.hB_succ`，条件 `1 ≤ k`），`hdrop` 在结构族上成立（`hdrop_fam`，条件 `1 ≤ k < n`）。

13. 第三项 `¬ BadBound` 恰好等价于逐限制的宽度下界 `≥ k+1`，也就是 Haken 的 G2（`HakenBadCountGap.hnotbad_iff_wide`、`badCountGapSucc_iff`）。计数给不出第三项，所以这条阈值只把缺口挪了个位置。

## 三、方向缺口

1. “窄 ⇒ 小”已证。宽不超过 `w`、结论句两两不同的证明，步数不超过 `Σ_{i≤w} C(2n,i)`（`PvsNP/HakenBWAssembly.lean`，`narrow_steps_le_of_distinct`）。这是四块零件合起来真正能给出的方向：宽上界给规模上界。

2. 逆否形式是“大 ⇒ 宽”。若一条 clause-distinct 证明的步数超过该阈值，则它必有一条宽于 `w` 的子句（`HakenBWAssembly.width_gt_of_length_gt`）。这只是 `narrow_distinct_steps_le` 的逆否，不是“宽 ⇒ 大”。

3. “小 ⇒ 窄”与“窄 ⇒ 小”不等价，仓库把不可逆性机检成定理。`no_free_converse` 证明并非所有宽度阈值都相等；`n = 2` 时 `w = 0` 与 `w = 1` 的阈值分别是 1 和 5（`HakenBWAssembly.threshold_strict`）。

4. 因此从 `p ⇒ q` 不能免费得到 `q ⇒ p`。四块零件给的是“窄且 distinct ⇒ 步数上界”，BW 指数下界要的是它的逆方向“步数小 ⇒ 存在同样大小的窄反驳”。

5. 第 4 步缺的是一条宽度下界：需要存在限制 `ρ` 使 `φ|ρ` 的最小反驳宽度至少 `w'`，才能撞上第 1 条的临界值。

6. 现有的 union bound 只数坏限制的个数上界（`HakenBWAssembly.exists_killing_restriction`、`card_bad_union_le`），不产出宽度下界。它的非空性是具体的：`v = 3, w = 2`、一条宽 2 子句时单句坏限制界是 `2²·3¹ = 12`，母空间是 `3³ = 27`，两者不等（`union_bound_nonvacuous`）；`12 < 27` 在同文件以 `example` 机检，母空间基数由 `card_restrictionsOn` 给。

7. BW 权衡 `BWSizeWidthTradeoff` 在文件里只有 `#check` 登记，没有证明（`HakenBWAssembly.lean` §6）。这条权衡要的正是缺的“宽 ⇒ 大”。

8. 另一份汇总把同一缺口写成“两侧正好差 2 倍”：若每鸽至多 `n-k` 个洞被赋值，则必有一只鸽子句宽至少 `k`（`HakenNoGo.no_narrow_below_k`）；非最后一鸽的鸽子句在整族好限制下宽度恒为 `n-1`，故 `r ≤ n-1` 时坏集二等于整族（`HakenGoodCount.bad2_all`）；宽度转移只在 `2q ≤ w` 且 `w-q < r` 时给 `w < 2r`（`HakenWidthTransfer.width_lt_two_mul`）。

9. 三条都是机检定理，合起来说明这条桥最多省一个常数因子 2，而缺口正好也是 2，没有余量。这只否定“单步限制 + union bound + 宽度转移”这一族策略，不否定 Haken 定理本身。

## 四、还站得住的结论

1. 塔的单调性无条件成立。`k ≤ n` 时 `minRefSize (php k) ≤ minRefSize (php n)`（`PvsNP/HakenMonotone.lean`，`phpSize_mono`）。证明只用了结构等式 `restrictCNF (ρS k) (php n) = php k` 与 W 口径限制引理的规模不增（`proofSizeW_restrictProofW_le`）。

2. `minRefSize` 取 `ℕ∞` 的 `sInf`，空集那支是 `⊤`，所以单调性不需要额外假设。用 `ℕ` 上的 `sInf` 会把“不可反驳”误当“规模 0”，这正是文件选 `ℕ∞` 的原因（`HakenMonotone.lean` §0 的说明）。

3. “一层钉死，整塔压住”成立，但指数不涨。`level_floors_tower` 说第 `k` 层的任何下界 `t` 对其上所有 `n ≥ k` 都成立；`php_exp_lower_bound_climbs` 说 `2^(k/20) ≤ minRefSize (php k)` 搬到 `php n` 仍是 `2^(k/20)`，不会自己变成 `2^(n/20)`（`HakenMonotone.lean`）。顶层 `2^(n/20)` 只能在 `k = n` 那层拿到，这是这条推论的真实边界。

4. 抽象下界能读回每条反驳。`w_lower_bound_of_minRefSize` 把 `t ≤ minRefSize φ` 变成“任何 W 反驳的规模都至少 `t`”；普通口径的对应物是 `ordinary_lower_bound_transfers` 与 `php_ordinary_lower_bound_of_minRefSize`（`HakenMonotone.lean`）。

5. 尾界有了不挂 `native_decide` 的版本。`perClause` 小 `W` 分支的 133 条私有公理换成内核 `decide`（`PvsNP/HakenTailClean.lean`，`perClause_small`，公理只剩 `propext` 与 `Quot.sound`）。

6. `perClause_clean`、`hB_tail_clean`、`wideCount_tail_clean`、`hB_from_fiber_tail_clean` 只依赖 `propext`、`Classical.choice`、`Quot.sound` 三条（`HakenTailClean.lean` §7 的 `#print axioms` 自检）。

7. 尾界读数：最紧实例 `W = 1, w = 2` 是 `160 ≤ 171`（`HakenTailClean.tight_reading`），最大实例 `W = 14, w = 29` 两侧约 `8.33e30` 与 `5.48e31`，边界 `W = 15, w = 31` 也成立（同文件 §6 的三个 `example`）。

8. 原件 `HakenTailBound.perClause` 仍带 133 条私有公理；`paper/AUDIT_AXIOMS_1206.md` 记录 `HakenTailBound` 与传递依赖 `HakenBipolarCount` 共 13 条定理、135 条私有公理。clean 版没有改原件，只提供可替代的干净链。

9. 宽计数的具体读数是 19。`v = cw = 3, W = 1` 时 `wideCount 3 3 1 = 1+6+12 = 19`（`PvsNP/HakenWideTail.lean`，`wideCount_three_three_one`）；旧修正版界 `2¹·3² = 18` 不够（`old_bound_short`），任何统一 `B` 至少是 19（`new_B_at_least_nineteen`）。

10. 同组读数还有 `wideCount 3 3 2 = 7`、`wideCount 4 3 1 = 57`（`HakenWideTail.wideCount_three_three_two`、`wideCount_four_three_one`）。源文件特别注明：任务卡把这条读数记作 `n = 8`，数值本身是 `v = 3` 的实例。

11. 宽计数的上界接口是 `hB_tail`：`wideCount v cw W · 20^W ≤ 3^v · 19^W`（条件 `1 ≤ W ≤ cw ≤ 2W+1`、`cw ≤ v`），有效 `B = 3^v·(19/20)^W`（`HakenWideTail.hB_tail`）。它数的是“子句里至少 `W` 个字面未定”的二项尾，不是生存估计那个事件。

12. 结构引理给出的小号公式是逐字的 `php (n-1)`，不是“包含”或“同构”（`HakenStructureProof.restrictCNF_ρS_eq_php`，`k = n-1`），这也是第 1 条单调性能够免费搬运的原因。

## 五、边界

这条线没有证明 Resolution 的 PHP 指数规模下界，`PHP.HakenLowerBound` 与 `ResolutionWidth.HakenLowerBound` 仍是未证的 `def`，也没有给出 P ≠ NP；已机检的只是限制机器、结构等式、四个接口的真假判决、若干计数上界与尾界，离 Haken 1985 的 `2^Ω(n)` 规模下界还缺一条宽度下界。
