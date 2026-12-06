# 定理台账（§SSSS1）

仓库：`projects/frontier/p-vs-np-lean`，commit 基线 `06d3f75`（本文件只新增台账，不改任何 `.lean`）。
范围：今晚批次的 19 个文件（`PvsNP/` 下）。**每一条的「文件:行号」都由 `grep -n '^theorem\|^lemma'` 实际产出，并由脚本逐条回读该行确认名字匹配**（校验脚本见 §核对方法）。

**「性质」列取值定义**

- `机检上界`：Lean 机检得到的容量/计数**上界**（"≤ 某数"）。
- `机检下界`：Lean 机检得到的**具体构造**，给出达到某数量的下界（"存在 F，模型数 = k"）。
- `机检引理`：为上面两类服务的机检辅助事实（语义正确性、求和恒等式、终止性等），本身不是容量界。
- `陈述（未证）`：只有 `def ... : Prop` 的形式陈述，仓库内**没有**对应定理。
- `外部证据（SAT）`：仓库内没有机检证明，只有仓库外的求解器/枚举旁证。

**「公理」列**：每个文件挑 1–2 个代表定理跑 `#print axioms`（临时文件写在 `/tmp/ax_<file>.lean`，未入仓库）。所有代表定理都只依赖 Lean 三条标准公理 `propext, Classical.choice, Quot.sound`（无 `sorryAx`、无自造 axiom），故记「干净」；同文件其余定理记「同文件」。

**「状态」列（2026-12-05 审计后新增）**：取值只有四种，依据 `vacuity_audit.md`（commit b1d61e1）与 `novelty_check.md`（commit 5a4e191）：

- `可背书`：前提有非退化实例，结论信息量与文字一致，可作为论文结论引用。
- `空真`：前提在非退化档造不出实例，或关键假设在证明里未被使用。
- `恒真`：结论对任意对象成立，零信息。
- `过度声明`：定理为真，但命名/文字宣称的内容超出已证范围（把已知结果当新结果、把上界写成真界、把不存在的迭代写成迭代）。

没有状态列的旧表按节首的「本节状态」统一处理；**任何条目都不删除，只标状态**。

---

## PvsNP/RestrictionBase.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `compatible_extend` | `RestrictionBase.lean:48` | 部分赋值与全赋值相容，当且仅当全赋值在每个已定变量上取值一致 | 同文件 | 机检引理 |
| `litEval_eq_true_iff` | `RestrictionBase.lean:64` | 文字求值为真 ⇔ 变量取值等于该文字要求的极性 | 同文件 | 机检引理 |
| `litEval_eq_false_iff` | `RestrictionBase.lean:68` | 文字求值为假 ⇔ 变量取值等于相反极性 | 同文件 | 机检引理 |
| `killsLit_iff` | `RestrictionBase.lean:79` | `killsLit` 为真 ⇔ 该文字的**反向**赋值已在限制里 | 同文件 | 机检引理 |
| `satLit_iff` | `RestrictionBase.lean:82` | `satLit` 为真 ⇔ 该文字的**正向**赋值已在限制里 | 同文件 | 机检引理 |
| `termEval_applyTermR` | `RestrictionBase.lean:104` | 相容赋值下，项求值 = 施加限制后再求值 | 干净 | 机检引理 |
| `applyDNF_correct` | `RestrictionBase.lean:170` | 相容赋值下，DNF 求值 = 施加限制后再求值（限制语义正确） | 干净 | 机检引理 |
| `sum_wtp` | `RestrictionBase.lean:239` | 单变量三值权重（未定/0/1）之和 = 1 | 同文件 | 机检引理 |
| `sum_wtp_ite_some` | `RestrictionBase.lean:244` | 排除某一取值的权重和 = 1 − p/2 | 同文件 | 机检引理 |
| `prod_ite_badp` | `RestrictionBase.lean:251` | 「每个坐标都避开指定值」的乘积恒等式 | 同文件 | 机检引理 |
| `total_weight_p` | `RestrictionBase.lean:262` | 部分赋值全空间的总权重 = 1 | 同文件 | 机检引理 |
| `prob_survive_p` | `RestrictionBase.lean:270` | 一个 k 文字项存活的概率 = (1 − p/2)^k | 同文件 | 机检引理 |
| `term_survives_count` | `RestrictionBase.lean:291` | 至少一个文字被杀的权重 = 1 − (1 − p/2)^k | 同文件 | 机检引理 |

## PvsNP/SwitchingStatement.lean

**本文件 0 条 theorem / lemma。** 全部是 `def ... : Prop` 形式陈述，即「switching lemma 本体」在这里只是**写下来的命题**，没有任何证明。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `SwitchingLemmaClaim` | `SwitchingStatement.lean:84` | switching lemma 的命题形式（宽度 s、深度 t 的坏事件权重界）——只有定义 | 无定理可查 | 陈述（未证） |
| `Corollary_DNF_to_depth` | `SwitchingStatement.lean:93` | 由 switching 得到的「DNF → 深度树」推论陈述——只有定义 | 无定理可查 | 陈述（未证） |
| `Corollary_iterated` | `SwitchingStatement.lean:121` | 迭代版推论陈述——只有定义 | 无定理可查 | 陈述（未证） |
| `Corollary_parity` | `SwitchingStatement.lean:139` | 奇偶函数深度下界推论陈述——只有定义 | 无定理可查 | 陈述（未证） |

## PvsNP/TreeToDnfCnf.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `lift_apply` | `TreeToDnfCnf.lean:50` | `lift` 在 `Fin n` 上就是原函数 | 同文件 | 机检引理 |
| `litEval_lift_pos` | `TreeToDnfCnf.lean:53` | 正文字在 `lift` 下求值 = 原变量取值 | 同文件 | 机检引理 |
| `litEval_lift_neg` | `TreeToDnfCnf.lean:57` | 负文字在 `lift` 下求值 = 原变量取值的否定 | 同文件 | 机检引理 |
| `any_map_cons` | `TreeToDnfCnf.lean:74` | DNF 单项前置文字的「任一」分解恒等式 | 同文件 | 机检引理 |
| `toDNF_eval` | `TreeToDnfCnf.lean:83` | 决策树转 DNF 保语义（逐点相等） | 同文件 | 机检引理 |
| `path_term` | `TreeToDnfCnf.lean:98` | 每条根到叶路径产生的项，长度 ≤ 树深度 | 同文件 | 机检引理 |
| `toDNF_width` | `TreeToDnfCnf.lean:113` | 转出的 DNF 宽度 ≤ 树深度 | 同文件 | 机检引理 |
| `tree_to_dnf` | `TreeToDnfCnf.lean:118` | 深度 ≤ t 的树 ⇒ 存在宽度 ≤ t 的等价 DNF | 干净 | 机检引理 |
| `all_map_cons` | `TreeToDnfCnf.lean:150` | CNF 单子句前置的合取分解恒等式 | 同文件 | 机检引理 |
| `toCNF_eval` | `TreeToDnfCnf.lean:159` | 决策树转 CNF 保语义 | 同文件 | 机检引理 |
| `path_clause` | `TreeToDnfCnf.lean:174` | 每条路径产生的子句，长度 ≤ 树深度 | 同文件 | 机检引理 |
| `toCNF_width` | `TreeToDnfCnf.lean:189` | 转出的 CNF 宽度 ≤ 树深度 | 同文件 | 机检引理 |
| `tree_to_cnf` | `TreeToDnfCnf.lean:193` | 深度 ≤ t 的树 ⇒ 存在宽度 ≤ t 的等价 CNF | 干净 | 机检引理 |
| `tree_to_dnf_function` | `TreeToDnfCnf.lean:202` | 函数若有深度 ≤ t 的树表示 ⇒ 有宽度 ≤ t 的 DNF | 同文件 | 机检引理 |
| `tree_to_cnf_function` | `TreeToDnfCnf.lean:210` | 函数若有深度 ≤ t 的树表示 ⇒ 有宽度 ≤ t 的 CNF | 同文件 | 机检引理 |
| `hasDepthTree_to_dnf` | `TreeToDnfCnf.lean:219` | `HasDepthTree` 前提 ⇒ 存在宽度 ≤ t 的等价 DNF | 同文件 | 机检引理 |
| `hasDepthTree_to_cnf` | `TreeToDnfCnf.lean:226` | `HasDepthTree` 前提 ⇒ 存在宽度 ≤ t 的等价 CNF | 同文件 | 机检引理 |

## PvsNP/CanonicalTreeBase.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `findMin_mem` | `CanonicalTreeBase.lean:40` | `findMin` 返回的项确实来自输入列表 | 同文件 | 机检引理 |
| `chosen_mem` | `CanonicalTreeBase.lean:55` | `chosen d` 属于 `d`（非空时） | 同文件 | 机检引理 |
| `length_filter_lt` | `CanonicalTreeBase.lean:93` | 过滤掉至少一个元素 ⇒ 长度严格减小 | 同文件 | 机检引理 |
| `dropVar_length_le` | `CanonicalTreeBase.lean:111` | 删一个变量后项长度不增 | 同文件 | 机检引理 |
| `dropVar_length_lt` | `CanonicalTreeBase.lean:114` | 项里确实含该变量 ⇒ 删后长度严格减小 | 同文件 | 机检引理 |
| `restrictTerm_some` | `CanonicalTreeBase.lean:119` | `restrictTerm` 成功时结果等于 `dropVar` | 同文件 | 机检引理 |
| `size_cons` | `CanonicalTreeBase.lean:126` | DNF `size` 的 cons 递推式 | 同文件 | 机检引理 |
| `size_append` | `CanonicalTreeBase.lean:129` | `size` 对列表拼接可加 | 同文件 | 机检引理 |
| `keepTerm_size_le` | `CanonicalTreeBase.lean:136` | 保留项操作不增大 size | 同文件 | 机检引理 |
| `keepTerm_size_lt` | `CanonicalTreeBase.lean:143` | 项含该变量 ⇒ 操作后 size 严格减小 | 同文件 | 机检引理 |
| `restrictDNF_size_le` | `CanonicalTreeBase.lean:154` | 对 DNF 做限制，size 不增（递归终止性的核心） | 同文件 | 机检引理 |
| `restrictDNF_size_lt` | `CanonicalTreeBase.lean:164` | DNF 里确实含该变量 ⇒ size 严格减小 | 同文件 | 机检引理 |
| `length_le_size` | `CanonicalTreeBase.lean:183` | 任一单项长度 ≤ 整个 DNF 的 size | 同文件 | 机检引理 |
| `dnfEval_append` | `CanonicalTreeBase.lean:192` | DNF 求值对拼接是「或」 | 同文件 | 机检引理 |
| `litEval_of_need` | `CanonicalTreeBase.lean:197` | 变量取值与文字极性一致 ⇒ 文字为真 | 同文件 | 机检引理 |
| `litEval_of_conflict` | `CanonicalTreeBase.lean:202` | 变量取值与文字极性相反 ⇒ 文字为假 | 同文件 | 机检引理 |
| `all_filter_var` | `CanonicalTreeBase.lean:210` | 删掉已定变量不改变项的合取求值 | 同文件 | 机检引理 |
| `restrictTerm_correct` | `CanonicalTreeBase.lean:228` | 限制单个项的语义正确性 | 同文件 | 机检引理 |
| `keepTerm_eval` | `CanonicalTreeBase.lean:251` | 保留项后的 DNF 求值 = 原项求值 | 同文件 | 机检引理 |
| `restrictDNF_correct` | `CanonicalTreeBase.lean:266` | 限制整个 DNF 的语义正确性 | 干净 | 机检引理 |

## PvsNP/CanonicalTree.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `dnfEval_of_any_isEmpty` | `CanonicalTree.lean:29` | DNF 含空项 ⇒ 恒真 | 同文件 | 机检引理 |
| `size_eq_zero_nil` | `CanonicalTree.lean:37` | size = 0 且无空项 ⇒ DNF 为空 | 同文件 | 机检引理 |
| `mem_restrictDNF` | `CanonicalTree.lean:49` | 限制后的子句必来自原 DNF 的某个子句 | 同文件 | 机检引理 |
| `lift_apply'` | `CanonicalTree.lean:81` | `lift` 在 `Fin (n+1)` 上就是原函数 | 同文件 | 机检引理 |
| `canonTreeAux_correct` | `CanonicalTree.lean:87` | 规范树（辅助递归）与 DNF 逐点同值 | 同文件 | 机检引理 |
| `canonTreeAux_depth` | `CanonicalTree.lean:157` | 辅助规范树深度 ≤ DNF 的 size | 同文件 | 机检引理 |
| `size_le_width_mul` | `CanonicalTree.lean:208` | 宽度 ≤ w 的 DNF：size ≤ 项数 × w | 同文件 | 机检引理 |
| `defaultFin_val` | `CanonicalTree.lean:227` | `defaultFin` 在变量合法时取原变量号 | 同文件 | 机检引理 |
| `canonTree_correct` | `CanonicalTree.lean:236` | 规范树与 DNF 逐点同值（任意 DNF 都可树化） | 干净 | 机检引理 |
| `canonTree_depth_le` | `CanonicalTree.lean:243` | 规范树深度 ≤ w × 项数（关键定量界） | 干净 | 机检引理 |

## PvsNP/SurvivalUnionBound.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `weight_sum_one` | `SurvivalUnionBound.lean:38` | 部分赋值的权重归一（和 = 1） | 同文件 | 机检引理 |
| `survivesB_iff` | `SurvivalUnionBound.lean:61` | 项存活 ⇔ 其支撑上每个坐标都没被赋成反极性 | 同文件 | 机检引理 |
| `survWeight_eq_pow` | `SurvivalUnionBound.lean:72` | 项的存活权重 = (1 − p/2)^宽度 | 同文件 | 机检引理 |
| `mem_badTerms` | `SurvivalUnionBound.lean:141` | 「坏项」= 宽度 > t 的项 | 同文件 | 机检引理 |
| `badEventB_iff` | `SurvivalUnionBound.lean:149` | 坏事件 ⇔ 存在宽度 > t 的存活项 | 同文件 | 机检引理 |
| `wtp_nonneg` | `SurvivalUnionBound.lean:166` | 0 ≤ p ≤ 1 时单点权重非负 | 同文件 | 机检引理 |
| `weight_nonneg` | `SurvivalUnionBound.lean:171` | 0 ≤ p ≤ 1 时任意部分赋值权重非负 | 同文件 | 机检引理 |
| `sum_map_nonneg` | `SurvivalUnionBound.lean:181` | 逐项非负 ⇒ 求和非负 | 同文件 | 机检引理 |
| `le_sum_map` | `SurvivalUnionBound.lean:191` | 非负项 ≤ 总和 | 同文件 | 机检引理 |
| `sum_map_le` | `SurvivalUnionBound.lean:205` | 逐项 ≤ ⇒ 求和 ≤ | 同文件 | 机检引理 |
| `sum_map_const` | `SurvivalUnionBound.lean:215` | 常数求和 = 长度 × 常数 | 同文件 | 机检引理 |
| `sum_comm_list` | `SurvivalUnionBound.lean:225` | 对赋值与对项的两个求和可交换 | 同文件 | 机检引理 |
| `badWeight_le_sum` | `SurvivalUnionBound.lean:238` | 坏事件权重 ≤ 各宽项存活权重之和（union bound 本体） | 同文件 | 机检引理 |
| `survWeight_le_pow_of_lt` | `SurvivalUnionBound.lean:265` | 宽度 > t 的项存活权重 ≤ (1 − p/2)^t | 同文件 | 机检引理 |
| `survival_prob_le` | `SurvivalUnionBound.lean:279` | 坏事件权重 ≤ |d| · (1 − p/2)^t（最终并集界） | 干净 | 机检引理 |

## PvsNP/RestrictionComp.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `compose_spec` | `RestrictionComp.lean:27` | 复合成功 ⇒ 两个限制相容且复合 = 并 | 同文件 | 机检引理 |
| `compose_none_of_not_agree` | `RestrictionComp.lean:35` | 不相容 ⇒ 复合失败 | 同文件 | 机检引理 |
| `killsLit_union` | `RestrictionComp.lean:41` | 并限制杀文字 ⇔ 任一限制杀它 | 同文件 | 机检引理 |
| `satLit_union` | `RestrictionComp.lean:46` | 并限制满足文字 ⇔ 任一限制满足它 | 同文件 | 机检引理 |
| `killsLit_eq_false_of_agree_of_sat` | `RestrictionComp.lean:52` | 若 σ 已满足该文字且 ρ 与 σ 相容，则 ρ 不杀它 | 同文件 | 机检引理 |
| `applyTermR_cons_none` | `RestrictionComp.lean:67` | 尾部已被杀 ⇒ 前置文字后仍被杀 | 同文件 | 机检引理 |
| `applyTermR_cons_some` | `RestrictionComp.lean:74` | 前置一个文字后 `applyTermR` 的三分支展开公式 | 同文件 | 机检引理 |
| `applyTermR_union` | `RestrictionComp.lean:86` | 先 σ 后 ρ 作用 = 直接用 ρ∪σ 作用（相容时） | 干净 | 机检引理 |
| `applyDNF_cons_kill` | `RestrictionComp.lean:160` | 首项被杀 ⇒ 直接丢弃继续处理其余 | 同文件 | 机检引理 |
| `applyDNF_cons_true` | `RestrictionComp.lean:168` | 首项被满足成空项 ⇒ 整个 DNF 变 `none`（恒真） | 同文件 | 机检引理 |
| `applyDNF_cons_pos` | `RestrictionComp.lean:177` | 首项变成非空项 ⇒ 挂回去继续 | 同文件 | 机检引理 |
| `applyDNF_union` | `RestrictionComp.lean:191` | DNF 版本的并限制分解 | 干净 | 机检引理 |
| `applyTermR_comp` | `RestrictionComp.lean:267` | 复合限制 = 依次施加两次 | 同文件 | 机检引理 |
| `applyDNF_comp` | `RestrictionComp.lean:273` | DNF 版本：复合限制 = 依次施加两次 | 同文件 | 机检引理 |
| `applyDNF_iter` | `RestrictionComp.lean:280` | 迭代限制 = 一次复合限制（方向为 ρ₂∘ρ₁） | 同文件 | 机检引理 |

## PvsNP/BarrierEscape.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `exists_linear_lt_two_pow` | `BarrierEscape.lean:126` | 对任意常数 c，存在 n 使 c·n < 2^n（存在性，不是对所有 n） | 同文件 | 机检引理 |
| `sparse_not_large` | `BarrierEscape.lean:148` | 只含单个函数的族不满足 `Large`（稀疏 ⇒ 不 Large） | 干净 | 机检引理 |
| `large_or_sparse` | `BarrierEscape.lean:169` | `Large P ∨ ¬ Large P`（纯排中，无信息量） | 同文件 | 机检引理 |

## PvsNP/BruteForceNonConstructive.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `scan_decides` | `BruteForceNonConstructive.lean:57` | 扫表判定器正确判定「全真」性质 | 同文件 | 机检引理 |
| `scan_runsInExp` | `BruteForceNonConstructive.lean:65` | 扫表判定器代价 2^n，确实在 `2^(O n)` 内 | 同文件 | 机检引理 |
| `brute_decides_true` | `BruteForceNonConstructive.lean:84` | 枚举全部真值表的判定器正确判定平凡性质 | 同文件 | 机检引理 |
| `brute_not_exp` | `BruteForceNonConstructive.lean:92` | 枚举 2^(2^n) 张表**不在** `2^(O n)` 内 | 干净 | 机检引理 |
| `scan_lt_brute` | `BruteForceNonConstructive.lean:110` | 每个 n 上扫表代价严格小于枚举代价 | 同文件 | 机检引理 |
| `constructive_trivial` | `BruteForceNonConstructive.lean:118` | 有限层上任何性质都存在判定器（构造性恒真） | 同文件 | 机检引理 |
| `nonconstructive_iff_relaxingDetector` | `BruteForceNonConstructive.lean:125` | 「非构造」⇔ `EscapeByRelaxingDetector` | 同文件 | 机检引理 |
| `nonconstructive_is_time_only` | `BruteForceNonConstructive.lean:138` | 判定器总存在；非构造性恰好等价于「所有判定器都超 2^(O n)」 | 干净 | 机检引理 |

## PvsNP/Width3Capacity5Eq.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `capacity_le_eight` | `Width3Capacity5Eq.lean:29` | n=5：含于奇数集且 3-可定义 ⇒ \|A\| ≤ 8 | 干净 | 机检上界 |
| `maxCapacity3_5_le` | `Width3Capacity5Eq.lean:147` | n=5：宽度 3 CNF 解集为奇数集子集 ⇒ 模型数 ≤ 8 | 同文件 | 机检上界 |
| `maxCapacity3_5_eq` | `Width3Capacity5Eq.lean:157` | n=5：上界 ≤ 8 且存在达到 8 的例子（上下界合一） | 干净 | 机检上界（含下界） |
| `degenerate_n5_sharp` | `Width3Capacity5Eq.lean:167` | n=5 退化情形：奇数集 16 个、16/8 = 2 | 同文件 | 机检引理 |

## PvsNP/Width3Capacity6.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_OddSet6` | `Width3Capacity6.lean:28` | 属于奇数集 ⇔ 编号 < 64 且重数为奇 | 同文件 | 机检引理 |
| `mem_EvenSet6` | `Width3Capacity6.lean:30` | 属于偶数集 ⇔ 编号 < 64 且重数为偶 | 同文件 | 机检引理 |
| `OddSet6_card` | `Width3Capacity6.lean:32` | 6 位奇数集恰有 32 个元素 | 同文件 | 机检引理 |
| `EvenSet6_card` | `Width3Capacity6.lean:33` | 6 位偶数集恰有 32 个元素 | 同文件 | 机检引理 |
| `xor_cancel` | `Width3Capacity6.lean:40` | 同一位置翻转两次回到原值 | 同文件 | 机检引理 |
| `bit_flip_ne` | `Width3Capacity6.lean:43` | 翻转第 i 位不影响第 j 位（j ≠ i） | 同文件 | 机检引理 |
| `mem_Subcubes6` | `Width3Capacity6.lean:63` | 子立方体集合 = 6 位中取 ≤ 3 个坐标 | 同文件 | 机检引理 |
| `nb_le_of_definable` | `Width3Capacity6.lean:75` | 可定义 ⇒ 每个偶数点被 ≤ 3 个子立方体「避开式」覆盖 | 同文件 | 机检引理 |
| `image_flip_Even` | `Width3Capacity6.lean:101` | 翻转任一位把偶数集映满奇数集 | 同文件 | 机检引理 |
| `nb_eq_sum_ite` | `Width3Capacity6.lean:104` | 邻域计数 = 各位翻转后落入 A 的指示和 | 同文件 | 机检引理 |
| `sum_indicator` | `Width3Capacity6.lean:110` | 对偶数点求和，翻转第 i 位后落 A 的个数 = \|A\| | 同文件 | 机检引理 |
| `sum_nb6` | `Width3Capacity6.lean:132` | 偶数点上邻域计数总和 = 6·\|A\| | 同文件 | 机检引理 |
| `cap6_le` | `Width3Capacity6.lean:148` | n=6：3-可定义 ⇒ \|A\| ≤ 16 | 干净 | 机检上界 |
| `definable_of_term` | `Width3Capacity6.lean:181` | 宽度 ≤ 3 的 CNF 的解集是 3-可定义的 | 同文件 | 机检引理 |
| `maxCapacity3_6_le` | `Width3Capacity6.lean:206` | n=6：宽度 3 CNF 的奇数模型数 ≤ 16 | 同文件 | 机检上界 |
| `degenerate_n6` | `Width3Capacity6.lean:216` | n=6 退化情形：奇数集 32 个、32/16 = 2 | 同文件 | 机检引理 |

## PvsNP/Width3Capacity7Face.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_EH` | `Width3Capacity7Face.lean:45` | 偶数半区成员判定 | 同文件 | 机检引理 |
| `mem_OH` | `Width3Capacity7Face.lean:48` | 奇数半区成员判定 | 同文件 | 机检引理 |
| `bit_lt_two` | `Width3Capacity7Face.lean:51` | 任一位取值只能是 0 或 1 | 同文件 | 机检引理 |
| `EH00_card` | `Width3Capacity7Face.lean:56` | 第 0 位为 0 的偶数点恰 32 个 | 同文件 | 机检引理 |
| `EH01_card` | `Width3Capacity7Face.lean:57` | 第 0 位为 1 的偶数点恰 32 个 | 同文件 | 机检引理 |
| `img_EH00_flip_self` | `Width3Capacity7Face.lean:60` | 翻第 0 位把 EH00 映到 OH01（暴力 `decide`） | 同文件 | 机检引理 |
| `img_EH00_flip_other` | `Width3Capacity7Face.lean:63` | 翻其他位把 EH00 映到 OH00 | 同文件 | 机检引理 |
| `img_EH01_flip_self` | `Width3Capacity7Face.lean:68` | 翻第 0 位把 EH01 映到 OH00 | 同文件 | 机检引理 |
| `img_EH01_flip_other` | `Width3Capacity7Face.lean:71` | 翻其他位把 EH01 映到 OH01 | 同文件 | 机检引理 |
| `oh_sum` | `Width3Capacity7Face.lean:78` | 半区上 A 的指示和 = 相应过滤后的基数 | 同文件 | 机检引理 |
| `inner_sum0` | `Width3Capacity7Face.lean:93` | EH00 上按位翻转求和的两分支公式 | 同文件 | 机检引理 |
| `inner_sum1` | `Width3Capacity7Face.lean:110` | EH01 上按位翻转求和的两分支公式 | 同文件 | 机检引理 |
| `sum_half0` | `Width3Capacity7Face.lean:129` | EH00 上邻域计数和 = 6a₀ + a₁ | 同文件 | 机检引理 |
| `sum_half1` | `Width3Capacity7Face.lean:154` | EH01 上邻域计数和 = 6a₁ + a₀ | 同文件 | 机检引理 |
| `cap7_le_26` | `Width3Capacity7Face.lean:180` | n=7：3-可定义 ⇒ \|A\| ≤ 26 | 干净 | 机检上界 |
| `maxCapacity3_7_le_26` | `Width3Capacity7Face.lean:220` | n=7：宽度 3 CNF 的奇数模型数 ≤ 26 | 同文件 | 机检上界 |
| `maxCapacity3_7_bounds_26` | `Width3Capacity7Face.lean:229` | n=7：≤ 26，且存在 24 个模型的例子（上下界合一） | 同文件 | 机检上界（含下界） |

## PvsNP/Width3Capacity7Witness.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `witness_models7` | `Width3Capacity7Witness.lean:36` | 显式 24 条子句的模型集恰为列出的 24 个点 | 同文件 | 机检下界 |
| `witness_odd7` | `Width3Capacity7Witness.lean:42` | 这 24 个点全部是奇数重数 | 同文件 | 机检引理 |
| `maxCapacity3_7_ge` | `Width3Capacity7Witness.lean:48` | 存在宽度 3、变量 < 7 的 CNF，恰有 24 个奇数模型 | 干净 | 机检下界 |
| `maxCapacity3_7_bounds` | `Width3Capacity7Witness.lean:60` | 旧版弱界：≤ 27，且 24 可达（注意上界是 27 不是 26） | 同文件 | 机检上界（含下界） |

## PvsNP/Width3Capacity8Face.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_EH` | `Width3Capacity8Face.lean:54` | 偶数半区成员判定 | 同文件 | 机检引理 |
| `mem_OH` | `Width3Capacity8Face.lean:57` | 奇数半区成员判定 | 同文件 | 机检引理 |
| `EH00_card` | `Width3Capacity8Face.lean:63` | 第 0 位为 0 的偶数点恰 64 个 | 同文件 | 机检引理 |
| `EH01_card` | `Width3Capacity8Face.lean:64` | 第 0 位为 1 的偶数点恰 64 个 | 同文件 | 机检引理 |
| `img_EH00_flip_self` | `Width3Capacity8Face.lean:67` | 翻第 0 位把 EH00 映到 OH01 | 同文件 | 机检引理 |
| `img_EH00_flip_other` | `Width3Capacity8Face.lean:70` | 翻其他位把 EH00 映到 OH00 | 同文件 | 机检引理 |
| `img_EH01_flip_self` | `Width3Capacity8Face.lean:75` | 翻第 0 位把 EH01 映到 OH00 | 同文件 | 机检引理 |
| `img_EH01_flip_other` | `Width3Capacity8Face.lean:78` | 翻其他位把 EH01 映到 OH01 | 同文件 | 机检引理 |
| `oh_sum` | `Width3Capacity8Face.lean:85` | 半区上 A 的指示和 = 过滤后基数 | 同文件 | 机检引理 |
| `flipN_inj_on` | `Width3Capacity8Face.lean:100` | 固定一位翻转在集合上是单射 | 同文件 | 机检引理 |
| `inner_sum0` | `Width3Capacity8Face.lean:108` | EH00 上按位翻转求和的两分支公式 | 同文件 | 机检引理 |
| `inner_sum1` | `Width3Capacity8Face.lean:122` | EH01 上按位翻转求和的两分支公式 | 同文件 | 机检引理 |
| `nbN_eq_sum_ite` | `Width3Capacity8Face.lean:138` | 邻域计数 = 各位翻转后落 A 的指示和 | 同文件 | 机检引理 |
| `sum_half0` | `Width3Capacity8Face.lean:144` | EH00 上邻域计数和 = 7a₀ + a₁ | 同文件 | 机检引理 |
| `sum_half1` | `Width3Capacity8Face.lean:169` | EH01 上邻域计数和 = 7a₁ + a₀ | 同文件 | 机检引理 |
| `cap8_le_48` | `Width3Capacity8Face.lean:195` | n=8：3-可定义 ⇒ \|A\| ≤ 48（计数/面拆分方法界；机检上界 47 见 `cap8_le_47`，真值只知在 [36,47]） | 干净 | 机检上界（方法） |
| `face_system_max` | `Width3Capacity8Face.lean:247` | 线性系统 7a+b ≤ 192、a+7b ≤ 192 ⇒ a+b ≤ 48（`omega`） | 同文件 | 机检引理 |
| `face_system_sharp` | `Width3Capacity8Face.lean:251` | 该线性系统的界 48 是紧的（存在 a+b = 48） | 同文件 | 机检引理 |
| `face_split_no_strict` | `Width3Capacity8Face.lean:255` | 证伪「所有解都 ≤ 47」，即 48 不可再改进 | 同文件 | 机检引理 |

## PvsNP/Width3Capacity8Witness.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `witness8_models` | `Width3Capacity8Witness.lean:73` | 显式 CNF 的模型集恰为 `A8` | 同文件 | 机检下界 |
| `A8_odd` | `Width3Capacity8Witness.lean:77` | `A8` 每点都是奇数重数 | 同文件 | 机检引理 |
| `A8_card` | `Width3Capacity8Witness.lean:80` | `A8` 有 36 个元素 | 同文件 | 机检下界 |
| `witness8_card` | `Width3Capacity8Witness.lean:84` | 该 CNF 恰有 36 个模型 | 同文件 | 机检下界 |
| `witness8_odd` | `Width3Capacity8Witness.lean:88` | 该 CNF 的模型（< 256）全为奇数重数 | 同文件 | 机检引理 |
| `witness8_width` | `Width3Capacity8Witness.lean:97` | 每条子句宽度 ≤ 3 | 同文件 | 机检引理 |
| `witness8_var` | `Width3Capacity8Witness.lean:100` | 所有文字变量 < 8 | 同文件 | 机检引理 |
| `maxCapacity3_8_ge` | `Width3Capacity8Witness.lean:106` | 存在宽度 3、变量 < 8 的 CNF，恰有 36 个奇数模型 | 干净 | 机检下界 |

## PvsNP/Width3Capacity9Face.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_EH` | `Width3Capacity9Face.lean:54` | 偶数半区成员判定 | 同文件 | 机检引理 |
| `mem_OH` | `Width3Capacity9Face.lean:58` | 奇数半区成员判定 | 同文件 | 机检引理 |
| `EH00_card` | `Width3Capacity9Face.lean:64` | 第 0 位为 0 的偶数点恰 128 个 | 同文件 | 机检引理 |
| `EH01_card` | `Width3Capacity9Face.lean:65` | 第 0 位为 1 的偶数点恰 128 个 | 同文件 | 机检引理 |
| `img_EH00_flip_self` | `Width3Capacity9Face.lean:68` | 翻第 0 位把 EH00 映到 OH01 | 同文件 | 机检引理 |
| `img_EH00_flip_other` | `Width3Capacity9Face.lean:71` | 翻其他位把 EH00 映到 OH00 | 同文件 | 机检引理 |
| `img_EH01_flip_self` | `Width3Capacity9Face.lean:76` | 翻第 0 位把 EH01 映到 OH00 | 同文件 | 机检引理 |
| `img_EH01_flip_other` | `Width3Capacity9Face.lean:79` | 翻其他位把 EH01 映到 OH01 | 同文件 | 机检引理 |
| `oh_sum` | `Width3Capacity9Face.lean:86` | 半区上 A 的指示和 = 过滤后基数 | 同文件 | 机检引理 |
| `flipN_inj_on` | `Width3Capacity9Face.lean:101` | 固定一位翻转在集合上是单射 | 同文件 | 机检引理 |
| `inner_sum0` | `Width3Capacity9Face.lean:109` | EH00 上按位翻转求和的两分支公式 | 同文件 | 机检引理 |
| `inner_sum1` | `Width3Capacity9Face.lean:123` | EH01 上按位翻转求和的两分支公式 | 同文件 | 机检引理 |
| `nbN_eq_sum_ite` | `Width3Capacity9Face.lean:139` | 邻域计数 = 各位翻转后落 A 的指示和 | 同文件 | 机检引理 |
| `sum_half0` | `Width3Capacity9Face.lean:145` | EH00 上邻域计数和 = 8a₀ + a₁ | 同文件 | 机检引理 |
| `sum_half1` | `Width3Capacity9Face.lean:170` | EH01 上邻域计数和 = 8a₁ + a₀ | 同文件 | 机检引理 |
| `cap9_le_84` | `Width3Capacity9Face.lean:196` | n=9：3-可定义 ⇒ \|A\| ≤ 84 | 干净 | 机检上界 |
| `pigeonhole9` | `Width3Capacity9Face.lean:248` | n=9：鸽笼直接给出 9·\|A\| ≤ 768，即 \|A\| ≤ 85 | 同文件 | 机检上界 |
| `face_beats_pigeonhole` | `Width3Capacity9Face.lean:254` | 84 < 85：面方法确实比鸽笼强 1 | 同文件 | 机检引理 |
| `face_system_max` | `Width3Capacity9Face.lean:257` | 线性系统 8a+b ≤ 384、a+8b ≤ 384 ⇒ a+b ≤ 84 | 同文件 | 机检引理 |
| `face_system_sharp` | `Width3Capacity9Face.lean:261` | 界 84 是紧的 | 同文件 | 机检引理 |
| `face_split_no_83` | `Width3Capacity9Face.lean:266` | 证伪「所有解都 ≤ 83」 | 同文件 | 机检引理 |
| `face_system_excludes_85` | `Width3Capacity9Face.lean:273` | 该线性系统解不出 a+b = 85 | 同文件 | 机检引理 |

## PvsNP/Width3Capacity9Witness.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `witness9_models` | `Width3Capacity9Witness.lean:75` | 显式 CNF 的模型集恰为 `A9` | 同文件 | 机检下界 |
| `A9_card` | `Width3Capacity9Witness.lean:78` | `A9` 有 64 个元素 | 同文件 | 机检下界 |
| `A9_odd` | `Width3Capacity9Witness.lean:82` | `A9` 每点重数为奇 | 同文件 | 机检引理 |
| `witness9_card` | `Width3Capacity9Witness.lean:86` | 该 CNF 恰有 64 个模型 | 同文件 | 机检下界 |
| `witness9_odd` | `Width3Capacity9Witness.lean:90` | 该 CNF 的模型（< 512）全为奇数重数 | 同文件 | 机检引理 |
| `A9_subset_OddSetN` | `Width3Capacity9Witness.lean:100` | `A9` 含于 9 位奇数集 | 同文件 | 机检引理 |
| `OddSetN_9_card` | `Width3Capacity9Witness.lean:103` | 9 位奇数集恰有 256 个元素 | 同文件 | 机检引理 |
| `witness9_width` | `Width3Capacity9Witness.lean:108` | 每条子句宽度 ≤ 3 | 同文件 | 机检引理 |
| `witness9_var` | `Width3Capacity9Witness.lean:111` | 所有文字变量 < 9 | 同文件 | 机检引理 |
| `maxCapacity3_9_ge` | `Width3Capacity9Witness.lean:117` | 存在宽度 3、变量 < 9 的 CNF，恰有 64 个奇数模型 | 干净 | 机检下界 |

## PvsNP/EvenCovered.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `even_covered_of_definable` | `EvenCovered.lean:39` | n=4：可定义 ⇒ 所有偶数点被覆盖 | 同文件 | 机检引理 |
| `even_covered_of_definable_n5` | `EvenCovered.lean:53` | n=5 版本 | 同文件 | 机检引理 |
| `even_covered_of_definable_n6` | `EvenCovered.lean:67` | n=6 版本 | 同文件 | 机检引理 |
| `even_covered_of_definable_n7` | `EvenCovered.lean:81` | n=7 版本 | 同文件 | 机检引理 |
| `mem_OddSetN` | `EvenCovered.lean:106` | 属于 n 位奇数集 ⇔ 编号 < 2^n 且重数为奇 | 同文件 | 机检引理 |
| `even_covered_of_definableN` | `EvenCovered.lean:134` | 任意 n 的版本（可定义 ⇒ 偶数点全覆盖） | 干净 | 机检引理 |
| `subcubesN_four` | `EvenCovered.lean:146` | n=4 的子立方体定义与旧文件定义相同 | 同文件 | 机检引理 |
| `coveredN_four` | `EvenCovered.lean:148` | n=4 覆盖谓词与旧定义等价 | 同文件 | 机检引理 |
| `definable3N_four` | `EvenCovered.lean:151` | n=4 可定义谓词与旧定义等价 | 同文件 | 机检引理 |
| `witness_n5` | `EvenCovered.lean:157` | 8 点显式集合含于奇数集且 3-可定义 | 同文件 | 机检下界 |
| `witness_n5_even_covered` | `EvenCovered.lean:163` | 该集合覆盖全部偶数点 | 同文件 | 机检引理 |
| `witness_n5_even_card` | `EvenCovered.lean:169` | n=5 偶数点共 16 个 | 同文件 | 机检引理 |

## PvsNP/PigeonholeN.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `flipN_flipN` | `PigeonholeN.lean:29` | 同一位翻转两次还原 | 同文件 | 机检引理 |
| `bitN_flip_ne` | `PigeonholeN.lean:34` | 翻第 i 位不影响第 j 位 | 同文件 | 机检引理 |
| `bitN_flip_same` | `PigeonholeN.lean:49` | 翻第 i 位使该位取反 | 同文件 | 机检引理 |
| `bitN_le_one` | `PigeonholeN.lean:61` | 单一位 ≤ 1 | 同文件 | 机检引理 |
| `weightN_flip_add` | `PigeonholeN.lean:67` | 翻一位后重数变化公式（+1−2b） | 同文件 | 机检引理 |
| `weightN_flip_parity` | `PigeonholeN.lean:85` | 翻一位使奇偶性翻转 | 同文件 | 机检引理 |
| `flipN_lt_pow` | `PigeonholeN.lean:93` | 翻转保持编号 < 2^n | 同文件 | 机检引理 |
| `mem_EvenSetN` | `PigeonholeN.lean:104` | 偶数集成员判定 | 同文件 | 机检引理 |
| `evenSetN_add_oddSetN` | `PigeonholeN.lean:109` | 偶数集与奇数集基数之和 = 2^n | 同文件 | 机检引理 |
| `evenSetN_card_eq_oddSetN` | `PigeonholeN.lean:131` | n ≥ 1 时两集等大（翻一位给出双射） | 同文件 | 机检引理 |
| `evenSetN_card` | `PigeonholeN.lean:148` | n ≥ 1 时偶数集基数 = 2^(n−1) | 同文件 | 机检引理 |
| `nbN_le_three` | `PigeonholeN.lean:165` | 覆盖 ⇒ 每个非 A 点邻域计数 ≤ 3 | 同文件 | 机检引理 |
| `sum_nbN` | `PigeonholeN.lean:193` | 邻域计数和 = 翻转对落入 A 的个数 | 同文件 | 机检引理 |
| `n_mul_card_le_sum` | `PigeonholeN.lean:214` | n·\|A\| ≤ 邻域计数和（单射上界） | 同文件 | 机检引理 |
| `sum_le_n_mul_card` | `PigeonholeN.lean:239` | 邻域计数和 ≤ n·\|A\| | 同文件 | 机检引理 |
| `n_mul_card_eq_sum` | `PigeonholeN.lean:260` | 两者相等：和恰好 = n·\|A\| | 同文件 | 机检引理 |
| `card_le_of_definableN` | `PigeonholeN.lean:269` | 可定义 ⇒ n·\|A\| ≤ 3·2^(n−1) | 同文件 | 机检上界 |
| `card_le_div_of_definableN` | `PigeonholeN.lean:291` | 可定义 ⇒ \|A\| ≤ 3·2^(n−1)/n（鸽笼最终式） | 干净 | 机检上界 |
| `bound_at_four` | `PigeonholeN.lean:300` | 该式在 n=4 取 6 | 同文件 | 机检引理 |
| `bound_at_five` | `PigeonholeN.lean:301` | 该式在 n=5 取 9 | 同文件 | 机检引理 |
| `bound_at_six` | `PigeonholeN.lean:302` | 该式在 n=6 取 16 | 同文件 | 机检引理 |
| `bound_at_seven` | `PigeonholeN.lean:303` | 该式在 n=7 取 27 | 同文件 | 机检引理 |
| `oddSetN_four` | `PigeonholeN.lean:307` | n=4 奇数集与旧定义相同 | 同文件 | 机检引理 |
| `witness_n4_bound` | `PigeonholeN.lean:311` | n=4 具体见证满足鸽笼界 | 同文件 | 机检引理 |

---

## 2026-12-05 追加批次（8 个文件，117 条）

本批同样只新增台账，不改 `.lean`。行号由 `grep -n '^theorem \|^lemma '` 逐条产出。**本轮为纯文档同步，机器上有其它编译线在跑，故未重跑 `#print axioms`**，公理列一律记「未跑（纯文档轮）」。

## PvsNP/Width3Capacity8Face47.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `bitN_zero` | `Width3Capacity8Face47.lean:37` | 0 的每一位都是 0 | 未跑（纯文档轮） | 机检引理 |
| `flipN_zero` | `Width3Capacity8Face47.lean:40` | 全 0 串翻第 i 位得到 $2^i$ | 未跑（纯文档轮） | 机检引理 |
| `bitN_two_pow` | `Width3Capacity8Face47.lean:43` | $2^i$ 的二进制只在第 i 位为 1 | 未跑（纯文档轮） | 机检引理 |
| `flipN_comm` | `Width3Capacity8Face47.lean:53` | 两次翻位可交换 | 未跑（纯文档轮） | 机检引理 |
| `subcubesN_mem` | `Width3Capacity8Face47.lean:57` | 子立方成员判定与位数取值一致 | 未跑（纯文档轮） | 机检引理 |
| `zeroOn_zero` | `Width3Capacity8Face47.lean:68` | 全 0 点在任意坐标集上取 0 | 未跑（纯文档轮） | 机检引理 |
| `nb_eq_three` | `Width3Capacity8Face47.lean:72` | n=8 时每点邻域计数恰为 3 | 未跑（纯文档轮） | 机检引理 |
| `face_forced` | `Width3Capacity8Face47.lean:99` | 若 $\lvert A\rvert = 48$，则存在 3 元坐标集 T 使 A 被强制为 S_T 的形状 | 未跑（纯文档轮） | 机检引理 |
| `cap8_le_47` | `Width3Capacity8Face47.lean:157` | n=8 容量上界从 48 收紧到 47（由 48 时的强制形状导出矛盾） | 未跑（纯文档轮） | 机检上界 |

## PvsNP/Width3Capacity8Face47Card.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `zeroOn_insert` | `Width3Capacity8Face47Card.lean:30` | 全 0 条件在插入坐标后仍成立 | 未跑（纯文档轮） | 机检引理 |
| `flipN_inj` | `Width3Capacity8Face47Card.lean:41` | 固定翻同一坐标时翻位是单射 | 未跑（纯文档轮） | 机检引理 |
| `faceEven_empty` | `Width3Capacity8Face47Card.lean:51` | 空坐标集的偶点面就是全部偶点集（128 个） | 未跑（纯文档轮） | 机检引理 |
| `halve` | `Width3Capacity8Face47Card.lean:60` | 每加一个坐标，偶点面基数减半 | 未跑（纯文档轮） | 机检引理 |
| `faceEven_card_three` | `Width3Capacity8Face47Card.lean:132` | 3 元坐标集上的偶点面恰 16 个点 | 未跑（纯文档轮） | 机检引理 |
| `Sset_card` | `Width3Capacity8Face47Card.lean:182` | 由 16 个面点各翻 T 内一位，所得集合基数恰 48 | 未跑（纯文档轮） | 机检引理 |
| `exists_Sset_eq` | `Width3Capacity8Face47Card.lean:208` | 若 $\lvert A\rvert = 48$，则 A 恰等于某个 $S_T$ | 未跑（纯文档轮） | 机检引理 |

## PvsNP/Width3Capacity12Face.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_EH` | `Width3Capacity12Face.lean:51` | 偶点半区成员判定 | 未跑（纯文档轮） | 机检引理 |
| `mem_OH` | `Width3Capacity12Face.lean:55` | 奇点半区成员判定 | 未跑（纯文档轮） | 机检引理 |
| `EH00_card` | `Width3Capacity12Face.lean:61` | n=12 的偶点半区基数 1024 | 未跑（纯文档轮） | 机检引理 |
| `EH01_card` | `Width3Capacity12Face.lean:62` | 另一半偶点半区基数 1024 | 未跑（纯文档轮） | 机检引理 |
| `flip_mem_EH` | `Width3Capacity12Face.lean:65` | 半区内翻一位仍落在对侧半区 | 未跑（纯文档轮） | 机检引理 |
| `flip_mem_OH` | `Width3Capacity12Face.lean:77` | 奇点半区翻一位的对偶事实 | 未跑（纯文档轮） | 机检引理 |
| `image_EH` | `Width3Capacity12Face.lean:89` | 翻位像集与另一侧的基数关系 | 未跑（纯文档轮） | 机检引理 |
| `oh_sum` | `Width3Capacity12Face.lean:111` | 奇点半区上的邻域计数和公式 | 未跑（纯文档轮） | 机检引理 |
| `flipN_inj_on` | `Width3Capacity12Face.lean:126` | 给定坐标集上的翻位限制为单射 | 未跑（纯文档轮） | 机检引理 |
| `inner_sum0` | `Width3Capacity12Face.lean:134` | 内层按 bit 求和的 c=0 情形 | 未跑（纯文档轮） | 机检引理 |
| `inner_sum1` | `Width3Capacity12Face.lean:151` | 内层按 bit 求和的 c=1 情形 | 未跑（纯文档轮） | 机检引理 |
| `nbN_eq_sum_ite` | `Width3Capacity12Face.lean:170` | 邻域计数写成逐位指示函数之和 | 未跑（纯文档轮） | 机检引理 |
| `sum_half0` | `Width3Capacity12Face.lean:176` | n=12 的 c=0 劈半恒等式：$\sum_{EH0} nbN = 11a + b$ | 未跑（纯文档轮） | 机检引理 |
| `sum_half1` | `Width3Capacity12Face.lean:201` | n=12 的 c=1 劈半恒等式：$\sum_{EH1} nbN = 11b + a$ | 未跑（纯文档轮） | 机检引理 |
| `cap12_le_512` | `Width3Capacity12Face.lean:227` | n=12 容量上界 512 | 未跑（纯文档轮） | 机检上界 |
| `pigeonhole12` | `Width3Capacity12Face.lean:279` | n=12 鸽笼式 $12\lvert A\rvert \le 6144$ | 未跑（纯文档轮） | 机检上界 |
| `face_system_max` | `Width3Capacity12Face.lean:285` | 两条半区不等式相加推出 $a+b \le 512$ | 未跑（纯文档轮） | 机检引理 |
| `face_system_sharp` | `Width3Capacity12Face.lean:289` | (256,256) 使两条不等式同时取等，512 处无整性松弛 | 未跑（纯文档轮） | 机检引理 |
| `face_split_no_strict` | `Width3Capacity12Face.lean:293` | 负结果：仅凭这两条不等式推不出 $\le 511$ | 未跑（纯文档轮） | 机检引理 |

## PvsNP/Width3Capacity13Face.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_EH` | `Width3Capacity13Face.lean:50` | n=13 偶点半区成员判定 | 未跑（纯文档轮） | 机检引理 |
| `mem_OH` | `Width3Capacity13Face.lean:54` | 奇点半区成员判定 | 未跑（纯文档轮） | 机检引理 |
| `EH00_card` | `Width3Capacity13Face.lean:60` | 半区基数 2048 | 未跑（纯文档轮） | 机检引理 |
| `EH01_card` | `Width3Capacity13Face.lean:61` | 另一半区基数 2048 | 未跑（纯文档轮） | 机检引理 |
| `flip_mem_EH` | `Width3Capacity13Face.lean:64` | 半区翻位落在对侧 | 未跑（纯文档轮） | 机检引理 |
| `flip_mem_OH` | `Width3Capacity13Face.lean:76` | 奇点侧对偶事实 | 未跑（纯文档轮） | 机检引理 |
| `image_EH` | `Width3Capacity13Face.lean:88` | 翻位像集与对侧基数关系 | 未跑（纯文档轮） | 机检引理 |
| `oh_sum` | `Width3Capacity13Face.lean:110` | 奇点半区邻域计数和公式 | 未跑（纯文档轮） | 机检引理 |
| `flipN_inj_on` | `Width3Capacity13Face.lean:125` | 限制翻位为单射 | 未跑（纯文档轮） | 机检引理 |
| `inner_sum0` | `Width3Capacity13Face.lean:133` | 内层求和 c=0 | 未跑（纯文档轮） | 机检引理 |
| `inner_sum1` | `Width3Capacity13Face.lean:150` | 内层求和 c=1 | 未跑（纯文档轮） | 机检引理 |
| `nbN_eq_sum_ite` | `Width3Capacity13Face.lean:169` | 邻域计数写成逐位指示函数之和 | 未跑（纯文档轮） | 机检引理 |
| `sum_half0` | `Width3Capacity13Face.lean:175` | n=13 的 c=0 劈半恒等式 $12a+b$ | 未跑（纯文档轮） | 机检引理 |
| `sum_half1` | `Width3Capacity13Face.lean:200` | n=13 的 c=1 劈半恒等式 $12b+a$ | 未跑（纯文档轮） | 机检引理 |
| `cap13_le_944` | `Width3Capacity13Face.lean:226` | n=13 容量上界 944 | 未跑（纯文档轮） | 机检上界 |
| `pigeonhole13` | `Width3Capacity13Face.lean:278` | n=13 鸽笼式 $13\lvert A\rvert \le 12288$ | 未跑（纯文档轮） | 机检上界 |
| `face_beats_pigeonhole` | `Width3Capacity13Face.lean:284` | 944 比鸽笼的 945 少 1，n=13 这一档面拆分严格优于鸽笼 | 未跑（纯文档轮） | 机检引理 |
| `face_system_max` | `Width3Capacity13Face.lean:287` | 解两条半区不等式得 $a+b \le 944$ | 未跑（纯文档轮） | 机检引理 |
| `face_system_sharp` | `Width3Capacity13Face.lean:291` | (472,472) 使两式取等 | 未跑（纯文档轮） | 机检引理 |
| `face_split_no_943` | `Width3Capacity13Face.lean:295` | 负结果：这两条不等式推不出 $\le 943$ | 未跑（纯文档轮） | 机检引理 |
| `face_system_excludes_945` | `Width3Capacity13Face.lean:302` | 945 不满足两式，故 944 是这对不等式的最优值 | 未跑（纯文档轮） | 机检引理 |

## PvsNP/Width3Capacity12Witness.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `witness12_models` | `Width3Capacity12Witness.lean:106` | 显式 clause 清单的模型集恰为列出的 A12（4096 点逐一 decide） | 未跑（纯文档轮） | 机检下界 |
| `witness12_card` | `Width3Capacity12Witness.lean:109` | A12 基数 = 198 | 未跑（纯文档轮） | 机检下界 |
| `witness12_odd_aux` | `Width3Capacity12Witness.lean:113` | A12 每点重量为奇数 | 未跑（纯文档轮） | 机检引理 |
| `witness12_odd` | `Width3Capacity12Witness.lean:117` | 4096 点内的模型全为奇重量 | 未跑（纯文档轮） | 机检引理 |
| `A12_subset_OddSetN` | `Width3Capacity12Witness.lean:127` | A12 含于奇点集 | 未跑（纯文档轮） | 机检引理 |
| `witness12_width` | `Width3Capacity12Witness.lean:132` | 每条 clause 宽至多 3 | 未跑（纯文档轮） | 机检引理 |
| `witness12_var` | `Width3Capacity12Witness.lean:135` | 每个文字的坐标小于 12 | 未跑（纯文档轮） | 机检引理 |
| `maxCapacity3_12_ge` | `Width3Capacity12Witness.lean:142` | n=12 容量下界 198（显式见证打包） | 未跑（纯文档轮） | 机检下界 |

## PvsNP/PigeonholeHalf.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `mem_EH` | `PigeonholeHalf.lean:33` | 一般 n 的偶点半区成员判定 | 未跑（纯文档轮） | 机检引理 |
| `bitN_zero_le_one` | `PigeonholeHalf.lean:48` | 每一位取值至多 1 | 未跑（纯文档轮） | 机检引理 |
| `nbN_eq_sum` | `PigeonholeHalf.lean:55` | 邻域计数等于逐位指示函数之和 | 未跑（纯文档轮） | 机检引理 |
| `sum_ite_mem_card` | `PigeonholeHalf.lean:61` | 指示函数求和等于满足谓词的元素个数 | 未跑（纯文档轮） | 机检引理 |
| `card_T_zero` | `PigeonholeHalf.lean:72` | 第 0 位上的计数集基数 = 对侧计数 | 未跑（纯文档轮） | 机检引理 |
| `card_T_ne` | `PigeonholeHalf.lean:102` | 第 i 位（$i \ne 0$）上的计数集基数 = 同侧计数 | 未跑（纯文档轮） | 机检引理 |
| `inner_zero` | `PigeonholeHalf.lean:133` | 内层求和在第 0 位的恒等式 | 未跑（纯文档轮） | 机检引理 |
| `inner_ne` | `PigeonholeHalf.lean:139` | 内层求和在 $i \ne 0$ 的恒等式 | 未跑（纯文档轮） | 机检引理 |
| `sum_half_general` | `PigeonholeHalf.lean:147` | 一般 n 的劈半恒等式 $\sum_{EH_c} nbN = (n-1) Cnt_c + Cnt_{1-c}$ | 未跑（纯文档轮） | 机检引理 |
| `sum_half0` | `PigeonholeHalf.lean:181` | c=0 特例 $\sum_{EH0} nbN = (n-1)a + b$ | 未跑（纯文档轮） | 机检引理 |
| `sum_half1` | `PigeonholeHalf.lean:187` | c=1 特例 $\sum_{EH1} nbN = (n-1)b + a$ | 未跑（纯文档轮） | 机检引理 |
| `num5` | `PigeonholeHalf.lean:194` | n=5 取 A = 全奇点集时恒等式数值成立 | 未跑（纯文档轮） | 机检引理 |
| `num6` | `PigeonholeHalf.lean:198` | n=6 的数值复核 | 未跑（纯文档轮） | 机检引理 |
| `num7` | `PigeonholeHalf.lean:202` | n=7 的数值复核 | 未跑（纯文档轮） | 机检引理 |
| `num8` | `PigeonholeHalf.lean:206` | n=8 的数值复核 | 未跑（纯文档轮） | 机检引理 |

## PvsNP/FaceFormulaNumeric.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `two_mul_div_le` | `FaceFormulaNumeric.lean:45` | $2\lfloor a/n \rfloor \le \lfloor 2a/n \rfloor$（含 n=0） | 未跑（纯文档轮） | 机检引理 |
| `three_pow_sub` | `FaceFormulaNumeric.lean:55` | $3 \cdot 2^{n-1} = 2 \cdot (3 \cdot 2^{n-2})$（$n \ge 2$） | 未跑（纯文档轮） | 机检引理 |
| `face_le_pigeon` | `FaceFormulaNumeric.lean:64` | 一切 $n \ge 3$ 数值面界不超过鸽笼界 | 未跑（纯文档轮） | 机检引理 |
| `val3` | `FaceFormulaNumeric.lean:72` | n=3 两面界都为 4 | 未跑（纯文档轮） | 机检引理 |
| `val4` | `FaceFormulaNumeric.lean:73` | n=4 都为 6 | 未跑（纯文档轮） | 机检引理 |
| `val5` | `FaceFormulaNumeric.lean:74` | n=5 面界 8，鸽笼 9 | 未跑（纯文档轮） | 机检引理 |
| `val6` | `FaceFormulaNumeric.lean:75` | n=6 都为 16 | 未跑（纯文档轮） | 机检引理 |
| `val7` | `FaceFormulaNumeric.lean:76` | n=7 面界 26，鸽笼 27 | 未跑（纯文档轮） | 机检引理 |
| `val8` | `FaceFormulaNumeric.lean:77` | n=8 都为 48（方法值，未含 47 的结构改进；不是容量上界） | 未跑（纯文档轮） | 机检引理 |
| `val9` | `FaceFormulaNumeric.lean:78` | n=9 面界 84，鸽笼 85 | 未跑（纯文档轮） | 机检引理 |
| `val10` | `FaceFormulaNumeric.lean:79` | n=10 面界 152，鸽笼 153 | 未跑（纯文档轮） | 机检引理 |
| `val11` | `FaceFormulaNumeric.lean:80` | n=11 面界 278，鸽笼 279 | 未跑（纯文档轮） | 机检引理 |
| `val12` | `FaceFormulaNumeric.lean:81` | n=12 都为 512 | 未跑（纯文档轮） | 机检引理 |
| `strict3` | `FaceFormulaNumeric.lean:84` | n=3 严格性等价于不整除 | 未跑（纯文档轮） | 机检引理 |
| `strict4` | `FaceFormulaNumeric.lean:85` | n=4 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict5` | `FaceFormulaNumeric.lean:86` | n=5 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict6` | `FaceFormulaNumeric.lean:87` | n=6 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict7` | `FaceFormulaNumeric.lean:88` | n=7 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict8` | `FaceFormulaNumeric.lean:89` | n=8 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict9` | `FaceFormulaNumeric.lean:90` | n=9 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict10` | `FaceFormulaNumeric.lean:91` | n=10 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict11` | `FaceFormulaNumeric.lean:92` | n=11 同上 | 未跑（纯文档轮） | 机检引理 |
| `strict12` | `FaceFormulaNumeric.lean:93` | n=12 同上（仅限 n=3 到 12 的有限段） | 未跑（纯文档轮） | 机检引理 |
| `counterexample15` | `FaceFormulaNumeric.lean:98` | n=15 两面界相等但 15 不整除 $3 \cdot 2^{14}$ | 未跑（纯文档轮） | 机检引理 |
| `strictness_claim_false` | `FaceFormulaNumeric.lean:103` | 一般严格性刻画 $\forall n \ge 3,\ face < pigeon \leftrightarrow n \nmid 3 \cdot 2^{n-1}$ 为假 | 未跑（纯文档轮） | 机检引理 |

## PvsNP/SwitchingInstance.lean

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 |
|---|---|---|---|---|
| `restrictionCount_eq` | `SwitchingInstance.lean:72` | k 变量限制总数为 $3^k$ | 未跑（纯文档轮） | 机检引理 |
| `resWidth_le_width` | `SwitchingInstance.lean:82` | 限制后残余宽度不超过原宽度 | 未跑（纯文档轮） | 机检引理 |
| `resWidth_le_unassigned` | `SwitchingInstance.lean:87` | 残余宽度不超过未赋值坐标数 | 未跑（纯文档轮） | 机检引理 |
| `bad_imp_unassigned` | `SwitchingInstance.lean:96` | 坏限制必有超过 t 个坐标未赋值 | 未跑（纯文档轮） | 机检引理 |
| `badCount_le_unassigned` | `SwitchingInstance.lean:106` | 坏计数不超过未赋值数超过 t 的限制个数 | 未跑（纯文档轮） | 机检引理 |
| `badCount_eq_zero_of_width_le` | `SwitchingInstance.lean:117` | 所有项宽不超过 t 时坏计数为 0 | 未跑（纯文档轮） | 机检引理 |
| `seven_unassigned_restrictions` | `SwitchingInstance.lean:134` | n=3 上至少 2 个坐标未赋值的限制恰 7 个 | 未跑（纯文档轮） | 机检引理 |
| `badCount_three_one_le` | `SwitchingInstance.lean:141` | n=3、t=1 时任意 DNF（不限项宽）坏计数至多 7 | 未跑（纯文档轮） | 机检上界 |
| `instance_ok` | `SwitchingInstance.lean:150` | 题面参数 n=3,s=2,t=2 的计数版结论成立，但坏计数恒为 0，是退化实例 | 未跑（纯文档轮） | 机检引理 |
| `instance_ok_nonvacuous` | `SwitchingInstance.lean:164` | 改成 t=1 后的非退化实例：最坏坏比例 7/27 不超过 1/2 | 未跑（纯文档轮） | 机检上界 |
| `weight_all_none` | `SwitchingInstance.lean:224` | 全不赋值限制的权重为 $(19/20)^3$ | 未跑（纯文档轮） | 机检引理 |
| `bad_all_none` | `SwitchingInstance.lean:230` | 全不赋值对宽 2 项在 t=1 是坏限制 | 未跑（纯文档轮） | 机检引理 |
| `weight_form_fails_at_t1` | `SwitchingInstance.lean:236` | 加权概率版结论在 p=1/20,t=1 下不成立（坏权重 361/400 大于 1/2） | 未跑（纯文档轮） | 机检引理 |

---

## §统计

| 文件 | 定理/引理数 | 其中 theorem | 其中 lemma |
|---|---|---|---|
| RestrictionBase.lean | 13 | 3 | 10 |
| SwitchingStatement.lean | 0 | 0 | 0 |
| TreeToDnfCnf.lean | 17 | 10 | 7 |
| CanonicalTreeBase.lean | 20 | 2 | 18 |
| CanonicalTree.lean | 10 | 5 | 5 |
| SurvivalUnionBound.lean | 15 | 5 | 10 |
| RestrictionComp.lean | 15 | 7 | 8 |
| BarrierEscape.lean | 3 | 3 | 0 |
| BruteForceNonConstructive.lean | 8 | 8 | 0 |
| Width3Capacity5Eq.lean | 4 | 4 | 0 |
| Width3Capacity6.lean | 16 | 16 | 0 |
| Width3Capacity7Face.lean | 17 | 17 | 0 |
| Width3Capacity7Witness.lean | 4 | 4 | 0 |
| Width3Capacity8Face.lean | 19 | 19 | 0 |
| Width3Capacity8Witness.lean | 8 | 8 | 0 |
| Width3Capacity9Face.lean | 22 | 22 | 0 |
| Width3Capacity9Witness.lean | 10 | 10 | 0 |
| EvenCovered.lean | 12 | 12 | 0 |
| PigeonholeN.lean | 24 | 24 | 0 |
| **旧批合计（19 文件）** | **237** | **179** | **58** |
| Width3Capacity8Face47.lean | 9 | 9 | 0 |
| Width3Capacity8Face47Card.lean | 7 | 7 | 0 |
| Width3Capacity12Face.lean | 19 | 19 | 0 |
| Width3Capacity13Face.lean | 21 | 21 | 0 |
| Width3Capacity12Witness.lean | 8 | 8 | 0 |
| PigeonholeHalf.lean | 15 | 15 | 0 |
| FaceFormulaNumeric.lean | 25 | 25 | 0 |
| SwitchingInstance.lean | 13 | 9 | 4 |
| **新增批合计（8 文件）** | **117** | **113** | **4** |
| **全台账合计（27 文件）** | **354** | **292** | **62** |

- 文件数：27 个（旧批 19 + 新增 8，全部存在）
- 定理/引理总数：**354** 条
- `机检上界` 条数（旧批 13 + 新批 7）：**20**
  （旧批：capacity_le_eight、maxCapacity3_5_le、maxCapacity3_5_eq、cap6_le、maxCapacity3_6_le、cap7_le_26、maxCapacity3_7_le_26、maxCapacity3_7_bounds_26、cap8_le_48、cap9_le_84、pigeonhole9、card_le_of_definableN、card_le_div_of_definableN；
  新批：cap8_le_47、cap12_le_512、pigeonhole12、cap13_le_944、pigeonhole13、badCount_three_one_le、instance_ok_nonvacuous）
- `机检下界` 条数（旧批 8 + 新批 3）：**11**（按行计）
  （旧批：witness_models7、maxCapacity3_7_ge、A8_card、witness8_card、maxCapacity3_8_ge、A9_card、witness9_card、maxCapacity3_9_ge；新批：witness12_models、witness12_card、maxCapacity3_12_ge）
- `陈述（未证）` 条数：**4**（SwitchingStatement 的四个 `def ... : Prop`）
- `外部证据（SAT）` 条数：**0**（本台账文件内没有任何 SAT 旁证形式的定理；SAT 材料在仓库外/脚本里）
- 公理：旧批以 `#print axioms` 验过；**新增批本轮为纯文档同步，未跑 `#print axioms`**，公理列标「未跑（纯文档轮）」，不得当作已验。

> 口径说明：若把「具体构造的基数等式」（`witness_models7`、`A8_card`、`witness8_card`、`A9_card`、`witness9_card`）单列，则纯 `∃F, models.card = k` 形式的**容量下界**是 **3** 条（`maxCapacity3_7_ge`、`maxCapacity3_8_ge`、`maxCapacity3_9_ge`），加上 5 条基数计算共 8 行标为 `机检下界`；本表按「行」计为 8，按「独立下界陈述」计为 3。

## §没有的东西

1. **`cap3(7) = 24` 没有机检证明。** 机检只到夹逼 `24 ≤ cap3(7) ≤ 26`：
   - 下界 24：`Width3Capacity7Witness.lean:48`（`maxCapacity3_7_ge`，真机检构造）；
   - 上界 26：`Width3Capacity7Face.lean:220`（`maxCapacity3_7_le_26`）；
   - 84 行的 `Width3Capacity7Witness.lean:60`（`maxCapacity3_7_bounds`）写的是 ≤ **27**，是更旧的弱版本，别引用成 26。
   - 「= 24」这一步（把上界从 26 砍到 24）目前**只有仓库外的 SAT/枚举旁证**，Lean 里没有。
   - **2026-12-05 晚更新**：`tools/n7_audit.py` 用**完整枚举**（无求解器、无抽样，16 个 case、175,744,896 对、0 个 25 解）给出 $L_3(Q_6)=24$，从而 $\mathrm{cap}_3(7) \le 24$。这是完整枚举，不是 SAT 旁证，但**仍不是 Lean 机检**。旧的「$25$ 不可达」直线证明（`Width3Capacity7Extremal.lean` 的 $155<158$）已作废：距离 2 的点对公共偶邻居是 2 个不是 1 个，正确夹逼是 $79 \le Q \le 155$。（旧上界 $155$ 已被 $306/153$ 取代。）
2. **n = 8 的 48 不可达，机检上界是 47（真值未知）。** 机检区间为 `36 ≤ cap3(8) ≤ 47`：
   - 下界 36：`Width3Capacity8Witness.lean:106`（`maxCapacity3_8_ge`）；
   - 上界 47：`Width3Capacity8Face47.lean:157`（`cap8_le_47`，若 `|A| = 48` 则 A 被强制为 `S_T`，再导出 5 邻居矛盾；不依赖 SAT）。
   48 只是计数与面拆分的方法界（`cap8_le_48`，`Width3Capacity8Face.lean:195`），不再作为容量上界。`face_system_sharp`（同文件 :251）只说明**线性松弛**在 `(24,24)` 取等，不是容量 48 可达；47 是否可达仍无结论。
3. **switching lemma 本体未证。** `PvsNP/SwitchingStatement.lean` 里 `SwitchingLemmaClaim`（84 行）等四个命题**全是 `def ... : Prop`，文件内 0 条 theorem/lemma**。仓库里实际机检到位的是它的**弱化替身**：`SurvivalUnionBound.lean:279` 的 `survival_prob_le`（单个宽项存活概率的并集界，不含「限制后存在小决策树」这一核心结论）。
4. **没有「P ≠ NP」或任何无条件分离。** 本批 19 个文件的 237 条定理里没有一条是关于复杂性类分离的；`BarrierEscape.lean` 只给屏障的**定义**与一个纯排中（`large_or_sparse`，169 行，无信息量）。
5. **`BruteForceNonConstructive` 的 `brute_not_exp`（92 行）不是下界定理**，它只说明「枚举全函数空间」这个特定判定器的代价函数不在 `2^(O n)`；不构成对任何问题的电路/图灵机下界。
6. **`Definable3N` / `CoveredN` 只对「有限 n 的奇数集」说话**，没有对一般布尔函数或 P/poly 的陈述；n ≥ 10 的 Face 文件（`Width3Capacity10Face.lean`、`11Face`）不在本批台账范围内（未审计）。

---

## §核对方法

1. 行号来源：`grep -n -E '^(theorem|lemma) ' PvsNP/<file>.lean`，逐文件列出后再由 `/tmp/pnp3/extract.py` 回读该行及签名，人工对照。
2. 写完后逐条回验：对台账每一行取 `文件:行号`，`sed -n '<行号>p'` 必须是以 `theorem`/`lemma` 开头且包含该定理名；任何一条不匹配即整份作废重做。
3. 计数：`grep -c '^theorem '` 与 `grep -c '^lemma '` 分别统计。旧批 237（19 文件），新增批 117（8 文件，其中 SwitchingInstance 为 9 theorem + 4 lemma），全台账 354。
4. 公理：每个文件 1–2 个代表定理，临时文件 `/tmp/ax_<file>.lean`（`import PvsNP.<file>` + `#print axioms`），在 `lake env lean` 下运行；全部输出仅 `[propext, Classical.choice, Quot.sound]`。

---

## 附：2026-12-05 晚增补（FSS 链 / 电路桥 / 逐项界 / n=7 完整枚举）

本节是当晚新增文件的台账。行号全由 `grep -n -E '^(theorem|lemma) '` 实取。**本轮为纯文档同步，未跑 `#print axioms`**，公理列记「未跑」，不得当作已验。

### PvsNP/KillWideTerms.lean

本节状态：`可背书`。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 | 状态 |
|---|---|---|---|---|---|
| `kill_wide_exists` | `KillWideTerms.lean:69` | 若宽项存活概率之和 `Σ (1-p)^{w_i} < 1`，则存在限制 `ρ` 使全部宽项被杀死（一阶矩 + 乘法原理） | 未跑 | 机检引理 | 可背书 |

### PvsNP/RestrictionExpectation.lean

本节状态：`可背书`（`term_survive_prob` 的概率读法仅限 p∈[0,1]，见 `vacuity_audit` P2-2）。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 | 状态 |
|---|---|---|---|---|---|
| `term_survive_prob` | `RestrictionExpectation.lean:84` | 单个项在随机限制下严格存活的概率恰为 `(1-p)^宽度`（对一切 `p : ℚ` 的精确等式） | 未跑 | 机检引理 | 可背书 |
| `wide_expected_decrease` | `RestrictionExpectation.lean:155` | 宽项数目的期望等于 `Σ_{宽项} (1-p)^宽度`（线性性） | 未跑 | 机检引理 | 可背书 |

### PvsNP/FssAssembly.lean

本节状态：混合。`kill_all_wide_of_small`、`kill_persists`、`fss_step_instance` 可背书；`fss_step` 过度声明；`restricted_vars_le` 恒真；`iterated_kill` 过度声明。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 | 状态 |
|---|---|---|---|---|---|
| `kill_all_wide_of_small` | `FssAssembly.lean:69` | 把 `kill_wide_exists` 的假设改写成显式可算形状 `宽项数 × (1-p)^t < 1` | 未跑 | 机检引理 | 可背书 |
| `fss_step` | `FssAssembly.lean:101` | 一步限制后：没有宽项，且变量数不增 | 未跑 | 机检引理 | 过度声明 |
| `iterated_kill` | `FssAssembly.lean:227` | 再限制只会更钉死，已经杀光的宽项永远杀光（归纳） | 未跑 | 机检引理 | 过度声明 |
| `fss_step_instance` | `FssAssembly.lean:148` | 数值实例：`n = 8`、4 条宽 4 项、`t = 3`、`p = 1/2`，界 `4·(1/2)^3 = 1/2 < 1`，存在限制杀光这 4 条宽项且变量数 `≤ 8` | 未跑 | 机检引理 | 可背书 |
| `restricted_vars_le`（同文件） | — | `freeVars ρ ≤ k` 对任意 ρ 成立（`card(filter) ≤ card(univ)`） | 未跑 | 恒真废话 | 恒真 |

- `fss_step` 为什么是过度声明：`strictAliveB` 只覆盖「变量全未被赋值」的项，`wideCount=0` 只给残余宽度 ≤ w−1，推不出 ≤ t；文件头的「宽度压到阈值以下」超出已证（`vacuity_audit` P0-1、P0-3）。
- `iterated_kill` 为什么是过度声明：阈值 t 全程不动，没有记录残余宽度下降，不是 FSS 的逐轮降阈值迭代（P0-2）。

- 数值实例的实际期望是 `4·(1/2)^4 = 1/4`，比界 `1/2` 小一半；界 `< 1` 才是 `fss_step` 可用的关键，`1/4` 只是实际值。

### PvsNP/CircuitDnfBridge.lean

本节状态：`可背书`（`vacuity_audit` 评「六份里最干净」）。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 | 状态 |
|---|---|---|---|---|---|
| `toDNF_correct` | `CircuitDnfBridge.lean:199` | 电路转 DNF 保语义：`dnfEval x d = C.eval x`（叶子门 + 门集不含 MOD 时） | 未跑 | 机检引理 | 可背书 |
| `circuit_parity_implies_wide` | `CircuitDnfBridge.lean:270` | 把「奇偶性没有窄项」接到电路侧：若 DNF 表示奇偶性，则宽项存在 | 未跑 | 机检引理 | 可背书 |

- 该模块在远程 9050 上整模块编译通过（主控回报全绿），本机未再编译（本机禁 `lake`/`lean`）。

### PvsNP/SwitchingPerTerm.lean

本节状态：三条包装定理 `过度声明`（同一不等式的三种记法，实例值均 > 1，不能作为成果）；`perTerm_gt_one` 是负面标定，可背书。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 性质 | 状态 |
|---|---|---|---|---|---|
| `badWeight_le_perTermSum` | `SwitchingPerTerm.lean:49` | 坏权重 `≤ Σ_{坏项} (1-p/2)^{w_i}`（逐项求和形状） | 未跑 | 机检引理 | 过度声明 |
| `ptD_perTerm_sum` | `SwitchingPerTerm.lean:134` | 实例 `n=4`、24 条宽 2 项、`t=1`、`p=1/4`：`Σ (1-p/2)^{w_i} = 24·(7/8)^2 = 147/8` | 未跑 | 机检引理 | 可背书 |
| `ptD_badWeight_le_perTerm` | `SwitchingPerTerm.lean:148` | 同一实例：坏权重 `≤ 147/8` | 未跑 | 机检引理 | 过度声明 |
| `perTerm_lt_unionBound` | `SwitchingPerTerm.lean:192` | `147/8 < 88/3`：逐项界比全局并集界紧 | 未跑 | 机检引理 | 可背书 |
| `gap_reduction` | `SwitchingPerTerm.lean:195` | 收紧量 `88/3 - 147/8 = 263/24` | 未跑 | 机检引理 | 可背书 |

- 降级理由：`badWeight_le_perTermSum` 等是 `badWeight_le_sum` ∘ `survWeight_eq_pow` 的换名，`147/8`、`21` 都 > 1，推不出存在性（`vacuity_audit` P1-3）。`perTerm_gt_one` 已自认真空，保留作负面标定。

- 结论不是「switching 证完了」：`147/8 > 1`，逐项界仍是真空。真正缺口是对「残余宽度分布」做条件化 + Chernoff，库里还没有。

### tools/n7_audit.py（不属于 Lean，单列）

| 对象 | 文件:行号 | 说的是什么（一句话） | 性质 |
|---|---|---|---|
| `cap3(7) = 24` | `tools/n7_audit.py`（PHASE C/D） | `L_3(Q_6)=24` 完整枚举：120 个尺寸向量，104 个被代数不等式杀掉，16 个 case 全枚举，175,744,896 对，0 个 25 解；同一引擎在 24 有解（正向对照）；ILP 交叉检查 `Q_6: MILP=24` | 外部证据（完整枚举，非 Lean 机检，非搜索） |
| `L_3(Q_7) = 48` | `tools/n7_audit.py`（PHASE E） | 同引擎在 `Q_7` 给 48，这是 3-limited packing 方法在 n=8 的方法界，`> 47`，所以这条归约**改不动** `cap3(8) ≤ 47` | 外部证据（完整枚举 / ILP） |

- 复跑：主控本机独立跑一次，`pairs=175744896`、`hits=0`、`complete=True`，与仓库内结果一致。

## 附二：2026-12-05 审计落库（状态字段 + 空真/恒真/过度声明标记）

本节把 `vacuity_audit.md`（b1d61e1）与 `novelty_check.md`（5a4e191）的结论落到台账。**不删任何条目**，只加状态。未单列的文件按「文件级状态」继承；单列的是审计点名的那几条。

### PvsNP/Depth2ParityEndToEnd.lean（审计新补）

| 定理名 | 依据 | 状态 |
|---|---|---|
| `oddSet_card` | n=1→1=2^0；n=2→2=2^1，实质计数 | 可背书 |
| `even_card_eq_odd_card` | n=2 实例；翻转双射 | 可背书 |
| `term_mentions_all` | n=2，`xorDNF`，T={0,1}=全坐标 | 可背书 |
| `term_pins_all` | n=2，唯一接受点；实质引理 | 可背书 |
| `parity_dnf_terms_lower_bound` | n=2 取等；只证 2^(n-1)，弱于经典 n·2^(n-1)（`novelty_check` §1） | 可背书（弱版） |
| `depth2_parity_needs_wide_term` | n≥2 造不出实例；`hWF/hdepth/hfan` 证明里未用（`vacuity_audit` P1-1） | 空真 |
| `parity_terms_exponential` | n=2 实例；内容全在无深度版 | 可背书 |
| `depth2_parity_exponential` | 仅 n=1 平凡实例，3 个假设未用 | 空真 |
| `no_small_depth2_circuit` | ② 的逆否，零新增（P1-2） | 可背书（无新增） |
| `xor_terms_bound` / `xor_bound_tight` | 具体证人：7 门、2 项 | 可背书 |

统计：10 条中 `可背书` 8、`空真` 2。**没有删除任何条目。**

### 文件级状态（未单列的旧表按此继承）

| 文件 | 状态 | 依据 |
|---|---|---|
| `RestrictionBase.lean` | 可背书 | `vacuity_audit` §6 未点名问题；语义与概率恒等式均有具体实例 |
| `SwitchingStatement.lean` | 可背书（仅陈述） | 4 条 `def ... : Prop`，无定理可判；不得写成「已证 switching lemma」 |
| `TreeToDnfCnf.lean` | 可背书 | 结构归纳，无空真风险 |
| `CanonicalTreeBase.lean` / `CanonicalTree.lean` | 可背书 | 语义保持 + 终止性，均有具体 DNF 实例 |
| `SurvivalUnionBound.lean` | 可背书 | 并集界本体，实例 p=1/4 可核 |
| `RestrictionComp.lean` | 可背书 | 复合语义，有相容/不相容两侧实例 |
| `BarrierEscape.lean` | 可背书（弱） | `large_or_sparse` 是纯排中，零信息；其余为屏障定义 |
| `BruteForceNonConstructive.lean` | 可背书（弱） | `brute_not_exp` 只针对枚举判定器，不是下界定理 |
| `Width3Capacity5Eq.lean` / `Width3Capacity6.lean` / `Width3Capacity7Face.lean` / `Width3Capacity7Witness.lean` / `Width3Capacity8Face.lean` / `Width3Capacity8Witness.lean` / `Width3Capacity8Face47.lean` / `Width3Capacity8Face47Card.lean` / `Width3Capacity9Face.lean` / `Width3Capacity9Witness.lean` / `Width3Capacity10Face.lean` / `Width3Capacity10Witness.lean` / `Width3Capacity11Face.lean` / `Width3Capacity11Witness.lean` | 可背书（仅作机检事实） | 数值本身机检；但 n=9/10/11 上界被文献 80/149/273 支配，不得作为新上界宣称（`novelty_check` §6） |
| `Width3Capacity12Face.lean` / `Width3Capacity13Face.lean` | 过度声明（若作为新界） | n=12 与文献 512 平；n=13 的 944 弱于文献 896 |
| `Width3Capacity12Witness.lean` | 可背书（仅机检） | 下界 198 是构造 + `decide`，不 claim 数值首创 |
| `PigeonholeHalf.lean` | 可背书 | 一般 n 劈半恒等式，含 n=5..8 数值复核 |
| `FaceFormulaNumeric.lean` | 可背书（弱） | 只做数值比较与负结果（`strictness_claim_false`） |
| `PigeonholeN.lean` | 可背书 | 与 Krotov–Potapov 式 (1) 同型，作为机检引理可用 |
| `EvenCovered.lean` | 可背书 | 覆盖必要条件，有 n=4..7 与一般 n 版本 |
| `SwitchingInstance.lean` | 混合 | `instance_ok`（:150）坏计数恒 0，是退化实例 → `空真`；`instance_ok_nonvacuous`（:164）已补非退化版 → `可背书`；`badCount_three_one_le`（:141）→ `可背书` |

### 审计点名的三个「必须处理」在台账中的落点

1. `fss_step`（`FssAssembly.lean:101`）：`过度声明`。头注「宽度压到阈值以下」必须改成「宽度至少降 1」，除非补上残余宽度记账引理与阈值递减版本（`vacuity_audit` P0-1）。
2. `iterated_kill`（`FssAssembly.lean:227`）：`过度声明`。阈值 t 不动，不是迭代；保留条目但不得计入 FSS 进展（P0-2）。
3. `restricted_vars_le`（`FssAssembly.lean`）：`恒真`。`freeVars ρ ≤ k` 对任意 ρ 成立，零信息（P0-3）。

### 新颖性对台账的约束

- `parity_dnf_terms_lower_bound` 只能写 `2^(n-1)`，且必须注明弱于经典 `n·2^(n-1)`（`novelty_check` §1）。
- `cap3(7)=24` 不是 Lean 定理；Lean 内只到 `[24,26]`。24 不在 Krotov–Potapov 的表里，但是可枚举常数，价值在证据强度不在数学新颖性（§4）。
- n=9/10/11/13 的上界全部被文献支配，只能当机检记录（§6）。
- 全库没有「证明了 P≠NP」的条目，也不许新增这样的写法。

---

## 附三：2026-12-06 PackingBridge 入账（两条）

本节登记 `PvsNP/PackingBridge.lean`（commit `9345080`）。主控已远程核验：3144 jobs 全绿；两条定理的 `#print axioms` 只给 `propext, Classical.choice, Quot.sound`，无 `sorryAx`，无自造 axiom。

**口径声明（必须先写，否则会读错）**：`Packing3 k B := ∀ z < 2^k, (B ∩ B₁(z)).card ≤ 3`，即文献的 **λ=3 闭球负载口径**（每个半径 1 闭球里最多 3 个点），**不是**「任意两点汉明距离 ≥ 3」（那是 λ=1 的普通填充，更强）。投影 `projN x := x / 2`，去掉第 0 坐标，把 `Q_n` 送到 `Q_{n-1}`。

| 定理名 | 文件:行号 | 说的是什么（一句话） | 公理 | 状态 |
|---|---|---|---|---|
| `packing3_image_projN` | `PackingBridge.lean:239` | `1 ≤ n`、`A ⊆ OddSetN n`、`Definable3N n A` 时 `Packing3 (n-1) (A.image projN)`：宽 ≤3 CNF 可定义的奇点集，投影后是 `Q_{n-1}` 上的 3 重半径 1 填充 | 干净 | 可背书 |
| `card_le_of_packing_bound` | `PackingBridge.lean:313` | 若「`Q_{n-1}` 上任意 3 重半径 1 填充的基数 ≤ M」则 `A.card ≤ M`：把上一条包成接文献数值界的接口 | 干净 | 条件式 |

**状态说明**：`可背书` 沿用附二定义。新增第五档 `条件式`，专指这一条：定理本身机检为真、前提有非退化实例，但结论要接一条**本仓库没有形式化的外部数值界**（`hbound`，即 Krotov–Potapov 的 `P_3^2(n-1,1)`）；不补这条信条时只能当接口，不得作为独立上界引用。该定理不引入任何 axiom，缺的只是文献那条数值界。

**具体验算（同文件 `Concrete` 段，全部 `decide`）**：n=5 投影 8 点，最大球负载 3，负载总和 40 = 5·8；n=6 投影 16 点，32 个球负载**全恰为 3**，总和 96 = 6·16；n=7 投影 24 点，最大负载 3，总和 168 = 7·24。三例一致说明界 3 是紧的（不是 ≤2 混过），也给出这三条主结论的非退化实例。

**唯一缺口**：文献 `P_3^2(n-1,1)` 的数值界（Krotov–Potapov 2021 Thm 4）不在 Lean 里。因此本节只机检了「包含关系」那一半，数值上界仍属外部事实。不得写成「证明了 cap3 的新上界」，也不得与文献那几格作优劣比较（口径不同：本文只对集合陈述，文献用多重集）。
