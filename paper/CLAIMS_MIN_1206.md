# CLAIMS_MIN_1206 — 最小可辩护主张清单（abstract 级）

- 日期：2026-12-07 01:1x（Asia/Shanghai）
- 仓库：`projects/frontier/p-vs-np-lean`，HEAD `7445a71`
- 只读作业：未编译、未改任何 `.lean` / `verify_all.sh` / 论文正文。数字来源为 `paper/AXIOM_TABLE_1206.md`（12-07 01:05）、`paper/AUDIT_W3_1206.md`（12-06 22:30）、`paper/FINAL_CLAIM_AUDIT.md`（12-06）、`paper/CLAIMCHECK_1206.md`（12-06），以及本清单对 `verify_all.sh` 的 `awk` 实测（157 条）。
- 用途：写 abstract / cover letter / 答辩口径时，**只从这里挑句子**。表外的话一律不说。

## §0 一句话口径（不可改写）

**能说**：用 Lean 4 形式化验证了一条复杂度理论塌缩链——一条无条件 oracle 分离、一条无条件 `PSPACE` 包含、一条带具名前提的 oracle 坍缩。
**不能说**：证明了 `P ≠ NP`；证明了 `P = NP`；得到了新的组合上界；解决了（哪怕是相对化的）P vs NP。

---

## §1 可对外主张（k = 11 条）

信任基记号：**三件套** = `propext / Classical.choice / Quot.sound`（Lean 内核标准三条）。**+N ax** = 三件套外加 N 条 `native_decide` 生成的私有公理 `*._native.native_decide.ax_*`（信任假设是「编译器 + VM 正确」，不是数学假设）。

| # | 主张（中文，一句话） | 机检证据（文件:定理） | 信任基 | 可直接抄进 abstract 的英文句 | 主要风险点 |
|---|---|---|---|---|---|
| **C1** | 存在显式 oracle `B`，使 `P^B ≠ NP^B`（无条件；BGS 方向） | `PvsNP/Verifier.lean:75:bgs_separation`；第二份独立证明 `PvsNP/BGSStage.lean:146:bgs_separation_unconditional` | 三件套（两份证明互不依赖，均无 `sorryAx`） | "We machine-check, in Lean 4, an unconditional oracle separation: there is an explicitly constructed oracle `B` with `P^B ≠ NP^B`." | ①「只是重做 BGS 1975」——要主动承认，卖点是机检而非新定理；②`Verifier` **不在** `verify_all.sh` 的 157 条清单内，审稿人跑清单看不到它；③`RouteBGS.lean:120` 有同名**条件式**版本，引用必须带文件名，否则 `#print axioms` 会指错 |
| **C2** | `PSPACE ⊆ P^{codeOracle2}`，`codeOracle2` 显式构造（**无条件**，无前件） | `PvsNP/CollapseExactD0Final.lean:388:pspace_subset_OracleP_unconditional_final`（经 `pspace_subset_OracleP_of_smallD` + `ExactGapSmallD_final`，printer 家族 `d=0/2/≥3` + 五符号 decoder） | 三件套（`#print axioms` 原样输出，见 FINAL_CLAIM_AUDIT §2.3） | "We machine-check, unconditionally, that `PSPACE ⊆ P^{codeOracle2}` for an explicitly constructed oracle `codeOracle2`, via exact printers with closed-form step counts." | ①这条**很容易被写成带前提**（见 §3.1：前提归属反了）；②它单独看弱（`P^A` 本来就可以很大），只有和 C3 接起来才有叙事；③它是 `FINAL_CLAIM.md` 的**漏引项**，必须补进主表 |
| **C3** | 若具名机器级条件 `UpspaceSliceGap` 成立，则 `P^A = NP^A`（同一 oracle，**条件式**） | `PvsNP/Collapse.lean:122:bgs_collapse`；配对版 `PvsNP/BarrierWitness.lean:114:barrier_pair_of_sliceGap` | 三件套 + **未证前件** | "If a named machine-level condition `UpspaceSliceGap` holds of the upspace oracle, then `P^A = NP^A` at that oracle; the condition is a `Prop`, not an axiom, and we do not prove it." | ①前件可满足性**未证**（库里是具名开放缺口 `OpenGaps.SliceGapOpen`）；②p1 §3.3 把 `bgs_collapse` 归到 `AlgCollapseUncond.lean`，实际声明在 `Collapse.lean:122`（该文件只 `#check`）——复现命令会指错文件；③任何「无条件坍缩」的措辞都是过度声明 |
| **C4** | PARITY 的最优 DNF 恰有 `2^(n-1)` 项、`n·2^(n-1)` 个字面量 | `PvsNP/ParityDnfTight.lean:173:parity_dnf_exact`、`:179:parity_size_exact` | 三件套 | "The optimal DNF for PARITY has exactly `2^(n-1)` terms and `n·2^(n-1)` literals, machine-checked for every `n ≥ 1`." | ①前提是 `0 < n`（平凡但非空），不能写「无前提」；②这是 Xu 2021 的经典结果，只能当 formalization |
| **C5** | PARITY 的最优 CNF 恰有 `2^(n-1)` 个子句（构造 + 匹配下界，双向） | `PvsNP/ParityCnfLower.lean:380:parity_cnf_sharp`（上界构造 `:374:parityCNF_tight`） | 三件套 | "The optimal CNF for PARITY has exactly `2^(n-1)` clauses; both the construction and the matching lower bound are machine-checked." | ①`parityCNF_tight` **只给上界**，不声称最小——引用「紧」必须用 `parity_cnf_sharp`；②同样要 `n ≥ 1` |
| **C6** | 二元扇入、常数深度、无真 MOD 门的电路（NC⁰ 型片段）算不出 PARITY；深度须 `≥ log2 n` | `PvsNP/ACC0NoParity.lean:125:acc0_no_parity_of_depth`；`ACC0BinaryXor.lean:361:acc0_binXor_no_parity_of_depth`；封闭例 `:370:binXor_no_parity_at_1025`（`F = ℚ`, `d = 10`, `n = 1025`） | 三件套 | "A constant-depth circuit with binary fan-in AND/OR/NOT and no nontrivial MOD gates that computes PARITY on `n` inputs needs depth at least `log2 n`; the closed instance `n = 1025`, depth `10` over `ℚ` is machine-checked." | ①**术语陷阱**：形式化对象是**二元扇入**（`arity = 2`），按标准术语是 NC⁰ 型，不是无界扇入的 AC⁰——写 "AC⁰" 会被审稿人一击即中；②前两条带 4 个结构前提（`h2`/`WellFormed`/`ModTrivial`/正确性），只有 `binXor_no_parity_at_1025` 是封闭句 |
| **C7** | `php n` 的任何 Resolution 反驳宽度 `≥ n`；结构残余上宽度 `≥ k`（⚠️ 仅宽度，无规模后果） | `ResolutionWidth.lean:216:php_width_ge`；`HakenStructWidth.lean:206:struct_width_ge_k` | 三件套 | "Every Resolution refutation of the pigeonhole principle `php n` has width at least `n`; this is a width bound only, with no size consequence." | ①这条**平凡**（`axiomWidth (php n) = n`），只能当屏障记录；②写成 `2^Ω(n)` 即过度声明；③**本清单不裁定 Haken\*/Resolution\* 的更大断言范围**，如论文另有 Haken 章节，以其自身审计为准 |
| **C8** | 6-cube 任 25 点集，Hamming 距离 1/2 的**有序**点数 `≤ 306` 且 `306` **可达**（等价：无序对 `≤ 153` 且可达，故 `< 158`） | 单点入口 `PvsNP/Width3Capacity7Summary.lean:41:width3_25_exact`（= `Exact.lean:535:exact_max_306` + `Cor158.lean:136:unordered_le_153`）；可达见证 `T306 = {0..24}`（`T306_count`） | 三件套 + **20 ax**（AXIOM_TABLE 12-07 口径；旧审计写 21，差 1 是 `Tab.dg_le_four` 后改成内核 `decide`） | "For every 25-point subset of the 6-cube, the number of ordered pairs at Hamming distance 1 or 2 is at most 306, and 306 is attained — equivalently at most 153 unordered pairs, attained, hence fewer than 158." | ①**两半必须都说**：只说 `≤ 306` 丢了下界，只说「最大 306」没给可达性；②`assembly_25_le_310` 的 **310 不可达**（`arith_tight` 只是表达式在 `(1,8,8,8)` 取值，不是点集见证），写 310 当极值即错；③这是**全体 64 点**上的结论，不是奇重半边，别和 `cap3` 混；④唯一携带 native 信任扩展的对外条目 |
| **C9** | 宽 3 容量 `cap3(n)`：`n = 4,5,6` 恰为 `6, 8, 16`；`n = 7` 在 `[24,26]`（24 下界机检，24 上界来自独立枚举证书）；`n = 8` 在 `[36,47]` | `Width3Capacity.lean:258:maxCapacity3_4_eq`、`Width3Capacity5Eq.lean:157:maxCapacity3_5_eq`、`Width3Capacity6Witness.lean:46:maxCapacity3_6_eq`；`Width3Capacity7Witness.lean:48:maxCapacity3_7_ge` + `Width3Capacity7Face.lean:229:maxCapacity3_7_bounds_26`；`Width3Capacity8Witness.lean:maxCapacity3_8_ge` + `Width3Capacity8Face47.lean:cap8_le_47` | 三件套（`4/5/6/7` 的模块在 148 个干净模块内；`Width3Capacity8Face47` **不在** 157 清单，按其文件头自检 + 单跑） | "The width-3 capacity is exactly 6, 8 and 16 at `n = 4, 5, 6`; at `n = 8` it lies in the machine-checked interval `[36,47]`; at `n = 7` Lean gives `[24,26]` while the matching upper bound 24 comes from a separate exhaustive-enumeration certificate." | ①`n = 7` 的 24 **上界不是 Lean 定理**（是 `n7_certificate.md` 的枚举 + SHA-256），证据类型必须分开写；②`n = 9..13` 的数字被 Krotov–Potapov (2021) 支配，只能当方法记录，**不得**写成新上界；③`cap3` 的定义依赖 `Definable3N` 与 `definition_align.md` 的对齐口径 |
| **C10** | 每个宽 3 CNF 可定义的奇点集都投影成 3 重半径 1 球填充，从而 `cap3(n) ≤ P_3^2(n-1,1)` | `PvsNP/PackingBridge.lean:packing3_image_projN`；条件化数值 `card_le_of_packing_bound` | 三件套（`PackingBridge` **不在** 157 清单，按文件头自检 + 单跑） | "Every width-3-CNF-definable odd set projects to a 3-fold radius-1 packing, embedding `cap3(n)` into the multifold packing number of Krotov–Potapov (2021); the inclusion is machine-checked, the numeric bound is not." | ①**包含 ≠ 上界**：文献数值是显式假设，不是形式化结论；②写成「我们证明了 KP 界」即错 |
| **C11** | artifact 体检：157 条清单模块，148 条只依赖三件套，9 条额外依赖 27 条 native 公理（全在 6-cube 链），检查范围内 0 `sorry` / 0 `admit` / 0 手写 `axiom` | `paper/AXIOM_TABLE_1206.md` §0/§2/§4（`verify_all.sh` `awk` = 157；`out/axiom_sweep_20261207_005217/dirty.tsv` 去重 = 27） | —（审计自身） | "Of the 157 checked modules, 148 depend only on Lean's three standard axioms and 9 additionally on 27 machine-named `native_decide` certificates confined to the 6-cube chain; there are no `sorry`, `admit`, or user-declared axioms." | ①`ARTIFACT.md` §10 仍写「现为 152 条（00:10 实测）」——**过期**，必须同步到 157；②裸 `grep sorry` 会数出 123 行 / 1610 行（全是文档头注释），必须写明「剥注释口径」；③20 vs 21 的 ax 计数差要先跑一次 `#print axioms exact_max_306` 定案 |

> **合计**：11 条里只有 **C8** 一条带 native 信任扩展；其余 10 条的公理闭包只有内核三件套。这句话本身就是很好的 abstract 素材，但**不要**说成「无公理」（见 N8）。

---

## §2 不可对外说（m = 9 条）

| # | 不许说的话 | 为什么 | 只能怎么说 |
|---|---|---|---|
| **N1** | 「我们证明了 `P ≠ NP`」/「Lean 验证了 `P ≠ NP`」 | 全库没有任何无条件断言无 oracle 世界 `P ≠ NP`；`Main.lean` 的 `P_ne_NP := sorry` 已于 2026-12-06 删除，现在该文件是空 `namespace` + 说明注释，全库 `sorryAx` 入口为 0 | "We do **not** prove, and do **not** claim, `P ≠ NP`." |
| **N2** | 「无条件坍缩」/「存在 oracle 使 `P^A = NP^A`（无条件）」 | `bgs_collapse` 与 `barrier_pair_of_sliceGap` 都以 `UpspaceSliceGap` / `SliceGapFor codeOracle2` 为前件，前件可满足性未证 | "Conditional on a named machine-level condition; the condition is not proved here." |
| **N3** | 「`UpspaceSliceGap` 已证」/「前提已消掉」/「只差一个技术引理」 | 库里它是具名开放缺口 `OpenGaps.SliceGapOpen`，且机检等价于「每个切片语言 ∈ PSPACE」；`SavitchRelGap.lean` 明确反推还缺两块 | "The gap is named, machine-readable, and open." |
| **N4** | 「新数学」/「新上界」/「首次」/「解决了 BGS 之后的空白」 | `CLAIMS.md` §0 与 `novelty_check.md` 明令；组合界都是经典或被 KP 2021 支配 | "The contribution is the formalization, not the mathematics." |
| **N5** | 「证明了 AC⁰ 下界」（不加限定） | 形式化对象是二元扇入 + 无真 MOD 门 = NC⁰ 型片段，且是量词形式带结构前提 | "A bounded-fan-in, constant-depth (NC⁰-type) PARITY lower bound." |
| **N6** | 「PHP 的 Resolution 指数 size 下界」/`2^Ω(n)` | `PHP.HakenLowerBound` 与 `ResolutionWidth.HakenLowerBound` 仍是未证的 `def`；机检到的只有宽度 | "Width only; no size consequence is claimed." |
| **N7** | 「6-cube 最大值是 310」/「上界 310 且紧」 | `assembly_25_le_310` 真但松；`arith_tight` 只是算术表达式取值，不是点集见证；`exact_max_306` 给的双向结论才是极值 | "310 is a valid but non-attained bound; the exact maximum is 306, attained." |
| **N8** | 「无公理」/「axiom-free」/「零信任扩展」 | 9 个模块 / 27 条 native 私有公理；`native_decide` 的语义信任无法用 `#print axioms` 消掉（它正是打印出来的东西） | "Three kernel axioms, plus 27 named `native_decide` certificates confined to one chain." |
| **N9** | 任何超出 `php_width_ge` / `struct_width_ge_k` 的 Haken\*/Resolution\* 断言 | 本清单不裁定该范围；那批条件式 size 界已被 `no_nonvacuous_witness` 机检为空真 | 需要时引 Haken 自己的审计文件，不在本清单里扩写 |

---

## §3 三条特别检查（逐条裁决）

### 3.1 「`PSPACE ⊆ OracleP`」——任务书里的前提归属是反的

- 机检事实：`pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`，**无前件**，公理三件套（`FINAL_CLAIM_AUDIT` §2.3 原样输出）。
- **带** `UpspaceSliceGap` 前提的是**坍缩式**：`bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A`（`Collapse.lean:122`），以及 `barrier_pair_of_sliceGap`。
- 所以正确写法是**两行**，不能合并：
  1. `PSPACE ⊆ P^{codeOracle2}` —— 无条件；
  2. `UpspaceSliceGap → ∃ A, P^A = NP^A` —— 条件式，前件具名未证。
- 把包含式写成「有前提」是**少说**（undersell），把坍缩式写成「无条件」是**多说**（overclaim）。两种都算标签错。
- 附带：`p1_collapse.md` 的 abstract 这一句本身是**对的**（"an unconditional inclusion from PSPACE into the polynomial-time oracle class of a second constructed oracle"），但 §3.3 的文件归属写错（`AlgCollapseUncond.lean` → 应为 `Collapse.lean:122`）。

### 3.2 「6-cube 25 点最大恰好 306」——两半都在，必须都说

- 上界：`exact_max_306` 第一合取项 `∀ T ⊆ range 64, #T = 25 → pairSet T ≤ 306`（`assembly_25_le_306`）。
- 可达：第二合取项 `∃ T, #T = 25 ∧ pairSet T = 306`，见证 `T306 = {0..24}`，`T306_subset` / `T306_card` 是**内核 `decide`**（不靠 native），只有 `T306_count` 是 native。
- 非空真：`AUDIT_W3_1206` §3.2 给了三条 kernel 级 `example`（`range 25` 实例），退出码 0。
- 因此可写「最大**恰好** 306」；不可写「上界 306，可能更小」，也不可写「310」。
- 注：`310` 只是 16 个块对上界之和（取等不相容），`308` 的 8 组极值集对与 `310` 的 20 组全枚举**无解**，这是 306 的独立第二证据路径。

### 3.3 「P ≠ NP」——只能写「没有证明，也不声称」

- `PvsNP/Main.lean` 现在是空 `namespace` + 注释（原 `P_ne_NP := sorry` 已删），所以「全库 import 即带假声明」这条旧风险**已消除**。
- 但**历史审计文件**（`FINAL_CLAIM_AUDIT` §2.8）仍记录着 `sorryAx`，若审稿人读旧文件会以为还在——建议在 artifact 里加一行「已于 12-06 删除，`grep -n sorry PvsNP/Main.lean` 只命中注释」。
- 对外唯一允许的句子：**"We do not prove, and do not claim, `P ≠ NP`; the unconditional results are oracle-relative."**

---

## §4 审稿人最可能打的三枪 + 我们的挡法

### 第一枪：「这是 BGS 1975 加重做已知 PARITY 界，没有新数学，凭什么发表？」

**挡法（不辩解，先认）**：
1. abstract 第一句就写 "The contribution is the formalization, not the mathematics."——把「无新数学」变成前提而不是弱点。
2. 三条可核卖点，全部是文献里没有的**形式化**产物：
   - 三段链**同时**机检：无条件分离（C1）+ 无条件包含（C2）+ 具名条件坍缩（C3），且三段在**不同 oracle** 上，边界写死在定理类型里；
   - exact printers：`d = 0 / 2 / ≥3` 四种打印机的**闭式步数**（`3|ys|+8`、`3m²+6m+1` 等），这是「oracle 调用要先把查询打印出来」这一层的真工程，非形式化文献通常跳过；
   - 每个数字都带**证据类型标签**（定理 / 枚举证书 / 假设），`n = 7` 的 24 就是范例。
3. 如果审稿人仍不接受 formalization 类贡献，那这本就不是目标期刊——**不硬辩**。

### 第二枪：「你的坍缩是条件式，前件没证，所以你什么都没证。」

**挡法（把「条件式」做成卖点）**：
1. 明确三段结构：一条无条件分离、一条无条件包含、一条条件坍缩。**不说**「我们证明了坍缩」。
2. 前件不是黑箱、不是 axiom、不是藏在定义里：`UpspaceSliceGap` 是具名 `Prop`，机器级读法是「每个切片语言由一台预算为 `|x|^d + d` 的空间判定器决定」；且机检等价于 `∀ j q, sliceLang j q ∈ PSPACE`（`SliceGapProbe.lean:101` 双向）。
3. 给**非空真**证据：`SliceGapDecide.lean` 在小规模上机检为真（`SliceGap_small_true`），说明前件不是恒假句子。
4. 给**缺口地图**：`SavitchRelGap.lean` 明写反推还缺 `SliceMemInNP + OraclePSpaceWitness` 两块——审稿人能自己判断难度，而不是怀疑我们藏了东西。
5. 一句话收口："We prove the implication, not the antecedent."

### 第三枪：「`native_decide` / 306 vs 310 / 157 条清单 / 公理计数——你们的信任基和数字对不上。」

**挡法（一张表 + 一条命令）**：
1. 信任基一句话：**3 条内核公理 + 27 条 native 私有公理（9 个模块，全部点名到「文件 / 定理 / 表规模」），0 `sorry` / 0 `admit` / 0 手写 `axiom`**。27 条全在 `Width3Capacity7*` 家族，正文只有 C8 一条主张用到。
2. 数字全部给双向证据：306 有上界 + 可达 + 非空真三件；310 明写「真但松、不可达」，并说明 `arith_tight` 不是见证——**主动交代比被问出来强**。
3. 复现命令写进 artifact：`awk` 数 157、`dirty.tsv` 去重数 27、`verify_all.sh` 129/129（旧清单）→ 需补一次 157 条全量跑（本清单未编译，见 §5）。
4. 预先声明口径差：①清单 **157**（`verify_all.sh` 头已同步），`ARTIFACT.md` §10 的 152 是 00:10 的过期读数；②`exact_max_306` 的 ax 计数 **20**（AXIOM_TABLE 01:05）vs **21**（AUDIT_W3 22:30）——差 1 是 `Tab.dg_le_four` 改成内核 `decide`，投稿前跑一次 `#print axioms` 定案；③裸 `grep sorry` 的 123/1610 是注释，必须写「剥注释后 0」。

### 备用第四枪（一句话挡）：「你们说的 AC⁰ 其实是 NC⁰。」

**挡法**：全部改写成 "bounded (binary) fan-in, constant depth, no nontrivial MOD gates — an NC⁰-type fragment"，并在正文注明与无界扇入 AC⁰ 的区别。这是一击即中的术语问题，**不值得辩，直接改**。

---

## §5 交卷计数与未决项

**可对外主张 k = 11 条**（C1–C11）。其中带 native 信任扩展的 **1 条**（C8），条件式 **1 条**（C3），其余 9 条为无前件或仅有平凡前件（`n ≥ 1` / 结构量词）的无条件陈述。

**不可对外说 m = 9 条**（N1–N9）。

**投稿前必须先做的四件事**（都不需要编译即可确认，除第 3 条）：
1. `ARTIFACT.md` §10 的清单数 152 → **157**（与 `verify_all.sh` 头、AXIOM_TABLE 同步）。
2. `p1_collapse.md` §3.3 的 `AlgCollapseUncond.lean:bgs_collapse` → **`Collapse.lean:122`**。
3. 跑一次 `#print axioms PvsNP.Width3Capacity7Exact.exact_max_306`，把 20 / 21 定成一个数，并回填 AUDIT_W3 与 Summary 头注释。
4. 决定 `Verifier` / `BGSStage` / `Collapse` / `CollapseExactD0Final` 是否进 `verify_all.sh` 清单——现在 **C1、C2、C3 三条头条一条都不在 157 条复现范围内**（已 `grep` 确认四个文件均未收录），审稿人跑 `bash verify_all.sh` 复现不出任何一条主结论。这是全清单最严重的复现缺口，必须修。

**本清单不覆盖**：`Haken*` / `Resolution*` 的更大断言范围（N9）；`n ≥ 9` 的容量数值之数学地位（只登记，不当新界）；`ReadsWithinTheorem`（仅 CI 构建）。

---

_只读作业 · 2026-12-07 · 未编译 / 未改代码 / 未改论文正文_
