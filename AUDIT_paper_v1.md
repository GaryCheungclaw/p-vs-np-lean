# AUDIT_paper_v1 —— 对抗性审稿意见

对象：`paper_v1.md`（commit `77aaf4d`；稿内自称仓库状态 `3a66e0a`）。
方法：把稿子里 **138 处唯一 `file:line`** 全部打印出来对行；其中 **52 处**核到 `theorem/def` 的陈述体（不只看"行号落在某条定理上"）；13 个主数字 + 8 个补充数字逐个 grep；§8 命令逐条实跑；`lake build` 实跑。未改 `paper_v1.md`、未改任何 `.lean`。

实跑记录（本机，`leanprover/lean4:v4.35.0`，`.lake` 已就绪）：

| 命令 | 结果 |
|---|---|
| `lake env lean PvsNP/BarrierSummary.lean` | EXIT 0，无任何输出（该文件 0 条 `#print axioms`） |
| `lake env lean PvsNP/CollapseExactD0Final.lean` | EXIT 0，10 行公理输出，⊆ {propext, Classical.choice, Quot.sound} |
| `lake env lean PvsNP/ParamBlockMachine.lean` | EXIT 0 |
| `lake env lean PvsNP/DagEndToEnd.lean` | EXIT 0 |
| `lake build` | **EXIT 1，32 条 Lean error** |
| `grep -n "#print axioms" …BarrierSummary.lean …AlgCollapseWorld.lean` | BarrierSummary **0 行**，AlgCollapseWorld 30 行 |
| `lake env lean PvsNP/File.lean` | EXIT 1（`no such file or directory`） |
| `grep -n "theorem bgs_collapse " PvsNP/Collapse.lean` | 命中 `:122`，EXIT 0 |

---

## 致命（会被拒）

1. **[`paper_v1.md:4` ↔ `:5` ↔ `:115-117`] 引用基线是假的：稿子声称在 `3a66e0a` 逐条 grep 过，但三条引用所在的文件在那个 commit 不存在。**
   稿 L4 写 "Repository state: commit `3a66e0a`"，L5 写 "All citations … were checked by grep at that commit"。`git cat-file -e 3a66e0a:PvsNP/Q24VsQ18.lean` → `fatal: path … exists on disk, but not in '3a66e0a'`；`PvsNP/SavitchDag.lean` 同样不存在。这两个文件是 **稿子自己的 commit `77aaf4d` 才加的**（`git diff --stat 3a66e0a 77aaf4d` → 只加 `Q24VsQ18.lean`(237 行)、`SavitchDag.lean`(497 行)）。因此 L115–117 的 `Q24VsQ18.lean:78 / :86 / :148` 三处**不可能**在 `3a66e0a` 被核过，"checked by grep at that commit" 是可直接证伪的陈述。
   改法：头部改为 `77aaf4d` 并重跑 grep；或把 Q24/Q18 段降级为"在稿后 commit 补核"。

2. **[`paper_v1.md:54`] `d ≥ 3` 归约归错了定理，头条无条件定理的关键一块没被描述。**
   稿："The case `d ≥ 3` is reduced to the small cases by `printsExactQueryAt_const1` (`PvsNP/CollapseExactD0Final.lean:344`)"。但 `printsExactQueryAt_const1` 的陈述是 `PrintsExactQueryAt s (fun _ => 1)`，即 **`d = 0` 的打印机**（`CollapseExactD0Final.lean:344-345`），与 `d ≥ 3` 无关。实际承担 `d ≥ 3` 的是 `printsExactQueryAt_big (hd : 3 ≤ s.d)`（`CollapseExactBigDSmall.lean:720`）→ `ExactGapBigD_uncond`（`:752`）→ `pspace_subset_OracleP_of_smallD`（`:760`，其证明体是 `pspace_subset_OracleP_unconditional hA ExactGapBigD_uncond`）。稿子既写反了归约方向，又把整段 big-d 机器（本稿最强的工程量之一）漏掉，"Composing the two" 的两件也不是它说的那两件。
   改法：改写为"`d = 0` 由 `printsExactQueryAt_const1` 闭合，`d ≥ 3` 由 `printsExactQueryAt_big` 独立无条件闭合（`ExactGapBigD_uncond`），`d = 1,2` 另有专证；三者合成 `pspace_subset_OracleP_unconditional_final`"。

3. **[`paper_v1.md:94`] 用 **Q18** 的 `w4_normal_laps` 给 **Q24** 的 `savitch_capstone` 的"十四圈"背书 —— 正是稿子自己在 §7.4 承认不能混的那两台。**
   `savitch_capstone` 在 `realTM24 : TM Q24 Alph` 上（`PvsNP/SavitchCapstone.lean:123-131`）。而 `w4_normal_laps : ∀ k : Fin 14, LapCloseable 4 k.1`（`PvsNP/Round15Stuck.lean:213`）里的 `LapCloseable` 定义在 **`realTM18b`** 上（`Round15Stuck.lean:62-63`）。两台机不是一台：`collapse_not_injective`（`Q24VsQ18.lean:148`）、`lift_diverges`（`:86`）都只在说明"它们不同"。Q24 侧真正的对应物是 `RealLap`（`Round15Stuck.lean:66`）与 `realLap_14`（`:138`）。稿子把 Q18 的十四条当成 Q24 收口定理的覆盖证据，审稿人只要把 §4 这句和 §7.4 的"Q24 与 Q18 未统一"并排引用，稿子就站不住。
   改法：这句改成 `realLap_14`/`RealLap` 口径，或明确写"Q18 侧 14 圈、Q24 侧 `realLap_14`，两者数值同、机器不同"。

4. **[`paper_v1.md:92`] "usable lap counts are `k ≤ 2^w − 2`" 与上一句引的 `penultimate_general` 直接矛盾（差一格）。**
   同句前半："`penultimate_general … : ¬ LapCloseable w (2^w − 2)` says the lap before it also fails"，下一句却说"Consequently the usable lap counts are `k ≤ 2^w − 2`"。按稿子自己刚给的记号（`LapCloseable` 的下标就是圈号 `k`），`k = 2^w − 2` **恰恰是被证否的那一格**。真正的口径是：常圈能闭合的是 `k ≤ 2^w − 3`（`lap_closed` 要求 `k + 1 < 2^w − 1`，`PvsNP/SavitchLapClosed.lean:327`；`run_prefix` 要求 `m ≤ 2^w − 2`，`SavitchFullLedger.lean:61`），机器能**到达**的计数器值是 `2^w − 2`。稿子把"能到达的值"和"能闭合的圈号"用同一个 `k` 混写。
   改法："the largest reachable counter value is `2^w − 2`; the last lap that closes normally is `k = 2^w − 3`; `2^w − 2` and `2^w − 1` are both excluded by theorem"。

5. **[`paper_v1.md:96`] 417 被叫 "refined upper bound"、"actual run … seven steps longer" —— 方向整个反了，而这是稿子最想展示的那组数。**
   稿："the refined upper bound is `totalW5Edge = 417`, and the actual run of the edge lap is seven steps longer, `totalW5 31 - totalW5Edge = 7`"。库里的事实相反：`corrected_general`（`PvsNP/StepLedgerGap.lean:258`）的 docstring/命题是"**天真全圈和 = 真账 + `(w + 2)`**"；`corrected_at_w5 : prefixCost 5 31 = (prefixCost 5 30 + 13) + 7`（`:262`）；`naive_ne_actual : 424 ≠ 417`（`:215`）。即 **424 是按公式累加的天真值（= `totalW5 31`），417 是实测的交账值（`prefixCost 5 30 + 13`）**。417 比 424 小 7，不可能是任何上界；实际运行比公式**短** 7 步，不是"长 7 步"。
   改法："the closed-form lap sum overcounts by 7 (`424 = 417 + 7`); the measured handoff takes 417 steps (`prefixCost 5 30 + 13`)；因此端点圈没有闭式，只有分解式 `ledger_424` 与一般等式 `corrected_general`"。

6. **[`paper_v1.md:118`] "The relativization barrier is the separation of some oracle world" —— 库自己的 docstring 明确说"不是"，且 `RelativizationBarrier` 三个字段里没有一个关于相对化。**
   `barrier_relativization := bgs_separation`（`PvsNP/BarrierSummary.lean:45-46`）。同文件 docstring（`:40-42`）写："本定理只是一个存在性分离（一个世界），「相对化论证不足以解决 P vs NP」这句元语句的展开在 `RelativizationBarrier.lean`，**不在本定理内**"。`PvsNP/RelativizationAudit.lean:69-71` 更直接："所谓「相对化屏障」在库里**恰好等于** `bgs_separation`，没有多出任何关于证明的内容"；`relativizing_ne_collapseFamily`（`:84`）的 docstring 说它"**不**说「相对化的证明推不出坍缩」，因为「相对化的证明」在库里没有定义"。再看被称作"barrier package"的 `RelativizationBarrier`（`PvsNP/RelativizationPackage.lean:37-57`），三字段是 `collapse`（条件塌缩）、`no_naive`（`algOracleBit` 像里没有 `upspaceOracle`）、`no_bounded`（无有界呈现）——**没有一条是相对化陈述**。稿子 §1 的 hedge（"formalized in the direction that is provable"）与 §6 这句直陈互相打架，而摘要把它列进"three classical barriers - relativization (unconditional)"。
   改法：摘要与 §6 统一降级为"we formalize the BGS separation half and the fact that the collapse family is not relativizing (which is equivalent to the separation half); we do **not** formalize the meta-statement that no relativizing proof can settle P vs NP"。

## 重要（会被要求大修）

1. **[`paper_v1.md:144-148`, `:157`] `lake build` 在交付目录里实跑失败：EXIT 1，32 条 error，来自两个未跟踪文件。**
   `error: PvsNP/OracleTM.lean:170:83: unsolved goals`（共 4 条）与 `PvsNP/SavitchCellStep.lean:185:12`（共 28 条）。两文件 `git status --short` 均为 `??`；`SavitchCellStep.lean` 的 mtime 是 **今天 21:39**（审稿过程中还在被改）。检查过：`77aaf4d` 里没有任何 tracked 文件 import 它们，所以干净 checkout 大概率能过；但稿子承诺的是"repo builds with Lake … `lake build`"，读者照做必失败，而 L157 又写"was not re-run here"。
   改法：commit 或移走这两个文件；在 §8 写真实的 `lake build` EXIT，并注明只对 `3a66e0a`/`77aaf4d` 的 tracked 树成立。

2. **[`paper_v1.md:151`, `:154-157`] §8 的两条"可复现命令"按字面都不成立。**
   (a) "each cited file ends with `#print axioms` commands, so the axiom set is printed on every check" —— **8 个被引文件根本没有 `#print axioms`**：`BarrierSummary.lean`、`Collapse.lean`、`QueryDiag.lean`、`Relativization.lean`、`SpaceSim.lean`、`TqbfRoute.lean`、`TuringMachine.lean`、`Verifier.lean`。恰好包括承载摘要核心主张的 `Collapse`（`bgs_collapse`）与 `Verifier`（`bgs_separation`），以及 §8 自己点名要 audit 的 `BarrierSummary`。
   (b) "`grep -n "#print axioms" PvsNP/BarrierSummary.lean PvsNP/AlgCollapseWorld.lean` … the expected output is `[propext, …]` for each declaration" —— BarrierSummary 命中 0 行，这条命令给不出它承诺的输出。
   改法：给这 8 个文件补 `#print axioms`（或改口径为"the files listed in Appendix B"），并把 §8 的命令换成真能出结果的。

3. **[`paper_v1.md:112`, `:9`] "Semantics is checked cell by cell" / "row-by-row semantic agreement" 会读成"机器被逐格编译成 DAG"，而仓库里唯一的机器→DAG 结果只到"位向量 + 状态码"粒度，稿子把它整段省了。**
   `dag_eval_agrees`（`PvsNP/DagEndToEnd.lean:84`）确实逐格，但对象是**任意四输入局部规则**，不是 Savitch 机器。唯一的机器→DAG 在 `PvsNP/SavitchDag.lean`（A45，稿子的 commit 才加），其文件头 `:8-14` 明写："⚠️ 对齐粒度：**位向量（逐位读数）/ 块读数（数值）+ 状态码**，不是机器单步的带面逐格"，"断在哪：逐格对齐断在「机器步语义 → 局部规则」这一层"。稿子 §5 一个字没提 A45，于是"cell by cell"在读者眼里自动升格。
   改法：§5 补一段 A45，写明"machine→DAG 只到状态码 127 + 块读数 `some (k+1)` 的粒度（848 ≠ 424，212 ≠ 106）"，并删掉摘要里无条件式的 "row-by-row"。

4. **[前提漏写，4 处]** 下列定理的假设稿子没写，读者会以为是全称命题：
   - `scan_steps_eq_11`（`PvsNP/RewindInductive.lean:185`）要 `hinv : scanInv c`；稿 L99 只说"by structural induction"。
   - `lap_chain_any_w`（`PvsNP/BandAnyWidth.lean:609`）要 `hk : k + 1 < 15`；稿 L101 说"arbitrary band lengths `w ≥ 11` support one lap and then `k` laps"——**k 被卡在 14**，与"arbitrary"直接冲突。
   - `arbitrary_width_full`（`PvsNP/ReadSetBound.lean:160`）要 `h18 : 18 ≤ w`；稿 L102 说"arbitrary width"。
   - `ReadsWithin`（`ReadSetBound.lean:84`）是 **3 个字段**（`bound` / `blank0` / `corridor`），稿 L102/L187 只提了 `bound`（"stays within offset ten"）。
   改法：逐条补上；`lap_chain_any_w` 那句要么改写，要么换一条真任意的定理。

5. **[`paper_v1.md:118`, `:124`] 头条里的谓词一个都没定义。**
   `Algebrizing`（`PvsNP/AlgStatement.lean:59`）、`sepStatement`（`PvsNP/AlgBarrierConditional.lean:59`）、`AlgCollapseWitness`（`AlgBarrierConditional.lean:71`）、`IndistSmallDag`、`Property`、`PrU`、`Large`/`Fast`、`testFn`/`HasDagCircuitOfSize` 在全文没有任何非形式说明（且仓库里共有 `Algebrizing`/`AlgebrizingPos`/`AlgebrizingSharp`/`AlgebrizingOn`/`AlgebrizingOnAlg`/`AlgebrizingOnAlgAsked` 六个同名族谓词，见 `AlgStatement.lean:59`、`AlgWorldSeparation.lean:30`、`AlgSharp.lean:73`、`AlgCollapseWorld.lean:274`、`AlgAW.lean:79,103`——稿子没说是哪一个）；§2 只定义了 TM/PSPACE/DAG。审稿人无法判断"`¬ Algebrizing sepStatement`"到底排除了什么。
   改法：§2 加 6 行"barrier predicates"小表，一句话定义每个谓词。

6. **[`paper_v1.md:104`, `:141`] `421 ≠ 160` 没有定理支撑，只出现在一句注释里。**
   唯一出处是 `PvsNP/Q24VsQ18.lean:39` 的文件头注释"`|Q24| = 229 + 160 + 16 + 16 = 421 ≠ 160 = |Q18|`"；`grep` 全库没有任何 `Fintype.card Q24 = 421` 之类的定理。同文件真正机检的是 `codes_disjoint`（`:158`）：清零入口码 `3000`，且 `∀ s : Q18, s.val < 160`。稿子把它写成已核事实（§4、§7.4 各一次）。
   改法：换成 `codes_disjoint` 的陈述（"the reset-phase code is 3000, outside `Q18`'s range 0..159"），或补一条 `#eval`/`decide` 的基数定理。

7. **[`paper_v1.md:138`] 96 / 50 / 2 / 1 / 149 这组数没有 file:line，且与仓库自带的生成器口径不同。**
   稿子给的口径来自 `PAPER_OUTLINE.md:587`（"已证 96 / 带前提 50 / 定义 2 / 未证 1 = 149 行"），那是**手写 markdown 表的人工计数**；仓库的自动清单 `HEADLINES.md:3` 走的是另一套（"抓取文件 41 个，解析成功 427 条"）。两个数不可比，而 §5 "All citations are of the form `PvsNP/File.lean:line`" 又让读者以为一切都有源码出处。
   改法：写明"counting is over the outline table `PAPER_OUTLINE.md`, not over Lean declarations; the generated `HEADLINES.md` counts 427 entries"，并给出两套口径的换算说明。

8. **[`paper_v1.md:108`] "65536 − 256 = 65280 uncovered functions" 是两个 `by decide` 的减法，不是覆盖性定理。**
   `uncovered_count : 65536 - 256 = 65280`（`PvsNP/GateCountBound.lean:111`）与 `card_ignoring_third : 2^8 = 256`（`:105`）都只是 `norm_num`/`decide` 级算术；文件 docstring（`:88-92`）自己说"「表数 < 65536」是假命题；本卡数的是被覆盖的函数（≤256）"。稿子把纯算术当成"9 门表覆盖不了 65280 个四输入函数"的结构性证据。
   改法：改述为"only 256 of the 65536 four-input functions can be realised (arithmetic shadow of `four_input_needs_more`)：真正的结构定理是后者"。

9. **[`paper_v1.md:120`] "Non-vacuity is proved, not asserted" —— 见证是 `C ≡ univ`，结论在该见证上是 `PrU = 1` 的废话。**
   `not_vacuous = repair_satisfiable`（`PvsNP/NaturalFix.lean:95`），其 docstring（`:86-94`）自述"一致性：新前提集与见证共存（`C ≡ univ` 是模型）……这里记录**可满足性**本身"。可满足性 ≠ 非空性；取 `C = univ` 时密度界 `2^{-cm} ≤ 1` 自动成立。
   改法：改为"consistency: the hypothesis set is satisfiable (witness `C ≡ univ`)；这不是该定量界有用性的证据"。

10. **[`paper_v1.md:11`] 摘要自相矛盾："proves `P ≠ NP`, separates the two classes, or removes a barrier" 全否，但贡献 3 正是"some oracle separates the classes"。**
    同一页里 L11 说"does not … separate the two classes"，L23 说"The separation half, unconditionally: some oracle separates the classes"。审稿人会当成作者不清楚自己在主张什么。
    改法："does not separate P from NP in the unrelativized sense; it does exhibit an oracle world in which the formalized classes differ"。

11. **[缺失标准章节]** 审稿人会要而稿子没有：
    - 与已有形式化的对比（Coq 的 Cook–Levin、Isabelle AFP 的 complexity 条目、其他 Lean 复杂度工程），现在参考文献只有 5 条且全是原始论文；
    - Lean/mathlib 依赖清单（只有 `lean-toolchain` 一行；`lake-manifest.json` 的 mathlib commit 没写）；
    - 全库 `sorry`/axiom 审计口径（现在只报了 4 个文件的抽查，而 `HEADLINES.md` 已有 427 条全量公理审计，反而没用上）；
    - §4/§5 两条工程线一条证明思路都没有（§3.1/§3.2 有，§4/§5 纯清单）；
    - §1 贡献 7 说这两条线"support the above"——仓库里没有任何定理把 DAG/Savitch 线与塌缩定理连起来，这句要删。

## 次要（文字/格式）

1. [`paper_v1.md:5`→`:151`] 引用格式范例 `PvsNP/File.lean:line` 被后文当成真命令抄进 §8：`lake env lean PvsNP/File.lean` 实跑 EXIT 1（`no such file or directory`）。
2. [`paper_v1.md:96`] "It is tight in the constant"：`prefixCost5_le`（`CapstoneW5.lean:183`）已给线性界 `≤ 20k`；`12k²` 在 `k = 30` 是 10800 对真实 404（27 倍松），只有 `k = 1` 取等。源码注释也只说"紧处是 `k = 1`"。
3. [`paper_v1.md:96`, `:141`] 附录 13 行里 15/31/16/7 是 `norm_num`/`decide` 恒等式（`BlockCeiling.lean:444-445`、`ParamBlockMachine.lean:182`、`StepLedgerGap.lean:218`），不构成证据；真正的定理是 `end_lap_fails_general` / `penultimate_general` / `corrected_general`。
4. [`paper_v1.md:99`] "Minimal width is eleven (`min_band_width`)"：该定理只给 `11 ≤ bandWidth`（`BandPrecondition.lean:144`），"最小"还要 `prefix_band_ok`（`:85`，11 格可达）。补一句引用即可。
5. [`paper_v1.md:185`（§7.5）] "The naive bound `HSpace` is false as stated"：被证否的是 `GapHSpaceReal`（`SavitchSpaceBudgetMono.lean:109`），`HSpace` 是另一个 `def`（`SavitchSliceGapFinal.lean:51`）。名词要统一。
6. [`paper_v1.md:100`] "Only the corrected upper bound is general (`corrected_general`)"：`corrected_general` 是**等式**，不是上界。
7. [`paper_v1.md:63`] "every language in `OracleNP A` is either already in `OracleP A` or is a slice"：证明的关键一步是 `OracleP.exists_enum`（任何 `OracleP` 语言都有一个 slice 编号），不是"或是一个 slice"这种描述性说法。
8. [`paper_v1.md:9`, `:47`] "self-delimiting code oracle"：机检的只有单射 `codeQuery_inj`（`CodeOracleRoute.lean:82`）与 `codeQuery_budget_lt_length`（`:114`）；"self-delimiting" 是编码设计的描述，没有前缀码定理。
9. [`paper_v1.md:90`] "The engineering line builds a concrete machine"：实际是 **三台**（`realTM11`、`realTM18b`、`realTM24`），§7.5 只提到 18b 的规格，`realTM11` 全文无名。
10. [`paper_v1.md:96`] "the machine does reach the thirty-first lap (`w5_all_thirty_laps`)"：该定理（`Round15Stuck.lean:190`）说的是 `∀ m : Fin 31`，跑 `prefixCost 5 m` 后读数 = `wrap 5 m`，是**读数**命题；"到达第 31 圈"应引 `w5_top_state`（`:197`）/`w5_top_read`（`:205`）。
11. [`paper_v1.md:113`] "Two caveats are recorded in the development"：两条都是论文自己的免责声明，不是库里的记录；措辞会让人以为有对应定理。
12. [`paper_v1.md:104`] `same_trace_both`（`MainTableW5.lean:152`）比的是**交账圈**（`k = 14 / 30`）的前 6 个状态码，不是常圈；稿子只说"both lines traverse the same state-code sequence"，没说这是端点。

## 通过项（抽查中确认没问题的）

- 138 处唯一引用全部落在真实声明上（无一跳到空行/注释/别的定理）；**52 处核到陈述体，46 处强度一致**（6 处不符即上面致命/重要所列）。
- **13 个主数字全部在引用行存在**；其中 11 个语义正确：305（`SavitchK14:144`）、12（`CapstoneW5:125,193`）、106（`GeneralLocalRule:110`）、318（`SpaceTimeDagGen:224`、`DagEndToEnd:156`）、15/31（`BlockCeiling:444-445`）、11（`RewindInductive:185`）、34（`BandAnyWidth:517`）、424（`StepLedgerGap:208`）、7（`:218`）、14（`SavitchK14:130`）、30（`CapstoneW5:113`）；错 2（417 的"上界/实际"方向、424 的"actual"）。
- 补充数字 713 / 404 / 127 / 2003 / 16 全部对上（`SavitchK14:148`、`CapstoneW5:135`、`BandAnyC:359,382`、`ParamBlockMachine:182`）。
- 公理口径抽查通过：4 个代表文件 EXIT 0，输出只有 `propext` / `Classical.choice` / `Quot.sound`，无 `sorryAx`。
- 口径干净：全文 `P ≠ NP` 只在否定语境出现；无 "breakthrough" / "significant" / "proof that" 式表述。
- `savitch_capstone` 的三条结论逐字正确（状态 `127`、块 `some k`、`221 + prefixCost 4 k + 22k`，`SavitchCapstone:129-131`）；`capstone_w5`（`CapstoneW5:113-116`）同样逐字正确。
- `natural` 的密度/余密度两个界逐字正确（`BarrierSummary:68-89`）；`algebrization` 两条都是蕴含、前件未证，稿子说法准确（`BarrierSummary:114-124`）。
- DAG 规模链全对：`106·t·(2t+1)`（`SpaceTimeDagGen:224`）、`≤ 318t²`（`DagEndToEnd:52`）、余量 `106t(t−1)`（`:62`）、`t = 1` 时 318 且 `≠ 27`/`≠ 106`（`SpaceTimeDagGen:337`、`DagEndToEnd:156`）。
- §4 最后一个 Q24/Q18 段与 §7.4 本身是准确的（`collapse_not_injective`、缝在 `127`、`14 = 2^4 − 2`），问题只出在 §4 前半段与 421。

---

**给作者的优先级建议**：致命 1/3/5 是"读者 10 分钟内能证伪"的硬错，先修；致命 2/4/6 涉及头条定性，紧接着修；重要 1/2/4/5 与 §8 一起改。致命六条没清完不建议投。

**报告**：致命 6 条；重要 11 条；次要 12 条｜抽查 52 处引用，强度不符 6 处｜数字核 21 个（13 主 + 8 补），错 2、无出处 1｜可复现命令：4 个文件 EXIT 0，`lake build` **EXIT 1（32 error，2 个未跟踪文件）**，§8 的 grep 命令对 BarrierSummary 空输出｜commit `P5 对抗审计paper_v1`｜本文件 131 行｜自查：未发现自夸句；本审计对稿子"零 sorry / 公理干净"这类卖点做了正面核实，其余一律按可证伪标准处理。
