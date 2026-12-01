# 第二步收口 · 状态总账（S2-N114）

> 写于 HEAD `31231a2` ＋ 本卡的两个新文件。
> 机检口径：`lake env lean PvsNP/SecondStepLedger.lean` → **EXIT=0**，零 error / 零 warning；
> 本卡新增四条连接定理的 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`。
> 本文件**只记账**，不改任何已存在文件。

一句话：**三道屏障的「分离/矛盾」头条都已机检；但没有任何一条是无条件的屏障定理——**
相对化的分离方向无条件、塌缩方向缺 Savitch；自然证明与代数化都还是「假设 ⇒ 矛盾」。

---

## 第一步（闭合塌缩定理）— 状态

**状态：条件式闭合。** 封面定理：

- `PvsNP.bgs_collapse : UpspaceSliceGap → ∃ A, OracleP A = OracleNP A`（`Collapse.lean`）。
  前提 `UpspaceSliceGap` 是显式 `def`（`Collapse.lean:109`），不是注释。
- `PvsNP.pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`
  （`CollapseExactD0Final.lean:388`）——**无条件**，这是腿一的地基。

**缺口（具名）：** `SliceGapFor codeOracle2`（`TqbfRoute.lean:130`）。N106 已机检等价于
「每个切片语言都落在 PSPACE」（`SliceGapProbe.lean:101`，
`sliceGapFor_iff_forall_slice_mem_pspace`），而主格正是 `NP^PSPACE ⊆ PSPACE`，
即 **Savitch**。仓库没有非确定性机器模型（N106 普查），N111 卡（`SavitchCore.lean`）
**没有产出文件**（见缺陷 D9）。

**对外铁律（沿用 Gary 2026-11-29 口径）：** 只能说「用 Lean 4 形式化验证了一个
复杂度塌缩定理（BGS 方向）」，不能说证明了 P ≠ NP。

---

## 第二步 · ① 相对化 — 状态

**已证（无条件）：**

| 定理 | 文件:行 | 内容 |
|---|---|---|
| `bgs_separation` | `Verifier.lean:75` | `∃ B, OracleP B ≠ OracleNP B` |
| `pspace_subset_OracleP_unconditional_final` | `CollapseExactD0Final.lean:388` | `PSPACE ⊆ P^{codeOracle2}` |
| `relativization_gives_alg_collapse_free` | `SecondStepLedger.lean`（本卡） | `¬ Relativizing (fun A => P^A = NP^A)`：坍缩命题不相对化 |

**条件式（一格就够）：** `exists_collapse_of_sliceGap`（`RelativizationBarrier.lean:182`）：
`SliceGapFor codeOracle2 → ∃ A, P^A = NP^A`。本卡把它与 `bgs_separation` 并成
`two_oracles_coexist`（同一前提下两件事同时成立）。

**缺口（具名，按依赖顺序）：**

1. `SliceGapFor codeOracle2` —— 唯一数学缺口，等于 Savitch（见第一步）。
2. 反向（坍缩 ⇒ SliceGap）需要两块额外机器（N106）：`RelativeDecidersInP A`、`SpaceInterp A`；
   仓库内只有 `SliceGapFor ⇒ 坍缩` 一个方向，`not_sliceGapFor_codeOracle2_of_no_collapse`
   只是逆否，不含反向信息。
3. N111 卡未执行 ⇒ 没有任何 `Reachable`/二分可达性的 Savitch 核心。

---

## 第二步 · ② 自然证明 — 状态

**已证（全部机检，零 sorry）：**

| 定理 | 文件:行 | 内容 |
|---|---|---|
| `Natural.natural_barrier_dag_closed` | `NaturalFinal.lean:229` | 旧头条：六件假设（`NaturalAgainstPPoly` + 桥 + `h0` + `∀c` 安全）⇒ False |
| `NaturalMinimal.natural_barrier_dag_minimal` | `NaturalMinimal.lean:141` | 一层 `LayerBarrierData` + 一层 `SecureAgainstSmallDag` ⇒ False |
| `NaturalMinimal.layerData_of_closed_hypotheses` | `NaturalMinimal.lean:177` | 旧假设 ⇒ 存在一层数据；`Constructive` 与 `h0` **不进证明** |
| `NaturalMinimal.natural_barrier_dag_closed_no_constructive` | `NaturalMinimal.lean:218` | 去掉 `Constructive`/`h0` 的旧头条 |
| `NaturalMinimal.strict_weaker_counterexample` | `NaturalMinimal.lean:361` | 具体 `C`：一层数据成立而 `Large` 假 ⇒ 新假设严格更弱 |
| `natural_barrier_excludes_poly_test` | `SecondStepLedger.lean`（本卡） | `∀ C c m, 一层数据 → 一层安全 → False`（对外版） |

**缺口：**

1. `LayerBarrierData` 与 `SecureAgainstSmallDag` 都是**前提**：没有无条件的小判定器、
   没有无条件的「与均匀不可区分」。屏障定理在文献里本来就是条件式的，这不是缺陷——但
   **不能**读成「自然证明路线被排除了」。
2. 安全性假设不能弱到「某一层一个测试」以外（`IndistinguishableAt` 已是最小；
   `natural_barrier_dag_minimal_self`，`NaturalMinimal.lean:118`）。
3. 四条必要性反例（`data_alone_not_false` :367 / `large_needed` :373 /
   `escape_needed` :387 / `small_needed` :403）说明三件数据 + 安全**一件都不能删**；
   要再弱化只能换模型，不是删假设。

---

## 第二步 · ③ 代数化 — 状态

**已证（全部条件式或诊断项）：**

| 定理 | 文件:行 | 内容 |
|---|---|---|
| `algebrization_barrier_of_one_alg_world` | `AlgBarrierConditional.lean:113` | 一个**代数**世界坍缩 ⇒ `¬ Algebrizing sepStatement` |
| `algebrization_barrier_of_collapse_world` | `AlgBarrierConditional.lean:123` | 同上，见证打包成 `AlgCollapseWitness` |
| `algebrization_barrier_of_alg_collapse_world` | `AlgBarrierConditional.lean:136` | `∃` 代数坍缩世界 ⇒ 不可代数化证明 |
| `AlgWorldSeparation.AlgebrizingPos` | `AlgWorldSeparation.lean:30` | 补 `0 < nbits` 的严格版谓词 |
| `algebrizing_implies_algebrizingPos` | `AlgWorldSeparation.lean:36` | 软版 ⇒ 严格版 |
| `alg_barrier_needs_alg_world` | `SecondStepLedger.lean`（本卡） | `¬ Algebrizing sepStatement ↔ ∃ 代数坍缩世界` |

**缺口（具名）：**

1. **① 与 ③ 之间没有桥**：相对化的坍缩见证是**任意** oracle，代数化屏障要求见证落在
   `algOracleBit` 的像里（`AlgCollapseWitness`，`AlgBarrierConditional.lean:65`）。
   任意坍缩 ⇒ 不可代数化 **推不出来**，§8 把它登记为 `def`，不是定理。
   本卡的 `alg_barrier_needs_alg_world` 把「必要性」精确成 `↔`，同时注明该 `↔`
   部分依赖软版定义偏弱（见缺陷 D2/D3）。
2. 代数 oracle 求值进 PSPACE 的机器：N113 卡（`AlgOracleSpace.lean`）**未产出**；
   实测估价 2,600–3,800 行（`ALGEBRAIZATION.md` 缺口 ①）。
3. 代数查询复杂度下界：全库无，全球无 Lean 版。
4. `mulExt` 系数的一般情形：N112 卡（`MobiusInversion.lean`）**未产出**，仍只有
   「0/1 值 + 经 ℤ 因子化」一档。
5. 软版 `Algebrizing` 的定义本身偏弱（漏 `0 < nbits`；收 `fun _ => False`）——
   这是定义缺陷，不是证明缺口。

---

## 今天新发现的缺陷清单（每条带文件:行 ＋ 机检定理性）

> 口径：「今天」＝ 2026-12-01 至 12-02 这轮（N101、N106、N107、N109、N110 与本卡）。

**D1 · 交接卡定理名两处写错（本卡发现）**
`PvsNP.NaturalFinal.natural_barrier_dag_closed` 不存在，真名 `PvsNP.Natural.natural_barrier_dag_closed`
（`NaturalFinal.lean:229`，命名空间是 `PvsNP.Natural`）；`PvsNP.AlgBarrierConditional.algebrization_barrier_of_one_alg_world`
不存在，真名 `PvsNP.algebrization_barrier_of_one_alg_world`（`AlgBarrierConditional.lean:113`）。
机检证据：`SecondStepLedger.lean` 用真名 `#check` 全过；用卡里的名字 Lean 报 unknown declaration。
教训：卡片里的名字也必须先 `grep`。

**D2 · `Algebrizing` 漏 `0 < nbits`（N109）**
定义在 `AlgStatement.lean:59-62`，没有正性前提。`nbits = 0` 时代数 oracle 退化：
`encQuery_zero`（`AlgWorldSeparation.lean:37`）、`algOracleBit_zero_apply_of_ne_nil`（:54）、
`algOracleBit_zero_eq_iff`（:103）机检；并证伪 R1 原话「任意 `f g` 逐点相等」
（`r1_pointwise_equal_claim_false`，:123）。补丁谓词 `AlgebrizingPos`（:30）。

**D3 · `Algebrizing_not_impl_relativizing` 被当成 AW 实质内容登记（N109）**
`AlgStatement.lean:88` 是 `def`；`algebrizing_not_impl_relativizing_trivially`
（`AlgWorldSeparation.lean:192`）三行证出（取 `S := fun _ => False`）。
结论：软版 L1 不能承载 AW；该命题只是退化性诊断（注释已于 `c427ff4` 更正）。

**D4 · 卡 ③ 原样形状符号写反且不可满足（N109）**
`separation_shape_unsatisfiable`（`AlgWorldSeparation.lean:177`）：恒 false 的 `f` 的代数 oracle
恰是 `⊥`，故「所有代数 oracle 满足 ∧ `⊤` 满足 ∧ `⊥` 不满足」不存在。
`exists_world_separating_statement`（:158）形状正确但内容空洞。

**D5 · 条件式屏障的「代数见证」不能省（N110）**
`algebrization_barrier_of_collapse_world`（`AlgBarrierConditional.lean:123`）必须要
`AlgCollapseWitness`；「任意坍缩 ⇒ 不可代数化」在 §8 只登记为 `def`。
本卡补 `alg_barrier_needs_alg_world`（`SecondStepLedger.lean`）把它精确成 `↔`，并注明
成立的一部分原因是软定义偏弱——**不许**把它读成 AW。

**D6 · 解释器总时间不是多项式（N104）**
`InterpCost.no_unconditional_polynomial`（`InterpCost.lean:290`）：
`∀ D, ∃ n t, t = 2^n ∧ (n+1)^D < totalBudget t n n`。
所以只能说「每步是当前空间的多项式」（`runCost_le_budget`，`InterpCost.lean:198`），
不能说「总时间多项式」。这是定理级反例，不是措辞问题。

**D7 · 自然屏障旧头条的六件假设有六件不被消费（N107）**
`layerData_of_closed_hypotheses`（`NaturalMinimal.lean:177`）把证明收紧到一层；
`natural_barrier_dag_closed_no_constructive`（:218）去掉 `Constructive` 与 `h0`；
`strict_weaker_counterexample`（:361）证新假设严格更弱（`propHalfAt1`：一层数据成立、`Large` 假）。
⇒ 任何文档照抄六件假设都是夸大（定理没错，是口径错）。

**D8 · N101 审计抓到的四条「名不副实」（`ae41395` 已只改注释）**
`carry_tradeoff`（`CarryTradeoff.lean:362`）= 四条独立事实并置（第三项 `rfl`），不是权衡；
`C_cannot_deliver_three`（:338）真因是「读啥写啥」（`C_write_is_read`），与 2 状态无关；
`blockWidth` 的「`⌈log₂ m⌉`」标签错（`blockWidth 4 = 3`；最小性刻画见
`CarryTradeoffSharp.blockWidth_spec`）；B 栏 `D·s·(s+2)` 是 `def BSteps` 不是 `run` 实测。
定理名与陈述未动，只有注释被修。

**D9 · 三张卡零产出（N111/N112/N113）**
`PvsNP/SavitchCore.lean`、`PvsNP/MobiusInversion.lean`、`PvsNP/AlgOracleSpace.lean`
均不在 `PvsNP/` 目录（`ls | grep` 无）。三个缺口因此仍是缺口，不是「已交给下一位」。

**D10 · HEAD 的构建产物不含最新两个代数化模块（流程缺陷）**
`.lake/build/lib/lean/PvsNP/AlgWorldSeparation.olean` 与 `AlgBarrierConditional.olean`
在 HEAD 缺失（`lake env lean` 只类型检查、不落 olean），所以「全库 N jobs 全绿」不能覆盖
HEAD 新增文件。本卡为让 `#check` 通过，用 `lean -o` 单文件补了这两个 olean（未跑 lake build）。
（S2-N115 已补：`lake build PvsNP.AlgWorldSeparation PvsNP.AlgBarrierConditional` 成功落盘，见 D11 附注。）

**D11 · `Algebrizing` 的 `nbits=0` 影响面登记（S2-N115；不改定义）**
`Algebrizing`（`AlgStatement.lean:59-62`）对 `nbits` 无约束；`nbits=0` 时 `algOracleBit p 0 m f`
退化（非空串恒 `false`、空串只剩 `f` 零向量一位——`encQuery_zero` / `algOracleBit_zero_apply_of_ne_nil`
/ `algOracleBit_zero_nil` / `algOracleBit_zero_eq_iff`，`AlgWorldSeparation.lean:37-132`）。
严格版 `AlgebrizingPos`（`AlgWorldSeparation.lean:30`）与 `algebrizing_implies_algebrizingPos`（:36）已机检备好。

**口径**：只有「结论对 `algOracleBit p nbits m f` 在 `nbits=0` 处做实质断言、把它当『代数世界』」算**危险**；
把 `Algebrizing` 当不透明 `Prop` 做结构推导（不碰具体 `nbits`）算**安全**。

软版 `Algebrizing` 在 **9 个 `.lean` 文件、29 个定理/假设级使用点**（纯注释提及不计）。

**危险用法：9 处（`nbits=0` 把退化 oracle 当代数世界）＋ 1 个使能 `def`：**

| # | 位置 | 形态 | 危险点 |
|---|---|---|---|
| 0 | `AlgBarrierConditional.lean:65` `AlgCollapseWitness`（def，使能） | `∃ p nbits m f, A = algOracleBit p nbits m f` | `∃` 含 `nbits=0` ⇒「代数坍缩世界」含退化 oracle |
| 1 | `AlgBarrierConditional.lean:116` `algebrization_barrier_of_one_alg_world` | 取任意 `(p nbits m f)` | `nbits=0` 时「代数世界坍缩」其实是退化 oracle 坍缩 |
| 2 | `:126` `algebrization_barrier_of_collapse_world` | 经 `AlgCollapseWitness A` | 见证可退化为 `nbits=0` |
| 3 | `:138` `algebrization_barrier_of_alg_collapse_world` | `∃` 代数坍缩世界 | 同 #0 |
| 4 | `:151` `algebrizing_separation_at_alg` | 结论 `∀ p nbits m f, P^Ã ≠ NP^Ã` | `nbits=0` 处对退化 oracle 断言分离 |
| 5 | `:158` `no_alg_collapse_of_algebrizing` | 「不存在代数坍缩世界」 | 排除了 `nbits=0` 退化见证 ⇒ 比字面弱 |
| 6 | `:172` `algebrizing_forces_collapse_everywhere` | 同 #4 实例化 | `nbits=0` 计入 |
| 7 | `:183` `bgs_oracle_collapses_of_alg_collapse` | 同 #4 实例化 | `nbits=0` 计入 |
| 8 | `:208` `collapse_barrier_ledger` | 结论里 `∀ p nbits m` | `nbits=0` 计入 |
| 9 | `SecondStepLedger.lean:141` `alg_barrier_needs_alg_world` | `¬Algebrizing ↔ ∃ A, AlgCollapseWitness A ∧ 坍缩` | `←` 用到的见证可退化为 `nbits=0` |

**安全用法：20 处（结构推导、不碰具体 `nbits`）：**
`AlgStatement.lean:59`(def) / `:71` `relativizing_implies_algebrizing`（对含 `0` 的全部 `nbits` 为真，本就正确）/ `:89` `Algebrizing_not_impl_relativizing`（D3，`fun _ => False` 平凡，与 `nbits` 无关）/ `:106` `subsetStatement_algebrizing`；`AlgSharp.lean:94` `algebrizing_implies_algebrizingSharp` / `:110` `algebrizing_of_sharp_of_witness`；`AlgSharpCounter.lean:100/114`；`AlgAW.lean:223/229`（软 ⟹ OnAlg，纯结构）；`AlgAskedVsSoft.lean:62/72/78/79`；`AlgWorldSeparation.lean:36` `algebrizing_implies_algebrizingPos`；`Regression.lean:130/160/161`（复述）；`AlgBarrierConditional.lean:91` `algebrizing_alg_failure_kills_all`（一般 `S`，结构）+ `:235` `unrestricted_collapse_barrier`（登记型 `def`，不含 `algOracleBit`）。

**结论：不动定义。** 理由：
1. 改软定义会波及 9 个 `.lean`、29 个定理级使用点，并**破坏**本就正确、对含 `0` 全部 `nbits` 成立的 `relativizing_implies_algebrizing`（须重证），代价远大于收益；
2. 真正被 `nbits=0` 污染的仅 9 处，全部集中在 `AlgBarrierConditional.lean`（8）与 `SecondStepLedger.lean`（1），加上一个使能 `def` `AlgCollapseWitness`；
3. 现成修补件齐备且都是「新增谓词」而非改旧定义：对外凡说「代数世界」处改用 `AlgebrizingPos`，或给 `AlgCollapseWitness` 加 `0 < nbits`，即可把退化情形挡在外面。
**影响文件数：** 动定义 = 9 个文件（全改 + 1 条定理重证）；不动 = 0 个文件（仅本登记，对外口径改用 `AlgebrizingPos`）。

> 附（S2-N115）：D10 的构建产物已补——`lake build PvsNP.AlgWorldSeparation PvsNP.AlgBarrierConditional`
> 成功（oleans 落盘，00:54）；`lake env lean PvsNP/SecondStepLedger.lean` **EXIT=0**，四条连接定理
> 公理仍 ⊆ `propext / Classical.choice / Quot.sound`。

> 附（S2-N118）：**D11 已修**。上面表格保留为**修复前**的登记快照，现状如下。
> * `AlgCollapseWitness`（`AlgBarrierConditional.lean:71`）的 `∃` 里加了 `0 < nbits`；
>   展开版 `algCollapseWitness_iff` 同步，新增守门定理 `algCollapseWitness_ne_zero`（`:90`）。
> * `AlgBarrierConditional` 的 8 条主定理全部重新过（`lake env lean` EXIT=0，`lake build PvsNP.AlgBarrierConditional` EXIT=0）；
>   直接消费见证的 3 处（`:146` / `:159` / `:181`）中，仅 `:146` 多解构出一个 `hnb`
>   （证明不用它，已在代码注释里写明原因：`algebrization_barrier_of_one_alg_world` 对任意 `nbits` 成立，
>   退化 `nbits=0` 情形仍由它直接覆盖）；另两处只做转发、不拆见证。其余 5 处不经过见证，签名不变。
> * `SecondStepLedger` 的 `alg_barrier_needs_alg_world` 改为
>   `¬ AlgebrizingPos sepStatement ↔ ∃ A, AlgCollapseWitness A ∧ 坍缩`。
>   **软版 `¬Algebrizing` 的 `↔` 不能保留**：`push Not` 只能拿到「原 `nbits`（可能为 0）」处的坍缩，
>   补不出 `0 < nbits`（`nbits=0` 的 oracle 在空串上可答 `true`，任何正位宽 oracle 在空串上恒答 `false`，
>   故它不在正位宽像里）——这正是 D11 说的「退化见证冒充代数世界」。
> * 公理自检仍只有 `propext / Classical.choice / Quot.sound`（两文件 `#print axioms` 全过）。
> * commit：`S2-N118`（`git log --oneline --grep=S2-N118`）。

**D12 · 两套 `NTM` 并存（S2-N123 已消除，留档）**
N116 的 `PvsNP/NondetTM.lean`（`NTM` 带 `blank/inp/start/accept/stepN` + `NStep/NRun/NAccepts/cfgAdj`）
与 N117 在 `PvsNP/CfgCode.lean` §7 的 local 临时版（`NTM` 带 `reject/δ` + `nmove`/`cfgAdj`）
曾并存。**已合并**：`CfgCode.lean` 改为 `import PvsNP.NondetTM`，删掉 local `NTM`/`nmove`/`cfgAdj`，
`cfgAdj_bound` 重述在 `NTM.cfgAdj M encCfg decCfg (encCfg a)` 上（显式界与 `nS+1` 不变，强度不降）。
两者语义差一条：N116 的 `NStep` 在**接受态自环**（local 版跟 `δ` 走）；对界无影响（自环落点为 `a`，
`ha` 已界住）。合并后 `cfgAdj_bound` 需 `[DecidableEq Q]`（`NStep` 的 `if` 要求，非数学前提）；
`PvsNP/CfgCode.lean` 无下游（`grep import PvsNP.CfgCode` 零命中），不影响他文件。
`lake env lean PvsNP/CfgCode.lean` EXIT=0，公理 ⊆ `propext / Classical.choice / Quot.sound`。

---

## 不许对外说的三句话（虚假声称黑名单）

1. **不能说「证明了代数化屏障」。** 只有条件式：`algebrization_barrier_of_one_alg_world`
   吃「一个**代数**世界坍缩」这个前提；无条件的代数化屏障在库里不存在，AW 定理也没证。
2. **不能说「解释器总时间多项式」。** `no_unconditional_polynomial`（`InterpCost.lean:290`）
   机检地否证了统一固定次数界；能说的只有「每步多项式」。
3. **不能说「`Algebrizing_not_impl_relativizing` 是成果」。**
   `algebrizing_not_impl_relativizing_trivially` 三行可证，它证明的是软版定义太弱。

追加三条（同样禁止）：

4. 不能说「`∃A, P^A = NP^A` 已证」——只有 `exists_collapse_of_sliceGap`，
   缺 `SliceGapFor codeOracle2`（= Savitch）。
5. 不能说「自然证明屏障无条件成立」——`natural_barrier_dag_minimal` 吃一层数据 + 一层安全。
6. 不能说「`carry_tradeoff` 证明了状态数与步数的权衡」——它是四条事实的并置。

---

## 收口判定

**现在是「收口」还是「还差一件」：** 文档与总账可以收口（三个屏障的头条都已并排、
名字已机检、缺陷已具名）；但**第二步整体还差一件**：`SliceGapFor codeOracle2`
（= Savitch 核心）。补上它，相对化才真正闭合；代数化则还差「代数 oracle 求值进 PSPACE
的机器」这一件（外加软定义本身的修补，N109 已写明）。

---

# 附录 A · 2026-12-02 凌晨：Savitch 链（N111–N129）

本节只登记，不改上面任何结论。

## A.1 已落盘（每条都单独 commit、单独 `lake env lean` = 0）

| 文件 | 行数 | 内容 | 它补的是哪一格 |
|---|---|---|---|
| `SavitchCore.lean` | 500 | `Reachable ↔ ∃k, Dbl`；`Reachable ↔ Dbl (log₂n+1)`；`frameBits`/`doublingSpace` 显式 | 图论核心 |
| `SavitchBudget.lean` | 363 | `DblT`（≤ 2^k 游走）↔ `WalkLen`，双向 | 带预算 |
| `DblLoop.lean` | 360 | `findMid` + 循环位账（`log₂n + 4` 位） | 枚举层 |
| `DblEval.lean` | 449 | `evalDbl` 递归判定器；`=true ↔ Reachable`；栈深 = `(k+1)·frameBits` | 递归层 |
| `DblStack.lean` | 400 | `Frame`/`Stack`、`StackInv`、`depth ≤ K+1`、`stack_bits_le` | 栈形状 |
| `DblBridge.lean` | 180 | `evalDbl = dblB` 逐点（消双胞胎） | 一致性 |
| `NondetTM.lean` | 497 | `NTM`/`NStep`/`NRun`/`NAccepts`；`det_as_ntm_accepts` | 非确定语法层 |
| `CfgCode.lean` | 400 | `encCfg` 单射 + 显式指数界 + `cfgAdj_bound` | 格局编码 |
| `SpaceGrowth.lean` | 328 | 单步 `= space ∨ +1`；`t` 步 `≤ |x|+1+t` | 逐格局空间 |
| `SpaceAccounting.lean` | 317 | `log₂(encCfg) ≤ nQ + nS·logCell nΓ + 2`；拼 `doublingSpace` | 空间算术 |
| `OpenGaps.lean` + `OPEN_GAPS.md` | 200 + 119 | 六块缺口全部只作 `def` 登记 | 单一事实来源 |

## A.2 仍然没有的（说清楚，别被上面的表骗了）

1. **那台真机**：`DblEval`/`DblStack` 是函数与栈形状，**不是** `TM` 转移表；
   「栈机运行 ↔ `evalDbl` 的模拟等价」**没证**。
2. **`O(log² n)` 工作带**：`doublingSpace` 的账是**递归深度 × 帧宽**，
   不是「一台输出机只用 `O(log²n)` 工作带」的机器定理。
3. **`SliceGapFor codeOracle2` 仍未被无条件产出**。上面十一件都是它的**零件**。

## A.3 两处口径必须一直带着说

- 「Savitch 的图论核心已机检」✅；「Savitch 定理已机检」❌。
- 「空间 = |x| + O(时间)」（带子格数）✅；「NP^PSPACE ⊆ PSPACE 已证」❌。

---

# 附录 B · D13（2026-12-02 01:25 机检）：26 条「自然证明屏障头条」是真空真

**来源**：远端 R2 只读分析提出 F1，本地 N130 机检证实并修正量词。证据文件 `PvsNP/SecureDagUnsat.lean`（302 行，commit `e7834ff`，EXIT=0）。

## B.1 事实

```lean
theorem large_secure_witness_false :
    -- 同一层上「largeness + 见证 h ∉ C m + SecureAgainstSmallDag C c n₀」= False
theorem secureAgainstSmallDag_all_univ :
    -- c ≥ 1 且 SecureAgainstSmallDag C c n₀ ⇒ ∀ m ≥ n₀, 1 ≤ m → C m = univ
```

**机制**：单点测试 `S := {f | f a = true}`（点 `a : Fin m → Bool`）
DAG 规模 = 1（`hasDag_var`），`PrFunSet S = 1/2`，故 `advPoint S h = 1/2` 对**任意** `h`；
而安全假设要求 `advPoint ≤ (1/2)·2^{-c·m} ≤ 1/4`。矛盾。

**推论**：任何「该层有 escape/见证 + hsec」的屏障定理，前提都不可满足 ⇒ **真空真**。

## B.2 影响面（26 条，逐条已核签名）

`natural_barrier_secure_dag`、`natural_barrier_secure_dag_layer`、`natural_barrier_dag_closed_ge1`、
`no_natural_property_dag_closed_ge1`（×2 文件）、`no_natural_proof_dag`、`no_natural_property_dag`、
`natural_barrier_dag_of_natural`、`natural_barrier_dag_closed`、`natural_barrier_dag_closed_at`、
`natural_barrier_dag_minimal`、`natural_barrier_dag_closed_via_minimal`、
`natural_barrier_dag_closed_no_constructive`、`closed_from_no_constructive`、
`natural_barrier_both`、`natural_barrier_inf`、`natural_barrier_large_weakuseful`、
`natural_barrier_single`、`natural_barrier_both_of_single`、
`natural_barrier_secure_dag_layer_weak`、`no_natural_property_dag_closed_final`、
`no_natural_property_dag_closed`（×2）、`no_natural_property_dag_closed_weak`、
`..._via_weak`、`natural_barrier_excludes_poly_test`（∀ 抬升版）。

`c = 0` 那半边同样活不下来：`c·m = 0` 时 largeness 自己就逼 `C m = univ`（`eq_univ_of_large_at_zero`）。

`m = 0` 时单点测试恰好打平（界也是 `1/2`），故核心那步要 `1 ≤ m`；但命上述定理的 `m` 均可取 `≥ 1`。

## B.3 这意味着什么（口径）

- 这些定理**不是错的**（真空真也是真），但它们**不承载 RR 的内容**：
  「小电路 ⇒ 可区分」这一步没有在证明里起作用（N119 早已查出 `hsize` 未被使用，`NaturalNoGo:87` 写成 `_hsmall`）。
- **不能说**「本库机检了自然证明屏障」。能说的是：「屏障的形式陈述已机检，但其前提在本库定义下不可满足，
  因此不构成 RR 定理的实例化」。
- **不是**我们定义错了`SecureAgainstSmallDag` 的强度问题：它要求「任何小测试都分辨不出**任何** `h ∉ C m`」，
  而单点测试对任意 `h` 都有 1/2 优势 —— 这条假设本身就是过强的。要修，得把 1/2 的界改成随测试密度浮动，或只在「随机 `h`」上要求（即退回 RR 的平均情形）。

## B.4 待办（下一步，未做）

1. 给 `SecureAgainstSmallDag` 一个**可满足**的替代（概率化口径：对随机 `h` 期望优势），重证一条屏障；
2. 或按 N107 的 `LayerBarrierData` 路线，明确「层数据 + 逃逸」是**假设**而非推导，并停止把 26 条称为屏障。

## B.5 修复进展（2026-12-02 01:32，`PvsNP/NaturalRepair.lean`，380 行，commit `36b2152`）

三条候选的机检结论：

| 口径 | 结果 |
|---|---|
| (P) 概率化（对随机 `h ∈ C m` 期望） | **仍不可满足**（`probSecureDag_false`）：单点测试在 `C m` 上的平均优势恒 1/2，与 h 无关 |
| (Q) 密度浮动 | 二分引理机检（`densitySecureDag_dichotomy`）；终局矛盾只到「论证」 |
| (S) 分布化（`C m` 条件均匀 vs 全局均匀） | **有模型**（`repair_satisfiable`，`C ≡ univ` 或 `C ≡ ∅`），且 `repair_satisfiable_large` 同时 largeness |
| (R) 只对 `S = C m` | 可满足但它自己逼 `C m = univ`，小电路从未进入，等于 D13 更弱前提版 |

选 (S)。已证：`indistSmallDag_implies_nearly_all` —— (S) + **小 DAG 判定器（真正被消费）** + 该层非空
⇒ `PrU C m ≥ 1 - (1/2)·2^(-c·m)`。以及 `indistSmallDag_implies_codensity`、`indistSmallDag_bit_marginal`。

**口径（重要）**：
- 这是**换口径**，不是复原。原 26 条头条**不能**原样搬到 (S) 上。
- RR 完整屏障（自然性质 ⇒ 无 PRF）**仍未形式化**，库里没有 PRF。
- 「小电路 ⇒ 可区分」只做到「该层接受率 ≥ 1−ε ⇒ 几乎全函数」，止步于此。

## B.6 (S) 口径的机检落地（2026-12-02，`PvsNP/D13Ledger.lean`，134 行，commit `31b2c47`）

单文件 `lake env lean PvsNP/D13Ledger.lean` EXIT=0，零 error / 零 warning，零 sorry，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。三件事：

1. **降级清单进库**：`d13Headlines : List String` 逐字抄录 B.2 的 24 个名字、26 条出现；
   `d13Headlines_length : d13Headlines.length = secondaryStepAppendixBHeadlineCount`（`rfl`，=26），
   `d13Headlines_eraseDups_length = 24`（`decide`），`d13Headlines_registered` 合并二者。
   从此附录 B 的口径有一份可 diff 的机检副本。
2. **`no_carryover`**：`¬ ∀ C c n₀, IndistSmallDag C c n₀ → SecureAgainstSmallDag C c n₀`。
   具体反例取空层 `C ≡ ∅`、`c=1`、`n₀=0`：`indistSmallDag_empty` 使 (S) 真空成立，
   而 `empty_not_secureAgainstSmallDag` 用单点测试（`advPoint_projSet = 1/2` vs 界 `1/4`）
   证旧前提为假；`exists_indist_not_secure` 给出存在性版。
   **结论：换口径 ≠ 复原，26 条头条不能原样搬到 (S) 上。**
3. 文件头口径注记：本库无 PRF，RR 完整屏障未形式化，(S) 只到「该层接受率 ≥ 1−ε ⇒ 几乎全函数」。

**仍然不能说**「本库机检了自然证明屏障」——旧前提不可满足；也不说「(S) 下屏障成立」——
`no_carryover` 正说明相反方向推不过去。
