# 宽度 3 会怎样：容量评估（n=4 到 n=11，n=4/5/6 为完整等式，n=7 由完整枚举定值，n=8 到 11 为两端机检的区间）

**状态口径（2026-12-05 审计后新增）**：本文每条主定理都带一个状态，取值只有五种：

- `可背书`：前提有具体实例、结论信息量与所写一致，可以作为论文结论引用（不等于「新」，新颖性见 `novelty_check.md`）。
- `空真`：前提在非退化档（n ≥ 2 或非空列表）造不出实例，或关键假设在证明里未被使用。
- `恒真`：结论对任意对象成立（如 `0 ≤ x`、`≤ 总数`、`P → P`），没有信息量。
- `过度声明`：定理本身为真，但文字、命名或定位宣称的内容超出已证范围（含把公开已知结果当成本文新结果、把上界写成真界）。
- `条件式`：定理本身机检为真、前提有非退化实例，但结论要接一条仓库内未形式化的外部假设（目前只用于 `card_le_of_packing_bound`，它把文献 `P_3^2(n-1,1)` 当成显式假设）；不补假设时只能当接口，不能当独立上界。

依据一律指向两份审计：`vacuity_audit.md`（commit b1d61e1）与 `novelty_check.md`（commit 5a4e191）。**本文不声称证明 P ≠ NP，也不声称任何新的组合上界方法。**

## 0 总表（n=5 到 n=11）

“下界/上界”的每一格都标出证据类型（文件:行号见“来源”列）；“证据类型与旁证”列说明**两端是否真的机检**，“状态（审计）”列是审计结论。绝大多数格对应一条 Lean 定理；唯一例外是 n=7 的上界 24，它来自 `tools/n7_audit.py` 的 Python 完整枚举，不是 Lean 定理，也不是 SAT 旁证（见 3.7）。

| n | 下界 | 上界 | 来源（下界文件 / 上界文件） | 证据类型与旁证 | 状态（审计） |
|---|---:|---:|---|---|---|
| 5 | **8** | **8** | `Width3Capacity5.lean:195` / `Width3Capacity5Eq.lean:157` | 等式，两端机检（上界走二阶矩 + Cauchy–Schwarz） | 可背书 |
| 6 | **16** | **16** | `Width3Capacity6Witness.lean:35` / `Width3Capacity6.lean:206` | 等式，两端机检（纯鸽笼，取等） | 可背书 |
| 7 | **24** | **24** | `Width3Capacity7Witness.lean:48` / `tools/n7_audit.py` | 下界机检（12 条宽 3 clause、24 个奇点模型）；上界由**完整枚举**给出（$L_3(Q_6)=24$，16 个 case、175,744,896 对、0 个 25 解），**非 Lean 机检，但也不是 SAT 旁证**：枚举无求解器、无抽样、无启发式剪枝。旧的面拆分上界 $26$（`maxCapacity3_7_le_26`）仍成立，已被枚举值 $24$ 取代（Lean 内仍只到 $[24,26]$） | 过度声明（若写成「Lean 定值 24」；只能写「下界机检 + 上界完整枚举」） |
| 8 | **36** | **47** | `Width3Capacity8Witness.lean:106` / `Width3Capacity8Face47.lean:157` | 两端机检，区间 $[36,47]$；上界由 `cap8_le_47` 给出（`cap8_le_48` 加一步「48 不可达」，直线证明，无 SAT 依赖）；**47 是上界，不是真界**，真值只知在区间内 | 可背书（写作上界；写「真界 47」即过度声明） |
| 9 | **64** | **84** | `Width3Capacity9Witness.lean:117` / `Width3Capacity9Face.lean:196` | 两端机检，区间 $[64,84]$（面拆分把鸽笼的 $85$ 压到 $84$） | 过度声明（若作为新上界；Krotov–Potapov 2021 的 $P_3^2(8,1)\le 80$ 更强，见 `novelty_check.md` §6） |
| 10 | **96** | **152** | `Width3Capacity10Witness.lean:123` / `Width3Capacity10Face.lean:230` | 两端机检，区间 $[96,152]$（面拆分把鸽笼的 $153$ 压到 $152$） | 过度声明（若作为新上界；文献 $P_3^2(9,1)\le 149$ 更强） |
| 11 | **136** | **278** | `Width3Capacity11Witness.lean:130` / `Width3Capacity11Face.lean:230` | 两端机检，区间 $[136,278]$（面拆分把鸽笼的 $279$ 压到 $278$） | 过度声明（若作为新上界；文献 $P_3^2(10,1)\le 273$ 更强） |

读表须知（诚实条款）：

- **n=8 的上界**：$48$ 不可达，机检定理 `cap8_le_47`（`PvsNP/Width3Capacity8Face47.lean:157`）。论证：若 $|A|=48$ 则每个偶点恰 $3$ 个 $A$-邻居，取偶点 $0$ 的三个邻居坐标 $T$，构造 $S$（$|S|=16\times 3=48$）并证 $S \subseteq A$，于是 $A=S$；但 $e_{t_1} \oplus e_j$（$j \notin T$）在 $A$ 中恰有 $5$ 个邻居，矛盾。**不依赖 SAT**。
- **n=7**：上界 $24$ 来自 `tools/n7_audit.py` 的**完整枚举**（把问题降到 $L_3(Q_6)$，120 个尺寸向量里 104 个被代数不等式直接杀掉，剩 16 个 case 逐一穷举，共 175,744,896 对，0 个 25 点解）。这是完整枚举，不是搜索，也不是 SAT 旁证；但它**不是 Lean 机检**，不能和 `maxCapacity3_7_ge` 并列成同一种证据。旧的「$25$ 不可达」直线证明已作废，见 3.7。
- **下界全是“显式见证 + `decide`”**：n=7/8/9/10/11 的下界都来自机器搜索找到的 clause 集（分别 12/16/12/16/16 条宽 3 clause），Lean 只证明“模型恰为这么多点且全奇重量”，**不证明最优性**；最优性由上界那一侧负责。
- **n=9/10/11 的上界**是同一招（按 bit 0 分半）逐 n 机检的实例，没有一般 n 的面拆分定理；每个 n 各自一个文件。

**状态读法**：上表的 n=9/10/11 三行之所以标 `过度声明`，不是说定理假，而是说**不能把它们当作本文的新上界成果**：`novelty_check.md` §5 已把 cap3(n) 归约为编码论的多重球填充 $P_3^2(n-1,1)$，而 Krotov–Potapov (2021) Theorem 4 在 n=9/10/11 分别给 80/149/273，全部强于本文的 84/152/278。这几条只能作为「机检记录」引用，不能作为贡献。n=8 的 47 反过来是文献公式没覆盖的一格（他们那条只到 48），但仍只是上界，区间内真值未知。

其它已机检的定值：n=4 的宽 3 容量 $6$（`maxCapacity3_4_eq`，`PvsNP/Width3Capacity.lean:258`）；n=5 的上界由两级矩加两次 Cauchy–Schwarz 得出（矩恒等式在 `PvsNP/Width3Capacity5Moments.lean` 逐条机检）。n=6 的 $16$ 已达奇点总数一半，宽 2 的计数引擎失效。n=7 靠面拆分把鸽笼的 $27$ 收紧到 $26$（之后完整枚举再收到 $24$，见 3.7）；n=8 面拆分恰在 $48$ 取等、压不动（3.8 节），机检上界 $47$ 由 `cap8_le_47` 的「48 不可达」结构论证给出（真值只知在 $[36,47]$）；n=9/10/11 又各压得动 $1$（3.9 节），但都仍被文献的球填充界压过。

## 0.1 逐定理状态表（审计后新增，38 条）

本表按「一条定理一个状态」列，覆盖宽度容量链、DNF/PARITY 链、FSS 链与 AC⁰ 地基。状态定义见文首。依据列只引两份审计的章节或结论，不复述证明。

| # | 定理 | 位置 | 状态 | 依据 |
|---|---|---|---|---|
| 1 | `maxCapacity3_4_eq` | `Width3Capacity.lean:258` | 可背书 | 等式两端机检；n=4 实例具体 |
| 2 | `maxCapacity3_5_ge` / `maxCapacity3_5_le` / `maxCapacity3_5_eq` | `Width3Capacity5.lean:195`、`Width3Capacity5Eq.lean:147/157` | 可背书 | 下界显式 8 点见证，上界走两级矩，实例可核 |
| 3 | `maxCapacity3_6_ge` / `maxCapacity3_6_eq` | `Width3Capacity6Witness.lean:35/46`、`Width3Capacity6.lean:206` | 可背书 | 纯鸽笼取等，16 点见证 `decide` 可核 |
| 4 | `maxCapacity3_7_ge` | `Width3Capacity7Witness.lean:48` | 可背书 | 12 条 clause、24 个奇点模型，`decide` 机检 |
| 5 | `maxCapacity3_7_le_26` / `maxCapacity3_7_bounds_26` | `Width3Capacity7Face.lean:220/229` | 可背书 | 面拆分机检；只能写区间 $[24,26]$，不能写 24 是 Lean 定值 |
| 6 | 「$\mathrm{cap}(7)=24$」这一句 | `tools/n7_audit.py`（非 Lean） | 过度声明 | 上界 24 是 Python 完整枚举，不是 Lean 机检；写成定理即超出证据（`vacuity_audit` 同口径，`novelty_check` §4 说 24 不在文献表但属可枚举常数，价值在证据不在新颖） |
| 7 | `maxCapacity3_8_ge` | `Width3Capacity8Witness.lean:106` | 可背书 | 16 条 clause、36 点模型，`decide` 机检 |
| 8 | `cap8_le_47` | `Width3Capacity8Face47.lean:157` | 可背书 | 结构论证机检，不依赖 SAT；只能称「上界」，不能称「真界」 |
| 9 | `cap8_le_48` | `Width3Capacity8Face.lean:195` | 可背书 | 计数/面拆分方法界；不能当容量上界引用（`face_split_no_strict` 已证这条路到头） |
| 10 | `cap9_le_84` | `Width3Capacity9Face.lean:196` | 过度声明 | 定理真，但作为新上界被 Krotov–Potapov 2021 的 80 支配（`novelty_check` §5、§6） |
| 11 | `cap10_le_152` | `Width3Capacity10Face.lean:230` | 过度声明 | 同上，文献 149 更强 |
| 12 | `cap11_le_278` | `Width3Capacity11Face.lean:230` | 过度声明 | 同上，文献 273 更强 |
| 13 | `cap12_le_512` / `cap13_le_944` | `Width3Capacity12Face.lean:227`、`13Face.lean:226` | 过度声明 | 同为方法界；文献分别给 512（平）与 896（强于 944），n=13 尤其不能当新界 |
| 14 | `maxCapacity3_9_ge` / `_10_ge` / `_11_ge` / `_12_ge` | 各 Witness 文件 | 可背书 | 显式 clause + `decide`；只证 $\ge$，不证最优（`novelty_check` §5 说构造属常规操作，可 claim 机检不 claim 数值首创） |
| 15 | `card_le_of_definableN` / `card_le_div_of_definableN` | `PigeonholeN.lean:269/291` | 可背书 | 与 Krotov–Potapov 式 (1) 同型（`novelty_check` §2）；作为机检引理可用，作为新方法不可 |
| 16 | `parity_dnf_terms_lower_bound` | `Depth2ParityEndToEnd.lean` | 可背书 | n=2 取等实例；但只证 $2^{n-1}$ 字面量，弱于经典 $n\cdot 2^{n-1}$（`novelty_check` §1） |
| 17 | `parity_terms_exponential` | 同上 | 可背书 | n=2 实例可核；内容全在无深度版 |
| 18 | `depth2_parity_needs_wide_term` | 同上 | 空真 | n≥2 造不出实例（`depth≤2` ⇒ 单门层，算不出 XOR₂），且 `hWF/hdepth/hfan` 在证明里被丢弃（`vacuity_audit` P1-1） |
| 19 | `depth2_parity_exponential` | 同上 | 空真 | 同上，只有 n=1 平凡实例 |
| 20 | `no_small_depth2_circuit` | 同上 | 可背书 | 真，但只是 ② 的逆否，零新增（`vacuity_audit` P1-2）；不得当独立成果 |
| 21 | `term_mentions_all` / `term_pins_all` / `oddSet_card` / `even_card_eq_odd_card` | 同上 | 可背书 | 有 n=1/2 实例，实质引理（`vacuity_audit` §1） |
| 22 | `xor_terms_bound` / `xor_bound_tight` | 同上 | 可背书 | 具体证人（7 门、2 项） |
| 23 | `kill_wide_exists` | `KillWideTerms.lean:69` | 可背书 | 审计唯一愿意背书的存在性定理；`killRho4` 已 `decide` 验 `wideCount=0` |
| 24 | `numeric_eight_not_lt` | 同上 | 可背书 | 负面标定（期望恰为 1，平均法失效），诚实 |
| 25 | `kill_all_wide_of_small` | `FssAssembly.lean:69` | 可背书 | 与 23 同内容，假设形状更好用 |
| 26 | `fss_step` | `FssAssembly.lean:101` | 过度声明 | 结论 (a) 真；但 (b) `freeVars ρ ≤ k` 恒真，(a) 的「宽度压到阈值以下」推不出（`strictAliveB` 只给残余宽度 ≤ w−1），文件头的声明超出已证（`vacuity_audit` P0-1/P0-3） |
| 27 | `restricted_vars_le` | `FssAssembly.lean` | 恒真 | `freeVars ρ ≤ k` 对任意 ρ 成立（`card(filter) ≤ card(univ)`），零信息（P0-3） |
| 28 | `kill_persists` | `FssAssembly.lean` | 可背书 | 真但极弱（过滤单调）；只能作引理 |
| 29 | `iterated_kill` | `FssAssembly.lean:227` | 过度声明 | 阈值 t 全程不动，没有迭代任何东西；名字与「逐轮降阈值」的 FSS 迭代不符（P0-2） |
| 30 | `badWeight_le_perTermSum` / `_wideCount` / `_widthMul` | `SwitchingPerTerm.lean:49` 等 | 过度声明 | 三条是同一不等式的三种记法，实例值 147/8、21 均 > 1，推不出存在性；当成果记账即过度声明（P1-3） |
| 31 | `perTerm_gt_one` / `wide_gt_one` | 同上 | 可背书 | 负面标定，文件自认「仍旧真空」，诚实 |
| 32 | `toDNF_correct` | `CircuitDnfBridge.lean:199` | 可背书 | 前提有真实例（`toDNF xorCircuit = some xorDNF` 机检），实质正确性定理 |
| 33 | `circuit_parity_implies_wide` | `CircuitDnfBridge.lean:270` | 可背书 | 审计评「六份里最干净」的实质结构定理 |
| 34 | `term_survive_prob` | `RestrictionExpectation.lean:84` | 可背书 | 精确等式；docstring 已限 p∈[0,1] 才有概率读法（`vacuity_audit` P2-2） |
| 35 | `wide_expected_decrease` | `RestrictionExpectation.lean:155` | 可背书 | 线性性，实例 7/64 机检 |
| 36 | `instance_ok` / `instance_ok_nonvacuous` / `badCount_three_one_le` | `SwitchingInstance.lean:150/164/141` | 可背书 | `instance_ok` 是退化实例（坏计数恒 0），已由 `instance_ok_nonvacuous` 补非退化版；后者可背书 |
| 37 | `packing3_image_projN` | `PackingBridge.lean:239` | 可背书 | 前提有非退化实例（n=5/6/7 三个具体 A，`Concrete` 段 `decide`）；口径是文献 λ=3 闭球负载（不是距离 ≥3）；只机检包含关系，不给数值上界 |
| 38 | `card_le_of_packing_bound` | `PackingBridge.lean:313` | 条件式 | 定理机检为真，但依赖未形式化的外部数值界 `P_3^2(n-1,1)`；不补该假设时只能当接口，不能当独立上界 |

统计：`可背书` 26 条，`空真` 2 条，`恒真` 1 条，`过度声明` 8 条，`条件式` 1 条。**没有删除任何定理条目，只加状态与限定语。** `条件式` 指定理本身机检为真、但结论要接一条仓库内未形式化的外部假设（见 `paper/LEDGER.md` 附三）。

## 1 宽 3 的容量

单个 term 是 clause 宽 $\le 3$ 的合取，即 3-CNF，解集 $A$ 只含奇点。判据（`Definable3_7`，`PvsNP/Width3Capacity7.lean:78`）：$A$ 可被 3-CNF 定义，当且仅当每个 $x \notin A$ 都有 $\mathrm{codim} \le 3$ 的子立方 $S$ 含 $x$ 且 $S \cap A = \emptyset$（clause 的伪解集恰是该子立方）。覆盖集是全集减去 $A$，不是只取偶点。因为 $A$ 全为奇重量，偶点自动不在 $A$ 内，所以『每个偶点被覆盖』是这条判据的必要条件，前面各节的鸽笼上界只用这一半；下界与见证要求 $A$ 外的全部点都被覆盖。结果：

| n | 宽 $\le 2$ | 宽 $\le 3$ | 证据 | 审计状态 |
|---|---|---|---|---|
| 4 | 4 | 6 | 机检，`maxCapacity3_4_eq`，`PvsNP/Width3Capacity.lean:258` | 可背书 |
| 5 | 4 | 8 | 机检，`maxCapacity3_5_eq`，`PvsNP/Width3Capacity5Eq.lean:157`（下界 `maxCapacity3_5_ge`，`PvsNP/Width3Capacity5.lean:195`；上界 `maxCapacity3_5_le`，`PvsNP/Width3Capacity5Eq.lean:147`） | 可背书 |
| 6 | 8 | 16 | 机检，`maxCapacity3_6_eq`，`PvsNP/Width3Capacity6Witness.lean:46`（上界 `maxCapacity3_6_le`，`PvsNP/Width3Capacity6.lean:206`；下界 `maxCapacity3_6_ge`，`PvsNP/Width3Capacity6Witness.lean:35`） | 可背书 |
| 7 | 8 | **24** | 定值：下界 `maxCapacity3_7_ge`（`PvsNP/Width3Capacity7Witness.lean:48`，$12$ 条 clause、$24$ 个奇点模型）是 Lean 机检；上界 $24$ 来自 `tools/n7_audit.py` 的**完整枚举**（$L_3(Q_6)=24$，16 个 case、175,744,896 对、0 个 25 解），**非 Lean 机检**。Lean 内的区间上界仍是 `maxCapacity3_7_le_26`（$26$，面拆分），已被 $24$ 取代 | 过度声明（作为「Lean 定值」时） |
| 8 | 16 | 落在 $[36,47]$ | 两端机检：下界 `maxCapacity3_8_ge`（`PvsNP/Width3Capacity8Witness.lean:106`）；上界 `cap8_le_47`（`PvsNP/Width3Capacity8Face47.lean:157`，$48$ 不可达的直线证明，不依赖 SAT）。区间内真值未知 | 可背书 |
| 9 | 16 | 落在 $[64,84]$ | 两端机检：下界 `maxCapacity3_9_ge`（`PvsNP/Width3Capacity9Witness.lean:117`，$12$ 条 clause、$64$ 个奇点模型）；上界 `cap9_le_84`（`PvsNP/Width3Capacity9Face.lean:196`，面拆分，$8a+b \le 384$、$a+8b \le 384$ ⇒ $a=b$ ⇒ $9a \le 384$） | 过度声明（作为新上界时；文献 80 更强） |
| 10 | 32 | 落在 $[96,152]$ | 两端机检：下界 `maxCapacity3_10_ge`（`PvsNP/Width3Capacity10Witness.lean:123`，$16$ 条 clause、$96$ 个奇点模型）；上界 `cap10_le_152`（`PvsNP/Width3Capacity10Face.lean:230`，面拆分 ⇒ $10a \le 768$） | 过度声明（作为新上界时；文献 149 更强） |
| 11 | 32 | 落在 $[136,278]$ | 两端机检：下界 `maxCapacity3_11_ge`（`PvsNP/Width3Capacity11Witness.lean:130`，$16$ 条 clause、$136$ 个奇点模型）；上界 `cap11_le_278`（`PvsNP/Width3Capacity11Face.lean:230`，面拆分 ⇒ $11a \le 1536$） | 过度声明（作为新上界时；文献 273 更强） |

宽 $\le 2$ 列等于 $2^{\lfloor n/2 \rfloor}$，与 `depth3_lower_sharp` 吻合，可作对照。

n=4 的数字：$16$ 个点里 $8$ 个奇点，容量 $6$；`maxCapacity3_4_eq` 同时给出 $\le 6$ 与 $=6$ 两侧。

n=5 的下界是显式的：$13$ 条宽 $3$ clause，模型恰为 $\{4,7,8,11,14,16,19,21\}$，$8$ 个点全为奇重量。见证由 `witness_models5` 与 `witness_odd5` 用 `decide` 验，再经 `maxCapacity3_5_ge`（`PvsNP/Width3Capacity5.lean:195`）打包。

n=6 的极值构造：坐标分 $3+3$ 两块，取 $A=\{$第一块重量偶$\} \cap \{$第二块重量奇$\}$，即 $4 \times 4 = 16$ 个点，全为奇重量。$8$ 条宽 $3$ clause 各禁一个全赋值（第一块的 $4$ 个奇赋值、第二块的 $4$ 个偶赋值），它们的伪解集拼成 $\{$第一块重量奇$\} \cup \{$第二块重量偶$\}$，这 $8$ 个 $\mathrm{codim}\,3$ 子立方盖住全部 $32$ 个偶点，在奇点里只占 $4 \times 4 = 16$ 个。见证为 $8$ 条宽 $3$ clause，模型恰为 $\{8,11,13,14,16,19,21,22,32,35,37,38,56,59,61,62\}$（`witness_models6` 与 `witness_odd6`，`PvsNP/Width3Capacity6Witness.lean:24`、`:29`）。该构造要求每块 $\le 3$ 坐标，$n \ge 7$ 不能照搬。

## 2 多数封闭还能用吗

不能。反例（n=4，clause $x_0 \vee x_1 \vee x_2$）：$1000$、$0100$、$0010$ 都满足，逐坐标多数是 $0000$，不满足（`majority_fails_width3`，`PvsNP/Width3Capacity.lean:277`）。宽 2 的伪解集是一个点，压不进去；宽 3 是一个 $2$ 点对，三个满足点各占一边，多数正好落到被禁的角。

## 3 n=5 上界：从矩到 $M \ge 22$，再到 $|A| \le 8$

要证容量 $\le 8$，等价于证任意 $A \subseteq \mathrm{Odd}_5$ 若 3-CNF 可定义则 $|A| \le 8$。反证，设 $|A| \ge 9$；核心定理 `capacity_le_eight`（`PvsNP/Width3Capacity5Eq.lean:29`）把 $|A| \ge 10$ 与 $|A| = 9$ 两种情形分别处理。下面按代码的实际分工拆开写。

### 3.1 一阶矩：`sum_nb`

对偶点 $u$ 记 $c(u)=|\{i<5 : u \oplus 2^i \in A\}|$，即 $u$ 的 $A$ 邻居数（代码里叫 `nb A u`）。翻第 $i$ 位是偶点集到奇点集的双射（`image_flip_Even`，`PvsNP/Width3Capacity5Moments.lean:31`），所以对每个 $i$ 求和的指示函数都数到 $|A|$ 个点。把 $u$ 的求和与 $i$ 的求和交换，得到

$$\sum_{u \in \mathrm{Even}_5} c(u) = 5\,|A|.$$

这就是 `sum_nb`（`PvsNP/Width3Capacity5Moments.lean:79`，$\mathbb{Z}$ 版）。$|A| \ge 10$ 时右边 $\ge 50$，而每个偶点的 $c(u) \le 3$（`nb_le_of_definable`，`PvsNP/Width3Capacity5.lean:111`；16 个偶点合计至多 $48$），直接矛盾。所以 $|A| \ge 10$ 的鸽笼分支只用这一步，$48 = 16 \times 3$ 和 $50 = 5 \times 10$ 的算术都在 `capacity_le_eight` 的证明里。

### 3.2 二阶矩：`sq_nb`、`pair_count`、`inner_eq`、`pair_weight`

记 $M$ 为 $A$ 内距离 $2$ 的点对数（`d2pairs A`，`PvsNP/Width3Capacity5Upper.lean:55`）。二阶矩是

$$\sum_{u \in \mathrm{Even}_5} c(u)^2 = 5\,|A| + 4M,$$

即 `sq_nb`（`PvsNP/Width3Capacity5Moments.lean:156`）。它的证明正好分四步，每步一个具名引理：

1. 把 $c(u)^2$ 写成 $\sum_{i,j}$ 的双重指示和，平方展开后交换求和，内层变成「同时翻 $i$ 和 $j$ 后仍落在 $A$ 里」的计数。
2. `inner_eq`（`PvsNP/Width3Capacity5Moments.lean:108`）把「对偶点 $u$ 求和」换成「对 $a \in A$ 求和」：由翻位双射与异或消去 $u \oplus 2^i \oplus 2^i = u$，内层和等于 $\sum_{a \in A} [a \oplus 2^i \oplus 2^j \in A]$。
3. `pair_count`（`PvsNP/Width3Capacity5Moments.lean:100`）是 $16 \times 16$ 的 `decide` 小表：给定 $a,b \in \mathrm{Odd}_5$，满足 $a \oplus 2^i \oplus 2^j = b$ 的 $(i,j)$ 数目等于 $a=b$ 时的 $5$、$d_2(a,b)$ 时的 $2$、其余 $0$。这一步吃掉了所有 $i,j$ 的组合，剩下的只是 $a,b$ 的关系。
4. `pair_weight`（`PvsNP/Width3Capacity5Moments.lean:143`）把上一步的「$5$ / $2$ / $0$」写成 $5[a=b] + 2\,\mathrm{adz}(a,b)$，其中 `adz` 是距离 $2$ 的指示（`PvsNP/Width3Capacity5Upper.lean:42`）。对 $a,b \in A$ 求和，对角给 $5|A|$，非对角给 $2$ 倍的 $A$ 内距离 $2$ 点对数，即 $4M$（每条无向边被 $(a,b)$ 与 $(b,a)$ 各数一次）。

同一模块里还有一条**独立的**二阶矩恒等式：对 16 个奇点求和，$\sum_{y \in \mathrm{Odd}_5} c(y)^2 = 6|A|^2 + 4|A|$，即 `sq_ident`（`PvsNP/Width3Capacity5Upper.lean:88`），取 $|A|=9$ 得 $522$。两条恒等式不是同一个和：`sq_nb` 只加偶点，`sq_ident` 加全部奇点；第 3.4 节用后者，第 3.5 节用前者。`sq_ident` 走的是 `sum_prod_adz`（同文件 `:111`）与 `degV`（`:60`）、`diagV`（`:61`）、`commV`（`:62`）三张 `decide` 小表。

### 3.3 桥：$a = 2M$

记 $a=\sum_{y \in A} c(y)$，$b=\sum_{y \notin A} c(y)$，则 $a+b=90$：全体奇点的 $c$ 之和等于 $A$ 中点的度数和，即 $9 \times 10 = 90$（度为 $10$ 见 `degV`，`PvsNP/Width3Capacity5Upper.lean:60`；这一步在 `n5_upper_le` 内由 `hsumV` 完成）。$A$ 内部的每条距离 $2$ 边对 $a$ 贡献 $2$，故 $a=2M$，即 `hA2M`（`PvsNP/Width3Capacity5Upper.lean:166`）。

### 3.4 两次 Cauchy–Schwarz

$A$ 侧有 $9$ 个点，补侧 $16-9=7$ 个点：

$$a^2 \le 9 \sum_{y \in A} c(y)^2, \qquad b^2 \le 7 \sum_{y \notin A} c(y)^2.$$

交叉相乘，把两个平方和并成全部 16 个奇点的 $522$（$|A|=9$ 时 `sq_ident` 给 $6 \cdot 81 + 4 \cdot 9 = 522$）：

$$7a^2+9b^2 \le 63 \cdot 522 = 32886.$$

若 $M \le 21$，则 $a=2M \le 42$，$b=90-a$。令 $f(a)=7a^2+9(90-a)^2$，其导数为 $32a-1620$，在 $[0,42]$ 上恒负（$32 \cdot 42 < 1620$），故 $f$ 单调递减；于是 $a \le 42$ 给出

$$7a^2+9b^2 = f(a) \ge f(42) = 7 \cdot 42^2 + 9 \cdot 48^2 = 12348+20736 = 33084 > 32886,$$

与上界矛盾，故 $M \ge 22$。这就是 `n5_upper_le`（`PvsNP/Width3Capacity5Upper.lean:178`）。$21$ 时左边 $33084$ 越过上界 $32886$，$22$ 时翻回界内，所以 $22$ 是这条不等式的临界值；这几个常数（$32886$、$33084$、$12348$、$20736$）都是 `n5_upper_le` 证明正文里的算术，不是外部数值。

### 3.5 收口：$|A| = 9$ 时的模 $3$ 矛盾

$M \ge 22$ 只是上界的一半。`capacity_le_eight`（`PvsNP/Width3Capacity5Eq.lean:29`）在 $|A|=9$ 时把两侧夹住：一方面 `sq_nb` 给 $\sum c^2 = 45+4M \ge 133$；另一方面 $c(u) \le 3$ 给 $c^2 \le 3c$，求和得 $\sum c^2 \le 3 \cdot 45 = 135$。夹逼加上 $M \ge 22$ 立刻逼出 $M = 22$ 且 $\sum c^2 = 133$。

接着看 $\sum_u c(u)(3-c(u)) = 3 \cdot 45 - 133 = 2$。每项在 $c \in \{0,1,2,3\}$ 下只能取 $0$ 或 $2$，总和为 $2$ 说明恰有一个偶点 $p$ 的 $c(p) \in \{1,2\}$，其余偶点的 $c$ 只能是 $0$ 或 $3$。但其余 $15$ 个偶点的 $c$ 之和是 $3$ 的倍数，于是 $45 - c(p) \equiv 0 \pmod 3$，即 $c(p) \equiv 0 \pmod 3$，与 $c(p) \in \{1,2\}$ 矛盾。这个模 $3$ 收口是 `capacity_le_eight` 的最后一段（`PvsNP/Width3Capacity5Eq.lean:29` 至 `:145`）；$133$、$135$、$45$、$2$ 都在该证明里，不是单独的公理或数值假设。

把上下界打包即得 `maxCapacity3_5_eq`（`PvsNP/Width3Capacity5Eq.lean:157`）：容量恰为 $8$。配套的 `degenerate_n5_sharp`（同文件 `:167`）给出计数推论 $16/8 = 2$，即 $m$ 个宽 $\le 3$ term 覆盖全部奇点只能推出 $m \ge 2$。

这条路线只用 $16$ 个点的两级矩与一张 $16 \times 16$ 的 `decide` 小表，没有大枚举。直接枚举 $\binom{16}{9}=11440$ 个子集在本机 kernel 里跑 $145$ 秒仍未完成（本机实测，非机检结论），所以走矩路线不只是更短，也是唯一可行的路。推广到更大的 $n$ 时，同样的矩算要重做。

### 3.6 n=6 为什么更简单：纯鸽笼，不需要矩

先给统一读法：本节与 3.7 的算术都是同一条一般定理的特例，即 `card_le_of_definableN`（`PvsNP/PigeonholeN.lean:269`）：`n ≥ 1`、`A ⊆ OddSetN n`、`Definable3N n A` ⇒ `n·|A| ≤ 3·2^(n-1)`，除法形式为 `|A| ≤ ⌊3·2^(n-1)/n⌋`（`card_le_div_of_definableN`，同文件 :291）。两个部件是逐点界 `nbN_le_three`（:165，`nbN` 是距离 1 的 A-邻居数，**不是**覆盖子立方数）与双计数恒等式 `n_mul_card_eq_sum`（:260）。下面 n=6 的 `sum_nb6`、`nb_le_of_definable`、`cap6_le` 就是这条定理在 n=6 的代入，不是一套独立算术。

n=6 的上界一步就够，不需要 n=5 那样的一阶矩加二阶矩，也不需要 Cauchy–Schwarz。核心只有一条：可定义（宽 $\le 3$）推出每个偶点的 $A$ 邻居数至多 $3$，即 `nb_le_of_definable`（`PvsNP/Width3Capacity6.lean:75`）。理由是判据本身：每个偶点 $e$ 都有一条 $\mathrm{codim} \le 3$ 的子立方含 $e$ 且不含 $A$；子立方最多锁死 $3$ 个坐标，$e$ 的 $6$ 个邻居 $e \oplus 2^i$ 里，凡坐标 $i$ 仍自由的都落在这块子立方里（因此不在 $A$），至多剩下 $3$ 个（$i$ 被锁死的那些）还能在 $A$。

一侧求和是机检恒等式 `sum_nb6`（`PvsNP/Width3Capacity6.lean:132`）：

$$\sum_{u \in \mathrm{Even}_6} nb(A,u) = 6\,|A|.$$

另一侧用逐点界 $nb \le 3$，$\mathrm{Even}_6$ 有 $32$ 个点（`EvenSet6_card`，同文件 `:33`），合计至多 $3 \cdot 32 = 96$。于是

$$6\,|A| \le 96 \quad\Longrightarrow\quad |A| \le 16.$$

这个算术就是 `cap6_le`（`PvsNP/Width3Capacity6.lean:148`）：证明里拿到 $6\,|A| \le 96$ 后直接 `linarith` 得 $|A| \le 16$，等价于若 $|A| \ge 17$ 则左边 $6 \cdot 17 = 102 > 96 = 3 \cdot 32$ 与上界矛盾。再与 `maxCapacity3_6_ge` 的 $16$ 点见证合并即 `maxCapacity3_6_eq`：容量恰为 $16$，配 `degenerate_n6`（`PvsNP/Width3Capacity6.lean:216`）得 $32/16 = 2$。

### 3.7 同一算术对 n=7 够不够

把 $6$ 换成 $7$：$\mathrm{Even}_7$ 有 $2^{6} = 64$ 个点，逐点界仍是 $nb \le 3$，求和仍是 $\sum nb = 7|A|$，于是

$$7\,|A| \le 3 \cdot 64 = 192 \quad\Longrightarrow\quad |A| \le 27.$$

这条只给上界 $27$，定不出 n=7 的容量：$192$ 不被 $7$ 整除（$192 = 7 \cdot 27 + 3$），鸽笼不能取等，只能得 $\le 27$。n=5 同理（$48/5$ 非整，鸽笼只得 $\le 9$，要补二阶矩才压到 $8$），每一条都要单独算，没有一条按整除性自动取等的通则。

**面拆分把 $27$ 再收紧 1 到 $26$（已机检）**。这一步不再用全部 $64$ 个偶点的大和，而是按坐标 $0$ 把偶点分成两半：

$$\mathrm{EH}\,0\,c = \{\,u \in \mathrm{Even}_7 : \text{bit}(u,0) = c\,\},\qquad |\mathrm{EH}\,0\,c| = 32 .$$

记 $a = |\{x \in A : \text{bit}(x,0) = 0\}|$、$b = |\{x \in A : \text{bit}(x,0) = 1\}|$，则 $|A| = a + b$。翻位双射给两个半边矩恒等式（`sum_half0`、`sum_half1`，同文件 `:129`、`:154`）：

$$\sum_{u \in \mathrm{EH}\,0\,0} nb\,A\,u = 6a + b,\qquad \sum_{u \in \mathrm{EH}\,0\,1} nb\,A\,u = 6b + a .$$

理由：$u \mapsto \mathrm{flip}\,u\,0$ 把 $\mathrm{EH}\,0\,0$ 双射到「奇点且 bit $0 = 1$」（贡献 $b$），而 $u \mapsto \mathrm{flip}\,u\,j$（$j = 1,\dots,6$）把 $\mathrm{EH}\,0\,0$ 双射到「奇点且 bit $0 = 0$」（贡献 $a$，共 $6$ 项）。两边再用逐点界 $nb \le 3$ 与 $|\mathrm{EH}\,0\,c| = 32$，得

$$6a + b \le 96,\qquad 6b + a \le 96 .$$

两式相加得 $7(a+b) \le 192$（这条与鸽笼等价，只能给 $27$）；但两式**相减**得 $5(a - b) \le 0$ 与 $5(b - a) \le 0$，合起来就是 $a = b$（`cap7_le_26`，同文件 `:180` 的 `omega` 步）。代回得 $7a \le 96$，故 $a \le 13$，于是

$$|A| = a + b = 2a \le 26 .$$

这一步之所以比鸽笼强，是因为它用上了「两半的点数相等」，而鸽笼只用了总和。对应的 CNF 层定理是 `maxCapacity3_7_le_26`（同文件 `:220`）。

下界是机检的显式见证：`maxCapacity3_7_ge`（`PvsNP/Width3Capacity7Witness.lean:48`）给出 $12$ 条宽 $3$ clause，模型恰为 $24$ 个奇点 $\{1,2,13,14,21,22,25,26,35,47,55,59,64,76,84,88,97,98,109,110,117,118,121,122\}$（`witness_models7` 与 `witness_odd7`，同文件 `:36`、`:42`）。这 $12$ 条 clause 的坐标三元组分落两组：$4$ 条只动 $\{2,3,4\}$，另外 $8$ 条只动 $\{0,1,5,6\}$；构造由机器搜索得到，不是手算。对这份 $A$，判据要求覆盖的补集是 $128-24=104$ 个点，即 $64$ 个偶点加 $40$ 个奇点。

于是 n=7 的容量落在

$$24 \le \mathrm{cap}(7) \le 26,$$

当时两端都是机检：下界 $24$ 是 `maxCapacity3_7_ge`（`PvsNP/Width3Capacity7Witness.lean:48`）给的显式见证，上界 $26$ 是 `maxCapacity3_7_le_26`（`PvsNP/Width3Capacity7Face.lean:220`）的面拆分。打包为 `maxCapacity3_7_bounds_26`（同文件 `:229`）。先前鸽笼给的 $27$（`maxCapacity3_7_le`，`PvsNP/Width3Capacity7.lean:215`）仍成立，但已被 $26$ 取代。旧记的区间 $[24,40]$ 与鸽笼上限直接矛盾，整条记录作废；其中『$\le 24$ 不可行』一半更被 $24$ 点见证直接证伪。教训：数值旁证必须先对鸽笼上限做一致性检查，再拿来当界。

**2026-12-05 晚追加：$25$ 也被排除了，精确值 $\mathrm{cap}(7)=24$ 已由完整枚举给出（但非 Lean 机检）**。路线是把 n=7 的问题降到 $Q_6$ 上的 $L_3(Q_6)$：宽 3 项可定义时，每个偶点的 $A$-邻居数 $\le 3$，去掉第 6 位给奇点集与偶点集各自到 $Q_6$ 的双射，于是 $\mathrm{cap}_3(7) \le L_3(Q_6)$。`tools/n7_audit.py` 对 $L_3(Q_6)=24$ 做完整枚举：$Q_6=Q_4\times Q_2$ 分四片，尺寸向量和 25 且每片 $\le 8$ 的共 120 个，其中 104 个被 $5n_a+n_b+n_c\le 48$ 这类必要不等式杀掉，剩 16 个 case 全枚举，共 175,744,896 对候选，0 个 25 点解。同一个引擎在 24（case 6,6,6,6）能找到解，作为正向对照；ILP 交叉检查也给 $L_3(Q_6)=24$（LP 松弛 27.4286）。所以 $\mathrm{cap}(7)=24$：下界 24 是 Lean 机检的 `maxCapacity3_7_ge`，上界 24 是完整枚举。

**作废：旧的「25 不可达」直线证明作废**。`PvsNP/Width3Capacity7Extremal.lean` 原来按「距离 2 的点对公共偶邻居至多 1 个」推「有序点数 $\le 310$，无序对数 $\le 155 < 158$」，从而说 $25$ 不可达。这一步错了：距离 2 的点对公共偶邻居是 **2** 个不是 1 个（`x` 与 `x⊕e_i⊕e_j` 中间的两个点都同时相邻）。于是只得到 $158 \le 2Q$，与 $Q \le 155$ 不矛盾，正确的夹逼是 $79 \le Q \le 155$。如果 `Width3Capacity7Extremal.lean` 的后续拼装依赖「$155 < 158$」这一步，就会卡死，不能当成 $25$ 不可达的机检证明。现在 $25$ 的排除只由 `tools/n7_audit.py` 的完整枚举承担。（本段 $155$ 属旧路线；现行机检上界：有序对 $\le 306$、无序对 $\le 153$，$153$ 可达。）

统一公式：3.6、3.7 与 3.8 的算术都是同一条一般界的代入，即 `card_le_of_definableN`（`PvsNP/PigeonholeN.lean:269`）及其除法形式 `card_le_div_of_definableN`（同文件 :291）：

$$|A| \le \left\lfloor \frac{3\cdot 2^{n-1}}{n} \right\rfloor .$$

代入对照：n=4 给 $24/4 = 6$（真值 6），n=5 给 $48/5 \to 9$（真值 8，松 1），n=6 给 $96/6 = 16$（真值 16，取等），n=7 给 $192/7 \to 27$（比面拆分上界 $26$ 松 1，比完整枚举定出的真值 $24$ 松 3；Lean 内只知 $[24,26]$），n=8 给 $384/8 = 48$（这是鸽笼方法界，与 `cap8_le_48` 一致；机检上界已由 `cap8_le_47` 收到 $47$，真值只知在 $[36,47]$）。因此 3.6 与 3.7 不是并列的特例技巧，而是同一条定理的两个代入点；n=5 需要二阶矩、n=7 需要面拆分，恰好说明一般界在 $n=5$ 与 $n=7$ 都不紧。

**诚实条款**：这个一般界对 n=4（6）、n=6（16）与真值一致，对 n=7 给 $27$，比现在的精确值 $24$ 松 3（面拆分也只到 $26$），对 n=5 松 1（公式 9，真值 8），n=8 公式给 48，比机检上界 $47$ 松 1（真值未知，只知 $36 \le \mathrm{cap}(8) \le 47$）；n $\ge$ 9 的松紧未知。它给出的是上界，不是容量精确值。

**关于 $\mathrm{cap}(7) = 24$ 的诚实条款（2026-12-05 晚更新）**：$24$ 现在不再是 SAT 旁证。它由 `tools/n7_audit.py` 的完整枚举给出（16 个 case、175,744,896 对、0 个 25 解），主控本机独立复跑结果一致。**但这仍不是 Lean 机检**：Lean 里的机检结论只有 $24 \le \mathrm{cap}(7) \le 26$（`maxCapacity3_7_bounds_26`）。引用时必须写清证据类型：下界是 Lean 机检，上界是 Python 完整枚举。旧的「$25$ 不可达」直线证明（`Width3Capacity7Extremal.lean` 的 $155<158$）已作废，原因见上。

### 3.8 n=8：方法界 48，上界 47，区间 $[36,47]$ 两端机检

把 3.7 的算术换成 $n=8$：$\mathrm{Even}_8$ 有 $2^{7} = 128$ 个点，逐点界仍是 $nb \le 3$，求和仍是 $\sum nb = 8|A|$，于是

$$8\,|A| \le 3 \cdot 128 = 384 \quad\Longrightarrow\quad |A| \le 48 .$$

这一次 $384$ 被 $8$ 整除（$384 = 8 \cdot 48$），鸽笼没有取整损失，直接给上界 $48$，而且恰好等于一般公式 $\lfloor 3 \cdot 2^{7} / 8 \rfloor$。**这个 48 是计数方法给出的界，不是容量真界**；下面的结构论证把它收到 47。

**面拆分同样停在 48（已机检）**。按坐标 $0$ 把 $128$ 个偶点分半，$|\mathrm{EH}\,0\,c| = 64$（`EH00_card`、`EH01_card`，`PvsNP/Width3Capacity8Face.lean:63`、`:64`）。翻位双射给两个半边矩恒等式（`sum_half0`、`sum_half1`，同文件 `:144`、`:169`）：

$$\sum_{u \in \mathrm{EH}\,0\,0} nb\,A\,u = 7a + b,\qquad \sum_{u \in \mathrm{EH}\,0\,1} nb\,A\,u = 7b + a ,$$

其中 $a$、$b$ 是 $A$ 中 bit $0$ 为 $0$ / 为 $1$ 的点数，$|A| = a+b$。理由与 n=7 相同：翻第 $0$ 位把 $\mathrm{EH}\,0\,0$ 双射到「奇且 bit $0 = 1$」（贡献 $b$），翻第 $j$ 位（$j = 1,\dots,7$）双射到「奇且 bit $0 = 0$」（贡献 $a$，共 $7$ 项）。配逐点界 $nb \le 3$：

$$7a + b \le 192,\qquad a + 7b \le 192 .$$

两式相加得 $8(a+b) \le 384$，即 $|A| \le 48$，**与鸽笼完全一样**（`cap8_le_48`，同文件 `:195`）。相减只给 $6(a-b) \le 0$ 与 $6(b-a) \le 0$，即 $a=b$，代回得 $8a \le 192 \Rightarrow a \le 24$、$|A| = 2a \le 48$，一步也没多出来。原因是 $(a,b) = (24,24)$ 让两条不等式同时取等（`face_system_sharp`，同文件 `:251`），所以「面拆分 + 每点 $nb \le 3$」这条路线在 n=8 **已证到头**，推不出 $< 48$（`face_split_no_strict`，同文件 `:255`）。这与 n=7（27 → 26）是本质不同的：那里 $192$ 不被 $7$ 整除，余数给了面拆分可乘之机；$n=8$ 整除后没有余数可挤。

**48 不可达：上界 47（已机检）**。计数方法看不到的地方，要用 $|A| = 48$ 时的形状刚性补一刀。若 $|A| = 48$，由 $8|A| = \sum nb \le 3 \cdot 128 = 384$ 取等知每个偶点恰有 $3$ 个 $A$-邻居。取偶点 $0$ 的三个 $A$-邻居坐标 $T$（$|T| = 3$），构造 $S$：把 $T$ 上的偶点面（$16$ 个点，`faceEven_card_three`，`PvsNP/Width3Capacity8Face47Card.lean:132`）每个点翻 $T$ 内一位，共 $16 \times 3 = 48$ 个点（`Sset_card`，同文件 `:182`）。由取等条件可证 $S \subseteq A$（`face_forced`，`PvsNP/Width3Capacity8Face47.lean:99`），于是 $|A| = |S| = 48$ 迫使 $A = S$（`exists_Sset_eq`，`PvsNP/Width3Capacity8Face47Card.lean:208`）。但取 $t_1 \in T$、$j \notin T$，点 $e_{t_1} \oplus e_j$ 是偶点，它在 $A = S$ 中恰有 $5$ 个邻居，与「每个偶点的 $A$-邻居数 $\le 3$」矛盾。故 $|A| \ne 48$，即 $|A| \le 47$：`cap8_le_47`（`PvsNP/Width3Capacity8Face47.lean:157`）。**这一步不是 SAT，也不是计数**：它用到了 $|A|=48$ 时解集被强制成 $S$ 的整体形状，线性不等式组本身看不到这个矛盾。

**为什么方法更松**：$(a,b) = (24,24)$ 让线性系统取等（`face_system_sharp`），但那只是**线性松弛**的极值，不是任何真实 3-CNF 可定义 $A$ 的极值；`face_split_no_strict` 正是说「只用这两条不等式」推不出 47。上界 47 需要上面的非线性刚性步骤，所以方法界 48 比机检上界松 1，且这个 1 改不动：不能把 47 退回 48，也不能把方法界当成容量上界。

**下界 36（已机检）**：`maxCapacity3_8_ge`（`PvsNP/Width3Capacity8Witness.lean:106`）给出 $16$ 条宽 $\le 3$ clause，模型集经 `decide` 验为恰好 $36$ 点且全为奇重量（`witness8_models`、`A8_card`、`witness8_card`，同文件 `:73`、`:80`、`:84`）。16 个面覆盖全部 $220$ 个非模型点（$128$ 个偶点全被覆盖），$256 - 220 = 36$。

于是

$$36 \le \mathrm{cap}(8) \le 47,$$

两端都是机检（第一次两端全机检的 n=8 区间），两个定理分别是 `maxCapacity3_8_ge` 与 `cap8_le_47`。中间的真值未知，$[36,47]$ 里除两端外一个候选值都没排除。方法界 $48$（`cap8_le_48`）只是这条路线的最强结论，**不是容量上界**。

**诚实条款**：$36$ 这个数最初来自 SAT/局部搜索找到的构造（$16$ 面块族，目标为最小化奇数点并集），但 **$36$ 本身已经机检**（`maxCapacity3_8_ge` 的显式见证 + `decide` 的模型表），不是旁证；$47$ 是机检上界（`cap8_le_47`，结构论证，无 SAT 依赖）；$48$ 是计数/面拆分方法界（`cap8_le_48`），不是真界。`face_split_no_strict` 只否掉「面拆分这条路」，不是否掉 $\mathrm{cap}(8) < 47$ 的可能：要用更强的手段（如二阶矩、层拆分、或直接对 $m$ 个 3-CNF 之并做结构论证）才能继续压。

### 3.9 n=9/10/11：同一招面拆分又各压得动 1

把 3.8 的算术推广一层：设偶点按 bit 0 分成两半，每半 $2^{n-2}$ 个点，逐点界仍是 $nb \le 3$，半边矩恒等式为

$$\sum_{u \in \mathrm{EH}\,0\,0} nb\,A\,u = (n-1)a + b,\qquad \sum_{u \in \mathrm{EH}\,0\,1} nb\,A\,u = (n-1)b + a .$$

于是 $(n-1)a + b \le 3\cdot 2^{n-2}$、$(n-1)b + a \le 3\cdot 2^{n-2}$，相减得 $a = b$，代回得 $n\,a \le 3\cdot 2^{n-2}$，故

$$|A| = 2a \le 2\left\lfloor \frac{3\cdot 2^{n-2}}{n} \right\rfloor .$$

代入三个新机检的 n：

| n | 鸽笼 $\lfloor 3\cdot 2^{n-1}/n \rfloor$ | 面拆分 $2\lfloor 3\cdot 2^{n-2}/n \rfloor$ | 机检定理 | 审计状态 |
|---|---:|---:|---|---|
| 9 | 85 | **84**（$3\cdot128/9 = 42.67 \to 42$） | `cap9_le_84`，`PvsNP/Width3Capacity9Face.lean:196` | 过度声明（文献 80 更强） |
| 10 | 153 | **152**（$3\cdot256/10 = 76.8 \to 76$） | `cap10_le_152`，`PvsNP/Width3Capacity10Face.lean:230` | 过度声明（文献 149 更强） |
| 11 | 279 | **278**（$3\cdot512/11 = 139.64 \to 139$） | `cap11_le_278`，`PvsNP/Width3Capacity11Face.lean:230` | 过度声明（文献 273 更强） |

三个 n 各压 $1$，理由是同一个整性事实：$a+b$ 若为奇数则 $a \ne b$，而 $a=b$ 要求 $|A|$ 为偶数，恰好把鸽笼的奇数上界挤掉 $1$（`face_beats_pigeonhole`、`face_system_sharp`、`face_split_no_*` 在每个文件里各自机检）。

下界一侧：`maxCapacity3_9_ge`（`PvsNP/Width3Capacity9Witness.lean:117`，$12$ 条 clause、$64$ 个模型）、`maxCapacity3_10_ge`（`PvsNP/Width3Capacity10Witness.lean:123`，$16$ 条 clause、$96$ 个模型）、`maxCapacity3_11_ge`（`PvsNP/Width3Capacity11Witness.lean:130`，$16$ 条 clause、$136$ 个模型），三者的模型集都用 `decide` 逐点验为全奇重量（点空间分别 $512/1024/2048$，单文件实测约 $11$ 秒 / $20$ 秒 / $27$ 秒，含编译依赖）。

**诚实条款**：这三个 $n$ 只有区间，没有精确值；面拆分只把鸽笼压 $1$，并不说明真值就在上界附近。下界是机器搜索构造 + `decide`，只证“$\ge$ 这么多”，不证最优。另外，上面那条 $2\lfloor 3\cdot 2^{n-2}/n \rfloor$ 只是逐 n 算术的归纳读法，**Lean 里没有一般 n 的面拆分定理**；n=9/10/11 是三个独立机检文件，不能当成一条一般定理的三个实例引用。

## 4 差空间全迷向那招能不能推广

宽 2 的链条：clause 解集对 $3$ 元多数封闭，配合全为奇重量，得 $(a-e)\cdot(b-e)=0$，故差空间全迷向，维数 $\le n/2$。宽 3 的对应封闭性是 $4$ 元近一致（NU4）：若 $4$ 个解点在每个坐标上至少 $3$ 个取同值，则逐坐标取该值的点仍是解；这是鸽笼论证；`n=4,5` 对全部宽 $\le 3$ clause 用 Python 检查未发现违例（未机检，代码库里没有对应定理）。但 NU4 没有唯一中位点，写不出双线性恒等式：$n=4$ 最优 $A$ 的平移差集上，Python 探索发现存在点积为 $1$ 的点对（未机检），全迷向直接不成立。要推广需换高阶条件（$4$ 阶张量、四次型或 $\mathbb{F}_2$ 上 $2$-rank），我没有可证候选，记未核实。

## 5 值不值得做

不建议按现有引擎做。计数下界是项数 $\ge 2^{n-1}/\text{容量}$；宽 3 在 n=6 的容量为 $16=2^{n-2}$（`maxCapacity3_6_eq`，`PvsNP/Width3Capacity6Witness.lean:46`），代入只得 $\ge 2$ 项（$32/16=2$），等于没有信息，即使容量定理完美也无用。n=4 的退化表述已在 Lean 里：`count_bound_degenerates`（`PvsNP/Width3Capacity.lean:284`）证明 $m$ 个宽 $\le 3$ term 覆盖全部奇点只能推出 $2 \le m$；n=5 的同型结论是 `degenerate_n5_sharp`（`PvsNP/Width3Capacity5Eq.lean:167`）。反过来，容量从 $2^{n/2}$ 跳到 $2^{n-2}$ 本身就是断层：宽 2 的精确结果不能靠加宽参数自然延续。宽 3 若要指数下界得换方法（如直接对「$m$ 个 3-CNF 之并覆盖奇点类」做结构或秩论证）。

## 6 仍未机检的部分

- n=7 容量：$\mathrm{cap}(7) = 24$。下界 $24$ 是 Lean 机检（`maxCapacity3_7_ge`，`PvsNP/Width3Capacity7Witness.lean:48`）；上界 $24$ 是 `tools/n7_audit.py` 的完整枚举（$L_3(Q_6)=24$，16 个 case、175,744,896 对、0 个 25 解），**非 Lean 机检**。Lean 内的区间上界仍是 `maxCapacity3_7_le_26`（`PvsNP/Width3Capacity7Face.lean:220`）。旧的「$25$ 不可达」直线证明已作废（公共偶邻居是 2 个不是 1 个，正确夹逼 $79 \le Q \le 155$）。
- $n = 8$：两端已机检，区间 $36 \le \mathrm{cap}(8) \le 47$（下界 `maxCapacity3_8_ge`，`PvsNP/Width3Capacity8Witness.lean:106`；上界 `cap8_le_47`，`PvsNP/Width3Capacity8Face47.lean:157`，由「48 不可达」的结构论证给出）；中间真值未知。方法界 $48$（`cap8_le_48`，`PvsNP/Width3Capacity8Face.lean:195`）是计数/面拆分路线的极限，不是真界。
- $n \ge 9$：n=9 区间 $[64,84]$、n=10 的 $[96,152]$、n=11 的 $[136,278]$，两端均已机检（见 3.9 与总表）；精确值全部未知，面拆分在每个 n 只压得动 1。
- NU4 封闭是否恰好刻画 3-CNF 可定义性：只做了单向的 Python 检查（未机检）。
- 「代价 $\ge 2^{n-2}$」对一般 $n$ 是否成立：无证明。
- 是否有已知文献处理「用 $\mathrm{codim} \le k$ 子立方覆盖一个奇偶类的最小代价」：未查。

n=4 的 $6$、n=5 的 $8$ 与 n=6 的 $16$ 不在本清单里：分别是 `maxCapacity3_4_eq`（`PvsNP/Width3Capacity.lean:258`）、`maxCapacity3_5_eq`（`PvsNP/Width3Capacity5Eq.lean:157`）与 `maxCapacity3_6_eq`（`PvsNP/Width3Capacity6Witness.lean:46`），均已机检。

## 7 如果做，第一步是什么

1. n=7 已卡死：$\mathrm{cap}(7)=24$（下界 Lean 机检，上界 Python 完整枚举，尚未形式化）。若要把它升为完整机检定理，需在 Lean 内重做 $L_3(Q_6)=24$ 的有限枚举，或给出新的 $25$ 不可达论证（旧的 $155<158$ 已作废）。n=8 的区间 $[36,47]$ 两端机检（$47$ 由 `cap8_le_47`），面拆分已证到头，下一步要么补二阶矩/层拆分，要么直接对「$m$ 个 3-CNF 之并」做结构论证。n=9/10/11 的区间见 3.9，面拆分在每个 n 只压得动 1，与 n=8 一样需要更强的手段才能继续压。
2. 同时试证 代价 $\ge 2^{n-2}$，等价于 容量 $\le$ 奇点总数一半。n=4 是例外（$6>4$），故至少要 $n \ge 5$。
3. 纸面定理没拿到前不写 Lean。

第 3 节那条矩加 Cauchy–Schwarz 的路线，在 n=5 已经走通到等式（`maxCapacity3_5_eq`）。推广时只需重算 $n$ 点奇数图的度与二阶矩：`degree_comp`（`PvsNP/ModThreeDegreeComp.lean:51`）是 MOD₃ 代数化路线的次数记账工具，与本节的纯计数路线互相独立。
