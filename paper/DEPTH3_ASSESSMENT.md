# 深度 3 之后：下一级缺什么（评估报告）

只评估。未改任何 `.lean`，未跑 `lake`/`lean`，未跑 build。事实来源是仓库文件的 `grep`/`sed` 读取，加上 OpenAlex / Crossref 检索（2026-12-06）。凡写「已机检」，指该定理在仓库里存在且其所在文件头部自述机检通过；本轮未重跑。

## 0. 口径：下一级有两个候选

深度 3 宽度 2 已经在 `paper/p7_depth3.md` 与 `paper/p9_two_rungs.md` 里闭合（上界 `parity3Gen_terms`，下界 `depth3_lower_sharp_pos`，两边同值 `2^{⌈n/2⌉-1}`）。所以「下一级」不是一个方向，是两个：

| 候选 | 含义 | 现有引擎能不能过去 |
|---|---|---|
| **A 纵向**：深度 4，宽度 2 | 多一层门，宽度不变 | 不能。项从「2-CNF 解集」变成「若干 2-CNF 解集之并」，容量引擎失效（见 §1 机械 2） |
| **B 横向**：深度 3，宽度 3 | 层数不变，clause 放宽到 3 | 不能。多数封闭被机检证否（`majority_fails_width3`，`PvsNP/Width3Capacity.lean`），容量只剩 per-n 枚举与鸽笼上界（见 §1 机械 2） |

本报告两个都过，因为缺的机械不同。四问的一句话答案：

| 问题 | 一句话 |
|---|---|
| ① 深度 3 多出什么 | 五件机械：形状归一化与代表元、单项容量从 1 变成 `2^{⌊n/2⌋}`（组合变线性代数）、覆盖除容量的除法引擎、ℕ 截断的边界处理、两套互不包含的宽度接口；只有第二件是新的数学，也是两个候选方向唯一共同的死点 |
| ② FSS 补完能到哪 | 到一条带预算的限制存在定理（`q = 1-(1-p)^m`，代价 `k·q`）；但 `(期望, 代价)` 只依赖 `q`，所以「迭代」等价于把单轮定理重参数化，而单轮定理在宽度 2（`t=1`）与宽度 3（`t=2`）给出的界都弱于或循环于 `2^{n/2-1}`，不能到下一级 |
| ③ 文献已有 | 深度 2 的 `2^{n-1}` 项 / 宽度 `n`（Xu 2021 Prop 2.4）；深度 3 无界扇入的 `2^{Ω(√n)}`（Håstad 1986）；开关引理（FSS 1981、Håstad 1986）；λ 重填充的一般界与数值（Krotov–Potapov 2021）；`NEXP ⊄ ACC⁰`（Williams 2011/2014） |
| ④ 三个下一步 | S1 宽度 3 的计数路线只给线性 `n/3`（1 到 2 天）；S2 FSS 迭代等价性加支配性（2 到 3 天）；S3 深度 4 的形状定理加枚举侦察（5 到 8 天） |

**最该先做 S1**：1 到 2 天、零风险、用一条一般 n 的机检定理给 11 个 per-n 容量文件的方法论收口。

## 1. 深度 2 到深度 3，机械上多出来的五件东西

「多出来」指深度 2 不需要、深度 3 必须有，且不是同一段代码换个常数。每件都写：内容、仓库落点、下一级缺的一块。

### 机械 1：形状归一化与「代表元」接口

深度 2 只需要一条谓词桥：`depth2_not_iff_dnf` 与 `isDNF_of_depth_or`（`PvsNP/Target.lean`）。它说的是「深度 ≤2 且 OR 根 ⇒ `isDNF`」，两个半边各自计数，电路不需要变成另一种数据表示。

深度 3 需要真正的规范化：`evalC_norm`、`sizeC_norm`（等号，不是 ≤）、`normal_form3`、`depth3_all_shapes`（`PvsNP/Depth3Normalize.lean`），把任意深度 ≤3 电路规范成「深度 ≤2 / DNF3 / CNF3」三类之一；还要 `parity3Gen_covered` 与 `theorem_fires`（`PvsNP/CoverageWitness.lean`）把构造放进 `Covered n`，让主定理在具体成员上真的发射。`p7_depth3.md` §3 末尾自己写了这条接口的弱点：归一化讲的是 `Circuit`，计数讲的是三元列表 `DNF3`，所以计数定理吃的是「形状代表元」，不是任意列表。

下一级缺的一块：没有 `normal_form4`。深度 4 的严格交替形状至少两类（`∨∧∨∧` 与 `∧∨∧∨`），加坍缩至少 5 个 case。更麻烦的是 `normA` 只合并同型父子、从不拆分，`tree4_norm_fails` 与 `nat_implies_hw_false`（`PvsNP/NatWidth2Bridge.lean`）已经机检「自然宽度 2 不蕴含 `widthOK (normA c)`」。所以深度 4 的形状引理必须与宽度接口同时设计，否则拿到的是一批空转的代表元，这正是 `AGENTS.md` 第 6 条记的「接口空真比没写更坏」。

### 机械 2：单项容量从 1 变成 `2^{⌊n/2⌋}`

深度 2 的容量是 1，理由是「项提到全部变量就固定一个点」，做成结构引理是 `live_dim_zero` 与 `live_length_ge`（`PvsNP/DnfCubeBridge.lean`）。论证只用一句「项求值只读出现的文字」，无域、无线性代数。

深度 3 的容量是 `2^{⌊n/2⌋}`，链条在 `PvsNP/MajorityParity.lean`：`maj_coord_id` → `inner_eq_parity_sum` → `span_isotropic` → `dim_le_half` → `card_le` → `capacity_le_uncond`。数学前提两条：「宽度 2 的项解集对逐坐标多数封闭」，「奇重量加多数封闭 ⇒ 差空间全迷向 ⇒ 维数 ≤ n/2」。

这是深度 3 唯一新增的数学，也是下一级唯一卡死的地方：

- 宽度 3：多数封闭被机检证否（`majority_fails_width3`，`PvsNP/Width3Capacity.lean`；具体是 `x0∨x1∨x2` 的三个满足点逐坐标多数为 0，而 0 不满足）。一般 n 只有鸽笼上界 `card_le_of_definableN`（`PvsNP/PigeonholeN.lean`，`n·|A| ≤ 3·2^{n-1}`），n=4/5/6 是精确等式 6/8/16，n=7 到 11 是区间 `[24,26]`/`[36,47]`/`[64,84]`/`[96,152]`/`[136,278]`（`paper/LADDER.md` 十四到十四补六）。
- 深度 4 宽度 2：一个项是「2-CNF 解集之并」。它是不是多数封闭，仓库没有结论，记为**未验证**；即使封闭，容量论证要的是「并」的维数界，`dim_le_half` 这种子空间论证不适用于并。所以两套引擎（组合容量、迷向容量）都不适用。

### 机械 3：覆盖乘容量的除法引擎（可复用，本身不缺）

两级用的是同一个引擎：`oddCount` 给 `2^{n-1}` 个奇点（`PvsNP/Depth3LowerGeneral.lean`），`count_lower_bound` 说「每项容量 C、覆盖全部奇点 ⇒ `2^{n-1} ≤ |d|·C`」。深度 2 代 `C=1`，深度 3 代 `C=2^{⌊n/2⌋}`，得到 `depth3_lower_sharp_pos` 的 `2^{n-1-⌊n/2⌋}`。

这一块不需要重做，下一级也不缺。但它把全部风险集中到机械 2：引擎是除法，分母没有指数上界就没有指数下界。换句话说，下一级真正缺的是分母，不是这个引擎。这与 `paper/ACC0_PLAN_1205.md` §0 的判断同构（有界扇入下「次数界」与「叶子数」是同一个数，定理内容等于「读不到全部输入」）。

### 机械 4：ℕ 截断与边界反例

深度 2：`depth2_bound_false_at_zero`（空 OR，深度 1，0 字面量，逐点等于 `PARITY₀`）与 `depth2_n1_sharp`。

深度 3：`depth3_bound_false_at_zero`（空 DNF 满足全部三条前提、结论为假）、`one_lower`、`one_upper`、`boundary_numbers`（记录 `2^{blk 0}/2 = 0` 与 `2^{0-1-0/2} = 1` 的分叉），都在 `PvsNP/Boundary.lean`。

下一级缺的一块：不需要新思想，但换台阶必须重做，因为计数表达式变了。深度 3 用的是「计算式」`2^{blk n}/2`，指数式在 n=0 读到 1，所以上界用计算式、下界带 `1 ≤ n`。深度 4 若沿用同一构造，边界簿记是 1 天量级的复制工作；若构造变了，必须先重做这张表才能写定理。

### 机械 5：宽度接口的两套路线互不包含

深度 3 有两条并列路线：`NatWidthBridge.coverage_bridge`（自然宽度 2 加严格交替 `Alt`）与 `Depth3Capstone.depth3_all_gates_uncond`（归一化后的 `widthOK (normA c)`）。`tree4_norm_fails` 与 `nat_implies_hw_false` 机检两者互不包含，所以论文里必须两条都写，不能合成一条。

下一级缺的一块：深度 4 需要第三次设计。`normA` 的合并规则在 4 层会同时改变交替型与宽度，而 `NatWidth2` 与 `Alt` 都不带层数参数。这一条与机械 1 是同一笔债，不是两笔。

### 小结表

| 机械 | 深度 2 的解法 | 深度 3 的解法（落点） | 下一级缺的一块 |
|---|---|---|---|
| 1 形状归一化 | `isDNF_of_depth_or` | `normal_form3`、`depth3_all_shapes`、`parity3Gen_covered` | 无 `normal_form4`；`normA` 不保宽度 |
| 2 单项容量 | 容量 1（`live_dim_zero`） | 容量 `2^{⌊n/2⌋}`（`MajorityParity` 七条链） | 宽度 3 多数封闭失效；深度 4 是「并」，两套引擎都不适用 |
| 3 覆盖除容量 | `2^{n-1} ≤ |d|·1` | `count_lower_bound` 代 `C=2^{⌊n/2⌋}` | 不缺，但依赖机械 2 的分母 |
| 4 边界 | `depth2_bound_false_at_zero` | `depth3_bound_false_at_zero`、`boundary_numbers` | 构造变了就要重做簿记（1 天） |
| 5 宽度接口 | 单条谓词桥 | `coverage_bridge` 与 `widthOK (normA c)` 两条 | 第三条设计，且与机械 1 合并做 |

## 2. 现有 FSS 缺口补上后能到哪

### 2.1 先纠正一件事：一般 w 的尾和已经机检，不是缺口

`paper/AUDIT_FSS_1205.md` 审的是 2026-12-05 白天那版（`FssAssembly.lean` 240 行）。夜里 `f7b718d` 又落了 `PvsNP/BinomialTail.lean`（454 行），里面三条正好是「一般 w」：

- `binomTail p w t = Σ_{j<w-t} C(w,j)·p^j·(1-p)^{w-j}`（`:251`）
- `sum_weight_resid_wide`（`:258`）：单个项「残余仍宽」的概率等于 `binomTail p T.width t`，精确等式，宽度任意
- `expectedResidWide_eq_lsum_binomTail`（`:344`）：整个列表 `E = Σ_T binomTail p w_T t`；`prob_method_budget_binomTail`（`:380`）把 `prob_method_budget` 的假设换成尾和

所以真正缺的不是尾和，是三块接口：(a) `usedVars` 与 `residWidth` 的复合法则（`FssAssembly.lean:169` 有 `compose`、`:197` 有 `aliveCount_compose_le`、`:204` 有 `wideCount_compose_le`，但没有 `usedVars (compose σ ρ) ≤ usedVars σ + usedVars ρ`）；(b) 第二轮只在存活坐标上抽样时的预算记账；(c) 子立方 parity 桥：限制后算的是「自由坐标上的 parity ⊕ 常数」，仓库没有 `parityN` 与 restriction 的交换律。

### 2.2 补完后能写的陈述

定理形状（FSS-iter，目标）：对任意 `k`、`t`、`m`、`p ∈ [0,1]`，令 `q = 1-(1-p)^m`。若 `Σ_{T∈d} binomTail q (width T) t < 1`，则存在 `ρ : Fin k → Option Bool` 使 `residWide d t ρ = 0` 且

```
usedVars ρ · (1 - Σ_T binomTail q (width T) t) ≤ k · q
```

这是把 `IteratedShrink.lean:261` 的 `prob_method_budget`（单轮，`usedVars·(1-E) ≤ k·p`）里的 `p` 换成 `q`。

关键观察（这是本节最有价值的一句）：「迭代」不是新的自由度。复合只记录「哪些坐标被赋值过」，不记录值；`residWidth` 只看被赋值坐标的个数，不看取值。m 轮独立抽样后每个坐标被赋值的概率恰是 `q = 1-(1-p)^m`，于是「残余宽项的期望」与「已用坐标的期望」都只是 `q` 的函数。所以 m 轮 `p` 与一轮 `q` 给出**完全相同的** `(E, E[usedVars])`，也就给出完全相同的界。补上迭代不会增加任何新的不等式，只是把单轮定理重参数化。这条本身可以机检成一条小定理（两轮情形即可说明，见 S2）。

### 2.3 代入 PARITY 的数字，以及为什么到不了下一级

**宽度 2，阈值 `t = 1`**（残余宽度 ≤ 1 的项，文字都是单文字，故每个残余项必须提到全部自由坐标，容量回到 1）：

- `binomTail q 2 1 = (1-q)^2`。存在性要求 `M(1-q)^2 < 1`。
- 预算给 `usedVars ≤ k·q/(1-E) ≤ 2nq`（当 `M(1-q)^2 ≤ 1/2`），于是自由坐标 `n' = n - usedVars ≥ n - 2nq`。
- 深度 2 的覆盖论证（在子立方上）给 `M ≥ 2^{n'-1} ≥ 2^{n-1-2nq}`。
- 若 `M = 2^{αn}`，下界要求 `q ≥ 1 - α - 1/n`；存在性要求 `q > 1 - 2^{-αn/2}`。两者相容，例如 `q = 1 - 2^{-αn/2}`。把 `q` 代回下界，指数变成 `n-1-2nq ≈ -n`，界退化成常数。

结论：`t=1` 一格给不出任何指数界。原因不是常数松，而是**循环**：要拿到 `2^{n/2-1}` 必须先假定 `M ≥ 2^{n/2-1}`（否则存在性条件自动满足、下界自动变强，两边都无法同时成立）。

**宽度 2，阈值 `t = 2`**：宽度 2 的项本来就满足 `residWidth ≤ width ≤ 2`，所以「残余宽项为 0」恒真，`residWide_exists_trivial`（`FssResidual.lean:192`）就是取 `ρ` 全留空。`prob_method_budget` 在 `p → 0` 时给 `usedVars = 0`，推回的正是现有 `capacity_le_uncond + count_lower_bound`，即 `depth3_lower_sharp_pos` 本身，零新增。`t = 0` 无意义（要求全赋值），`t ≥ 3` 对宽度 2 不存在。所以宽度 2 只有 `t=1` 一格可用，而它循环。

**宽度 3，阈值 `t = 2`**（这是 FSS 对横向候选 B 的唯一用法：把残余宽度压到 2，再用现有容量）：

- `binomTail q 3 2 = (1-q)^3 + 3q(1-q)^2 = (1-q)^2(1+2q)`。存在性要求 `M(1-q)^2(1+2q) < 1`。
- 残余宽度 ≤ 2 的项在原空间接受集 ≤ `2^{usedVars}·2^{n'/2}`（`usedVars` 个坐标任意，其余走 `capacity_le_uncond`），覆盖 `2^{n-1}` 个奇点给 `M ≥ 2^{n/2-1-usedVars/2}`，即 `M ≥ 2^{(n-usedVars)/2-1}`。
- 因为 `usedVars ≥ 0`，右边的指数 `(n-usedVars)/2-1 ≤ n/2-1`，**恒弱于**现有界；而杀光宽项要求 `1-q < M^{-1/2}` 量级，`q ≈ 1`，`usedVars ≈ n`，界退到常数。

结论：FSS 对宽度 3 的作用是负的，它把 `2^{n/2-1}` 换成 `2^{(n-usedVars)/2-1}`。对 `t ≥ 3` 没有容量可用（多数封闭失效），FSS 就算把宽度压到 3 也没有分母。

### 2.4 所以补完 FSS 的正确用途是什么

不是新下界，是两件确定能拿的东西：

1. 一条机检的「限制存在性 + 预算」定理（真定理，可进论文附录），把 `IteratedShrink` 从「单步条件引理」升级为「带迭代与预算的接口」。
2. 一条机检的**负结果**：FSS 加预算在宽度 2 与宽度 3 上都给不出超过 `2^{n/2-1}` 的界。这是 20 到 60 行算术（见 S2 的 (c)），但它把「FSS 还没做完」变成「FSS 已证明不够」，后者对项目有用得多。

## 3. 文献已有、不可能超过的部分

逐条给依据。这一节的作用是划线，避免把已知结果当新数学重做。

1. **深度 2 的 `2^{n-1}` 项、宽度必须为 `n`**。Xu 2021（arXiv:2109.13917）Prop 2.4 原句已逐字记在 `paper/novelty_check.md`：「Every DNF (or CNF) formula computing PAR_n requires width n and 2^{n-1} clauses」。我们的 `dnf_size_lower_sharp` / `both_sides_sharp`（`n·2^{n-1}` 字面量）是这条经典界的机检重做，`p6_depth2_complete.md` 摘要自己写了「不是新数学」。不能宣称新。

2. **深度 3 无界扇入的 `2^{Ω(√n)}`**。Håstad 1986，Almost optimal lower bounds for small depth circuits，DOI `10.1145/12130.1213`（Crossref 已核，STOC 1986）。我们的宽度 2 结果 `2^{n/2-1}` 数值更强但模型更窄，两者不冲突；但「深度 3 一般门」这一档的最优界是文献的，不要试图在那里超过。

3. **开关引理 / FSS 本身**。Furst–Saxe–Sipser 1981 与 Håstad 1986。仓库 `FssAssembly.lean` 是「逐实例条件引理 + 杀光持久性」，`AUDIT_FSS_1205.md` §3.3 明说它没有从电路规模推出宽项数、也没有选 `t ≈ log(#terms)` 的机制，不能用于大 DNF。`novelty_check.md` 还点出更硬的一条：Håstad 的 `(5pk)^s` 需要「编码树 / 典范限制」把受限函数写成小决策树，而我们只保证「没有宽项」，两者不等价。所以不能写成「实现了 switching lemma」。

4. **λ 重填充的数值界**。Krotov–Potapov 2021，On Multifold Packings of Radius-1 Balls in Hamming Graphs，IEEE Trans. Inform. Theory 67:3585–3598，DOI `10.1109/TIT.2020.3046260`（Crossref 已核）。`paper/WIDTH_ASSESSMENT.md` 记了具体差距：n=9/10/11 文献给 80/149/273，我们 Lean 内是 84/152/278；n=7 文献 24，我们 Lean 内只有 `[24,26]`。`packing3_image_projN`（`PvsNP/PackingBridge.lean:239`）只做包含关系 `cap3(n) ≤ P_3^2(n-1,1)`，数值一律引文献。这一半不可能超过，也不该尝试。

5. **`NEXP ⊄ ACC⁰` 与三道屏障**。Williams 2011/2014（`paper/references.md` 已核 DOI）、Smolensky 1987、Razborov–Rudich 1997。`paper/ASSESSMENT_DEPTH4.md` §5 已经写清：第 4 级做完是「机检验证一个已知定理」，不是新数学。

6. **我们自己的 `2^{⌈n/2⌉-1}` 精确计数**。OpenAlex 检索（2026-12-06，「parity depth three formula width two」「majority closed 2-CNF parity lower bound」「isotropic subspace odd weight majority closed set」）无同名结果；`p7_depth3.md` §8 自述「不声称新颖，容量论证是标准的 majority-closure 计算」。判定：可宣称的只有 artifact（无残余容量假设、n=0 与 n=1 的边界、`#eval` 表、三个默认公理），不能宣称定理本身新。若论文想写「此前未见」，状态是**未验证**，不是已确认。

## 4. 建议的三个下一步（按性价比排序）

约束：每条都 ≤ 2 周形式化；不碰 `>2 周` 的工程（`ASSESSMENT_DEPTH4.md` 已把 ACC⁰-SAT 判死，不再投）。

### S1 `width3_count_linear_only`：宽度 3 的计数路线只给线性下界（1 到 2 天）

内容：用 `PigeonholeN.card_le_of_definableN`（已机检，一般 n：`n·|A| ≤ 3·2^{n-1}`）接计数引擎，得 `M ≥ 2^{n-1} / (3·2^{n-1}/n) = n/3`；再证 `n/3 < 2^{n/2-1}`（n ≥ 6 起，`norm_num` 加 `nlinarith`）。打包成一条：宽度 3 的容量乘计数路线对每个 n 只给 `⌈n/3⌉` 项，与宽度 2 的真值 `2^{n/2-1}` 差一个指数。

为什么值：把 11 个 per-n 容量文件（`Width3Capacity5` 到 `Width3Capacity11`，见 `LADDER.md` 十四）的方法论一次性收口，结论从「每个 n 一个区间」升级为「这条路线的天花板是线性」。`LADDER.md` 里 `count_bound_degenerates` 只在 n=4 说了「只剩 2 项」，一般 n 的版本还没有。

风险：低。唯一坑是 `Definable3N`（集合口径）到 `Term`（列表口径）的一般 n 桥；per-n 版本 `definable_of_term`（`Width3Capacity7.lean:189`）有，一般 n 要 30 到 60 行。

失败退到：桥写不动就只证算术部分（`n/3` 与 `2^{n/2-1}` 的比较），把「计数路线」标成纸面结论，其余照发。

### S2 `fss_iterated` 与 `fss_cannot_beat`：把 FSS 收尾成「等价 + 支配」（2 到 3 天）

内容四块：
(a) 复合账：`usedVars (compose σ ρ) ≤ usedVars σ + usedVars ρ`，`residWidth` 的复合律（60 行，`compose` 已在 `FssAssembly.lean:169`）。
(b) 两轮归约：两轮 `p` 的 `(E, E[usedVars])` 等于一轮 `q = 1-(1-p)^2` 的（100 到 200 行，用 `BinomialTail` 的逐坐标因子引理做卷积；也可只证 `usedVars` 与尾和两边分别相等，避开分布层）。
(c) `fss_cannot_beat_capacity`：`t=1`（宽度 2）与 `t=2`（宽度 3）两格，对每个 `M, q` 证明导出的指数 ≤ `n/2-1` 或退化为常数（20 到 60 行算术）。
(d) `parity_restrict`：限制后是自由坐标的 parity ⊕ 常数（80 到 150 行，可选；不做则 (c) 的 `t=1` 一格标纸面）。

为什么值：这是唯一能一次性回答「FSS 值不值得继续投」的动作，且产出是论文级的负结果加一条真接口。做完之后 FSS 线可以关闭，不再占子线。

风险：中低。(b) 的分布层若卡住，退到只做 `usedVars` 的期望等式（不需要联合分布）。真正的风险是 (c) 的陈述方式：必须写成「对每个 M, q，derived ≤ existing」，不能写成「FSS 无用」这种没有量词的句子，否则违反本仓库的空真纪律。

失败退到：只交 (a) 加一条单轮尾和版本的 `prob_method_budget`（已是真定理），把 (c) 写成数值反例表（`M = 2^{n/2-1}`，n = 8、16、32 三个点），标注「未机检一般 n」。

### S3 深度 4 宽度 2 的边界（5 到 8 天，先侦察后动工）

内容：
(a) 侦察（1 到 2 天）：n = 6 或 8 上枚举「4 层、每 clause ≤2 文字」的小对象，看能否用少于 `2^{⌈n/2⌉-1}` 项算 PARITY（`#eval`/`decide`，照 `Parity6Search.lean` 的写法）。
(b) 若侦察找不到更优：`normal_form4` 加 `depth4_all_shapes`（300 到 500 行，照 `Depth3Normalize.lean` 的结构，5 个 case）。
(c) 归约 `depth4_width2_lower`：需要「若干 2-CNF 解集之并」的容量引理。这是新数学，仓库零底座，**未验证**。

为什么排第三：这是唯一可能「往上走」的方向，但它的第一步就可能证否自己（深度 4 若真的更强，就要新容量引擎，超过 2 周，触犯判死线）。所以必须先做 (a) 的枚举，不许直接写 (c)。

风险：高。(a) 有实打实的概率找到更优对象（`parity4two_computes` 在 n=4 已经说明深度 3 比深度 2 省一个指数，深度 4 再省一格不是不可能的）；(c) 没有文献可抄。

失败退到：只交 (a) 与 (b)，加一条机检说明「4 层宽度 2 的项接受集是 2-CNF 解集之并，`dim_le_half` 那类子空间论证不适用」（给具体反例，照 `majority_fails_width3` 的写法），明确写「容量引擎不适用」，不做下界。

### 排序理由

S1 的单位成本产出最高（1 到 2 天换一条一般 n 的判死定理，顺手收口 11 个文件）；S2 次之（2 到 3 天换 FSS 线的关闭决定，且负结果可进论文）；S3 最贵且第一步就可能失败，所以最后做，且必须先侦察。

## 5. 判死清单与未验证清单

**判死（有仓库依据）**

1. FSS 加预算在宽度 2 上给不出超过 `2^{⌈n/2⌉-1}` 的界：依据 `binomTail q 2 1 = (1-q)^2`（`BinomialTail.lean:251`）与 `prob_method_budget` 的 `1-E` 除法损失（`IteratedShrink.lean:261`），两条要求相容于同一 `q`，见 §2.3。
2. FSS 在宽度 3 上只会削弱现有界：残余宽度 ≤2 后套 `capacity_le_uncond` 得 `2^{(n-usedVars)/2-1}`，恒 ≤ `2^{n/2-1}`。
3. 宽度 3 的容量乘计数路线只给线性：`card_le_of_definableN` 给 `n·|A| ≤ 3·2^{n-1}`，相除即 `n/3`。
4. 深度 4 与宽度 3 都不能复用 `MajorityParity` 的七条链：宽度 3 的多数封闭已被 `majority_fails_width3` 证否；深度 4 的项是「并」，不是子空间。

**未验证**

1. 深度 4 宽度 2 是否存在严格优于 `2^{⌈n/2⌉-1}` 的构造（未做枚举；S3 的 (a) 就是补这一格）。
2. 深度 4 宽度 2 的项接受集是否多数封闭（未证，也未找反例）。
3. `2^{⌈n/2⌉-1}` 在文献中的状态：OpenAlex 未检出同名结果，不等于不存在；只能写「未检出」。
4. Håstad 1986 的界是否在宽度 2 的子类上已经被覆盖（未读原文，只核了 DOI 与标题）。

**本报告没做的事**

未改 `.lean`，未跑 `lake`/`lean`，未跑 `verify_all.sh`。所有「已机检」均为文件自述，未经本轮复跑；若要写入论文，S1 到 S3 的产物必须过一次全库或至少目标模块的编译（`AGENTS.md` 第 7 条：子线自报的 EXIT=0 不可信）。
