# 空真体检（vacuity audit）— 2026-12-05

范围：6 个模块，只判「前提有没有非平凡实例 / 结论有没有信息量 / 是否只是改名」。

```
PvsNP/Depth2ParityEndToEnd.lean
PvsNP/FssAssembly.lean
PvsNP/KillWideTerms.lean
PvsNP/SwitchingPerTerm.lean
PvsNP/CircuitDnfBridge.lean
PvsNP/RestrictionExpectation.lean
```

## 方法与免责

- **只做陈述层判定**，没改任何 `.lean`。
- 未重新编译：本机禁 `lake`/`lean`；`origin/main` 落后本地 **2809** 个提交（`git rev-list --left-right --count origin/main...HEAD` = `0 2809`），远程 CI 构建跑的是旧代码，没有核验价值。所以「编译通过」不在本报告背书范围内；下面的「实例」全部引用文件里**已有名字、已机检（`decide`/`norm_num`）**的见证定理，不是我口算的。
- 判定口径：
  - **A 前提可满足**：给得出具体 n / 具体对象 / 可核数字。给不出（或只在退化档 n=1 / 空列表）→ 标「疑似空真」。
  - **B 结论信息量**：实质界 / 恒真废话（`0 ≤ x`、`≤ 总数`、`P→P`）/ 具体证人。
  - **C 重复度**：和哪条是同一证明项、同一命题换名、或特例。

## 总表

### 1. Depth2ParityEndToEnd

| 定理 | 前提实例 | 结论信息量 | 重复于 |
|---|---|---|---|
| `oddSet_card` (n>0) | n=1→`1=2^0`；n=2→`2=2^1` | 实质计数等式 | 新 |
| `even_card_eq_odd_card` (n>0) | n=2→`2=2` | 实质（翻转双射） | 新 |
| `term_mentions_all` (hcomp) | n=2，d=`xorDNF`，T=`[pos0,neg1]`，接受点 (0,1)；termVars={0,1}=全坐标 | 实质引理 | 与 `dnf_no_parity_of_width_lt`、`circuit_parity_implies_wide` 同一「翻未读坐标」机制，陈述不同 |
| `term_pins_all` (hm) | n=2，T=`[pos0,neg1]`，唯一接受点 (x₀=1,x₁=0) | 实质 | 新 |
| `parity_dnf_terms_lower_bound` (n>0 + hcomp) | n=2，d=`xorDNF`，`2^(2-1)=2 ≤ 2` 取等 | **实质（指数项数下界）** | 新（是 `dnf_no_parity_of_width_lt` 的定量升级） |
| `depth2_parity_needs_wide_term` | **n≥2 举不出**；仅 n=1（单输入门 `x₀`）平凡实例 | 结论本身实质（∃宽项） | `CircuitDnfBridge.circuit_parity_implies_wide` 原样，**`hWF/hdepth/hfan` 三个假设在证明里被直接丢弃**（证明项只吃了 `hd/hn/hpar`） |
| `parity_terms_exponential` | n=2，`xorCircuit`/`xorDNF`，`2 ≤ 2` 取等 | 实质 | 即 `parity_dnf_terms_lower_bound` 经 `toDNF_correct` 抬到电路口径 |
| `depth2_parity_exponential` | **仅 n=1 平凡实例**（同上） | 实质（内容全在无深度版） | `parity_terms_exponential` 原样，3 个假设未用 |
| `no_small_depth2_circuit` | n=1，C=`const false`（nodes 单节点，depth=1，fanin=0），d=`[]`，`0<1` 成立 | 结论=②的逆否，非新信息 | ② 的逆否命题 |
| `xor_terms_bound` / `xor_bound_tight` | `xorCircuit`（7 门，depth=4）、`xorDNF`（2 项） | 具体证人（好） | 新 |

> **关键判定**：`depth2_*` 两条的前提在 n≥2 **举不出**，不是「还没找到」，而是**可证不可能**：`WellFormed` 要求每节点 `level < depth`，且引用节点的 `level` 严格更小；`depth ≤ 2` ⇒ 电平只有 0、1；电平 0 的节点不能有引用（否则找不到 level<0），所以只能是 `inp`/`const`；电平 1 的门只能吃「至多 2 个输入/常量」，一层 `and/or/not/mod` 的任何单门都算不出 XOR₂（`mod 2` 只能给 XNOR，且 `toDNF` 本来就排除 MOD）。所以这两条作为**深度 2 定理**是空真的；有内容的只有去掉深度前提的 `parity_terms_exponential` / `parity_dnf_terms_lower_bound`。
> 附带纠正：文件头「诚实条款 2」把原因写成「NOT 要单独占一层、AND/OR 再各占一层」，这是对某种**多层构造**的说明，不是不可能性的证明；真正的不可能性来自「depth≤2 ⇒ 单门层」。

### 2. FssAssembly

| 定理 | 前提实例 | 结论信息量 | 重复于 |
|---|---|---|---|
| `lsum_pow_le_len_mul` | p=1/2，`fourWide4`（4 条宽 4，t=3）：`4·(1/2)^4=1/4 ≤ 4·(1/2)^3=1/2` | 实质不等式 | 新（把和式压成「个数×幂」） |
| `kill_all_wide_of_small` | `4·(1/2)^3=1/2<1`，具体 `killRho4` 已 `decide` 验 `wideCount=0` | 实质（存在性） | `KillWideTerms.kill_wide_exists` + `lsum_pow_le_len_mul` 的包装，结论相同、假设更好用 |
| `restricted_vars_le` | 无前提；`freeVars ρ ≤ k` 对**任意** ρ 成立（`card(filter) ≤ card(univ)`） | **恒真废话（零信息）** | 新，但没内容 |
| `fss_step` | (a) 同上一行，可满足；(b) 对任意 ρ 恒成立 | **(a) 实质；(b) 恒真废话**——「变量数不增」这一半是空的 | (a)=`kill_all_wide_of_small`；(b)=`restricted_vars_le` |
| `kill_persists` | `wideCount killRho4 3 = 0` 已机检 | 真但极弱（过滤单调 ⇒ 多钉不会复活） | `wideCount_compose_le`（=`filter_length_le` 单调性） |
| `iterated_kill` | 同上，叠任意 σ₁σ₂σ₃ 仍 0 | 弱：它只重复「宽项数还是 0」，**没有记录残余宽度下降** | `kill_persists` 的归纳 |

> **两个硬问题**：
> 1. `fss_step` 的 (b) 是 `freeVars ρ ≤ k`，而 k 是总坐标数 ⇒ 对任何 ρ 都真，**不是**「比上一轮变量少」。有意义的形状应是 `freeVars (compose σ ρ) ≤ freeVars ρ`（也平凡可证，但至少是「不增」的正确对象）。现在这一半是凑字数。
> 2. 文件头宣称「宽度被压到阈值以下」。按本文件的定义 `strictAliveB`（**任一支撑坐标被钉死就算死**），`wideCount=0` 只推出「每个宽项**至少**被钉一个坐标」，即残余宽度 **≤ w−1**，**推不出 ≤ t**。要「≤t」得靠 t 轮迭代 + 每轮阈值下降，而 `iterated_kill` 恰恰把阈值钉死不动、只重复证同一个 0。**这句是过度声明，必须改。**

### 3. KillWideTerms

| 定理 | 前提实例 | 结论信息量 | 重复于 |
|---|---|---|---|
| `kill_wide_exists` | `fourWide`（4 条宽 3，t=2，p=1/2）：`4·(1/2)^3=1/2<1`；`killRho`(钉 0,3,4) 已 `decide` 验 `wideCount=0` | **实质（平均法：期望<1 ⇒ 存在杀光限制）** | 新；与同仓库「并集界」`badWeight_le_sum`/`survival_prob_le` 是不同工具（那边给上界，这边给存在性） |
| `numeric_eight_not_lt` | `eightWide`：期望 `8·(1/8)=1`，恰不满足 `<1` | 诚实标定（说明平均法在这一档失效） | 新（负面标定，好） |

> 这是这批里**唯一一条我愿意背书为「有真内容」的存在性定理**。但注意它的「杀」也是 `strictAliveB` 口径，与下节的口径不一致问题一样存在。

### 4. SwitchingPerTerm

| 定理 | 前提实例 | 结论信息量 | 重复于 |
|---|---|---|---|
| `badWeight_le_perTermSum` | p=1/4，`ptD`（24 条宽 2，t=1）：RHS `=24·(7/8)^2=147/8` | 真不等式，但**零新增**：纯合成既有两条 | `SurvivalUnionBound.badWeight_le_sum` ∘ `survWeight_eq_pow` |
| `badWeight_le_wideCount` | 同上：RHS `24·(7/8)=21` | 同上；且 `ptD` 里 24 条全是坏项 ⇒ 与 `|d|` 版本数值完全一样 | `SurvivalUnionBound.survival_prob_le`（把 `|d|` 换成 `#坏项`，实例里两者相等） |
| `badWeight_le_widthMul` | `hw` 对 `ptD` 成立（全宽 2）⇒ 又得 `147/8` | 同上 | `badWeight_le_perTermSum` 在「等宽」下的特例 |
| `perTerm_gt_one` / `wide_gt_one` | — | 自认：`147/8 > 1`、`21 > 1` ⇒ **这三条界在本档全都不能推出「存在杀光」** | — |

> 判定：三条「定理」是**同一条已存在的不等式换三种记法**，数字上界全 > 1，对 n=4 这一档**不可用**。文件自己写了「仍旧真空」，属实。

### 5. CircuitDnfBridge

| 定理 | 前提实例 | 结论信息量 | 重复于 |
|---|---|---|---|
| `circuitEval_compat` | 无前提（任意 C、任意 xs） | 实质口径桥 | 新 |
| `toDNF_correct` | `toDNF xorCircuit = some xorDNF`（`by decide`） | **实质正确性定理** | 新 |
| `circuit_parity_implies_wide` | n=2，`xorCircuit`；`xor_width_instance` 给出 `∃t∈xorDNF, 2≤t.length` | **实质** | 新（`Depth2ParityEndToEnd` 那条是它的空真加壳版） |
| `xor_width_instance` | 具体 ∃，`decide` | 具体证人（好） | 新 |

> 这个模块是六份里**最干净**的：前提（`toDNF C = some d`）有真实例且被机检，结论是实质结构定理。唯一要提的是 `toDNF` 对 MOD 返回 `none`，所以「前提可满足」隐含「电路无 MOD 门」——这不影响它，但**正是它让 `Depth2ParityEndToEnd` 的深度前提只剩 n=1**。

### 6. RestrictionExpectation

| 定理 | 前提实例 | 结论信息量 | 重复于 |
|---|---|---|---|
| `term_survive_prob` | **无前提**；n=8、宽 3、p=1/2 ⇒ `1/8`（`term_survive_prob_instance` 机检） | **实质精确等式** | 与 `SurvivalUnionBound.survWeight_eq_pow` **同形不同模型**（`(1-p)^w` vs `(1-p/2)^w`），不算重复但要标口径 |
| `wide_expected_decrease` | **无前提**；`demoDNF`、t=3 ⇒ `7/64`（`expectedWide_instance` 机检） | **实质（线性性）** | 新 |
| 数值表（`survive_table_row1..4`、`expectedWide_instance2`、`weight_total_eight`） | 具体 | 具体证人（好） | 重复同一形状的不同数 |

> 无前提 ⇒ 「前提可满足」自动成立，不存在空真；结论是精确等式/恒等式，信息量足。这份是**地基里最可信的一块**。

## 必须处理

按优先级：

### P0-1 `fss_step` 的「宽度压到阈值以下」是过度声明（FssAssembly 头注 + §3 注释）
`strictAliveB` 的「死」= 至少一个支撑坐标被钉，**不是**被证伪。所以 `wideCount d t ρ = 0` 只给「每个宽项残余宽度 ≤ w−1」，给不出 ≤ t。要么
(a) 把结论改写成「残余宽度 ≤ max(t, w−1)，且迭代 t 轮后 ≤ t」，并补一条**残余宽度记账引理**（`|T|ρ| = |supp T| − #(dom ρ ∩ supp T)`）；要么
(b) 删掉那句声明，明说这一步只做「宽度至少降 1」。

### P0-2 `iterated_kill` 没迭代任何东西
阈值 t 全程不动，所以第 2 步起只是在重复「还是 0」。真正的 FSS 迭代必须**逐轮下调阈值**（t, t−1, …）并证明每轮都适用。现在的形状对 FSS 无用，建议废掉或改写成「阈值序列 + 残余宽度」版。

### P0-3 `fss_step`(b) / `restricted_vars_le` 是恒真废话
`freeVars ρ ≤ k` 对任意 ρ 成立。改成 `freeVars (compose σ ρ) ≤ freeVars ρ`（或「每轮至少钉 1 个新坐标」），否则这半条不算交付。

### P1-1 `depth2_parity_needs_wide_term` / `depth2_parity_exponential` 空真（n≥2 举不出）
两个选择：
- **废**：它们就是 `circuit_parity_implies_wide` / `parity_terms_exponential` 加了 3 个**证明里根本没用**的假设。删掉深度版，保留无深度版（已有）。
- **留但改名**：把 `depth2_` 前缀去掉，或者显式加 `n = 1` 的说明。现在的名字会让读者以为「深度 2 有内容」。

> 顺带：`hWF/hdepth/hfan` 在证明项里被丢弃，这一点可以直接从源码看出来（`exact circuit_parity_implies_wide hd hn hpar` / `exact parity_terms_exponential C d n hd hn hpar`）。这是「前提白挂」的典型，属于空真的近亲。

### P1-2 `no_small_depth2_circuit` 只是 ② 的逆否
不假，但零新增。建议留着当接口可以，但别再当「第 ③ 步独立成果」记账。

### P1-3 SwitchingPerTerm 三条全是改名，且界 > 1
`badWeight_le_perTermSum` / `_wideCount` / `_widthMul` = `badWeight_le_sum` ∘ `survWeight_eq_pow` 的三种记法，实例数值 `147/8`、`21` 都 > 1，推不出存在性。建议：**只留 `perTerm_gt_one` 这条负面标定 + 一段说明「这条路到此为止」**，把三条包装定理降级为 `private`/删掉，别再进 CHANGELOG 当进展。

### P2-1 两套「杀」的口径必须对齐
- `RestrictionExpectation`/`KillWideTerms`/`FssAssembly`：`strictAliveB`，「被钉死就算死」，存活概率 `(1-p)^w`。
- `SurvivalUnionBound`/`SwitchingPerTerm`：`survivesB`，「被钉到相反值才算死」，存活概率 `(1-p/2)^w`；**这个才对应** `CanonicalTreeBase.restrictTerm`（只有 `hasConflict` 才 `none`、才可删）。

两套都自洽，但**只有后者能接上仓库里真正的「限制后 DNF 改写/删项」机器**。FSS 链要落地到 CanonicalTree，必须换到 `survivesB` 口径（代价是常数从 `1-p` 变 `1-p/2`，界会松，但语义对）。现在两条线并行且名字都叫「杀/存活」，很容易被误读成同一件事。

### P2-2 `term_survive_prob` 的「对一切 p:ℚ」不要当概率读
它是代数恒等式；p>1 时右边为负，不可能是概率。建议在 docstring 里点明「仅 p∈[0,1] 时有概率解释」，避免被引用成概率陈述。

## 一句话结论

- 26 条主定理里，**2 条疑似空真**（`depth2_parity_needs_wide_term`、`depth2_parity_exponential`：n≥2 造不出实例，且深度假设在证明里未使用）。
- **2 条结论含无信息量部分**（`restricted_vars_le` 整条恒真；`fss_step` 的 (b) 半条恒真）。
- **6 条是同一条换名/特例/逆否**（`depth2_parity_needs_wide_term`、`depth2_parity_exponential`、`no_small_depth2_circuit`、`kill_all_wide_of_small`、`kill_persists`+`iterated_kill`、SwitchingPerTerm 三条）。
- 真正有内容、实例可核的：`parity_dnf_terms_lower_bound`、`kill_wide_exists`、`toDNF_correct`、`circuit_parity_implies_wide`、`term_survive_prob`、`wide_expected_decrease`。
