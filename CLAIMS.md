# CLAIMS.md — 这个 artifact 能说什么，不能说什么

最后更新：2026-12-04 凌晨（夜班第二轮）

写这份东西的原因：我们证了一堆机器可检验的东西，但对外一句话说错，整件事就变成吹牛。
所以把每条主张按"已证 / 条件式 / 未证"分档，每档给出 Lean 定理名和验证方式。

---

## 一、无条件已证（零 sorry，公理只有 propext / Classical.choice / Quot.sound）

### C1. 严格空间类塌缩到单个 oracle
`PvsNP.DSPACEStrict ⊆ PvsNP.OracleP PvsNP.codeOracle2`

- 定理：`PvsNP.headline_strict`（`PvsNP/HeadlineStrict.lean`）
- 另一条同样内容的组合证明：`PvsNP.headline_strict_via_pspace`
- 也可以从逐见证形式进：`PvsNP.headline_strict_witness`

### C2. 主定理的字面形态
`PvsNP.PSPACE ⊆ PvsNP.OracleP PvsNP.codeOracle2`，其中 `PSPACE` 是**本仓库定义的弱口径 PSPACE**。

- 定理：`PvsNP.pspace_subset_OracleP_unconditional_final`（`PvsNP/CollapseExactD0Final.lean`）
- ⚠️ 这里的 `PSPACE` 是"限时模拟 + 单带 + 输入计入空间 + 超时算拒绝"的类，不是教科书 DSPACE 的并集。详见 `SEMANTIC_BRIDGE.md` 与 `AUDIT_REVIEW.md` §1、§2。

### C3. 相对化屏障的两个见证：一个无条件，一个有前提

**不等号半边无条件**：`∃ B, OracleP B ≠ OracleNP B`，见证是 `bgsOracle`。
- 定理：`PvsNP.bgsOracle_separates` / `PvsNP.barrier_separation_uncond`（`PvsNP/BarrierWitness.lean`）

**等号半边有条件**：`∃ A, OracleP A = OracleNP A` 目前**没有**无条件证明。
- 条件式：`PvsNP.barrier_pair_of_sliceGap : SliceGapFor codeOracle2 → 一对见证`
- 夹逼式：`PvsNP.barrier_pair_of_middle`，两条中间包含显式写进签名
- 为什么做不到：`NP^{codeOracle2} ⊆ PSPACE` 需要 `SliceGapFor codeOracle2`，这是库里已记录的缺口（`SliceGapProbe.lean` §7、`BarrierSummary.lean` §1）。`PSPACE ⊆ P^{codeOracle2}` 才是无条件的那一头
- 无条件的纯逻辑件：`PvsNP.barrier_collapse_iff_slice_absorb`（坍缩见证 ⟺ 存在 oracle 的 NP 切片被 `P^A` 吞）。注意 `barrier_pair_iff_slice_absorb` 两侧还各带一个分离见证的合取项，不是同一条

### C4. 切片式 oracle NP 的分离（无条件，弱于教科书 BGS）
`∃ B, PvsNP.OracleP B ≠ PvsNP.OracleNP B`

⚠️ 这里的 `OracleNP A` 定义为 `OracleP A ∪ OracleNPSlice A`，只含「对输入串长度不敏感的切片式验证器」，比教科书的 `NP^A` 窄。所以证得的是**比 BGS 更弱的分离**，不能直接说成「BGS 定理」。教科书口径的 `NP^A`（配对验证器 `OracleNPPair`）仓库自己标为 future strengthening。

- 定理：`PvsNP.bgs_separation`（`PvsNP/Verifier.lean:75`）
- 重新接线的零假设版本：`PvsNP.bgs_separation_unconditional`（`PvsNP/BGSStage.lean`）

### C5. test language 属于 NP^A 是具体机器证出来的，不是假设
`∀ A, PvsNP.testLang A ∈ PvsNP.OracleNP A`

- 定理：`PvsNP.testLangInNP`（`PvsNP/TestLangInNP.lean`）
- 具体数字：验证机 `queryOTM` 在 `|y| + 2` 步内停机并接受当且仅当 `A y = true`，见 `PvsNP.certCheck_linear_clock`

### C6. 空间预算的几条语义引理
- `PvsNP.configCount_ge`：格局数上界够用
- `PvsNP.acceptsInSpace_mono_of_halts`：停机后加大预算不改变判定
- `PvsNP.acceptsInSpace_not_mono_example`：`flipTM` 在 `S = 1` 判 false、`S = 2` 判 true，弱口径的边界被写死

文件：`PvsNP/SemanticLemmas.lean`

### C7. 自然证明屏障的计数内核
若某个性质在某个 n₀ 之后的每一层都至少占一半真值表（`Large`），且该性质排除所有小电路（`Useful`），则每个 n ≥ n₀ 的层上**至少一半真值表**不能由该规模的电路计算。（逐层版不成立：`n < n₀` 的小层没有保证）

- 定理：`PvsNP.RRCore.large_useful_half_not_small`（`PvsNP/NaturalProofsCore.lean`）
- 接入：`Small` 直接用仓库的 `PvsNP.Natural.Circuit` 与 `HasCircuitOfSize`
- ⚠️ 这不是完整的自然证明屏障：没有 PRF，没有敌手，没有区分优势
- 附带一条更正：仓库 `Natural.Large`（参数化密度 `2^{-c·n}`）与内核 `Large`（固定一半）**不是同一个量**。内核推出仓库（c=1），反过来只在 `c=0` 成立，`c≥1` 时仓库密度严格低于一半（`PvsNP.RRBridge.repo_threshold_below_half`）

### C8. 代数化屏障的两层代数工具
多线性扩展存在且唯一，代数化 oracle 的第一层已接线。

- `PvsNP.RRCore` 之外的 `PvsNP.MultilinearExtension.lean`：`extPoly` 显式构造，`extPoly_eval`（布尔点一致）、`extPoly_multilinear`（每变量次数 ≤ 1）、`extPoly_unique`
- `PvsNP/AlgOracle.lean`：`algOracle A p`，在布尔点上等于原 oracle（`algOracle_cube`），次数 ≤ 1，一致 ⇒ 扩展相等（`algOracle_congr`）
- 编码假设：只用长度恰为 n 的查询（`encPt = List.ofFn`），其它长度信息丢弃，写在文件头
- ⚠️ 这不是 algebrization：低次测试、自校正、代数化归约都没有

---

## 二、条件式（链条已机器检验，缺口是显式假设）

### K1. 证明复杂度路线
"EF 无多项式长度证明 ⇒ NP ≠ coNP ⇒ P ≠ NP"

- 定理：`PvsNP.RouteProofComplexity.ef_lower_bound_implies_P_ne_NP`
- 显式假设：`hlower`（EF 无多项式界，公开问题）、`hbridge`（Cook–Reckhow 对应）、`hTAUT`、`hcompl`
- 诚实评价：假设承担了全部重量，Lean 检查的是记账链条，不是下界

### K2. Williams 路线
"非平凡 SAT 算法 + easy witness 桥 + 非确定时间层级定理 ⇒ NEXP ⊄ C"

- 定理：`PvsNP.RouteWilliams.williams_conditional`
- ⚠️ 诚实评价：`EasyWitness` 直接定义成 `NEXPSubsetC → InFast`，主定理的证明是一句三段论，内容全在 `hBridge` 假设里

### K3. 教科书 PSPACE 的口径升级
"教科书 PSPACE ⊆ P^A" 需要两条未形式化的桥：多带转单带的 `O(S)` 空间模拟，以及 `PSPACE ⊆ DSPACEStrict`（仓库里叫 `PSPACEHalting`）。

- 文档：`SEMANTIC_BRIDGE.md` §2
- 进展（2026-12-04 夜）：缺口已经从 `PSPACEHalting` 压到 `StepSimGapPoly`，见下方
- 条件式：`PvsNP.pspace_subset_dspaceStrict_of_stepSimGapPoly : StepSimGapPoly → PSPACE ⊆ DSPACEStrict`
- ⚠️ **两条中间接口已被证明是空真**（重要，防止误引）：
  - `PvsNP.payloadStepGap_false : PayloadStepGap s → False`（要求全 `Cfg` 单射，但 `hinLap` 把像压进有限集）
  - 所以 `pspace_subset_dspaceStrict_of_payloadGap` 是**真空条件式**，不能当进展引用
- 现在的活缺口是 `BlockLapGap`：`pspace_subset_dspaceStrict_of_blockLapGap`，且已证它非空（`exDec_blockLapGap`），不是空话

**已落地的真机器（2026-12-04 清晨）**：
- `PvsNP/LapMachine.lean`：一台真单带 TM `N`（三相位：定位 → 6 格窗改写 → 归位），`δ` 逐条写死
- `PvsNP.lap_run_closed`：`run (2*tape.length + 14) ⟨scan0, [], none, pre ++ [st q] ++ 窗 ++ post⟩ = ⟨home, [], none, pre ++ 窗' ++ post ++ [blank]⟩`，**逐字等式**
- 紧性：`lap_run_pred` + `lap_not_halted` 证明 `2n+13` 步时尚未停机 ⇒ `2n+14` 是最小停机步数，不是上界
- 实测：6 格带面 26 步、9 格 32 步，各比 `2n+14` 少一步都停不了
- 还没接的：`tape.length = lapWidth x` 与「末态 = `encOf (s.M.step c)`」的布局翻译，之后才是 `hlap`

**布局层的三次迭代（每条都是机器可检验的结论，不是设计笔记）**：
1. `PvsNP/LapMachine.lean` 原地布局：一趟 `2n+14`（逐字等式、双侧紧），但每趟带长 **+1**（`lap_space_succ`）⇒ T 趟后空间爆
2. `PvsNP/SlideWindow.lean` 滑窗布局：19 态真机，一趟 `17` 步，带长**严格不变**（反掉 +1），但每趟**吃 1 格**（`right` 吃 post 头、`left` 吃 pre 尾）⇒ 同样要预垫 T 格
3. `PvsNP/PointerLayout.lean` 指针布局：状态在格 0、one-hot 指针标记与数据交错，一步 `4n+14`（常数形状），带长 `2n+3` **严格不变**（`ptrCfg_len`、`ptr_step_closed`），实测 n=4 → 30 步、n=6 → 38 步，各比闭式少一步都停不了

⇒ 结论：常数带宽 + 滑窗 + 固定空间三者不可兼得（单带 3 格窗）；指针布局是唯一同时满足"带长只依赖 n"和"每步常数趟"的，代价是每步 O(n)。
⚠️ 本层仍未接 `encOf`，`hlap` 仍是结构字段。

**第四条也是最后一条：`LapTMData` 本身不可满足（`not_forall_lapTMData`）**
- 原因链是硬的：`encOf` 把状态编码成 `accept`/`reject` 标签 → 该标签在 `step` 下是不动点 → 编码格局恒停 → `hlap` 逼出「整条编码磁带冻住」
- 反例：`flipDec`（0 步未接受、1 步接受，`Tbudget ≥ 1`）
- ⇒ `pspace_subset_dspaceStrict_of_lapTMData` 的前提 `(∀ s, Nonempty (LapTMData s))` 被证否，这条路拿不到无条件结论
- ⇒ 要接这个门，只能改编码接口：用**独立的 halt tag 符号**，而不是复用 `accept`/`reject`；且指针布局 `2n+3` 与平坦块串 `W` 格不同宽不同形，翻译层要重建

**第五条：编码修好了（`PvsNP/HaltTag.lean`）**
- `encH M c = ⟨(tag, c.state), left, head, right⟩`，`tag : Fin 3` = run / halt-accept / halt-reject，带面原封不动
- `encH_step : (simM M).step (encH M c) = encH M (M.step c)` 与 `encH_halted_iff : halted (encH c) ↔ M.halted c`（只要 `M.reject ≠ M.accept`）
- **新接口 `StepData` 有非平凡实例**：`pickDec_stepData : Nonempty (StepData pickDec)`，`#eval` 实测 `[]` 上 tag 序列 `[0,1,1,1]`、`[true]` 上 `[0,2,2,2]`
- **对照定理 `pickDec_contrast`：同一个判定器 `¬ Nonempty (LapTMData pickDec) ∧ Nonempty (StepData pickDec)`** —— 编码表达力就是那条坎，不是难度
- `verdictSimulates_of_stepData : StepData s → VerdictSimulates s` 已证，接口本身不差东西
- 剩下的只有全称前提 `∀ s, Nonempty (StepData s)`：一般机器的 `hlap`（扫描式 `L x = O(W)`）与 `hhalt`（计数停机）

**第六条：初始化层的两条硬定律（`PvsNP/InitBuilt.lean`）**
- `spread_read_write_conflict`：单带不能"边读边写"铺开数据（目标位置还在未读区时它的值要写到更远处）
- `layCost_must_quadratic`：铺带面必须右→左处理，代价 `Θ(n²)`，接这台机要把趟价的次数从 `d` 升到 `max d 2`
- `layout_needs_growth`：铺布局 ⇒ `L x ≥ |x| + 3`；`initLapData_f0_ne_layout`：第 0 格带长被 `hinit` 钉死为 `|x|`，`2|x|+3` 格布局不可能预存
- 只在 `stallDec`（永不接受的退化机）上完整构造出 `InitLapData`，**不是全称**

**这一夜的净结论（可以对外说的）**：`PSPACE ⊆ DSPACEStrict` 没有拿到，但我们把「为什么拿不到」压成了四条机器可检验的、互不相同的障碍（空真接口 / 非单射 / 每趟增长 / 编码恒停），每条都有具体的 Lean 定理名和反例。这本身是可发表的负面结果。

**这一夜的硬发现（值得写进论文）**：
1. 逐趟模拟的时钟层是能真做完的：`lapTM` 整点停机、空间 `C+A+3`、全程 `≤ 3C+3A+8`、`∃ d'` 算术全逐字证完（`PvsNP/VerdictClose.lean`）
2. 但 `lapTM` 的判定层**结构上做不到**：状态只有 `Fin 4` 不携带符号，`l.map (sw σ)` 不是单射（`[dat,b1]` 与 `[b1,b1]` 像相同），所以任何单射编码都不可能"一趟=一步"（`lapTM_accept_eq_reject` 那条不可能性定理）
3. 结论：需要一台 δ 携带值的步进机。这不是"再努力一点"能补的，是接口设计问题。这条正好呼应第一步"定义比定理重要"的主题

---

## 三、明确未证（不许对外说）

- ❌ P ≠ NP
- ❌ 教科书 PSPACE ⊆ P^A（只证了弱口径版和 DSPACEStrict 版）
- ❌ "P vs NP 不能用相对化方法解决"这个元数学陈述（我们只证了屏障需要的两个见证）
- ❌ 任何关于现实计算复杂度的物理断言

---

## 四、验证方式（可复现）

| 手段 | 覆盖 | 结果 |
|---|---|---|
| con-leche（独立 K 内核） | 5 个模块 | 397,993 / 390,142 / 389,429 / 396,396 / 389,845 条，RC=0 |
| con-ron（第二个独立 K 内核） | 5 个模块 | 条数与 con-leche 逐字相等，RC=0 |
| lean4lean（olean 级重放） | 5 个模块 | 本模块声明全过，但**必须用按 v4.35.0 重编的二进制**（toolchain 自带的是 nightly 构建，头不兼容，`reproduce.sh` 会优先用重编版）；**不是独立内核** |
| leanchecker | 主模块 | RC=0 |
| nanoda | 仅小模块 | 全量导出需 17.7 GB，本机放弃 |

复现命令见 `VERIFY.md`。定义清单见 `AUDIT.md`，语义审计见 `AUDIT_REVIEW.md`。

---

## 五、一句话口径（对外）

> 我们用 Lean 4 机器检验了一个复杂度理论的塌缩结果：严格空间类落进单个 oracle 的多项式时间类。相对化屏障方面，分离方向的见证是无条件的，坍缩方向的见证压在一条已命名的切片义务上。全部定理零 sorry，只依赖三个标准公理，主模块经两个独立内核交叉验证。我们没有证明 P ≠ NP。

禁止措辞清单见 `SEMANTIC_BRIDGE.md` §4。

---

## 六、单调模型：借用的真定理与它的欠账（2026-12-04 12:2x，Gary 拍板）

**结论口径**：monotone P ≠ monotone NP 是**已证真定理**（Razborov 1985，团函数无多项式规模单调电路）。
Gary 2026-12-04 12:24 定：**先按它成立来用**，等以后真有证明用到它时，再回来补 k 阶测度的机器化。

**我们的机器化状态（诚实登记）**：

| 层 | 内容 | 状态 |
|---|---|---|
| 已证 | 依赖集引理 `dep_card_le`、`eval_congr`、`eval_mono` | `PvsNP/Monotone.lean`，机检过 |
| 已证 | `or_lower_bound : 算 n 元 OR 的单调电路规模 ≥ n` | 同上，机检过 |
| 已证 | `no_mono_circuit_xor` | 同上，机检过 |
| **未证** | k 阶测度（k-近似 + 随机 k-子集期望）⇒ CLIQUE 超多项式下界 | `PvsNP/Razborov.lean` 在做（R3） |

**借用规矩**：下游若用到 monotone 分离，一律写成**具名假设**（`MonotoneSep`），
不许新增 `axiom`、不许 `sorry`、不许把它写进 `def`。
等 R3 把 k 阶测度做完，`MonotoneSep` 由定理替换，下游签名不变。

**对外措辞**：可以说「单调模型下 P ≠ NP 已被证明（Razborov），我们机器化了它的技术内核」；
**不可以**说「我们证明了 monotone P ≠ NP 的形式化版本」，因为 k 阶测度还没落地。
