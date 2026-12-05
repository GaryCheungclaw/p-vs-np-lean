# 第四级台阶：ACC⁰ / Williams 路线可行性评估

只评估：未写 Lean、未跑 build、未改任何 `.lean` 与论文。事实来源全部是仓库 `grep` + `paper/references.md` 已核对条目。
凡本文说「已证」，指该文件在仓库里存在且其头部自述机检通过（本轮未重跑）。

## 0. 四问结论

| 问题 | 结论 |
|---|---|
| ① 能不能拆成可独立引理 | **可行**，而且已经拆完并落了骨架（`RouteWilliams3.lean` 606 行，`williams_acc0` 条件式机检） |
| ② 哪一步最难形式化 | **ACC⁰ 的 SAT 算法**。判定：**当前仓库不可行**（缺定义，不是缺工作量） |
| ③ 工作量 | 11,000–25,000 行，**60–170 人日**（3–8 人月）；L3 有 30–50% 概率返工，上限翻倍 |
| ④ 有没有缩小版 | 有，但**不是 Williams 的缩小**：把精确次数法从 MOD₃ 推到「允许二元 MOD₂ 门」，3–7 人日 |

## 1. Williams 路线的拆解（我自己的拆法）

装配层 **L0**（已机检）：给定见证系统 `W`、规模参数 `Sew`、归约 `(C,x) ↦ R`（`size R ≤ Sr n`）、
ACC⁰-SAT 算法（门槛 `sizeLimit`、时间 `time m = 2^m/m^k`），加上两条纯算术
`hSize : Sr n ≤ sizeLimit (n^c)` 与 `hFits : n + Sew n ≤ time (n^c)`，
再假设 `NTMonotone` 与层级缺口，则 `False`。这条就是 `RouteWilliams3.williams_acc0`（§253 起）。

下面五条是**互不重叠**的数学内容，L0 只做装配：

| 引理 | 数学内容 | 仓库现状 | 判定 |
|---|---|---|---|
| **L1 易见证**（IKW） | `NEXP ⊆ C` ⇒ 每个见证可取成 ≤ `n^d` 的 C-电路真值表 | 只有 `[IKW02]` 条目；无 NEXP/P-poly 见证语义层 | **不确定**（数学有定理，形式化缺底座） |
| **L2 简洁反驳** | 多项式时间把 (C 电路 `c`, 输入 `x`) 变成变量数 `m = n^{O(1)}`、规模 poly 的电路 `R`，使 `R` 可满足 ⇔ `c(x)=1`；再自指（用 L 自己的 ACC⁰ 电路当被反驳对象） | `RouteWilliams3` 只有接口 `SuccinctRefutation`；无 tableau 构造、无自指 | **不确定**（缺 ACC⁰ 组合封闭 + 真值表语义桥） |
| **L3 ACC⁰-SAT** | `m` 变量、poly 规模、常数深度的 ACC⁰ 电路，可满足性可判于 `2^m/m^{ω(1)}` | `ACC0SATAlgebra`（704 行）只有零点判定器的一小块，且 `PolyDecider ⇒ ACCSATAlgorithm` 的桥 `hSat` **被机器检验证伪** | **不可行**（判死点，见 §2） |
| **L4 非确定层级** | `NTIME(2^{n^c}) ⊄ NTIME(2^{n^c}/n^{ω(1)})`（对角线 + padding） | 只有 `TimeHierarchy.lean` 504 行的**确定性常数档**链（`DTIME(0) ⊊ DTIME(n+1)`）；`TimeHierarchyGeneral` 在 quarantine | **不可行-as-is**（无非确定类、无 `TIME(f)` 定义） |
| **L5 记账** | `Sew / Sr` 与 `sizeLimit / time` 的支配关系 | `hSize` / `hFits` 已是显式算术前提 | **可行**（剩余是数值代入） |

## 2. 为什么 L3 是判死点（逐条给证据，不是「工作量大」）

1. **没有成本模型。** `ACCSATAlgorithm.time` 只是一个字段；`ACC0SATAlgebra` 头部自述
   「`time` 是声明的上界，`run` 与 `time` 之间没有执行语义」。仓库有大量 TM 模拟（步数账很细），
   但**没有**可复用的 `TIME(f)` 类定义。⇒「更快 SAT 算法」这句话在 Lean 里**目前无法陈述**。
2. **没有快速多项式算法。** Mathlib 内 `find -iname "*fft*|*walsh*|*karatsuba*"` **零命中**，
   `grep -i multipoint` 零命中；`Analysis/Fourier/` 只有 `AddCircle`、`Convolution` 与
   `FiniteAbelian/{Orthogonality,PontryaginDuality}`（特征标正交性），**没有** FFT/NTT/Walsh-Hadamard。
   若要「在子立方体上批量求值」，无底座。
3. **MOD_m（m ≥ 2）的多项式表示不存在。** `ACC0ModExact.lean`：`polyOfGate'` 对 `k ≥ 2` 返回占位符 `0`，
   且 `mod_two_empty_placeholder_gap` **机器证明**它在具体赋值上算错。L3 的输入恰好是带 MOD_m 门的电路。
4. **语义桥缺失。** `CircuitClass.truthTable` 只要求长度 `2^n`；`ACC0ToWilliams3` 头写明
   「没有证第 i 位 = 第 i 个赋值的 eval，W3 自己也没有形式化」。真值表当见证在语义上悬空。
5. **组合封闭性缺一块。** `ACC0Syntax` 证了 AND/OR 封闭；**NOT 未实现**；L1/L2 要 C 对 XOR 封闭，
   那需要 MOD₂ 门 —— 与第 3 条冲突。
6. **概率层只有整数计数。** `Restriction` 254 + `RestrictionGeneric` 482 + `SelfCorrection` 363 +
   `ShrinkDepth2` 320 行是「带重数的整数计数」，不是有限乘积概率空间；`AC0_ASSESSMENT.md` 估过
   只搭 `rsum_eq_prod` / `cond_rwt_mul` / `cyl_weight` 三条就要 200–400 行。
7. **几何障碍（本评估新发现，最关键）。** `ACC0Syntax.Gate` 的 AND/OR 是**二元**门（`and a b` / `or a b`），
   只有 `modG` 是无界元数。于是 `degree_le_of_depth` 给出 `totalDegree ≤ 2^depth`，深度固定时是**常数**。
   真 ACC⁰ 允许**无界扇入** AND/OR，那时一次 OR 的次数就是 `n`，界退化成 `n^d`，精确次数法**直接失效**。
   因此 `ACC0ModThreeCircuit` 的 `n ≤ 2^C.depth` 是**有界扇入**电路的定理，不能读成「MOD₃ ∉ ACC⁰」。
   这解释了为什么第 1–3 级的经验不能平移到第 4 级：前三级能用规模/项数计数，因为门是二元或宽度受限。

判定汇总：L1 不确定、L2 不确定、**L3 不可行**、L4 不可行-as-is、L5 可行。整条路线**不可行**。

## 3. 工作量（按行数折算人日）

基准：**今天深度 3 全套 = 11 个模块 3,035 行**（`MajorityParity` 320、`Boundary` 300、`TermCapacity` 237、
`Depth3LowerGeneral` 218、`Parity3Construct` 299、`Depth3Normalize` 318、`Depth3LowerCNF` 88、
`Depth3AllGates` 320、`NatWidth2Structural` 318、`NatWidth2Bridge` 297、`Width3Capacity` 320），一天内多线并行完成。
另一个基准：ACC⁰ 线**已有约 8,200 行**（17 个 `ACC0*.lean` 共 6,819 行 + 限制/自校正底座约 1,400 行），
跨 E15–E34 若干卡，**仍然没有 SAT 算法**。

| 项 | 行数 | 人日 | 依据 |
|---|---|---|---|
| L4 非确定层级 + `TIME(f)` | 2,000–4,000 | 10–25 | 现有 504 行只到确定性常数档；要 NTM 步数语义 + padding + 对角线 |
| L1 易见证 | 1,500–4,000 | 10–30 | 需 NEXP/P-poly 见证层 + IKW 引理本身 |
| L2 简洁反驳 | 2,000–4,000 | 10–20 | tableau + 自指 + 组合封闭 |
| L3 ACC⁰-SAT | 5,000–12,000 | 30–90 | 必须先补 §2 的 (1)(3)(4)(5)(6)；研究级算法 |
| L5 记账 | 300–800 | 2–5 | 已有条件式 |
| **合计** | **11,000–25,000** | **60–170** | 3–8 人月 |

口径：按熟悉本仓库的一人算，不含现学 Mathlib。「本仓库一天 3,000 行」的速度不适用：那些卡都有纸面证明可直译，
L3 没有；L3 若卡在算法正确性论证（概率 30–50%），总人日翻倍。

## 4. 缩小版：一条能做的，一条不能做的

**路线 S（建议做，3–7 人日）：「MOD₃ 算不出」推到允许二元 MOD₂ 门。**
目标定理：`n % 6 ≠ 3`、`2^d < n` ⇒ **不存在**深度 ≤ d、门为二元 AND/OR/NOT + MOD₂/MOD₁/MOD₀ 的电路在 `{0,1}^n` 上算出 `MOD₃`。
数学：在 `F₃` 上，二元 MOD₂ 门是 `1 + s + s²`（`s = x+y`），在 `{0,1}²` 上次数 ≤ 2 —— 与 AND/OR 同阶，
所以 `degree_le_of_depth` 的 `2^depth` **照旧成立**；再接 `modThreeBeta ≠ 0 ⇒ n ≤ totalDegree`。
做法：把 `polyOfGate'` 从 `k ∈ {0,1}` 扩到 `k = 2`（对 `F₃` 只是一个有限真值表），
扩 `ModTrivial` 谓词，其余直接复用 `ACC0ModThreeCircuit` 的骨架。
产出诚实命名：「**有界扇入**的 MOD₂-ACC 电路算不出 MOD₃」——不是「MOD₃ ∉ ACC⁰」。

**判死条件（写死）**：一旦要求**无界扇入**（真 ACC⁰），`degree_le_of_depth` 变成 `n^d`，路线 S 的全部推理作废，
只能改走近似方法（低次逼近 + 限制）。**投入 10 人日还没把「限制后误差不放大」写成引理，就停手**——
那一档是 `AC0_ASSESSMENT.md` 的 1,600–3,200 行 / 12–30 人日 / 30–50% 返工率。

**路线 H（不建议）**：PARITY ∉ 无界扇入 AC⁰，需要开关引理，就是 AC0_ASSESSMENT 的路线 A。
它比路线 S 贵 5–10 倍，且只到深度任意而非「ACC⁰ 全类」（PARITY 的 ACC⁰ 版本还需要 MOD 门的处理）。

## 5. What this would not show

即使 L1–L5 全部机检，结论只是 `NEXP ⊄ ACC⁰`。**它不是 P ≠ NP**，也不是 `NP ⊄ ACC⁰`：

- `NEXP` 比 `NP` 大得多；`NEXP ⊄ ACC⁰` 与 `NP ⊆ ACC⁰` **完全相容**（NP 可以很小，NEXP 很大）。
- `ACC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ P/poly`；本结论对 TC⁰、NC¹、P/poly 一句不说。P vs NP 要的是 `NP ⊄ P/poly` 级别，
  中间还差 ACC⁰ → TC⁰ → NC¹ → P/poly 四级。
- 屏障：证明的关键是**一致性的 SAT 算法**，不是相对化对角线（相对化技术给不出这类结论，[BGS75]）；
  它靠「算法存在」而非「可高效判定的困难性性质」，所以不撞自然证明（[RR97]），
  但这也意味着它**不提供**任何反对 P/poly 下界的新性质。代数化（[AW08]/[AW09]）是否覆盖 Williams 路线：**[需核实]**。
- 最重要：`NEXP ⊄ ACC⁰` 是 Williams 2011/2014 的**已知定理**（[Wi11]/[Wi14]）。第 4 级做完是
  「机检验证一个已知定理」，不是新数学。价值在可信度与可复用底座（成本模型、MOD 多项式、SAT 算法骨架），不在结论。

## 6. 未核实清单

- IKW 易见证引理的精确陈述与所需闭包条件（本库只有条目，未读原文）：**[需核实]**。
- Williams 算法是否用到多点求值 / FFT：若用到，§2 第 2 条从「子路线障碍」升级为「主路线障碍」：**[需核实]**。
- 无界扇入下精确次数法失效，本文只给上界 `n^d`，未给反例：**[需核实]**。
- Smolensky / Håstad 的具体条目：`references.md` 未收录，本文只提名字，不引 DOI。
- 代数化屏障对 Williams 路线的适用性：**[需核实]**。
