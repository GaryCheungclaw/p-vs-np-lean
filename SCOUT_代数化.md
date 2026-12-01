# SCOUT · 代数化屏障侦察报告

- 日期：2026-12-01 11:45（侦察卡 S2-N36）
- 性质：**只读侦察**。没有新建 `.lean`，没有 `lake build`，没有跑 gate。
- 一句话结论：**仓库里代数化的东西一个都没有（0 行），但骨架能复用；真正可做的最小 artifact 不是 AW 定理，而是「代数 oracle 定义 + 多线性扩展存在唯一 + mdeg≤2 唯一性失效 + P⊆NP 对任意代数 oracle 成立」这一套。真屏障（∃ 一对相等 + ∃ 一对不等）按今天的代价做不出来，别立项。**

---

## §1 仓库现状（全部带 文件:行号）

### 1.1 四个问题的答案

**Q1：现有 oracle 机器定义在哪、什么形状？**

- `PvsNP/Relativization.lean:24` `structure OTM (Q Γ : Type) extends TM Q Γ`，加四个字段：`ask / yes / no / wr : Q → Γ → Option Bool`。
- `:31` `structure OCfg` = 机器格局 + **查询缓冲 `buf : List Bool`**。
- `:45` `ostep (O : List Bool → Bool)`：到 `ask` 态就把整个 `buf` 丢给 `O`，答案只能是 **Bool**（`M.answer c (O c.buf)`）。
- `:50` `orun`、`:56` `unfold`（展开成 `QTree`）、`:109` `ODecidesInTime`、`:115` `OracleP`（`∃ k m M (p : ℕ[X])`）、`:127` `OracleNPSlice`、`:141` `OracleNP = OracleP ∪ OracleNPSlice`。

一句话：**查询 = 一个 `List Bool`，回答 = 一个 `Bool`。只能问布尔函数，问不了域元素。**

**Q2：有没有多项式相关的现成定义？**

- 只有**一元** `ℕ[X]`，而且只当时钟上界用：`Relativization.lean:115`、`Complexity.lean:30`。
- `MvPolynomial` 在 `PvsNP/*.lean` 里 **0 次**（`grep -c` 实测）；`Polynomial.natDegree` 只在 `PolyAssemble.lean:169-188` 做过一次纯算术放缩。
- **没有**低次扩展、没有插值、没有 `degreeOf`。`grep -rn "interpolat\|Lagrange" PvsNP` → 0 命中。

**Q3：有没有有限域 / `ZMod` / 域上求值？**

- `grep -rn "ZMod" PvsNP/*.lean | wc -l` → **0**；`FiniteField` → **0**。
- 仓库里的 `Fintype.card`（如 `AnsMachine.lean`、`BridgeClosed.lean:498`）**全是数状态数**，跟域无关。
- mathlib 那边是齐的：`Mathlib/Algebra/Field/ZMod.lean:27` 有 `instance : Field (ZMod p)`；`MvPolynomial/Degrees.lean:217` 有 `degreeOf`、`:433` 有 `totalDegree`。

**Q4：步骤一的 oracle 模型能不能直接复用？**

- **框架能复用，类型不能**。`orun / unfold / ODecidesInTime` 这套（`Relativization.lean:45-113`）与"回答是什么类型"无关，逻辑可原样搬；但 `ostep` 把回答硬绑成 `Bool`（`:45`），代数 oracle 的回答是域元素，塞不进去。
- 改 `OTM` 代价：`.wr` 在整个 `PvsNP/` 出现 **777 次**（`grep -c`），改答案类型 = 动 806 个文件的地基。**不划算。**
- 便宜的路：**位编码**。把"域元素元组"编码成 `List Bool`，回答的每一位再用一个 `List Bool → Bool` 的 oracle 问出来 —— 这样零改动就落回现成的 `OracleP`。这条是本报告最重要的工程结论（详见 §3 候选 C）。

### 1.2 顺手查到的两件事（对后面有用）

- 相对化屏障确实**两头都闭了**：`Verifier.lean:75` `bgs_separation : ∃ B, OracleP B ≠ OracleNP B`；`Collapse.lean:122` `bgs_collapse : ∃ A, OracleP A = OracleNP A`。这正是代数化要模仿的"一对相等 + 一对不等"形状——**模板已经在手**。
- `QueryDiag.lean`（275 行）有现成的查询计数/对角化机器：`QTree`（`:27`，`ask` 只分两支 `Bool → QTree`）、`exists_length_not_mem`（`:93`，计数引理）、`exists_oracle_diag`（`:237`）。但 `QTree` 的回答类型也是 Bool，代数查询树要另建。
- `grep -rn "OracleP.*⊆.*OracleP"` → **0 命中**：仓库**没有** oracle 单调性引理（"Ã 扩展 A ⇒ P^A ⊆ P^Ã"）。这是候选 C 必须新证的第一块砖。

---

## §2 数学上要形式化什么（按 AW 2008 原文）

出处：Aaronson–Wigderson, *Algebrization: A New Barrier in Complexity Theory*, ACM TOCT 1(1), 2009；DOI 10.1145/1490270.1490272；作者版 PDF `https://www.scottaaronson.com/papers/alg.pdf`（下文页码/节号均指该 PDF）。

### 2.1 代数 oracle 的精确含义（AW §2, Def 2.1/2.2）

- **Oracle**（Def 2.1）：一族布尔函数 `A = (A_m)`，`A_m : {0,1}^m → {0,1}`。
- **扩展**（Def 2.2）：给定有限域 `F`，`Ã_{m,F} : F^m → F` 是多项式，满足
  (i) `Ã_{m,F}(x) = A_m(x)` 对一切 `x ∈ {0,1}^m`；
  (ii) 存在**常数** `c`，使 `mdeg(Ã_{m,F}) ≤ c` 对一切 `m, F`。
- 术语（§2 正文）：`mdeg ≤ 1` 叫 **multilinear（多线性）**，`mdeg ≤ 2` 叫 **multiquadratic**；AW 明说"全部结论在 mdeg 放宽成 m 的线性/多项式函数时照样成立，且**全文从不需要 mdeg > 2**"。
- **唯一性**：mdeg ≤ 1 时，多线性多项式在 `F^m` 上由它在 cube 上的值唯一确定（这是 AW 对抗构造的起点："给定已查询点，造一条多线性 p 在那些点取 0、在其余 cube 点任意指定"——靠的就是多线性的自由度计算）。mdeg ≤ 2 时**不唯一**，这正是对手的缝隙。

### 2.2 `P^A` / `NP^A` 的代数版

- `C^Ã`（Def 2.2 末）：`C` 机器可以对**任意整数 m、任意有限域 F、任意点**查询 `Ã_{m,F}`。注意是"任意 F"——量词在机器外面，不是机器选 F。
- 形式化落点：所有"∀ 有限域 F、∀ 扩展 Ã（满足 mdeg ≤ c）"的量化都是**证明里的 Π**，也就是 Lean 里定理的显式参数。这点很关键：AW 的"对手选 Ã"在 Lean 里就是 `∀ Ã, ...`，不需要任何博弈语义。

### 2.3 代数化蕴含式的形状（AW §1.2 原文定义）

> "we say that a complexity class inclusion C ⊆ D **algebrizes** if `C^A ⊆ D^Ã` for all oracles `A` and all low-degree extensions `Ã` of `A`. Likewise, a separation `C ⊄ D` algebrizes if `C^Ã ⊄ D^A` for all `A, Ã`."

两句话三个要点，任何一个搞错定义就废：
1. **包含**方向：左边给 `A`，右边给 `Ã`（强的一侧拿到扩展）。
2. **分离**方向：**反过来**，左边给 `Ã`，右边给 `A`。
3. 这个不对称是本质的，AW 原话"These subtle asymmetries are essential"。

写成 Lean 的 `Prop` 大概长这样（示意，不是代码）：

```
def AlgebrizesIncl (C D : OracleClass) : Prop :=
  ∀ (A : Oracle) (Ã : Ext A), C.far A ⊆ D.far Ã
def AlgebrizesSep (C D : OracleClass) : Prop :=
  ∀ (A : Oracle) (Ã : Ext A), ¬ (C.far Ã ⊆ D.far A)
```

### 2.4 屏障实质：为什么相对化证明搬不过去

- 相对化证明只看 `A` 的**黑盒布尔回答**；代数化把查询点搬到 `F^m ∖ {0,1}^m`，机器能读出"非局部线索"——AW 原话（§1.3.2）："it can also search a low-degree extension of the haystack for 'nonlocal clues' of the needle's presence"。
- 形式化的表现：**"对 cube 上一致"推不出"对 `F^m` 上一致"**（mdeg ≥ 2 时），而 `Ã` 是被 `∀` 量化的。所以任何只在布尔点做文章的论证，在 `∀ Ã` 那一步就接不上。
- 屏障的两个**可形式化内核**（技术层面的"某类证明方法不行"是元数学，形式化不了；步骤一对相对化也是这么处理的，见 `STEP1_总账:22`）：
  - **(K1)** `∃ A, Ã, P^A = NP^Ã` —— 堵死"代数化的 P≠NP 证明"。
  - **(K2)** `∃ A, Ã, P^A ≠ NP^Ã` —— 堵死"代数化的 P=NP 证明"。
  两个都要，缺一个只堵一半。

---

## §3 可行性评估（拍板用）

### 候选 A · 代数 oracle 骨架 + 多线性扩展存在唯一

- **陈述**：对任意 `m`、任意域 `F`、任意 `f : (Fin m → Bool) → Bool`，存在**唯一**的 `p : MvPolynomial (Fin m) F`，`∀ i, degreeOf i p ≤ 1`，且 `∀ x : Fin m → Bool, eval (fun i => (x i : F)) p = (f x : F)`。
- **行数**：400–700。
- **依赖**：mathlib `MvPolynomial/Degrees.lean:217`（`degreeOf`）、`Eval`；**自己补一条 Möbius 反演引理**：多线性 `p` 在 cube 上恒 0 ⇒ `p = 0`（系数 = 对子集的交错和）。约 100 行。
- **风险**：mathlib 的 `MvPolynomial.funext`（`Funext.lean:33`）要求 `[IsDomain R]` 且 **R 无限**，有限域**用不了**——唯一性必须走"系数级"证明，这是本候选唯一可能卡死的地方。
- **工作量**：1–2 张卡，300–600 万 token（按 633 行 ≈ 320 万 token 的实测比，数学引理比机器构造便宜，估 2–4 千 token/行）。

### 候选 B · mdeg ≤ 2 时唯一性失效（对手有缝隙）

- **陈述**：存在 `f : Fin 1 → Bool → Bool`（或 m=2）与两个**不同**的 `p q : MvPolynomial (Fin 1) (ZMod 3)`，都 `degreeOf ≤ 2`、都在 cube 上等于 `f`。显式例子：`p = X`，`q = X^2`，在 `{0,1}` 上都是恒等，在 `2 ∈ ZMod 3` 处 `2 ≠ 4 = 1`。
- **行数**：60–150。
- **依赖**：候选 A 的 `Ext` 定义（否则没有"扩展"这个词可用）。
- **风险**：几乎不会证不出来；真正的风险是"太便宜，单独拿不出手"。
- **工作量**：0.5 张卡，50–150 万 token。

### 候选 C · "P ⊆ NP 对任意代数 oracle 成立"（第一个机检的代数化蕴含实例）

- **陈述**（用位编码，不新造机器）：
  `theorem oracleP_subset_oracleNP_alg (A) (Ã) (hext : Extends A Ã) : OracleP A ⊆ OracleNP (bitExtend Ã)`
  证明两步：① 单调性 `OracleP A ⊆ OracleP (bitExtend Ã)`（同一台机器、同一多项式时钟，归纳"每个到达的 buffer 都是合法 cube 编码"）；② `OracleP ⊆ OracleNP`（`Verifier.lean:81` 已有）＋ `OracleNP` 对 oracle 单调。
- **行数**：250–500（若改成新造 `AOTM` 机器模型则 600–1000，还要独立证 `unfold_eval` 那一套，不建议）。
- **依赖**：`Verifier.lean:81`；新证两条单调性（仓库 0 命中，必须自己写）；编码/解码合法性引理。
- **风险**：**编码合法性**。要证"oracle 机器在任何时刻缓冲里放的都是一条合法编码"，否则单调性不成立、定理退化成"对某个特定 oracle 成立"，性质直接没了。这是本候选真正的坎，也是唯一值得开卡的坎。
- **工作量**：2–3 张卡，500–900 万 token。

### 候选 D · 真屏障（K1 或 K2）—— 不推荐，只报代价

- K1 需要"`Ã` 求值 ∈ PSPACE"：对 `2^m` 个 cube 点求和，**指数时间、多项式空间**。要在本仓库的 TM 模型里造这台机器——对照步骤一（`PvsNP/` 现有 **806 个文件、300,314 行**），这是一次同量级工程。
- K2 需要代数查询复杂度下界：AW §5 的对抗构造（线性代数造消去多项式 × multiquadratic 修补）＋对角化。全球**没有** Lean 版本，估 5,000–15,000 行、20+ 张卡、1 亿 token 起，且有实质证不出来的风险（有限域上秩论证 + `|F|` 小时的退化情形）。
- **结论：现在不立项。** 等 A/B/C 落地、有了代数 oracle 的定义与单调性工具再说。

---

## §4 三个候选「它怎么会是假的」＋推荐

- **A 怎么死**：死于有限域唯一性。`MvPolynomial.funext` 只对无限整环（`Funext.lean:33`），有限域上"在 cube 上相等 ⇒ 多项式相等"要么自己写 Möbius 反演，要么整条卡住；卡住就只剩"存在性"，artifact 价值掉一半（没有唯一性，就没有"多线性"这个概念的合法性）。
- **B 怎么死**：死于"太便宜"。20 行反例不构成模型；如果 A 没先做出来，B 单独发不出去，只能当 A 的 §3 小节。
- **C 怎么死**：死于编码。"到达的缓冲一定是合法编码"如果证不出来（比如机器允许写任意 `List Bool`，而编码不是满射），单调性就崩，`∀ A` 变成"对某个 oracle"，定理从屏障工具退化成一条例子。

### 推荐

**A → B → C 串成一篇**："第一个机器检验的代数化模型骨架"，含三条基本事实（多线性扩展存在唯一 / mdeg 2 时唯一性失效 / `P^A ⊆ NP^Ã` 对一切 `A, Ã` 成立）。理由：

1. 这是**唯一**能在 1 万 token 量级内做出"全球没有"的机检内容的路线（AW 的模型从未被形式化过，定义本身就是新东西）。
2. 三条事实正好对应 AW 的三个承重点：模型合法性（A）、对手缝隙（B）、代数化蕴含实例（C）。审稿人挑不出"这只是定义"。
3. 真屏障（D）在 A/B/C 之后会便宜一截——因为 A 给了 `Ã` 的类型、C 给了 oracle 提升的工具。

**预估代价**：合计约 **800–1,350 行 Lean**、**4–6 张卡**、**1,000–1,700 万 token**（按 633 行 / 320 万 token 的实测比上下浮动）；若只做 A+B，300–500 万 token 即可见成果。

**本卡 token 粗估**：约 4.5 万（读卡 + 12 次 grep/sed + 1 次 arXiv/PDF 抓取 + 写报告）。
