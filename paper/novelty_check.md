# 文献新颖性核查（2026-12-05）

**范围**：五条待核结论（PARITY 的 DNF 下界、宽度覆盖计数、FSS 链、n=7 容量 24、cap3 家族）。
**通道**：只有 OpenAlex（`lit.py search/avail`）、Crossref（元数据 + DOI 302）、doi.org；arXiv 导出 API / PDF 可拉（用于读原文，不用于检索）。
**原则**：查不到就写「查不到，需人工核实」，不编文献、不编定理号、不编页码。每条判定只有三档：**已知 / 我们更弱 / 可能有新**。

---

## 0. 结论速览

| # | 结论 | 判定 | 一句话 |
|---|---|---|---|
| 1 | PARITY 的 DNF 下界 2^(n−1) | **已知（且我们更弱）** | 经典紧界是 **n·2^(n−1) 个字面量**（2^(n−1) 个满项），我们只证了 2^(n−1) 个字面量 |
| 2 | 宽度 w 的项覆盖 ≤ 2^(n−w) 个点 | **已知（显然）** | 固定 w 个坐标的子立方基数，定义级事实；双计数版就是球填充界 |
| 3 | FSS：限制 + 期望宽项数下降 ⇒ 宽项全灭 | **已知技术（我们更弱）** | 这是 switching lemma 的「一阶矩/联合界」半步，不含编码论证、不含复合、不给深度界 |
| 4 | n=7 容量 24（Q_6 上 3-limited packing） | **可能有新（仅作为具体常数）** | 对象已知、上界已知且比我们强；**24 这个值在 Krotov–Potapov 2021 的表里没有**，但未穷尽检索 |
| 5 | cap3 这一族量 | **已知量（我们在重算）** | cap3(n) ≤ P₃²(n−1,1)，即二元 3 重半径 1 球填充；文献有更强的界 |

🔴 **第 5 条带出一个必须马上处理的事实**：文献 2021 年的定理在 n=9…13 上**全面压过我们的上界阶梯**（见 §6 对照表）。这是本次核查最重要的产出。

---

## 1. PARITY 的 DNF 项数下界 2^(n−1)

**判定：已知，且我们的陈述严格弱于经典紧界。**

- 经典事实：任何计算 PARITY 的 DNF，每个项都必须是满项（宽度 n，否则该项同时接受一对奇偶性相反的点），故恰好每个奇重量点一个项，共 2^(n−1) 个项、**n·2^(n−1) 个字面量**，且该构造达到下界。这是深度 2 的精确复杂度。
- 文献里能直接查到、可逐字引的原句（Prop 2.4）：
  > "Every DNF (or CNF) formula computing PARn(x1,…,xn) requires every term (respectively, clause) to have width n, and contains at least 2^{n−1} terms (respectively, clauses). In particular, DT(PARn)=n."
  — Xu 2021, arXiv:2109.13917, §2.3, Proposition 2.4。
- 教材锚点（需人工核章节号，我不编页码）：Jukna 2012《Boolean Function Complexity》与 Crama–Hammer 2011《Boolean Functions》都把「PARITY 的 DNF 需要全部奇重量极小项」当标准例子。
- 与 Yao 1985 的关系：Yao 1985 是**用 switching lemma 分离 PH 的 oracle 论文**，不是这条 DNF 计数结论的出处；把 2^(n−1) 归给 Yao 是错的，别写。

**差异说明**：我们 p5 的定理是 `2^(n-1) <= size D`（size 按字面量计），而 `term_mentions_all` + `term_unique` 实际已经蕴含「每个接受项宽 n、每项只覆盖一个点」，所以**同一份证明直接给出 n·2^(n−1)**；现在写成 2^(n−1) 是记账偷懒（p5 §5 自己也这么说）。对外只能说「机检了一个更弱的版本」。

---

## 2. 宽度 w 的项最多覆盖 2^(n−w) 个点

**判定：已知，且是定义级显然。**

- 一个项固定 w 个坐标、其余 n−w 个自由，其模型集就是基数 2^(n−w) 的子立方；这是 DNF/子立方计数的第一行，任何教材（Jukna 2012；Crama–Hammer 2011）都这么写。
- 唯一有点内容的是**在奇/偶二部结构上做双计数**：每个奇点有 n 个偶邻居、每个偶点被 ≤3 个 A 点占据 ⇒ n|A| ≤ 3·2^(n−1)。这不是新东西：它就是多重球填充的球填充界的一个特例，文献里逐字给了通式
  > P_λ^q(n,r) ≤ ⌊ λ q^n / |B_r| ⌋  (式 (1))
  — Krotov & Potapov 2021, §II, 式 (1)。取 q=2, r=1, λ=3 即 |C|(n+1) ≤ 3·2^n，正是我们的鸽笼。

**差异说明**：我们的「宽度 ≥ n 的项覆盖受限」没有独立内容；有内容的是后面那条双计数，而它已在 2021 年以更一般的形式发表。

---

## 3. FSS 链（restriction + 期望宽项数下降 ⇒ 宽项全灭）

**判定：已知技术路线的极弱切片，我们更弱。**

- 标准对象：Håstad switching lemma 说的是**受限后函数的决策树深度**分布：
  > "Under the independent p-random restriction ρ∼R_p … for every integer s≥1, Pr[DT(f|ρ) ≥ s] ≤ (5pk)^s."
  — Xu 2021, §2.2, Theorem 2.3（Håstad 1986 / 1989 的表述）；Thapen 2022 Lemma 1 给的是变体 |S| ≤ (9pr)^s。
- 我们的 `kill_all_wide_of_small` / `fss_step`：若 #wide·(1−p)^t < 1，则存在 ρ 使 `wideCount = 0`。这是**只对「项原样存活」做一阶矩（联合界）**：宽 t 的项在每变量以概率 p 自由的限制下存活的概率是 p^t，故期望存活数 < 1 就可抽到一个全灭的限制。
- 差在哪（三点，按重要性）：
  1. **没有编码论证**。Håstad 的 (5pk)^s 需要「典范限制 / 编码树」把受限函数写成小决策树；我们只保证「没有宽项」，不保证受限函数可被深度 s 的决策树表示。两者不等价：没有宽项 ≠ 小深度。
  2. **没有复合**。FSS 的真内容是对受限后的 DNF 迭代再跑、并让变量预算逐层下降；我们的 `iterated_kill` 只是「已杀光不会复活」的持久性（审计 §3.4 已指出）。
  3. **没有规模→t 的选择机制**。假设里直接出现 #wide，未从电路规模推出；`fss_step` 的第二合取 `freeVars ≤ k` 还是恒真装饰（审计 §3.1）。
- Beame 1994《A switching lemma primer》是这条路线最常被引的讲解，但**无 DOI、OpenAlex 无条目，我未核实其具体表述**，故不引；引 Håstad 1986 + Xu 2021 + Thapen 2022 足够。

**差异说明**：可以说的只有「我们把 switching lemma 的第一步行（联合界那一步）机检了，并给了具体数值实例」。不能说这是 switching lemma 的复现，更不能说给出了 AC⁰ 下界。

---

## 4. n=7 容量 24 / Q_6 上的 3-limited packing

**判定：可能有新——但仅限于「24 这个具体常数」，对象和上界都不新。**

**(a) 对象是已知的，名字就叫 3-limited packing。** k-limited packing 的标准定义正是「对每个顶点 v，|N[v] ∩ B| ≤ k」：
- Gallant, Gunther, Hartnell. 2010. "Limited packings in graphs." *Discrete Applied Mathematics* 158(12):1357–1364. DOI: 10.1016/j.dam.2009.04.014
- Samadi. 2016. "On the k-limited packing numbers in graphs." *Discrete Optimization*. DOI: 10.1016/j.disopt.2016.08.002

我们的 `L_3(Q_6) = max{|A| : ∀y, |A ∩ ({y} ∪ {y⊕e_i})| ≤ 3}` 就是他们的 L₃(Q₆)。对 d-正则图，L_k ≤ k|V|/(d+1) 是一行双计数，Q₆ 给 ⌊3·64/7⌋ = 27，正是我们 Lean 里的 27。

**(b) 更强的上界已经发表。** 同一对象在编码论里叫 λ 重半径 1 球填充 P_λ²(n,1)：
- Krotov, Potapov. 2021. "On Multifold Packings of Radius-1 Balls in Hamming Graphs." *IEEE Trans. Inform. Theory* 67(6):3585–3598. DOI: 10.1109/TIT.2020.3046260
- 其 **Theorem 4(c)**（n≡2 mod 4，λ=3 ⇒ σ=1）给
  P₃²(6,1) ≤ 2⁶(3·6+3−2+1)/(6·8) = 64·20/48 = 26.67 ⇒ **≤ 26**，
  比我们的 27 好 1。（该式是我按原文公式代入算的，原文没有把这个特例写出来。）
- 他们的 **Table I** 只列 λ=2（n=2…9：2,4,5,10,16,32,48,96），**没有 λ=3 的表**；全文只在 Problem 3 提到 n=8、λ=3、基数 80 的存在性问题。所以 **P₃²(6,1) = 24 不在该文里**。

**(c) 所以 24 是否「新」取决于两件事**：
1. 有没有别的文献/表算过 P₃²(6,1)——我在 OpenAlex 用 "multifold packing"、"3-fold 1-packing"、"limited packing hypercube"（标题命中 0）、"multiple packing Hamming" 都查过，**没查到**。→ **查不到，需人工核实**（建议查 Krotov 2024《Multifold 1-perfect codes》DOI 10.1002/jcd.21947 的引用网、以及 IEEE-IT 全文的引用文献）。
2. 就算没发表过，6 维立方体上 λ=3 的完全枚举是**几分钟就能重算的常数**，审稿人不会把它当定理。它的价值只在「有 Lean 机检的 24 点下界见证（`maxCapacity3_7_ge`）+ Python 上界全枚举」，即**证据强度**，不是数学难度。

**(d) 任务书猜的 "anticode / diameter perfect code" 不是这一族。** 那些是**最小距离**语言（Delsarte 的 anticode 界给 A(n,d) ≤ 2^n/|anticode|），我们的条件是最多 3 个点落进每个半径 1 球，是**局部密度/多重填充**，两者只在 λ=1 时重合。别把 cap3 说成 anticode 界。
- 参照（用于说明区别）：Panek & Panek. 2021. "Optimal Anticodes, Diameter Perfect Codes, Chains and Weights." *IEEE Trans. Inform. Theory*. DOI: 10.1109/TIT.2021.3052685

---

## 5. cap3 这一族量

**判定：已知量，我们在重算；而且上界侧被文献全面压过。**

- 归约（两行，必须写进论文，否则会被审稿人当成重复发明）：
  把 Q_n 看成 Q_{n−1}×{0,1}。偶点 u=(z,b) 的 n 个奇邻居，翻前 n−1 位得到 (z⊕e_i, b) → 投影 z⊕e_i；翻最后一位得到 (z,1−b) → 投影 z。所以**偶点的奇邻居集在投影下恰是 Q_{n−1} 里的闭球 B₁(z)**。于是
  **cap3(n) ≤ P₃²(n−1, 1)**。
  这解释了为什么 CAPACITY_SECTION §3.5 的 L₃(Q₆) 恰好是 cap3(7) 的上界——不是巧合，是通式。
- 该通式下，我们逐 n 用鸽笼/劈半做出的上界，**除 n=8 外全部被 Krotov–Potapov Theorem 4 超过**（见 §6）。也就是说：「宽度 3 容量上界」这条方法线没有新东西，只有 n=8 的 47 是文献公式没覆盖的一格（n−1=7 ≡ 3 mod 4，他们那条只剩球填充 48，我们劈半到 47）。
- 下界侧（显式 3-CNF 见证 8/16/24/36/64/96/136/198）是构造 + Lean 机检；数值本身是「能找到多大」，文献没系统列过 λ=3 的表，但这类构造在编码论里属于常规操作（完美/多重完美码、trade）。**可以 claim 的是机检，不是数值首创。**

---

## 6. 上界对照表（我按 Krotov–Potapov Thm 4 逐格代入）

| n | 我们的上界（来源） | cap3(n) ≤ P₃²(n−1,1)，Thm 4 | 数值对照（口径不同，不作优劣结论） |
|---|---|---|---|
| 4 | 6（`maxCapacity3_4_eq`） | n′=3≡3: 2³·3/4 = 6 | 平（都精确） |
| 5 | 8（精确） | n′=4≡0: 16·18/32 = 9 | 我们（精确 8） |
| 6 | 16（精确） | n′=5≡1: 32·16/32 = 16 | 平（都精确） |
| 7 | 27（`cap7_le`）/ 精确 24 | n′=6≡2: 64·20/48 = 26 | **文献 26 < 我们 27** |
| 8 | 47（`cap8_le_47`） | n′=7≡3: 128·3/8 = 48 | 47 对 48，公式未覆盖这一格（不作优劣结论） |
| 9 | 84（`cap9_le_84`） | n′=8≡0: 256·30/96 = 80 | **文献 80 < 我们 84** |
| 10 | 152（`cap10_le_152`） | n′=9≡1: 512·28/96 = 149 | **文献 149 < 我们 152** |
| 11 | 278（`cap11_le_278`） | n′=10≡2: 1024·32/120 = 273 | **文献 273 < 我们 278** |
| 12 | 512（`cap12_le_512`） | n′=11≡3: 2048·3/12 = 512 | 平 |
| 13 | 944（`cap13_le_944`） | n′=12≡0: 4096·42/192 = 896 | **文献 896 < 我们 944** |

（Thm 4 的四条支：n≡0: 2^n(λn+3λ−4+σ)/(n(n+4))；n≡1: 2^n(λn+λ−2)/((n−1)(n+3))；n≡2: 2^n(λn+λ−2+σ)/(n(n+2))；n≡3: 2^nλ/(n+1)；λ=3 ⇒ σ=1。原文 PDF 存在 `paper/_refs/krotov_potapov.pdf`，第 II 节。）

**这张表意味着**：n=9…13 的「方法界」如果照原样写进论文，等于宣称一个被 2021 年 IEEE-IT 定理支配的结果。要么改引文献、要么把这几格撤掉，只留「机检下界 + n=8 的 47 + n=7 的精确 24」。

---

## 7. 对外表述建议（一句话版）

> 我们能 claim 的是：**在 Lean 4 里零 sorry 地机检了一组关于深度 2（DNF/宽 3 CNF）的有限 n 精确小计数与见证**——包括 PARITY 的 2^(n−1) 字面量下界（弱于经典 n·2^(n−1)）、n=7 容量下界 24 的显式见证、n=6 的精确 16、n=8 的机检上界 47——**以及一条「3-CNF 模型集 = 多重球填充」的桥**；
> 不能 claim 的是：**任何新的组合上界方法、任何 AC⁰ 下界、任何分离结果、任何一般 n 公式**。cap3 的上界阶梯除 n=8 外均被 Krotov–Potapov (2021) 的球填充型定理支配；n=7 的精确值 24 在文献表中未查到，但属于「可枚举常数」，价值在机检证据而非数学新颖性。

**一句话收口（如果只能留一句）**：
> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

---

## 8. 未核实 / 需人工核实

1. **P₃²(6,1) = 24 是否已发表**：OpenAlex 未查到 λ=3 的表；需查 IEEE-IT 全文的引用网与 Krotov 2024（DOI 10.1002/jcd.21947）。
2. **Jukna 2012 / Crama–Hammer 2011 的具体章节号**：书未取到全文，不编页码；引用只到书级。
3. **Beame 1994 "A switching lemma primer"**：无 DOI、OpenAlex 无条目，未核实表述，故未引。
4. **是否有 Lean/Coq 已机检过 PARITY 的 DNF 下界**：OpenAlex 检索 "formalization switching lemma proof assistant"、"formal verification circuit lower bounds" 无命中；**查不到，不能声称首例**（只能说「我们未检索到」）。
5. **Yao 1985 与 2^(n−1) 的关系**：Yao 1985（DOI 10.1109/SFCS.1985.49）是 oracle 分离，不是 DNF 计数出处；不要把这条结论挂到 Yao 名下。
