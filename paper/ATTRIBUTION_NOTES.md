# ATTRIBUTION_NOTES · 归属与引用核对（只读审计，未改任何正文）

生成：2026-12-04 22:xx · 子线 GG1-attribution-check
范围：`paper/p1_collapse.md` … `paper/p9_two_rungs.md`（9 篇）。任务书说的「四篇」按内容锁定为 PARITY 阶梯四篇 **p5 / p6 / p7 / p9**，其余五篇作为交叉核对一并扫过（因为 p3、p2 也点名了人）。
依据：`paper/references.md` 的 15 条已核对台账；**未新增任何网络来源**，也未编译 Lean。

---

## ⚠️ 结论先行（判死条件命中一处）

`p3_proofcomplexity.md:110`：

> "The pigeonhole formulas and the resolution proof system go back to Tseitin's work on the complexity of derivations [Ts70]."

**resolution 证明系统不是 Tseitin 的**（Davis–Putnam 1960 的消解过程 / Robinson 1965 的 resolution 规则；Blake 1937 更早的消解式）。Tseitin 1968/1970 的贡献是 Tseitin 公式、以及（正规）resolution 上的指数下界、和「推导复杂度」这一提法。同一句里把 pigeonhole 公式也归给 Tseitin 同样站不住（PHP 是 folklore，Haken [Ha85] 才是它的 resolution 下界来源）。
→ 这属于「点名的作者做的事与文中描述不符」，虽然只影响 p3 一句、不影响任何 PARITY 数字，但按判死条件必须报。

附带第二处命名问题（同一篇）：`p3:36` 与全文 5 处写作 **"Cook-Krajicek"**。证明系统 ↔ NP=coNP 的等价在文献里叫 **Cook–Reckhow 定理**（Cook 1971 提出，Reckhow 1976 博士论文定型）。Krajíček 是教科书作者，不是定理共同作者；且**Krajíček 在任何参考文献表里都没有条目**（`grep -r Kraj` → 仅 p3 正文 5 次命中，无书目）。

---

## §A 「已知结果」表述逐条（四篇）

`grep -n -i "known|classical|folklore|rediscover|standard"` 后逐条人工判读。**11 处，全部不点名、不带年份 —— 这一点是安全的。**

| # | 位置 | 原文（节选，逐字） | 点名？ | 判定 |
|---|---|---|---|---|
| A1 | p5:13 | "The checked bound is weaker than the sharp classical bound by a factor of n … the file does not claim to reprove the sharp bound." | 否 | 稳。只说「更弱」，不说是谁证的 |
| A2 | p5:63 | "The result is also not a claim about the literature. We do not know whether the same finite statement has been checked in another proof assistant" | 否 | 稳，且主动让出优先权 |
| A3 | p5:67 | "The classical analysis of parity in DNF is exact." | 否 | 措辞稳，但**整段零引用**（见 §D-2） |
| A4 | p6:5 | "This is a verification result about a known bound. It is not a separation result and not new mathematics." | 否 | 稳 |
| A5 | p6:11 | "This is a classical counting bound … the paper makes no claim about who proved the statement earlier." | 否 | **最稳的一句**，显式拒绝归属 |
| A6 | p6:90 | "the only references are the Lean 4 and Mathlib papers." | 否 | 句子稳，但**p6 没有参考文献表**，这两个引用无从解析（见 §C） |
| A7 | p6:118 | "Its value is not the theorem, which is classical, but that …" | 否 | 稳 |
| A8 | p7:139 | "It makes no claim of novelty … the capacity argument is a standard majority-closure computation." | 否 | 稳（"standard" 无引用，可接受） |
| A9 | p9:5 | "The depth-two bound is a known result redone; the exact depth-three count is a machine-checked artifact." | 否 | 稳（摘要级表述，最容易被审稿人拿去核对，但没点名就没有把柄） |
| A10 | p9:17 | "… is classical and this note claims no new mathematics there … asserting nothing about its history." | 否 | 很稳 |
| A11 | p9:108 | "The note makes no claim about the origin of the bounds beyond the cited sources …" | 否 | ⚠️ 半稳：这句把 §8 的五个引用**隐含**成了 origin 来源（见 §E-R1） |

**结论**：四篇里 0 处出现 "Shannon / Tseitin / Haken / Ben-Sasson / Cook" 与「深度 2 的界」绑定的归属句。唯一一处点名段落在 p9 §8（下表），而那里的框架是 "We mention these only to locate the technique"。

---

## §B 点名之处逐个核对（对照 `references.md` 台账）

| 人名 / 标签 | 出现位置 | 文中说法 | 台账记载的事实 | 判定 |
|---|---|---|---|---|
| Shannon [Sh49] | p9:112 | "established the counting perspective on circuit size" | 1949 BSTJ《The synthesis of two-terminal switching circuits》，开关电路综合 + 「几乎所有布尔函数需 ~2^n/n 个触点」的计数论证 | ✅ 相符 |
| Tseitin [Ts70] | p9:112 | "the counting of assignments falsified by clauses goes back to Tseitin's work" | 1968/1970《On the complexity of derivation in propositional calculus》：Tseitin 公式 + resolution 类系统的指数下界 | ⚠️ 松散：「被反驳子句的计数」不是他的提法，他只是第一个在 resolution 上做计数式下界的人。可改成 "in the style of" |
| Haken [Ha85] | p9:112 | "Haken's resolution lower bound" | 1985 TCS 39:297-308，PHP 的 resolution 指数下界 | ✅ 相符 |
| Ben-Sasson–Wigderson [BW01] | p9:112 | "the narrow-proofs viewpoint developed by Ben-Sasson and Wigderson" | 2001 JACM《Short proofs are narrow》，width–size tradeoff | ✅ 相符 |
| Cook [Co71] | p9:112 | "Cook's treatment of the complexity of theorem proving … is the usual setting for these bounds" | 1971 STOC，SAT 的 NP-完全性 + 证明系统与 NP=coNP 的联系 | ✅ 相符 |
| Cook [Co71] | p3:110 | "Cook's original connection between proof systems and the NP versus coNP question" | 同上 | ✅ 相符 |
| **Tseitin [Ts70]** | **p3:110** | **"The pigeonhole formulas and the resolution proof system go back to Tseitin"** | resolution = Davis–Putnam 1960 / Robinson 1965；PHP = folklore，Haken 用它 | ❌ **不符（判死项）** |
| **Krajíček（无标签）** | p3:36 等 5 处 | **"the Cook-Krajicek bridge"** | 该定理的标准名是 Cook–Reckhow（Reckhow 1976）；Krajíček 是教科书作者 | ❌ **命名不符 + 无条目** |
| Razborov–Rudich [RR97] | p2:11,64,118,126,149；p8:9,85 | "natural proofs framework / meta-theorem" | 1997 JCSS 55(1):24-35，自然证明屏障 | ✅ 相符（但 p8 书目里没有这一条，见 §D） |
| Baker–Gill–Solovay [BGS75] | p1:9,40,132；p2:11,126 | "oracles relative to which the two classes coincide and … differ" | 1975 SICOMP 4(4):431-442 | ✅ 相符 |
| Aaronson–Wigderson [AW08/AW09] | p1:132；p2:11,126 | "algebrization barrier" | STOC 2008 / TOCT 2009 | ✅ 相符 |
| Williams [Wi11/Wi14] | p2:126 | "the non-uniform ACC bounds of Williams" | CCC 2011 / JACM 2014，NEXP ⊄ ACC⁰ | ✅ 相符（标题里就是 nonuniform ACC） |
| Atserias–Buss–Müller [ABM23] | p2:126；p3:110 | "consistency of circuit lower bounds for nondeterministic time" | STOC 2023，题目逐字对应 | ✅ 相符 |
| Impagliazzo–Kabanets–Wigderson [IKW02] | p3:110 | "connecting proof complexity to circuit lower bounds and to easy witnesses" | JCSS 65(4)，"easy witness" 正是标题词 | ✅ 相符 |
| de Moura–Ullrich [dM21] | 全部 7 篇 | "Lean 4 theorem prover" | CADE-28 LNCS 625-635, 2021 | ✅ 相符 |
| mathlib Community [Mathlib20] | 全部 7 篇 | "Mathlib" | CPP 2020:367-381《The Lean mathematical library》 | ✅ 相符，⚠️ 但那是 Lean 3 时代的 mathlib 论文，正文用的是 mathlib4 仓库（`references.md` 自己也注了这一条） |
| `mcmorrod`（无标签） | p2:128 | "43-page formalization of four barrier statements, dated 2026-12-03 … [unverified]" | 台账里没有、也核不出 | ❌ **对他人未发表工作的具体断言**（页数 + 日期 + 内容范围），自标 unverified 但仍是指名 |

未出现：Håstad、Rudich 单独署名错误、任何 "we prove P≠NP"。

---

## §C [dM21] / [Mathlib20] 格式一致性

**不一致，四种写法并存。**

| 文件 | 有无 References 段 | [dM21] 写法 | [Mathlib20] 写法 |
|---|---|---|---|
| p1 | ❌ 无 | 仅正文 `[dM21]` | 仅正文 `[Mathlib20]` |
| p2 | ❌ 无 | 仅正文 | 仅正文 |
| p3 | ❌ 无 | 仅正文 | 仅正文 |
| p4 | ❌ 无 | 仅正文 | 仅正文 |
| p5 | ❌ 无 | 仅正文（p5:15） | 仅正文 |
| p6 | ❌ 无 | 仅正文 | 仅正文（且 p6:90 说"只有这两个引用"，却没有列） |
| p7 | ✅ 有 | `[dM21] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. CADE-28, LNCS, 2021.`（无页码、无 DOI） | `[Mathlib20] The mathlib Community. The Lean mathematical library. CPP 2020.`（无年份字段、无页码、无 DOI） |
| p8 | ✅ 有 | `[dM21] de Moura, Leonardo; Ullrich, Sebastian. 2021. … CADE-28, LNCS, 625-635.`（全名+年份+页码、无 DOI） | `[Mathlib20] The mathlib Community. 2020. … CPP 2020, 367-381.`（有年份+页码、无 DOI） |
| p9 | ❌ 无 | 仅正文（§9 两处） | 仅正文 |
| `draft_v1.md` | ✅ 有（全量 15 条） | 全名 + 年份 + 页码 + DOI | 全名 + 年份 + 页码 + DOI |

要点：
1. **7/9 篇没有书目**，但正文用了最多 15 个标签 → 每个 `[BGS75]`、`[Sh49]` 对读者都是悬空引用。
2. 有书目的两篇（p7、p8）**格式互不相同**（缩写 vs 全名；p7 连年份字段和页码都没有）。
3. **没有一篇带 DOI 或 URL**；`references.md` 里的 DOI 只存在于台账，没进正文。
4. `[Mathlib20]` 指 2020 年 Lean-3 期 mathlib 论文，正文用的是 mathlib4 —— 对形式化论文的审稿人来说，通常要求给 **repo + commit**，而不是只给一篇方法论出处。

---

## §D 漏引清单（该有引用而没有）

1. **`p3` 的 Cook–Reckhow**：命名了 Krajíček，却没有 Reckhow 1976，也没有 Krajíček 的任何条目 → 双缺。
2. **`p5:67`**："The classical analysis of parity in DNF is exact." 这是全文唯一的「经典结论」断言，**零引用**。p5 是四篇里唯一一篇连 `[dM21]` 都只在正文出现一次的。（审稿人最容易在这里写一句 "citation needed"。）
3. **`p8:9 / p8:85`**：点名 Razborov–Rudich 两次，p8 的 References 里只有 dM21 / Mathlib20 → 无名目。
4. **`p2:128`**：`mcmorrod` 被当成平行工作引用，但既不在已核对台账，也不在 unverified 清单里，只在正文自标 `[unverified]`。
5. **`p6:90`**："the only references are the Lean 4 and Mathlib papers" —— 这句话本身要求存在两个条目，而 p6 一个都没有。
6. **`p4:116`**："The machine model and the encoding arguments are standard Turing machine material" —— 全篇无任何图灵机教科书/论文引用（低风险，可不管）。
7. **`p6:72 / p9:42`**："parity over ZMod 3 has total degree exactly n" 作为标准事实陈述，无引用（低风险；若投理论 venue 可加一句 "standard"）。

---

## §E 三处最可能被审稿人挑的归属问题（只给建议，不改正文）

### R1（最可能）p9 §8：五个经典引用 + 一句"beyond the cited sources" = 隐含的 origin claim
现状：`p9:108` 说 "no claim about the origin of the bounds **beyond the cited sources**"，紧接着 `p9:112` 就是 Shannon / Tseitin / Haken / BW / Cook。读者会把「cited sources」读成「origin」。
更稳的写法（建议）：
> "The five references in the previous paragraph locate the technique; none of them is put forward as the origin of the depth-two PARITY bound, which we treat as elementary."
另外给 p9 补一个 References 段（现在完全没有）。

### R2（很可能）p5 的「经典分析是精确的」整段无引用
现状：`p5:67` 断言 DNF 表示 PARITY 的精确下界（2^(n-1) 项 / n·2^(n-1) 个字面量），**没有任何引用**，而 p5 是「已知结果重做」四篇里唯一一篇明说"classical ... is exact"却不挂来源的。
更稳的写法：
> 保留句子，句尾加 "a standard counting argument; see, e.g., [Jukna12, Ch. 1] or [Wegener87]." —— 但台账里没有这两条，**必须先按 references.md 的两步法核对后才能加**；在核对完成前，最稳的做法是把它改成 "This is the standard counting argument, included here for completeness." 并说明"不主张出处"。（后者零风险。）

### R3（很可能，且跨出四篇）p3 的 Tseitin / Cook–Krajicek
现状：见 §A 判死项。一处事实错 + 一处非标准命名 + 一个缺失的作者。
更稳的写法：
> "The pigeonhole formulas are the standard family for resolution lower bounds, and Haken proved the first exponential bound for them [Ha85]. Tseitin's work on the complexity of derivations [Ts70] introduced the graph-based formulas now named after him and the first counting-style lower bounds for resolution-like systems."
> 并把 "Cook-Krajicek bridge" 全部改成 "Cook–Reckhow bridge"，补 Reckhow 1976 条目（或用 "the Cook–Reckhow equivalence, as presented in Krajíček's monograph" 并补 Krajíček 条目）。

### 附加 R4（四篇之外，但事实风险最高）p2 的 `mcmorrod`
`p2:128` 对他人未发表工作给出页数（43）、日期（2026-12-03）、内容范围（four barrier statements）三项具体断言，同时自标 `[unverified]`。这三项只要有一项记错，就是一篇可被当事人指出的错误。建议：
> 删掉标识与页数，改成 "A concurrent, unpublished formalization of the barrier statements has been reported to us; we have not verified it and make no comparison of quality."
> 若要保留，至少去掉 "43-page" 与日期。

---

## §F 一句话账

- **四篇 11 处「已知/经典」表述：0 处点名** → 「含糊所以安全」这条策略执行到位，没有把「深度 2 的界」错挂到任何人头上。
- **点名集中在 p9 §8（5 条 6 人）与 p3 §5（7 条 10 人）**，前者基本无误（Tseitin 一句偏松），后者有 1 处硬错 + 1 处非标准命名。
- **引用格式：4 种写法，7/9 篇无书目，0 篇有 DOI** → 这是投稿前必须统一的第一件事，比任何单句归属都更显眼。
