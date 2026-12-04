# References · 参考文献台账

本文件由 `PAPER-refs` 子线生成（2026-12-04）。只做写作与联网核对，未编译任何 Lean。

## 核对方式（只有两种）

1. `curl -s "https://api.crossref.org/works?query.bibliographic=<标题>&rows=3"` 取 title / author / issued / DOI / volume / issue / page；
2. `curl -sI https://doi.org/<DOI>` 看是否返回 302 重定向到出版社。

两条都过才写进下面的“已核对”清单。**核对失败或找不到的一律不入正文、不编 DOI。**

## 统计

- 已核对：**15 条**（14 个独立 DOI 记录，其中 Aaronson-Wigderson 同时列 STOC 2008 与 TOCT 2009 两版；Williams 列 2011 与 2014 两版）
- 未核对：**3 条**（见文末 “unverified (not cited)”）
- 正文插入引用标记：**13 处**（只插方括号，未改任何句子）

## 标签约定

正文用短标签：`[BGS75]`、`[RR97]`、`[Sh49]` 等。标签与条目的对应关系见下。

---

## 已核对（cited）

[BGS75] Baker, Theodore; Gill, John; Solovay, Robert. 1975. Relativizations of the P =? NP question. SIAM Journal on Computing 4(4), 431-442. DOI: 10.1137/0204037

[RR97] Razborov, Alexander A.; Rudich, Steven. 1997. Natural proofs. Journal of Computer and System Sciences 55(1), 24-35. DOI: 10.1006/jcss.1997.1494

[AW08] Aaronson, Scott; Wigderson, Avi. 2008. Algebrization: a new barrier in complexity theory. Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008), 731-740. DOI: 10.1145/1374376.1374481

[AW09] Aaronson, Scott; Wigderson, Avi. 2009. Algebrization: a new barrier in complexity theory. ACM Transactions on Computation Theory 1(1), 1-54. DOI: 10.1145/1490270.1490272

[Wi11] Williams, Ryan. 2011. Non-uniform ACC circuit lower bounds. 2011 IEEE 26th Annual Conference on Computational Complexity (CCC 2011), 115-125. DOI: 10.1109/ccc.2011.36

[Wi14] Williams, Ryan. 2014. Nonuniform ACC circuit lower bounds. Journal of the ACM 61(1), 1-32. DOI: 10.1145/2559903

[Sh49] Shannon, Claude E. 1949. The synthesis of two-terminal switching circuits. Bell System Technical Journal 28(1), 59-98. DOI: 10.1002/j.1538-7305.1949.tb03624.x

[Ha85] Haken, Armin. 1985. The intractability of resolution. Theoretical Computer Science 39, 297-308. DOI: 10.1016/0304-3975(85)90144-6

[BW01] Ben-Sasson, Eli; Wigderson, Avi. 2001. Short proofs are narrow, resolution made simple. Journal of the ACM 48(2), 149-169. DOI: 10.1145/375827.375835

[IKW02] Impagliazzo, Russell; Kabanets, Valentine; Wigderson, Avi. 2002. In search of an easy witness: exponential time vs. probabilistic polynomial time. Journal of Computer and System Sciences 65(4), 672-694. DOI: 10.1016/s0022-0000(02)00024-7

[ABM23] Atserias, Albert; Buss, Sam; Müller, Moritz. 2023. On the consistency of circuit lower bounds for non-deterministic time. Proceedings of the 55th Annual ACM Symposium on Theory of Computing (STOC 2023), 1257-1270. DOI: 10.1145/3564246.3585253

[Co71] Cook, Stephen A. 1971. The complexity of theorem-proving procedures. Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (STOC 1971), 151-158. DOI: 10.1145/800157.805047

[Ts70] Tseitin, G. S. 1970. On the complexity of derivation in propositional calculus. Studies in Constructive Mathematics and Mathematical Logic, Part 2, 115-125. DOI: 10.1007/978-1-4899-5327-8_25 （1968 年俄文原版刊于 Steklov 研究所 Seminars in Mathematics 第 8 卷；此处引英文译本，元数据以 Crossref 记录为准）

[dM21] de Moura, Leonardo; Ullrich, Sebastian. 2021. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. 2020. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381. DOI: 10.1145/3372885.3373824 （正文用 mathlib4 仓库，本条目为其方法论出处；仓库本身无 DOI）

---

## 已核对但正文暂无处引用（verified, no matching sentence）

- [BGS75]、[AW08]/[AW09]：核对通过（DOI 均 302）。但 `draft_v1.md` 全文未出现 relativization / algebrization 的句子；按“只补方括号、不改句子”的硬要求，**未在正文插入**。若需要，可在 Section 8 加一句屏障谱系（相对化、自然证明、代数化），这需要主控批准改句。

## unverified (not cited)

以下是任务书里点名、但按上述两种方式**无法核对**的条目。按硬要求一律不入正文、不编 DOI。

1. **Atserias, Müller 2019（提取 / 证明分析）**：Crossref 按作者 + “consistency circuit lower bounds” 检索，无 2019 年 Atserias-Müller 合著条目。可核对到的同主题最近文献为 [ABM23]（Atserias, Buss, Müller, STOC 2023）。正文已在 “related no-go statements” 处引 [ABM23]，未冒称 2019。
2. **Ren-Williams refinement**：正文 Section 8 提到 “the Ren-Williams refinement”，Crossref 检索 “Symmetric alternation Ren Williams” 无匹配条目，故该处**不加标签**，只保留文字。需人工确认准确文献后再补。
3. **2026 年公开的形式化屏障项目（并行工作）**：未找到可核对的公开条目。正文 Section 8 已有 “Parallel work on formalizing complexity-theoretic barriers is ongoing” 一句，按“不改句子”要求未追加 “concurrent, unpublished”，也未编引用。建议主控决定是否加这半句。

---

_生成时间 2026-12-04；核对来源仅 Crossref 元数据 + doi.org 302 检查。_
