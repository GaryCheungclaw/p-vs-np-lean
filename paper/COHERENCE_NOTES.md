# COHERENCE_NOTES — p6 / p9 整篇通读（多轮编辑后）

> 只读通读，**未改任何正文**。行号对应当前文件版本（p6 127 行 / p9 159 行）。
> 问题类型：`重复` / `矛盾` / `断裂(指代)` / `摘要-正文` / `p6-p9不一致` / `引用`。
> 排序：先给最严重的 5 条（S1–S5），再给其余。

---

## 最严重 5 条

### S1 · p9 §8 引用 5 篇文献，但文末 References 只有 2 条 —— 引用断裂【引用】
- **位置**：p9:112（正文）vs p9:155–158（References）
- **原文**：
  - 正文 p9:112：「…Shannon's synthesis paper **[Sh49]** … Tseitin … **[Ts70]** … Haken … **[Ha85]** … Ben-Sasson and Wigderson **[BW01]**; Cook … **[Co71]** …」
  - References p9:155–158 只列 `[dM21]` 与 `[Mathlib20]` 两条。
- **问题**：`[Sh49] [Ts70] [Ha85] [BW01] [Co71]` 五条在正文被引用，文末 References 完全没有。这些条目在 `paper/references.md` 台账里确实已核对存在（第 40/42/48/50 行等），但**没有并入 p9 的 References 段**。说明 §8 Related work 是单独加的，References 段没跟着补。
- **建议**：把 References 段扩展为 7 条（dM21、Mathlib20 + Sh49/Ts70/Ha85/BW01/Co71，直接抄 `references.md` 已核对条目）。或若论文体系是"正文只引短标签、References 单独成册"，则需在 References 段加一句指向 `references.md` 的说明，否则读者按文末列表查不到。

### S2 · p6 §5 标题「the factor that is lost」与本段内容自相矛盾【矛盾】
- **位置**：p6:60（标题）
- **原文**：`## 5. Sharpness, and the factor that is lost`
- **问题**：本段核心结论是**因子 n 已被保住**（`dnf_size_lower_sharp` 给出 $n\cdot2^{n-1}\le\mathrm{size}\,D$，p6:64 明写「The factor n **is not** left inside the argument」），丢的只剩"与最小值的普遍等式"。标题却写「the factor that is lost」，像是紧界加入**之前**的旧版标题，直接和各段正文打架。
- **建议**：改标题，例如 `## 5. Sharpness: the factor n recovered, general equality open`（或 `Sharpness, and the equality that is still open`）。这是全文最容易被审稿人一眼抓住的"标题说谎"。

### S3 · p9 §2 同一组三个定理（`dnf_size_lower_sharp` / `cnf_size_lower_sharp` / `both_sides_sharp`）在 10 行内近乎逐字说了两遍【重复】
- **位置**：p9:30 与 p9:40
- **原文**：
  - p9:30：「For the disjunctive half a sharpened form, $n\cdot2^{n-1}\le\mathrm{size}\,D$, is also machine checked (`dnf_size_lower_sharp`) and is attained at n = 3; the conjunctive half has the same form, `cnf_size_lower_sharp`, and `both_sides_sharp` records the two together.」
  - p9:40：「…`dnf_size_lower_sharp` ($n\cdot2^{n-1}\le\mathrm{size}\,D$ …), so the factor n is not lost there; the conjunctive side is now covered by the same general statement, `cnf_size_lower_sharp` ($n\cdot2^{n-1}\le\mathrm{cnfSize}\,C$ …), with `both_sides_sharp` placing the two side by side.」
- **问题**：同一节里两组"三个定理 + 公式"的近重复。第一次是定理陈述后的即时补充，第二次是 n=3 讨论后的总结——两次覆盖完全相同的三点。加上 Abstract（p9:5）也说了同一件事，共 **3 次**。
- **建议**：删 p9:30 那一句（定理陈述后保留 2^{n-1} 与"已知界重做"即可），把紧界统一放到 p9:40 的 n=3 讨论里一次讲清；Abstract 保留摘要级一处。

### S4 · p6 §6 开头「Each … produces a linear constraint」被本节 (b) 自己推翻【矛盾】
- **位置**：p6:72（节首）vs p6:74–78 中的 (b) 段
- **原文**：p6:72「Three other developments reach the same function differently. **Each**, read as a statement about literal count, **produces a linear constraint** rather than an exponential one…」
  - (b) 却写：「…the translation to literals goes **the wrong way**: `dt_to_dnf` proves … an **upper bound**. An upper bound on size and a lower bound on leaves **compose to nothing** about literal count.」
  - (c) 也说「Again an upper bound, so this route also **stops at a product constraint**.」
- **问题**：节首承诺"每条都给一个线性约束"，但 (b) 明说对字面量计数**什么也推不出**（上下界不复合），(c) 也只到 product constraint。只有 (a) 给 product constraint（也非"linear in literal count"）。节首的统括句与实际三条不符，读者读到 (b) 会觉得前后打架。
- **建议**：把节首改成弱一点的统括，如「Each, read as a statement about literal count, yields at most a *product* constraint, and two of the three yield nothing at all; the exact loss is worth recording.」然后 (a)(b)(c) 各自如实说明"得出什么/得不出什么"。

### S5 · p9 §7「We repeat the qualification in … the implementation section」—— §9 并没有重复【断裂(指代)】
- **位置**：p9:100（声明）vs p9:118–153（§9 Implementation）
- **原文**：p9:100「**We repeat the qualification** in the abstract, here, and **in the implementation section**.」
- **问题**：逐一核对：Abstract（p9:5「Wider gates and non-alternating gate patterns are not covered.」）✅ 有；§7 本段 ✅ 有；§9（p9:118–153）通篇只讲 `sorry`/axioms/`decide`/文件表，**完全没有**复述 non-alternating / widthOK 这个限定。三处只兑现两处，交叉引用落空。
- **建议**：二选一——(i) 在 §9 开头补一句「The scope limits of §7 (non-alternating trees, wide clauses) hold throughout; the file table covers only the checked classes.」；或 (ii) 把 p9:100 改成「…in the abstract and here.」。

---

## 其余问题（按类型）

### 重复

**R1 · p6 `cl.Nodup` 限定在摘要/§5/§7 完整讲了三遍**【重复】
- p6:5（摘要）：「…with the honest qualification that reading a live clause as exactly n literals needs `cl.Nodup`, since without it only $n \le \mathrm{length}$ holds.」
- p6:66（§5）：「exactly n requires the extra hypothesis `cl.Nodup` … Without it a clause can pad itself with repetitions and only $n \le \mathrm{length}$ is available.」
- p6:90（§7）：「there the clause-level hypothesis `cl.Nodup` is what turns the lower bound on lengths into an exact count of n literals per live clause.」
- **建议**：摘要保留一句（这是"belongs in the statement"的限定，摘要该有）；§5 保留完整解释（正文该有）；**§7 那句删掉**（§7 是"不主张什么"，可只说"conjunctive sharp form carries the same hypothesis as §5"一句带过，不重复解释 padding/repetition）。三处 → 两处。

**R2 · p6 紧界 $n\cdot2^{n-1}$ 及"n=3 取到 12"在摘要/§5(两处)/§7 共四次**【重复】
- p6:5 摘要；p6:62（§5 开头，DNF/CNF 两侧 12）；p6:64（§5，`dnf_size_lower_sharp` + 12=3·2²）；p6:90（§7，sharp form + 2^n≤sizeC）。
- **建议**：§5 内部 p6:62 与 p6:64 已重复讲 12（见 R4）；§7 保留（它是"不主张普遍紧常数"的正面声明，位置合理）。真正可删的是 §5 内部的一次性重复，摘要与 §7 各留一处即可。

**R3 · p6 §5 末尾"The number 12 is therefore not a counterexample …"与 §5 开头 12 的讨论重复**【重复】
- p6:68 与 p6:62。p6:62 已经说清"weak 界 4 ≤ 12 成立、sharp 界 12 取等"，p6:68 又用一整句把它重讲一遍作为收尾。
- **建议**：删 p6:68，或把它并回 p6:62 结尾一句。当前它还与 S6 的指代问题叠加（见下）。

### 矛盾

**C1 · p6 §5「in agreement with `minDnfSize3_eq_12`」是自我循环**【矛盾/冗余】
- p6:62：「Combined with the explicit 12 literal DNF this gives `minDnfSize3_eq_12`. Both sides therefore equal … **in agreement with `minDnfSize3_eq_12`**」——前一句刚"得出"它，后一句又说"与之相符"，等于拿刚证的东西当旁证。
- **建议**：删「in agreement with `minDnfSize3_eq_12`」，改为「the minimum is 12 on both sides」。

**C2 · p9 把 CNF 紧界讲成与 DNF 完全对称，但 p6 坚持"exactly n 需要 `cl.Nodup`"**【p6-p9不一致】
- p6:5/66/90：明确 CNF 侧"精确每句 n 个字面量"需要 `cl.Nodup`，否则只有 $n \le \mathrm{length}$。
- p9:5（摘要）「both are attained at n = 3」、p9:40「the conjunctive side is now covered by the same general statement … with `both_sides_sharp` placing the two side by side」——**全程不提 `cl.Nodup`**，读起来两侧完全对称。
- **判定**：严格说 `cnf_size_lower_sharp` 本身是无条件的（用 $n\le\mathrm{length}$ 就够），p9 的陈述不算错；但 p6 把 `cl.Nodup` 抬成"belongs in the statement"，p9 又完全省略，两篇对同一限定的"诚实度"不一致。作为合并版，p9 至少应加半句：`both_sides_sharp` 的"每句恰好 n 个字面量"读法需 `cl.Nodup`。
- **建议**：在 p9:40 末尾补一句简短限定，与 p6 口径对齐（或反过来，p6 把 `cl.Nodup` 从摘要降为 §5 脚注，统一到"不是必需、只是精确读法"）。

### 断裂（指代）

**B1 · p6:68「The number 12 is therefore not a counterexample」的"therefore"失去指代**【断裂】
- 该句紧跟在 p6:66 讨论 `cl.Nodup`/padding 的段落之后，但它回应的其实是 p6:62 开头"weak 界读作 4、min 是 12"的落差。中间隔了一整段 Nodup 讨论，"therefore"和"counterexample（对什么而言）"都对不上。
- **建议**：把 p6:68 移回 p6:62 之后（紧跟 12 的讨论），或改写为「To be clear about the role of 12: the weak theorem asserts 4 ≤ 12 …」。

**B2 · p6:64 末句「This sharpened statement is machine checked, not read off the argument」自我拆台**【断裂】
- 同一段前文刚刚用散文"读"出了这个界（「The factor n comes from the single step that every live term is full width」），末句却说"不是从论证读出来的"。读者会困惑到底哪句算数。
- **建议**：改为「The sharp form is a separate Lean lemma (`dnf_size_lower_sharp`), not merely the prose argument above.」——点明"另有独立机器检查的引理"，而不是否定前文。

**B3 · p6 §5 用到的 `sharp_cnf_n3`、以及 `dnf_sharp3_lower`/`minDnfSize3_eq_12` 不在 p6 定理表里**【断裂/引用】
- p6:62 引 `dnf_sharp3_lower`、`minDnfSize3_eq_12`；p6:66 引 `sharp_cnf_n3`；但 p6 表（p6:100–119）只有 `cnf_bound_sharp_n3` / `minCnfSize3 = 12`，**没有**这三者，也没有 `DnfSharp3.lean` 行。
- **建议**：p6 表补一行 `dnf_sharp3_lower`, `minDnfSize3_eq_12` → `DnfSharp3.lean`；若 `sharp_cnf_n3` 是旧名/别名，统一成 `cnf_bound_sharp_n3`。否则读者按表查不到正文援引的定理。

### 摘要-正文

**A1 · p6 摘要"该界在 n=1 和 n=2 也取到"——正文只在 §5 一句带过，未给定理名**【摘要-正文/弱】
- p6:62 末「the value is also attained at n = 1 and n = 2」；p6:64「the only machine-checked equalities are at n = 1, 2, and 3」。摘要（p6:5）没提 n=1/2，正文提了但无定理名。
- **判定**：不算矛盾（"attained"指有例子，非"最小"），但"attained at n=1,2"与"machine-checked equalities at n=1,2,3"措辞不齐（attained vs equality）。
- **建议**：p6:62 统一用「the minimum is machine-checked at n = 1, 2, 3」，避免 attained/equality 混用。

### 轻微

**M1 · p9 摘要「non-alternating gate patterns are not covered」 vs §4 归一化路线覆盖部分非交替电路**【矛盾/轻】
- p9:5 说"非交替不覆盖"；但 p9 §4 的 `depth3_all_gates_uncond`（`widthOK(normA c)`）实际覆盖了 `wideRoot`（四叉根，非交替）。§4 自己也说"does not cover **all** width-two circuits"。
- **建议**：摘要改为「non-alternating trees of natural width two and wide clauses are not covered」，与 §7 的精确表述对齐；否则"not covered"过绝对。

**M2 · p9:30 与 p9:40 的 `$n\cdot2^{n-1}$ … with $0<n$` 与 p9:5 摘要的 `$0<n$` 一致，但 §2 首处（p9:30）漏写 `0<n`**【措辞/轻】
- p9:30 写「$n\cdot2^{n-1}\le\mathrm{size}\,D$ … attained at n = 3」，未标 `0<n`；p9:40 与摘要都标了。同一节两处范围标注不一致。
- **建议**：p9:30 补「for every n > 0」或与 p9:40 合并（见 S3，删掉 p9:30 即可一并消失）。

---

## 计数

| 类型 | 条数 | 条目 |
|---|---|---|
| 重复 | 3 | R1, R2, R3（另 S3 是重复） |
| 矛盾 | 4 | S2, S4, C1, C2（C2 兼 p6/p9） |
| 断裂（指代/交叉引用） | 4 | S1, S5, B1, B2, B3（S1 兼引用） |
| 摘要-正文 | 1 | A1 |
| p6-p9 不一致 | 1 | C2（+ M1 类同） |
| 引用（文末缺条） | 1 | S1 |
| 轻微 | 2 | M1, M2 |

**总计：14 条**（严重 5 / 中等 5 / 轻微 4）。
**无"编造"项**：每一条都能定位到原文行号与片段。

## 一句话总结
最该先改的是 **S1（p9 文末少 5 条引用）** 和 **S2（p6 §5 标题说"factor lost"、正文说已保住）**——这两条读者/审稿人一眼可见；**S3** 是六轮编辑叠加出来的同节重复，删一即可。
