# 自然证明屏障的有限玩具实例（机检记录）

本节记录一件范围很窄的事：在 `PvsNP/NaturalBarrierToy.lean` 里，把一个「自然性质加困难族」的屏障论证压成 16 个元素的有限玩具，并把哪一步成立、哪一步不成立全部交给 Lean 内核计算。全文不声称形式化了 Razborov 与 Rudich 的自然证明屏障，也不声称得到了任何关于 P vs NP 的新结论。玩具的用处只有一个：把自然证明论证里的三个谓词（大性、构造性、有用性）和一个伪随机假设拆成可以逐项判定的有限命题，看清屏障到底依赖哪一条。

行文约定。每条结论后面标出文件与定理名，格式为（文件，定理名）。本文件所有数值都由 `by decide` 或 `norm_num` 在内核里算出，不用 `native_decide`，没有 `sorry`，除 Mathlib 外不引入新公理。这三条只描述这一个玩具文件的审计状态，不外推到仓库其它文件。

## 1 玩具模型

论域是 `U := Fin 4 → Bool`，即 16 张二元布尔函数的真值表，下标 0 到 3 对应输入 00、01、10、11（`PvsNP/NaturalBarrierToy.lean`，`U`）。函数空间有 16 个元素，因为 `Fin 4` 有 4 个点、每点取值于 `Bool`，总数为 2 的 4 次方。性质就是谓词 `P : U → Prop`；基数 `card P` 是满足 `P` 的真值表个数，密度 `density P` 等于 `card P / 16`（同文件，`card`、`density`）。

三个谓词的定义如下：

1. 大性 `Large P ε` 定义为 `ε * 16 ≤ card P`，是密度的精确整数版，避免浮点（同文件，`Large`）。
2. 有用性 `Useful P G` 定义为 `∀ f ∈ G, ¬ P f`，即 `P` 把整个族 `G` 排除在外（同文件，`Useful`）。
3. 构造性 `Constructive P` 定义为 `P` 等于下面七个显式枚举性质之一（同文件，`Constructive`）。

这七个性质是：恒真 `pAll`、恒假 `pNone`、首坐标取真 `pAt0`、首坐标取假 `pNotAt0`、常函数 `pConst`、非常函数 `pNonConst`、GF(2) 仿射 `pAffine`。其中 `pConst t` 说 `∀ i, t i = t 0`，`pNonConst` 是它的否定，`pAffine t` 定义为 `(t 0 != t 1) == (t 2 != t 3)`（同文件，七个 `abbrev`）。这里的「构造性」只是七选一的有限枚举，是玩具版的可判定性替身，不是多项式时间可判定。

困难族取 `G := {fAnd, fOr}`，即 AND 与 OR 两张真值表（同文件，`G`）。两条机检事实：族里恰有两个不同函数（同文件，`G_card`、`G_nodup`），且二者在输入 00 处都取假（同文件，`G_zeros`）。后者是第 2 节反例的事实来源。`fracOn P G` 是 `G` 内满足 `P` 的比例，分母固定为 `G.card`，本文件里等于 2（同文件，`fracOn`、`fracOn_def`）。

七个性质与族 `G` 的计数如下，每个数都来自内核 `decide`（同文件，`card_all` 到 `card_affine`、`frac_all` 到 `frac_affine`）：

| 性质 | card | density | fracOn G |
|---|---|---|---|
| `pAll` | 16 | 1 | 1 |
| `pNone` | 0 | 0 | 0 |
| `pAt0` | 8 | 1/2 | 0 |
| `pNotAt0` | 8 | 1/2 | 1 |
| `pConst` | 2 | 1/8 | 0 |
| `pNonConst` | 14 | 7/8 | 1 |
| `pAffine` | 8 | 1/2 | 0 |

表里有两行是退化的，且退化方向相反。`pAll` 是大性拉满的一行，密度为 1，但它包含 `G` 的两个成员，`frac_all` 给出族内比例为 1，所以它不是有用的。`pNone` 按 `Useful` 的定义是有用的，`G` 的两个成员都不满足它，但基数为 0，在任何正 ε 处都不大（同文件，`frac_none`、`card_none`）。这两行都不能充当第 2 节的反例：前者缺有用性，后者缺大性。真正同时满足两条的是 `pAt0`，它的 8 张表与 `G` 的两张表不交，且刚好达到 ε = 1/2 的阈值。

## 2 裸屏障在玩具里不成立

先写清「裸屏障」指什么：不带任何困难性或伪随机假设，直接从大性、构造性推出无用性的否定，即命题 `∀ P, Large P (1/2) → Constructive P → ¬ Useful P G`。这条命题在玩具里是假的，Lean 给出直接否定（同文件，`bare_barrier_false`）。否定的证明只有一步：把反例 `pAt0` 和它的三条性质喂给假设。

反例是 `pAt0`，即首坐标取真的那 8 张表。三条同时成立：

1. 大性：`card pAt0 = 8`，而 `(1/2) * 16 = 8`，恰好取等，所以 `Large pAt0 (1/2)` 成立（同文件，`card_at0`、`pAt0_large`）。
2. 构造性：`pAt0` 是七个枚举性质之一，`Constructive pAt0` 由展开定义直接成立（同文件，`pAt0_constructive`）。
3. 有用性：`fAnd 0 = false` 且 `fOr 0 = false`，故 `G` 的两个成员都不满足 `pAt0`，`Useful pAt0 G` 成立（同文件，`G_zeros`、`pAt0_useful`）。

三条合起来就是显式反例（同文件，`barrier_fails_toy`）：`Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G`。这说明没有困难性假设的玩具模型不体现屏障，而不是说自然证明论证错了。屏障要成立，必须额外假定困难族对构造性性质「不可区分」。

作为对照，`pNotAt0` 同样是 8 张表、同样构造性，但它不是有用的：`fAnd 0 = false` 与 `fOr 0 = false` 恰好说明 `G` 的两个成员都满足首坐标取假，`frac_notAt0` 给出族内比例为 1（同文件，`frac_notAt0`）。所以第 2 节的反例只能站在「首坐标取真」这一侧；站到取假一侧，性质会把整个 `G` 包含进去，有用性就没了。这一点也解释了为什么有用性与大性在玩具里能同时成立而不矛盾：`pAt0` 的 8 张表与 `G` 的两张表恰好不交。

玩具里还有一条方向相反的非空真结果：存在有用但并不大的性质。单点性质 `pXor`（只含 XOR 一张表）把 `G` 整体排除，故有用（同文件，`pXor_useful`）；但 `card pXor = 1`，而 `(1/4) * 16 = 4`，故在 ε = 1/4 处不大（同文件，`card_pXor`、`pXor_not_large`、`exists_useful_not_large`）。这个见证非空，基数为 1 而不是 0（同文件，`pXor_card_ne_zero`）。它只说明「有用」与「大」在玩具里彼此独立，不能替代屏障。

## 3 加上伪随机假设之后

伪随机假设的玩具形式是 `PseudoRandom G δ`：对一切构造性性质 `P`，密度差满足 `|density P - fracOn P G| ≤ δ`（同文件，`PseudoRandom`）。这正是 Razborov 与 Rudich 论证里「困难族与随机分布不可区分」的有限对应物。注意它是关于七个显式性质的有限全称命题，不是关于伪随机函数族存在性的假设。

计数引擎有三块，都与具体性质无关。第一，性质与其补的基数之和等于 16（同文件，`card_compl`）。第二，大性直接给出密度下界 `ε ≤ density P`（同文件，`large_density`）。第三，有用性使族上比例归零：只要 `G` 非空，`Useful P G` 就推出 `fracOn P G = 0`（同文件，`useful_fracOn_zero`）。

`useful_fracOn_zero` 需要 `0 < G.card` 这个前提，因为 `fracOn` 的分母是 `G.card`，族为空时分母为零，比例没有意义。玩具里的 `G` 由 `G_card` 保证基数为 2，所以非空前提总能满足（同文件，`G_card`）。这个细节在一般形式化里对应「困难族非空」，不能省略。

条件屏障是这三块的直接合成：若 `0 < G.card`、`PseudoRandom G δ`、`δ < ε`、`Large P ε`、`Constructive P`、`Useful P G` 同时成立，则矛盾（同文件，`barrier_toy`）。证明只有三步：有用性给出 `fracOn P G = 0`，伪随机性给出 `density P ≤ δ`，大性给出 `ε ≤ density P`，三式与 `δ < ε` 冲突，最后 `linarith` 收尾。这里 `barrier_toy` 的签名里 `PseudoRandom` 仍是前提，所以它是条件式定理，不是无条件屏障。

在玩具里，这个前提本身可以机检。对七个性质逐一枚举，最大密度差恰为 1/2：`pAt0` 与 `pAffine` 是 `|1/2 - 0|`，`pNotAt0` 是 `|1/2 - 1|`，`pConst` 是 `|1/8 - 0|`，`pNonConst` 是 `|7/8 - 1|`，`pAll` 与 `pNone` 为 0，故 `PseudoRandom G (1/2)` 成立（同文件，`pseudoRandom_G`）。证明就是对 `Constructive` 的七路析取逐一 `simp` 加 `norm_num`。

把 `pseudoRandom_G` 代入 `barrier_toy`，取 ε = 3/4、δ = 1/2，得到玩具内的无条件版本：任何构造性且 3/4 大的性质都不可能对 `G` 有用（同文件，`barrier_G`）。其中 `0 < G.card` 由 `decide` 供给，`1/2 < 3/4` 由 `norm_num` 供给，`PseudoRandom G (1/2)` 由前一条定理供给。注意这是具体数值实例，不是对任意 ε、δ 的无条件定理。

屏障是严格不等式现象，取等会失效。在 ε = δ = 1/2 处，同一个 `pAt0` 仍是反例：`density = 1/2`、`fracOn = 0`，优势恰好等于 δ，不构成矛盾，所以该处的全称命题为假（同文件，`barrier_sharp`）。这也说明 `barrier_G` 用的是 3/4 而不是 1/2，不能把阈值悄悄放宽。

结论侧不是空真。`pNonConst` 的基数为 14，密度 7/8，在 ε = 3/4 处大（同文件，`nonConst_large_threeQuarters`）；它是构造性性质（同文件，`large_constructive_not_useful` 的第二个合取项）；但它不是有用的，因为 `G` 的两个成员都满足非常函数（同文件，`nonConst_not_useful`）。所以「大、构造性、非有用」在玩具里有真实实例，`barrier_G` 的结论侧不会因为前提永假而空转。

## 4 边界：这是玩具，不是一般形式化

必须把范围说死，否则这一节会被读成它没有做到的事。下表把八条主要结论的强度逐条摊开，所有定理都在 `PvsNP/NaturalBarrierToy.lean`：

| 定理 | 内容 | 是否条件式 |
|---|---|---|
| `barrier_fails_toy` | `pAt0` 同时大、构造、有用 | 否 |
| `bare_barrier_false` | 否定 ε = 1/2 的裸屏障命题 | 否 |
| `exists_useful_not_large` | 存在有用但 1/4 不大的性质 | 否 |
| `pseudoRandom_G` | 玩具内 `G` 是 (1/2)-伪随机 | 否，七性质枚举 |
| `barrier_toy` | 一般条件屏障 | 是，`PseudoRandom` 为前提 |
| `barrier_G` | ε = 3/4 的玩具屏障 | 否，依赖 `pseudoRandom_G` |
| `barrier_sharp` | ε = δ = 1/2 处屏障失效 | 否 |
| `large_constructive_not_useful` | 结论侧非空真见证 | 否 |

第一，这不是 Razborov 与 Rudich 屏障的形式化。RR 讨论的是多项式规模电路、P/poly、伪随机函数族、相对全体函数的密度大性、以及多项式时间可判定的构造性。本节的 `Constructive` 只是七个显式谓词的有限析取，`U` 只有 16 个元素，`G` 只有两个函数。两者共享的是论证骨架，不是定理本身。

第二，`PseudoRandom G (1/2)` 是玩具里被 `decide` 算出来的事实，不是关于真实伪随机函数的假设。它之所以成立，是因为构造性类只有七个谓词、困难族只有两个元素，枚举一遍即可。它不能当作「伪随机函数存在」的证据，也不能当作「自然证明屏障成立」的证据。

第三，`barrier_G` 是一个具体数值实例，ε = 3/4、δ = 1/2。一般形式的条件命题只有 `barrier_toy`，它把 `PseudoRandom` 留在前提里，并且对任意 ε、δ 只要 `δ < ε` 就成立。本仓库没有证明任何关于真实电路类的自然证明屏障。

第四，`barrier_fails_toy` 不是对自然证明论证的反驳。它说明的是裸命题缺少困难性假设，而这恰是 RR 的出发点：屏障不是自动的，需要不可区分性前提。把这条反例读成「自然证明不成立」是方向错误。

如果要走向真正的形式化，至少还缺四样东西：把 `U` 换成全体布尔函数或固定长度的真值表族；把 `Constructive` 换成多项式时间可判定；把 `G` 换成多项式规模电路可计算的函数族；把 `PseudoRandom` 换成关于伪随机函数存在性的真实假设。这四样在本文件里都没有，也不在本节的工作范围内。本节只交付 16 元素上的计数骨架，不交付上述任何一项。

因此，本节允许的说法只有一句：在一个 16 元素的有限玩具上，机检了自然证明论证的计数骨架，给出了裸命题的显式反例，并给出了加伪随机假设后的条件版本及其在 ε = δ = 1/2 处的失效实例（`PvsNP/NaturalBarrierToy.lean`，`barrier_fails_toy`、`barrier_toy`、`barrier_G`、`barrier_sharp`）。

本节的贡献不是新定理，而是把一条已知论证放到最小模型上核验。`barrier_fails_toy` 本身是一个负面结果：裸命题假。它的价值不在于推翻什么，而在于精确定位缺失的前提是伪随机性，而不是大性或构造性。

不允许的说法包括三条：「形式化了自然证明屏障」「证明了自然证明屏障」「玩具模型说明自然证明路线走不通」。这三种说法都超出了文件里任何一条定理的签名，其中第一条和第二条把有限玩具误当成一般形式化，第三条把「缺少前提」误当成「前提不可能成立」。

最后是可复核性。该 Lean 文件只有一处 `import Mathlib`，全部结论由 `by decide` 或 `norm_num` 在内核归约，不用 `native_decide`，没有 `sorry`，没有新增 `axiom`（同文件，文件头注释与各定理证明体）。复核只需编译 `PvsNP/NaturalBarrierToy.lean` 一个文件，不依赖仓库其它模块。

## 5 论域稳定性：从 16 张表到任意有限论域

第 1 到 4 节把论域固定在 `U := Fin 4 → Bool`，共 16 张真值表。
一个自然的追问是，第 2 节那条「四类成员齐备」的判据是不是 16 这个数字的巧合。
`PvsNP/NaturalBarrierUniverse.lean` 把论域换成 `Vec n := Fin n → Bool`，在 n = 3、4、5、6 上逐点重做，并给出对任意有限论域的一般形式。
本节只报告这个文件的机检结论。

先交代口径一致。
新文件把大性写成 `LargeOn ε P := ε * |X| ≤ |{x // P x}|`，有用性写成 `UsefulOn P G := ∀ f ∈ G, ¬ P f`，裸屏障见证写成 `HasWitnessOn C ε G`（同文件，`LargeOn`、`UsefulOn`、`HasWitnessOn`）。
七个构造性谓词与玩具同名同位，只有第七个从 `pAffine` 换成偶校验 `qEven t := |{i | t i}| % 2 = 0`，这是仿射条件在 n 维上的推广。
四处桥接保证没有偷换论域：`qEven (n := 4)` 与 `pAffine` 逐点相等（同文件，`qEven_four_all`、`qEven_four_eq_pAffine`），构造性枚举在 n = 4 上等价（同文件，`constructiveIn_four_iff`），大性在 n = 4 上等价（同文件，`large_four_iff`），于是 n = 4 的见证关系恰是玩具的 `HasBareWitness`（同文件，`hasWitness_four_iff`）。
所以下面的推广不是另一套定义，而是同一个判据换论域。

一般形式是 `bareBarrier_iff_general`（同文件）。
它设 `X` 任意有限，`C` 恰好枚举七个谓词 P₁ 到 P₇，只要 P₁ 恒真、P₂ 与 P₅ 不够大、P₃、P₄、P₆、P₇ 够大，就有 `¬ HasWitnessOn C ε G` 当且仅当 `G` 中同时出现 P₃、P₄、P₆、P₇ 的成员。
证明只用了三件事：P₁ 恒真使非空族不可能被它排除，P₂ 与 P₅ 不够大，以及四个大谓词被族排除时直接取反。
全程没有用到 `X` 的具体结构。

`Fin n → Bool` 上的实例是 `bareBarrier_iff_any`（同文件）。
它把「谁大」收成六条前提：`qNone` 与 `qConst` 不够大，`qAt0`、`qNotAt0`、`qEven`、`qNonConst` 够大，结论是 `¬ HasWitnessV G` 当且仅当四条件 `FourCond G`。
四个具体论域都是它的实例，不需要各自重证（同文件，`bareBarrier_iff_V3`、`bareBarrier_iff_V4`、`bareBarrier_iff_V5`、`bareBarrier_iff_V6`）。

六条前提的算术读数如下，全部由内核 `decide` 算出（同文件，`largeV3_at0` 到 `notLargeV6_const`，以及 `evalTable_agrees`）：

| n | 论域大小 | 七谓词基数（全/无/首真/首假/常/非常/偶） | 最小无见证族 | 最小有见证族 |
|---|---|---|---|---|
| 3 | 8 | 8, 0, 4, 4, 2, 6, 4 | 2 元 | 1 元 |
| 4 | 16 | 16, 0, 8, 8, 2, 14, 8 | 2 元 | 1 元 |
| 5 | 32 | 32, 0, 16, 16, 2, 30, 16 | 2 元 | 1 元 |
| 6 | 64 | 64, 0, 32, 32, 2, 62, 32 | 2 元 | 1 元 |

三条读数值得单说。
第一，`qNone` 的基数恒为 0，`qConst` 的基数恒为 2，所以这两条前提在所有 n 上成立，不随论域变大而变（同文件，各 n 的 `notLargeV3_none` 与 `notLargeV3_const` 一直到 `notLargeV6_none` 与 `notLargeV6_const`）。
第二，四个大谓词的基数都是论域的一半或更多：首真、首假、偶校验各占一半，非常函数占 2 的 n 次方减 2。
第三，最小无见证族在四个 n 上都是 2 元，最小有见证族都是 1 元（同文件，`verdict_table` 的第三个合取项给出势读数 `(2, 2, 2, 2)`，第一个合取项给出四个单元族都有见证）。

单元族永远不够，原因是首坐标谓词总有一侧能把它排除：对任意 f，若 `f 0 = true` 则 `qNotAt0` 是有用见证，否则 `qAt0` 是有用见证（同文件，`singleton_hasWitness_of_large`）。
双常族同样不够，因为 `qNonConst` 把两个常函数都排除（同文件，`verdict_table` 的第二个合取项）。
真正无见证的最小族是 2 元，例如 n = 4 的 `G4min = {XOR, NAND}`，两个成员分居首坐标两侧、又含非常函数，四条件齐备（同文件，`G4min`、`verdict_table`）。
这条判据的临界规模不随 n 变，在四个论域上都是 2。

判据对 ε 敏感，这一点在一般化后仍然成立。
把 ε 从 1/2 降到 1/8，`qConst` 的基数 2 也越过阈值，四条件不再充分，同一族 `G4min` 会多出 `qConst` 这个见证（同文件，`largeV4_const_eighth`、`witnessV4_eighth`、`four_conditions_not_enough_at_eighth`）。
所以全文固定 ε = 1/2，不是随手取的数。

## 6 边界：有限组合事实，不是屏障形式化

本节必须把范围说死。
`PvsNP/NaturalBarrierUniverse.lean` 里的一切都是 `Vec n` 上的有限组合事实：论域最大 64 个元素，谓词是七个显式写出的布尔条件，族是手写的有限集合，所有基数由 `decide` 在 2 的 n 次方个元素上逐一枚举。
这里没有困难性、没有伪随机性、没有多项式时间、没有电路规模。
文件对真实 P vs NP 零断言，对 Razborov 与 Rudich 的自然证明屏障也零断言。

具体说清四条界限。
第一，「构造性」仍是七个谓词的有限枚举（同文件，`ConstructiveIn`），不是多项式时间可判定，换 n 只换论域大小，不换这个替身的性质。
第二，第七个谓词 `qEven` 是偶校验，不是某个复杂度类的性质，它在 n = 4 上等于玩具的仿射条件只是巧合对齐（同文件，`qEven_four_all`），不能读成「仿射性质就是自然性质」。
第三，一般化 `bareBarrier_iff_general` 泛化的是论域基数，不是 RR 定理的内容，RR 依赖伪随机函数族的存在性假设，本节没有任何一条定理触及它。
第四，第 2 节那条裸命题在玩具里为假，本文件把同一现象推到 n = 3 到 6，仍然只是「缺少困难性假设时屏障不成立」，不是对自然证明路线的否定。

不允许的说法有三条：「形式化了自然证明屏障」「证明了自然证明屏障」「论域稳定性说明自然证明必然成立或必然失败」。
三条都超出文件里任何一条定理的签名。
文件能支持的只有一句：在一个 2 的 n 次方元素、n 取 3 到 6 的有限模型上，四条件判据的形式与临界规模都不随论域大小改变，且这一判据已在任意有限论域上机检（同文件，`bareBarrier_iff_general`、`bareBarrier_iff_any`、`verdict_table`）。

可复核性。
该文件 import 链只到仓库内的 `PvsNP/NaturalBarrierFamilies` 与 Mathlib，所有结论由 `by decide` 或 `norm_num` 在内核归约，不用 `native_decide`，没有 `sorry`，不新增 `axiom`（同文件，文件头注释与各证明体）。
复核只需编译 `PvsNP/NaturalBarrierUniverse.lean` 一个文件。
