# 打破自然证明屏障：六条思路与可派卡

判断口径：本周期能不能交出一张**带具体数值、机检为真**的卡。故按「能不能出真定理」排，刻意不按名气排（算法方法与 GCT 名气最大，反而靠后）。

## 1 稀疏（放弃 Large）
破缝：RR 要 Large 才逼出 2^{-cn} 的区分优势；性质若极小，优势可压到可忽略，理论上躲开。
最强反驳：硬函数是**稠密**的，不是稀疏的。规模 s 的函数至多 2^{O(s log s)} 个，占真值表空间 2^{2^n} 的比例双重指数小。n=2 时 16 个函数里只有 4 个有规模 1 的电路，剩 12 个（密度 3/4）全硬。所以「对 P/poly 有用」的集合天然是大；真要稀疏，就得点名具体函数并证它硬，这正是目标本身。
剩余空间：只在对已有下界的受限类（AC0、单调）成立；对 P/poly 为零。
卡：证 `Nat.card {f : Fn 2 // HasCircuitOfSize f 1} = 4`，补集 12 个、密度 3/4，即 hard 集 Large(1/2)。这是杀稀疏路线的真定理。

## 2 非构造（放弃 Constructive）
破缝：RR 只挡 2^{O(n)} 可判的性质；若判定要 2^{ω(n)} 就绕开。
最强反驳：有限层里构造性恒真（`constructive_trivial`：任何性质都有布尔判定器）。渐近上，最自然的「非构造但有用」性质就是「f 难」，其有用性等于猜想，循环。暴力扫真值表要 2^{2^n}，恰在 2^{O(n)} 之外。
剩余空间：只在「时间成本」这一维；一旦要求有用就回到循环。
卡：定义 bruteForce，cost n = 2^{2^n}，证 `¬ RunsInExp bruteForce`，复用 `exists_linear_lt_two_pow`（对每个 c 有 n 使 c·n < 2^n）。精确钉住时间维。

## 3 算法方法（Williams）
破缝：论证对象是算法不是性质，RR 三条件不适用。
最强反驳：自限。要推 TC0/NC1 就要这些类的 SAT 算法，而它几乎和所要下界一样难；一般电路 SAT 若到 2^n/n^{ω(1)} 会撞 ETH 级信念。现状停在 ACC0（Williams 2011）与 NQP（Murray 与 Williams，我记得）。
剩余空间：真有非平凡算法就出真下界，但缺的正是算法。
卡：证 counting 引擎 `Nat.card (Fn 2) = 16 > 4`（规模 1 只覆盖 4 个）⇒ 存在硬函数；再证 `EscapeByAlgorithmicMethod True False` 为假，说明空形状不是定理、必带具体 SAT 算法。

## 4 代数几何（GCT）
破缝：GCT 在轨道闭包上做，不在布尔性质框架里，RR 形式上不适用。
最强反驳：GCT 有自己的墙。Ikenmeyer 与 Panova 证 occurrence obstruction 不能分离 permanent 与 determinant；multiplicity obstruction 要的 plethysm 系数算不出。且 GCT 到 P≠NP 还差一段桥。
剩余空间：multiplicity 仍开，但几十年无实质下界。
卡：在 4 个变量的 ℚ 多项式上取 det = ad 减 bc、perm = ad 加 bc。证 det ≠ perm（代 a=d=0、b=c=1 得 负1 与 1），且两者都是两次两项、公式极小。说明「有区分却无硬度」，即玩具版 Ikenmeyer 与 Panova。

## 5 证明复杂度（含单调）
破缝：下界来自证明系统或单调电路，RR 直接不覆盖单调模型。
最强反驳：Razborov 单调 clique 下界所用证书本身就是自然性质，正因自然才推不到 P/poly；现有证明复杂度下界（resolution、AC0 Frege）离 P/poly 太远，Razborov 的元结果还说强系统证不出所需下界。
剩余空间：受限模型真下界已到手，越到强模型越空。
卡：取 P =「f ≠ constTrue」。证 `Natural P {constTrue}` 三条件全成立（`constructive_trivial` 加 `large_not_useful_of_ne` 加对 {constTrue} 有用），同时 `¬ UsefulAgainst P（规模 1 电路）`（constFalse 属于 P 且规模 1，密度 15/16）。机检「受限类自然性质存在、只在 P/poly 处失效」。

## 6 其余：元复杂度 MCSP
破缝：拿「真值表是否有小电路」这个语言做性质，它不是 2^{O(n)} 可判，绕开构造性；且是当下最活的屏障自觉路线。
最强反驳：循环。MCSP 难与电路下界等价；把它当有用性质，有用性就是待证猜想。Hirahara 的二分（我记得有，未逐条核实）说要么有 PRF 要么得下界，仍是二选一。
剩余空间：作为框架能出新无条件结果（如 MKtP 变体），直冲 P/poly 仍循环。
卡：证 `UsefulAgainst P C ↔ ∀n f, P n f → f ∉ C n`；取 P 为补硬集时等价于 `P = hardset`，并在 n=2 数出该集 12 个成员（非0），说明「有用性 = 硬集 = 猜想」。

## 排序（按本周期能交付的机检增量）
1. 稀疏：卡最便宜，交付硬函数稠密这条承重墙（4/16，真定理）。
2. 非构造：bruteForce 非构造是纯真定理，钉死时间维。
3. 证明复杂度：受限类 Natural 存在，装配现有引理即得，真定理。
4. 算法方法：counting 引擎真，但有趣的一半是条件命题。
5. 元复杂度：卡基本是恒等式，真内容全在未解问题。
6. 代数几何：卡要多项式 API 成本最高，且推不动路线（occurrence 已被杀）。

## 诚实条款
确定：RR 1997；Williams 2011；Ikenmeyer 与 Panova 的 no occurrence obstruction；Razborov 1985 单调 clique；计数界「规模 s 函数至多 2^{O(s log s)}」；有限层 `constructive_trivial` 与本仓库 n=2 计数（16 与 4）已亲手核。
二手记忆、未逐条核实：Murray 与 Williams 的 NQP；Hirahara 二分；Razborov 2015 的 kDNF 结果；「一般电路 SAT 到该速度违反 ETH 级信念」属信念非定理。凡标「我记得」处，请当待核实。
