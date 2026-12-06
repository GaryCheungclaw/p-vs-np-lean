# Haken 与 PHP：Resolution 下界的机检现状

本节写清一件事：本仓库在 Resolution 证明复杂度这条线上，哪些东西已经用 Lean 机检，哪些东西还只是条件式，哪些东西明确没有做。全文不会声称已经证明 PHP 的指数下界，因为按现在的形式化，它不成立。已机检的是一批零件、一批条件式定理和一批数值负结果；缺口在第 4 节逐条列数字。

行文约定。每个结论都带四样东西：定理名、所在文件、是否条件式、是否依赖 `native_decide`。这里把「条件式」定义为：定理签名里出现至少一个未被本仓库证明的数学假设，或者出现为了凑阈值而显式挂上的计数前提。纯结构前提（例如「电路良形」「电路没有 MOD 门」）单独标成「结构」，不算未证假设，但也不能悄悄省略。`by decide` 走内核归约，不增加公理；`native_decide` 走编译执行，审计上要单独记账，两者在这一节里严格区分。

## 1 动机：为什么盯着 Resolution 下界

### 1.1 证明复杂度在 P vs NP 里的位置

P vs NP 问的是判定问题的代价。证明复杂度把同一个问题换成另一种代价：给定一个不可满足的公式，最短的反驳有多长。若某个不可满足公式族的每个反驳都至少需要超多项式长度的证明，那么 NP 不等于 coNP；而 NP 等于 coNP 会推出多项式层级塌缩。Resolution 是最弱、最干净的一档命题证明系统：没有削减规则，没有扩展变量，每一步只是把两条子句按一个互补变元消去。它的下界因此有两重意义。第一，它是所有更强系统下界的底座，若连 Resolution 都证不出指数下界，更强的系统更无从谈起。第二，它的组合结构足够透明，下界可以落成具体的计数定理，适合形式化。

本仓库不碰「Resolution 是否有多项式界」这种开放问题。它做的是把已知证明拆成可以逐条检查的命题，并把拆不动的地方明确标成缺口。这比写一段看起来成立的英文证明有用，因为 Lean 会对每一步做类型检查。

### 1.2 为什么 PHP 是试金石

鸽巢原理公式 `php n` 说：n+1 只鸽子、n 个洞，每只鸽子至少进一个洞，每两个鸽子不能进同一个洞。它在 Resolution 里的反驳存在，而且 Haken 1985 证明任何反驳的规模都是 2 的 Omega(n) 次方。这条结果是 Resolution 下界的标准试金石，原因有三条：

1. 公式本身是单调的、对称的，没有编码技巧可以藏复杂度。
2. 宽度下界容易拿到，宽度与规模之间的权衡是独立的一层，两层分开，适合做形式化拆分。
3. 一旦这条线打通，同样的机器可以搬到 Tseitin 公式、随机 CNF 等族上。

本仓库已经做到第 2 条的前半：宽度下界 `n ≤ proofWidth π` 是机检的。后半，即从宽度到规模的指数桥，没有做到；第 4 节会给出四条具体死路和各自的数字。

### 1.3 这一节能对外说什么

可以说的三句话：

1. PARITY 在 DNF 与 CNF 两个方向上的 2^(n-1) 下界已机检，而且紧性由显式构造达到。
2. 在有界扇入、无真 MOD 门的电路片段内，任何算 PARITY 的电路必须满足 `n ≤ 2^depth`，这条已机检。
3. `php n` 的任意 Resolution 反驳宽度至少为 n，这条已机检；结构限制后的残余公式也保持 k 的宽度下界。

不能说的两句话：

1. 不能说「已证明 PHP 的 Resolution 规模指数下界」。所有带 `size_lower` 的定理都带前提，逐条列在第 3.9 节。
2. 不能说「PHP 不在 AC⁰ 里」。第 3.3 节的定理只覆盖有界扇入且无 MOD 门的片段，真正的 AC⁰ 下界是 Furst-Saxe-Sipser 与 Hastad 的文献结果，本仓库没有形式化。

### 1.4 与三道屏障的关系

本仓库另有相对化、自然证明、代数化三条屏障支线。它们管的是电路下界路线，回答「某类证明技术为什么推不出 P 不等于 NP」。本节的下界不属于那一层。Resolution 的宽度与规模下界是证明复杂度内部的无条件计数结果，不相对化于任何 oracle，也不依赖伪随机函数存在性。把两件事混在一起讲会误导读者，所以这里明确切开：屏障支线讨论的是元层面的限制，本节讨论的是一个具体证明系统的具体计数。

还有一个容易混的点。PARITY 的 DNF 下界是电路复杂度里的深度 2 下界的一个侧面，不是 AC⁰ 下界。第 3.3 节的 ACC0NoParity 也只覆盖有界扇入片段。三件事的强度依次是：DNF 下界最弱，有界扇入无 MOD 门次之，真正的 AC⁰ 最强。本节只声称前两件。

### 1.5 阅读路线

想快速判断本节能不能支撑某个引用，读三处即可。第一，第 3.9 节的总表，看定理名、文件、条件、`native_decide` 四列。第二，第 4.7 节的四条死路对照表，看每个缺口有没有数字。第三，附录 B 的引用口径速查，看哪些句子可以直接写、哪些必须改写。

想复核证明，按第 5.3 节的顺序单跑文件。想理解为什么缺口堵不上，读第 4.5 节的算术，那里只有一行不等式，但它是四条死路的共同根。

## 2 形式化口径

口径必须先钉死，否则「宽度」「规模」这些词会在不同文件里漂移。本节列出的定义就是后面所有定理引用的定义，没有第二套。

### 2.1 语法与求值

文件 `PvsNP/ProofAnalysis.lean` 定义：

| 对象 | 定义 | 位置 |
|---|---|---|
| 字面量 | `abbrev Lit := ℕ × Bool` | ProofAnalysis 第 41 行 |
| 子句 | `abbrev Clause := List Lit`，允许重复与重言式 | 第 44 行 |
| CNF | `abbrev CNF := List Clause` | 第 47 行 |
| 子句满足 | `ClauseSat c σ := ∃ l ∈ c, σ l.1 = l.2` | 第 70 行 |
| 公式满足 | `CNFSat φ σ := ∀ c ∈ φ, ClauseSat c σ` | 第 73 行 |
| 不可满足 | `Unsatisfiable φ := ¬ Satisfiable φ` | 第 79 行 |

`Lit` 用自然数编号变元，`Bool` 表示正负。子句按列表处理，不做去重，不做排序。这一点后面会直接影响宽度读数：宽度按字面量个数数，重复出现也各算一个。

### 2.2 反驳

`ResStep` 有三条子句：左父句、右父句、结论句。`ResStep.Legal` 要求存在一个枢轴变元，左父句含正文字、右父句含负文字，两条父句的其余文字合起来恰是结论句的多重集（模掉枢轴）。`ValidFrom avail steps` 要求每一步的两条父句要么在初始可用集 `avail` 里，要么是更早某一步的结论。`IsRefutation π φ` 要求 `π` 相对 `φ` 合法，且最后一步的结论是空句。

这一定义把「反驳」写成一条具体的步骤列表，而不是存在性命题。好处是每个下界定理都能对任意列表做归纳；代价是宽度与规模都要在列表上定义，不能借用图论语言。

### 2.3 宽度与规模

| 量 | 定义 | 文件 |
|---|---|---|
| 单步宽度 | `stepWidth s := max (max s.left.length s.right.length) s.out.length` | PHPLower 第 47 行 |
| 证明宽度 | `proofWidth π := (π.map stepWidth).foldr max 0` | PHPLower 第 51 行 |
| 证明规模 | `proofSize π := (π.map (fun s => s.left.length + s.right.length + s.out.length)).sum` | ProofAnalysis 第 63 行 |
| 公理宽度 | `axiomWidth φ := (φ.map List.length).foldr max 0` | ResolutionWidth |
| 限制后宽度 | `clauseWidth (restrictClause ρ c)` | ResolutionRestriction |

注意两件事。第一，规模按三条子句的长度求和，不是按步数。第二，宽度数的是字面量个数，包括重复。这两条会在第 4.5 节变成「1 比 1 的账」这个说法的基础。

### 2.4 `php n` 的编码

`PvsNP/PHP.lean` 定义：

1. 变元 `phpVar p h := Nat.pair p h`，表示「鸽子 p 进洞 h」。
2. 鸽子子句 `pigeonClause n p` 是 n 个字面量的析取，对 h 从 0 到 n-1 取正文字 `(phpVar p h, true)`。含义是鸽子 p 至少进一个洞。
3. 洞子句 `holeClause p q h` 是两个负文字的析取，禁止鸽子 p 与 q 同时进洞 h。
4. `php n` 是全部鸽子子句与全部洞子句的列表。子句总数是 (n+1) + C(n+1,2)·n。n = 8 时是 9 + 36·8 = 297。

`php_unsat` 机检了 `php n` 不可满足：任取一个赋值，若两只鸽子进同一洞则违反洞子句，若某只鸽子一个洞都没进则违反鸽子子句，两者必居其一。

### 2.5 限制

`PvsNP/ResolutionRestriction.lean` 定义偏赋值 `Partial := ℕ → Option Bool`，以及 `restrictClause ρ c`：把每个文字按 `ρ` 求值，赋成假则删掉该文字，赋成真则整条子句记为真（在 CNF 里直接丢弃），未赋值则保留。`restrictCNF ρ φ` 对每条子句做同样处理，再滤掉被满足的子句。机检的接口是 `mem_restrictCNF`：`c ∈ restrictCNF ρ φ` 当且仅当存在原句 `c₀ ∈ φ`，`c₀` 没被 `ρ` 满足，且 `c = restrictClause ρ c₀`。

这套口径有一个重要后果：限制只会删字面量，不会加字面量。因此「限制后宽度」永远不超过「原宽度」，差值恰好是被赋值的文字数（可能更少，因为重复文字会一起消失）。第 4.5 节的算术就是从这里来的。

### 2.6 口径表

| 概念 | 形式化名字 | 文件 |
|---|---|---|
| 子句与 CNF | `Clause` `CNF` | ProofAnalysis |
| 反驳 | `IsRefutation π φ` | ProofAnalysis |
| 宽度 | `proofWidth` `stepWidth` | PHPLower |
| 规模 | `proofSize` | ProofAnalysis |
| 限制 | `restrictClause` `restrictCNF` | ResolutionRestriction |
| 鸽巢公式 | `php n` `pigeonClause` `holeClause` | PHP |
| 宽度型反驳 | `IsRefutationW` `proofWidthW` | RestrictRefutation |
| 三值权重 | `wt3 a b c g` | HakenWidthTransfer |

口径只有这一套。后面若出现「宽」「规模」「限制」，都指表里的定义。

### 2.7 两种反驳口径

仓库里有两套并行的反驳定义，本节都用得到，必须分清。

| 口径 | 类型 | 定义位置 | 本节用在哪 |
|---|---|---|---|
| 列表式 | `ResProof := List ResStep` | ProofAnalysis | 第 3.4、3.6、3.8 节 |
| 宽度型 | `List WStep` 加 `IsRefutationW` | RestrictRefutation | 第 3.5、3.7 节 |

列表式的每一步带左右父句与结论句，`Legal` 检查枢轴条件，`ValidFrom` 检查父句来源。宽度型的 `WStep` 把「从可用子句集里取两条做消去」写成更粗的步，`proofWidthW` 数的是步内出现的子句宽度。两者不互相翻译，但结论形状一致：都是「某族反驳的宽度至少 k」。第 3.5 节的 `struct_width_ge_k` 用宽度型，第 3.4 节的 `php_refutation_width_ge_n` 用列表式。引用时不要把 `proofWidth` 与 `proofWidthW` 混写。

### 2.8 为什么证明是列表而不是 DAG

列表式定义把证明当成步骤序列，不记录子句复用。一个 DAG 证明里被多次引用的中间子句，在列表里要重复写多次。于是 `proofSize` 是「写出来的总字面量数」，不是「DAG 的节点数」。这带来两个后果。第一，列表式的规模下界比 DAG 规模下界更强，因为列表是 DAG 的一种展开。第二，文献里的 dag-like size-width 权衡不能直接套过来，`SizeWidthTradeoff` 只对 tree-like 成立，对列表式是严格加强。第 3.8.1 节与第 4.6 节都会回到这一点。

## 3 已机检结果

本节按主题分块。每块先讲结论，再给定理名与文件，最后给读数。第 3.9 节把全部结论压成一张表。

### 3.1 PARITY 的 DNF 下界与紧性

**结论。** 任何在 n 位布尔立方体上逐点等于 PARITY 的 DNF，字面量总数至少 2^(n-1)。这个界是紧的：显式构造的 DNF 恰有 2^(n-1) 个项，每项 n 个字面量，规模为 n·2^(n-1)。

**定理。**
1. `parity_dnf_lower_bound`，文件 `PvsNP/ParityDnf.lean`，无未证假设，不用 `native_decide`。签名是：若 `0 < n` 且 `dnfEval x D = true ↔ psum x = 1` 对所有 x 成立，则 `2^(n-1) ≤ size D`。
2. `parity_term_lower`，文件 `PvsNP/ParityDnfLower.lean`，无未证假设，不用 `native_decide`。给出项数下界。
3. `parity_term_lower_attained` 与 `parity_size_lower_attained`，文件 `PvsNP/ParityDnfTight.lean`，无未证假设，不用 `native_decide`。前者说 `(parityDNF n).length = 2^(n-1)`，后者说 `size (parityDNF n) = n·2^(n-1)`，于是下界被等号达到。

**证明骨架。** 四步。第一，DNF 里不能有空项，否则 DNF 恒真，与 PARITY 在偶点取假矛盾。第二，字面量总数不小于项数。第三，奇点集合有 2^(n-1) 个元素，用显式单射把 n-1 位串送到奇点。第四，每个奇点被某个项接受，且项被奇点唯一确定，于是奇点集合单射进项集合。四步合成 `2^(n-1) ≤ 项数 ≤ 字面量总数`。

**读数。** `ParityDnf.lean` 末尾用 `#eval` 列出 n = 3 的穷举：256 个 minterm 子集中能算 PARITY 的，最小字面量总数是 12，即 3·4。这不是定理，是读数，但和 `parity_size_lower_attained` 的公式 3·2^2 = 12 对得上。

**这条为什么值得单列。** 它把「下界」与「构造」放在同一台机器上闭合。很多下界证明只给不等式，读者无法判断界是否紧；这里 `parityDNF n` 的项数与规模都被精确算出，下界与上界在同一条定理链上相遇。第 3.2 节的 CNF 版同理。两条合起来说明：PARITY 的 DNF 与 CNF 表示复杂度都是 2^(n-1) 量级，这不是方法松弛，而是真实值。

### 3.2 PARITY 的 CNF 对偶下界

**结论。** 任何在 n 位立方体上逐点等于 PARITY 的 CNF，子句数至少 2^(n-1)，字面量总数也至少 2^(n-1)。这个界同样紧：显式构造 `parityCNF` 恰有 2^(n-1) 条子句。

**定理。**
1. `parity_clause_lower`，文件 `PvsNP/ParityCnfLower.lean`，无未证假设，不用 `native_decide`。若 CNF 逐点等于 PARITY 且 `0 < n`，则子句数 `φ.length ≥ 2^(n-1)`。
2. `parity_size_lower`，同文件，无未证假设，不用 `native_decide`。同上条件下 `cnfSize φ ≥ 2^(n-1)`。
3. `parityCNF_length` 与 `parity_cnf_sharp`，同文件，无未证假设，不用 `native_decide`。前者给构造的精确子句数，后者把下界补成等号。

**证明骨架。** 和 DNF 对偶。若一条子句漏掉某个变元，它的证伪集是一个维数至少 1 的子立方体；PARITY 在任何维数至少 1 的子立方体上真假各半，所以这条子句不可能只证伪偶点。于是每条子句必须固定全部 n 个变元，只排除一个赋值。偶点有 2^(n-1) 个，每个偶点必须被某条子句排除，于是偶点单射进子句集合。

**诚实点。** 文件头写明「不用 native_decide」，全文只有一处出现这个词，还是在注释里。实际证明只用 `decide` 与内核归约。

### 3.3 有界扇入无 MOD 门片段内没有 PARITY

**结论。** 设域 F 的特征不等于 2。若电路 C 良形、没有真 MOD 门（只有 AND、OR、NOT 与恒真常数），深度为 d，且在 {0,1}^n 上算出 PARITY，则 `n ≤ 2^d`。因此当 `2^d < n` 时这样的电路不存在。

**定理。**
1. `acc0_no_parity_of_depth`，文件 `PvsNP/ACC0NoParity.lean`，结构前提为 `C.WellFormed`、`C.ModTrivial`、`(2 : F) ≠ 0`，不用 `native_decide`。
2. `no_acc0_parity`，同文件，结构前提同上，结论是不存在深度不超过 d 的这类电路。
3. `rat_no_acc0_parity`，同文件，把域取成有理数，特征前提自动消掉。
4. `no_acc0_parity_at_1025`，同文件，n = 1025、d = 10 的封闭数值实例，无剩余假设。

**证明骨架。** 两条界夹同一个对象。第一条，`ModTwoDegree.modTwo_degree_lower_bound`：在特征不等于 2 的域上，精确表示 n 位奇偶函数的多项式全次数至少 n。第二条，`ACC0Algebraize.degree_le_of_depth`：良形且无真 MOD 门的电路，其输出多项式全次数不超过 2^depth。两条合起来就是 `n ≤ 2^depth`。

**诚实范围。** 这不是「PARITY 不属于 AC⁰」。`ModTrivial` 明确排除了 MOD_2 门；只要有 MOD_2 门，PARITY 一个门就够。真正的 AC⁰ 下界针对无界扇入，本仓库没有形式化。定理的内容更接近「有界扇入的电路读不到所有输入」，因为扇入不超过 2、深度为 d 的电路最多读 2^d 个输入。这一点在文件头第 2 条写得很清楚。

**多项式方法的三个边界。** 第一，域的特征不能是 2。`ZMod 2` 上奇偶函数的多项式次数论证退化成 0，定理无法陈述。第二，次数下界 n 与电路次数上界 2^d 夹的是同一个多项式对象，这要求电路输出能被一个多项式精确表示，而 `ModTrivial` 正好保证这一点。第三，结论 `n ≤ 2^d` 是「深度必须随 log n 增长」，不是「深度必须无限增长」。若扇入无界，一个 AND 门的次数就是 n，PARITY 的 n 次需求落进界内，方法立刻失效。这三条边界决定了本定理只能算 AC⁰ 的一个片段，不能冒充完整下界。

### 3.4 PHP 的宽度下界

**结论。** `php n` 的任意 Resolution 反驳，宽度至少 n；等价地，若所有步宽都小于 n，则该证明不可能是 `php n` 的反驳。

**定理。**
1. `refutation_uses_pigeon`，文件 `PvsNP/PHPLower.lean`，无未证假设，不用 `native_decide`。对每个 p < n+1，任意反驳都必有某一步以 `pigeonClause n p` 为父句。这比「用上一条公理」强：反驳必须用上全部 n+1 条鸽子子句。
2. `php_refutation_width_ge_n`，同文件，无未证假设，不用 `native_decide`。结论 `n ≤ proofWidth π`。
3. `php_no_narrow_refutation`，同文件，无未证假设，不用 `native_decide`。结论：全步宽小于 n 的证明不是反驳。
4. `php_proofSize_ge_n`，同文件，无未证假设，不用 `native_decide`。结论 `n ≤ proofSize π`，这是线性规模界，不是指数界。

**证明骨架。** 反证。假设某条鸽子子句从未被当父句。把那只鸽子从鸽群里去掉，剩下 n 只鸽子可以单射进 n 个洞（显式映射 `skipMap`），对应赋值满足 `php n` 的除该鸽子子句以外的全部子句。再用「带洞可靠性」`validFrom_sound_except`：若一个赋值满足除某条从未被使用的公理以外的全部公理，则它满足整条推导的所有结论。于是空句被满足，矛盾。既然每条鸽子子句都必须被使用，而鸽子子句宽度恰为 n，反驳宽度就至少 n。

**非空真检查。** `php 1` 的显式反驳 `phpOneProof` 宽度为 2，`php_one_width_bound` 机检了 `1 ≤ 2`。n = 1 处界不紧，差 1，文件如实记账。`phpOne_uses_pigeon_witness` 给出主定理在这个实例上的见证。

**边界。** 文件 §7 明说：`PvsNP.PHP.HakenLowerBound` 是 2^(n/20) ≤ proofSize 的指数下界，本文件没有证；从宽度到规模的桥也没有。`php_proofSize_ge_n` 只是线性，不能冒充指数。

**跳过映射的细节。** 证明里用的赋值不是随便造的。`skipMap n pstar` 把 n 只鸽子送到 n 个洞：编号小于 pstar 的鸽子去同号洞，编号大于 pstar 的鸽子去减一的洞。`skipMap_inj` 机检了它是单射，`skipMap_lt` 机检了洞号合法。对应赋值 `skipAssign n pstar` 在每只留下的鸽子上取它映射到的洞为真、其余洞为假，于是洞子句全满足；被跳过的那只鸽子的鸽子子句因为全假而唯一不被满足。可靠性引理 `validFrom_sound_except` 的关键设计是「不显式构造用到的公理列表」，只追踪某条公理有没有被当过父句。这样避免了一个常见的形式化陷阱：定义「用到的公理集」需要遍历整条推导并处理重复，容易写出循环论证。`refutation_uses_pigeon` 直接对这个追踪做归纳，得到「每条鸽子子句都必须被使用」。

### 3.5 结构限制：把 `php k` 逐字嵌回残余

**结论。** 存在一族结构限制：挑 k+1 只鸽子、k 个洞，把其余鸽子全部钉死。限制后的残余公式逐字包含 `php k` 的每一条公理，而且不产生空句。于是残余公式的任何反驳宽度至少 k。

**定理。**
1. `php_k_embeds_structural`，文件 `PvsNP/HakenStructRestrict.lean`，无未证假设，不用 `native_decide`。对 `2 ≤ k ≤ n`，存在显式集合 P、H 满足 `StructData n k P H`，且 `∀ c ∈ php k, c ∈ restrictCNF (ρS k) (php n)`。
2. `php_k_embeds`，同文件，无未证假设，不用 `native_decide`。这是上一条的逐条嵌入版本。
3. `struct_width_ge_k`，文件 `PvsNP/HakenStructWidth.lean`，无未证假设，不用 `native_decide`。若 `1 ≤ k ≤ n` 且 σ 是残余公式的宽度型反驳，则 `k ≤ proofWidthW σ`。

**证明骨架。** 结构限制的做法是：编号不超过 k 的鸽子保留全部 k 个洞的选择；编号大于 k 的鸽子被钉到互不相同的洞上。这样每只多余鸽子贡献一条真子句和若干条假子句，假子句在限制中被丢弃，真子句也丢弃，不产生空句。留下的鸽子子句宽度恰为 k，洞子句全是负文字。HakenStructWidth 先证一个通用引理：若 CNF 的每条子句要么全负、要么宽度至少 k，且没有空句，则它的任何反驳宽度至少 k。残余公式正好满足这个形状（`residual_allNeg_or_wide`）。

**读数。** n = 8、k = 4：原公式 297 条子句，残余 45 条。残余里空句 0 条，宽度恰为 4 的子句 5 条（鸽子 0 到 4），全负子句 40 条，全正子句 5 条。5 条鸽子子句逐条宽度都是 4，所以下界 k = 4 被取到，是紧的。

**这一块的地位。** 它只说明「残余里有一个小的 PHP」，不说明「原公式的反驳规模大」。要把残余的宽度下界搬回原公式，需要宽度转移，下一小节。

### 3.6 结构计数与宽度转移

**结论一（计数）。** 结构限制族的大小是 C(n+1,k+1)·C(n,k)。对一条宽度不超过 w 的子句，能让它限制后仍宽至少 W 的限制，其数量至多 C(n,k)·C(n-1,k-1)。因此若 `3·|π|·C(n,k)·C(n-1,k-1) < C(n+1,k+1)·C(n,k)`，就存在一条限制把 π 的每条子句都压到宽度小于 W。

**结论二（转移）。** 给定三元权重与两条坏事件界 B1、B2，若 `3·|π|·(B1+B2)` 小于总权重，则存在一个三值赋值 g，使每条子句被赋值至少一半，且限制后的宽度小于 r。于是原证明宽度小于 2r。

**定理。**
1. `family_card`，文件 `PvsNP/HakenStructCount.lean`，无未证假设，不用 `native_decide`。等式为 `(family n k).card = (n+1).choose (k+1) * n.choose k`。
2. `exists_narrow`，同文件，显式数值前提 `hsize : 3·π.length·(n.choose k * (n-1).choose (k-1)) < (family n k).card`，不用 `native_decide`。结论：存在 PH 使所有子句限制后宽度小于 W。
3. `exists_width_drop`，同文件，显式数值前提，不用 `native_decide`。取 W = w，得到严格宽度下降。
4. `width_transfer`，文件 `PvsNP/HakenWidthTransfer.lean`，显式重量界前提 `hB1`、`hB2` 与大小前提 `hsize`，不用 `native_decide`。结论：存在三值赋值 g，使 `2·assignedOn ≤ clauseWidth` 且限制后宽度小于 r。
5. `width_transfer_proofWidth`，同文件，同样的显式前提，不用 `native_decide`。结论：`proofWidth π < 2r`。

**读数。** n = 8、k = 4：族大小 8820，单句坏集上界 2450，3 倍是 7350，整数商 1。也就是说这条 union bound 在 n = 8 只允许 `|π| ≤ 1` 的反驳，而任何 `php 8` 的反驳至少 3 步。n = 12、k = 6 同样：族 1,585,584，坏集 426,888，三倍 1,280,664，商仍是 1。这就是第 4.4 节死路四的数字来源。

宽度转移的 n = 8 读数更直接：`v = 81`，`w ≤ 8`，`r = 4`，取 `a = 33`、`b = c = 1`，则 `B1 = 1792·35^76`，`B2 = 83014470·35^77`。`numbers_n8_vacuous` 机检了 `35^81 ≤ 3·3·(B1+B2)`，即连 `|π| = 3` 都已违反大小前提。任何 `php 8` 的反驳至少 3 步，所以这组参数下转移定理的前提不可满足，是空前提。`numbers_n8_det_blocks` 进一步机检 `7 < 2·4` 与 `¬(8 < 2·4)`：宽 8 的子句正好卡在 `w = 2r` 的边界上，确定性部分也过不去。

**三倍因子从哪来。** `clausesOf π` 的长度至多 3|π|，因为每一步贡献左句、右句、结论句三条，重复不合并。union bound 用 `3|π|` 乘单句坏集上界，所以所有阈值里都出现 3。这不是宽松的估计，而是列表式口径的硬性代价。若改用 DAG 口径，这个因子会变小，但 DAG 的形式化本身没有做，不能在这里假设。

**union bound 的完整形式。** 设坏集族为 `badSet n k c W`，则坏限制总数不超过 `Σ_{c ∈ clausesOf π} |badSet n k c W|`，再由单句界得到 `≤ 3|π|·C(n,k)·C(n-1,k-1)`。若这个数小于族大小，就存在一条不在任何坏集里的限制。结论是「所有子句同时变窄」，不是逐条变窄。这一步的机检形式是 `card_biUnion_le'` 与 `exists_of_ssubset`，前者给并集上界，后者从真子集取出一个见证。

### 3.7 双极墙定理

**结论。** 在双极前提（洞侧不双真、鸽子侧不超过 n-k 个真）下，不可能把所有鸽子子句同时压到宽度小于 k。这不是计数不够，而是结构上互斥。

**定理。**
1. `no_joint_narrow`，文件 `PvsNP/HakenNoGo.lean`，无未证假设，不用 `native_decide`。它把两支合起来：W ≤ k 时不存在这样的限制；W > n 时存在。
2. `one_shot_wall`，同文件，无未证假设，不用 `native_decide`。即使给足洞侧前提，`allPigeonNarrow ρ n k` 仍然不可能。
3. `refutation_width_ge_k`，同文件，结构前提 `NoHoleDoubleTrue`、`NoPigeonOver`，不用 `native_decide`。结论：任何宽度型反驳的宽度至少 k。
4. `no_narrow_bipolar_refutation`，文件 `PvsNP/HakenWidthUpgrade.lean`，结构前提同上，不用 `native_decide`。这是升级到双极口径后的同一堵墙。

**证明骨架。** 鸽子子句有 k 个未定字面量时才可能窄于 k+1；但每只被钉死的鸽子至多贡献 1 个已赋值坐标，而 `NoPigeonOver ρ n (n-k)` 限制真值的鸽子数。计数后得到 `hs.length ≤ n - #pinned`，与「所有鸽子句宽小于 k」冲突。n = 8、k = 5 的实例用 `ρ8b` 机检：鸽子 0 宽 7，鸽子 1 宽 5，空限制下宽度仍是 8，窄到 5 的鸽子个数为 0。

### 3.8 条件式 size 界

这是全节最容易被误读的部分。以下每一条都带前提，且前提不是装饰。

**3.8.1 宽度与规模权衡的条件式版本。** 文件 `PvsNP/SizeWidthConditional.lean`。假设 `SizeWidthTradeoff`：若 π 是 φ 的反驳，则 `2^(proofWidth π - axiomWidth φ) ≤ proofSize π`。在这个假设下：

1. `size_lower_of_excess`：若 `axiomWidth φ + k ≤ proofWidth π`，则 `2^k ≤ proofSize π`。条件式，假设为 `SizeWidthTradeoff`，不用 `native_decide`。
2. `php_size_lower_conditional`：PHP 实例，条件式，不用 `native_decide`。
3. `php_proven_width_gives_constant`：把已证的 `n ≤ proofWidth π` 代进去，只能读出常数 1。条件式，不用 `native_decide`。

**为什么这条路线在 PHP 上是死的。** 需要正的宽度超出量，即 `proofWidth ≥ n + Omega(n)`，才能得到 2^Omega(n)。而已知 `php n` 有宽度 O(n) 的反驳，超出量是 0。文件头还注明：`SizeWidthTradeoff` 对一般 dag-like resolution 是严格加强，文献只证了平方松弛版；本仓库的证明是列表式 dag-like，所以这个假设不能悄悄当成文献定理用。

**3.8.2 Haken 链的条件式 size 下界。** 文件 `PvsNP/HakenWidthWFix.lean`、`HakenSpaceV4.lean`、`HakenStandardize.lean`、`HakenAssembly.lean`、`HakenIterate.lean`。

1. `php_size_lower_noDrop`，HakenWidthWFix 第 295 行。前提六个：`href`、`hB`（B = 2^(n-1)）、`hcard`、`hpos`、`hno`、`hnotbad`。结论 `2^(n/4) ≤ proofSize π`。条件式，不用 `native_decide`。
2. `php_size_lower_noDrop_final`，HakenSpaceV4 第 491 行。前提：`href`、`hvars`、`hwidth`、`hnotbad`。结论同上。名字带 final，最容易误读；`hB` 只是由 `hB_of_clauses` 从 `hvars` 与 `hwidth` 内部供给，前提没有消失。条件式，不用 `native_decide`。
3. `php_size_lower_noDrop_noWeakening`，HakenStandardize 第 386 行。前提：`href`、`NoWeakening π`、`hwidth`、`hnotbad`。文件自注：无 weakening 时 `hvars` 自动，`hwidth` 仍需。条件式，不用 `native_decide`。
4. `size_lower_of_injective_family`，HakenAssembly 第 216 行。它消掉了 `hwidth`，但换成三个单射钉前提 `hpin`、`hinj`、`hk`。条件式，不用 `native_decide`。
5. `php_size_lower_conditional`，HakenIterate 第 296 行。前提：`href`、`hdrop`、`hB`、`hwidth`。文件头自注「没有无条件 2^Omega(n)」。条件式，不用 `native_decide`。

**前提是真的多余前提。** 两条负结果支撑这一点。`exists_refutation_hB_fails`（HakenStandardize 第 377 行）机检：对任意 `php n` 的反驳，存在另一条反驳使 `hB` 失败（通过 `padStep` 加宽句）。所以 `hB` 不能对所有反驳成立。`php_wrapper_hwidth_false`（HakenOldWrapperFalse 第 170 行）机检：旧口径的 `hwidth` 断言为假，`n8_not_le` 给显式反例。这两条都是否定性结果，不是纸面声明。

**条件式 size 定理的前提账。** 下表把五条主定理的前提逐条列出。引用时少写一条，整条定理就不成立。

| 定理 | 前提 | 结论 |
|---|---|---|
| `php_size_lower_noDrop` | `href`、`hB`、`hcard`、`hpos`、`hno`、`hnotbad` | `2^(n/4) ≤ proofSize` |
| `php_size_lower_noDrop_final` | `href`、`hvars`、`hwidth`、`hnotbad` | `2^(n/4) ≤ proofSize` |
| `php_size_lower_noDrop_noWeakening` | `href`、`NoWeakening`、`hwidth`、`hnotbad` | `2^(n/4) ≤ proofSize` |
| `size_lower_of_injective_family` | `hpin`、`hinj`、`hk`、`href`、`hW`、`hdrop`、`hB`、`hcard`、`hpos` | `2^t ≤ proofSize` |
| `php_size_lower_conditional` | `href`、`hdrop`、`hB`、`hwidth` | `2^(n/4) ≤ proofSize` |

五个前提里，`hnotbad` 是最容易被漏掉的。它不是数值界，而是「不存在一条坏限制」的存在性否定。文件里通常写成 `¬ BadBound n ρ₀ W π ρ` 或类似形状。它的作用是让 union bound 的补集非空。没有它，计数只能给出「坏限制不多」，不能给出「存在好限制」。

**但这五条前提合起来是不可满足的**，见 3.8.4。上表应读作「在互相矛盾的前提下，结论为空真」，而不是「只要前提成立就有下界」。

**hB 为什么不能自动成立。** `hB` 要求每条子句的宽存留集大小不超过 B。反驳可以故意加入一条很宽的子句（`padStep`），使某个宽存留集超过 B。所以 `hB` 不是证明的固有性质，而是对证明形状的限制。`exists_refutation_hB_fails` 机检了这一点。任何声称「所有反驳都满足 hB」的定理都是错的，`php_wrapper_hwidth_false` 也机检了旧包装的同类错误。

**3.8.3 目标本身没有证。** `HakenMeasure.lean` 定义 `HakenMain : Prop := ∀ n π, IsRefutation π (php n) → 2^(n/20) ≤ proofSize π`。这是 `def`，不是 `theorem`。`hakenMain_iff_php` 只是 `Iff.rfl`，没有给出证明。真缺口是未证，不是「假装证了」。

**3.8.4 空真检查（2026-12-06 追加，结论反转）。** `HakenVacuity.lean` 早先三条只覆盖 n = 2 路线。`PvsNP/HakenConditionalSize.lean` 直接检查 3.8.2 的 `hnotbad`：`conditional_hypotheses_inconsistent` 与 `no_nonvacuous_witness` 机检证明，只要 `hvars` 与 `n ≥ 2`，全赋值限制 `fullIdx` 必是「非坏限制」（μ 从 n+1 掉到 0，每条子句宽 0 < n-1），于是 `BadBound` 恒真、`hnotbad` 恒假。

因此 `php_size_lower_noDrop_final`、`php_size_lower_conditional` 及其同族定理是**空真**，不是「条件式但前提可满足」。它们不能当作 PHP 的 size 下界使用，论文引用时必须写「空真」，不能写「条件式」。

根因不是常数，是定义：`BadBound` 的「好」只要求 μ 严格降，没有要求「只降 1 且残余仍含 `php k` 结构」。全赋值一步把 μ 打到 0，正好绕过 Haken 归纳。修复要重定义「好限制」并同步重做坏集计数，那等于重写整条链。

结构版 `struct_size_lower_conditional` 不空真（`n = 8, k = 1` 有具体见证，宽度 2 紧贴 k = 1），但它把宽度-规模权衡当显式前提；而 `residual_axiomWidth_eq` 机检结构残余公理宽度恰为 k，纯结构下界能给的指数 `proofWidthW σ − k` 可以是 0。

### 3.9 已机检结论总表

条件列说明：无 = 无未证假设；结构 = 结构谓词前提；数值 = 显式数值前提；未证 = 未证文献假设或残余坏集前提。`native_decide` 列：无 = 无直接使用；间接 = 经 import 依赖 HakenTailBound；有 = 本文件直接使用。

| 编号 | 定理（文件） | 条件 | native_decide |
|---|---|---|---|
| A1 | `parity_dnf_lower_bound`（ParityDnf） | 无 | 无 |
| A2 | `parity_term_lower`（ParityDnfLower） | 无 | 无 |
| A3 | `parity_term_lower_attained`（ParityDnfTight） | 无 | 无 |
| A4 | `parity_size_lower_attained`（ParityDnfTight） | 无 | 无 |
| A5 | `parity_clause_lower`（ParityCnfLower） | 无 | 无 |
| A6 | `parity_size_lower`（ParityCnfLower） | 无 | 无 |
| A7 | `parityCNF_length` 与 `parity_cnf_sharp`（ParityCnfLower） | 无 | 无 |
| A8 | `acc0_no_parity_of_depth`（ACC0NoParity） | 结构 | 无 |
| A9 | `no_acc0_parity`（ACC0NoParity） | 结构 | 无 |
| A10 | `rat_no_acc0_parity`（ACC0NoParity） | 结构 | 无 |
| A11 | `no_acc0_parity_at_1025`（ACC0NoParity） | 无 | 无 |
| A12 | `refutation_uses_pigeon`（PHPLower） | 无 | 无 |
| A13 | `php_refutation_width_ge_n`（PHPLower） | 无 | 无 |
| A14 | `php_no_narrow_refutation`（PHPLower） | 无 | 无 |
| A15 | `php_proofSize_ge_n`（PHPLower） | 无 | 无 |
| A16 | `php_k_embeds_structural`（HakenStructRestrict） | 无 | 无 |
| A17 | `struct_width_ge_k`（HakenStructWidth） | 无 | 无 |
| A18 | `card_surv_gen`（HakenSurvival） | 无 | 无 |
| A19 | `family_card`（HakenStructCount） | 无 | 间接 |
| A20 | `exists_narrow`（HakenStructCount） | 数值 | 间接 |
| A21 | `exists_width_drop`（HakenStructCount） | 数值 | 间接 |
| A22 | `width_transfer`（HakenWidthTransfer） | 数值 | 间接 |
| A23 | `width_transfer_proofWidth`（HakenWidthTransfer） | 数值 | 间接 |
| A24 | `numbers_n8_vacuous`（HakenWidthTransfer） | 无 | 间接 |
| A25 | `numbers_n8_det_blocks`（HakenWidthTransfer） | 无 | 间接 |
| A26 | `no_joint_narrow`（HakenNoGo） | 结构 | 间接 |
| A27 | `one_shot_wall`（HakenNoGo） | 结构 | 间接 |
| A28 | `refutation_width_ge_k`（HakenNoGo） | 结构 | 间接 |
| A29 | `no_narrow_bipolar_refutation`（HakenWidthUpgrade） | 结构 | 无 |
| A30 | `card_good_ge`（HakenBipolarCount） | 无 | 间接 |
| A31 | `no_good_narrow_of_W_le_k`（HakenBipolarCount） | 无 | 间接 |
| A32 | `size_lower_of_excess`（SizeWidthConditional） | 未证 | 无 |
| A33 | `php_size_lower_conditional`（SizeWidthConditional） | 未证 | 无 |
| A34 | `php_proven_width_gives_constant`（SizeWidthConditional） | 未证 | 无 |
| A35 | `php_size_lower_noDrop`（HakenWidthWFix） | 未证 | 无 |
| A36 | `php_size_lower_noDrop_final`（HakenSpaceV4） | 未证 | 无 |
| A37 | `php_size_lower_noDrop_noWeakening`（HakenStandardize） | 未证 | 无 |
| A38 | `size_lower_of_injective_family`（HakenAssembly） | 未证 | 无 |
| A39 | `exists_all_narrow_tail`（HakenTailBound） | 数值 | 有 |
| A40 | `php_wrapper_hwidth_false`（HakenOldWrapperFalse） | 无 | 无 |
| A41 | `exists_refutation_hB_fails`（HakenStandardize） | 无 | 无 |
| A42 | `no_family_n2_false`（HakenVacuity） | 无 | 无 |

表中 42 条都是 Lean 里实际存在的定理，零 `sorry`、零 `admit`、零新增 `axiom`。A39 是唯一直接使用 `native_decide` 的一条，三处分别在第 186、216、220 行；标「间接」的条目是因为传递 import 了 HakenTailBound，审计时按依赖闭包记账。A29 的依赖闭包里没有 HakenTailBound，所以仍是「无」。

条件列里的「无」指没有未证假设，不表示定理没有前提。所有关于反驳的定理都带 `href : IsRefutation π φ` 这类对象前提，那是定理的论域，不是额外假设。真正的条件式只有「未证」与「数值」两类；「结构」是谓词前提，例如电路良形或双极限制。

## 4 未解决缺口

这一节写四条死路，每条带机检定理和数字。所谓死路，不是「还没试」，而是已经试过并且用 Lean 证明此路不通。

### 4.1 死路一：单发窄化与残余要求互斥

**想做的事。** 从 `|π| < 2^(n/8)` 出发，找一条限制同时满足两件事：(a) 把 π 的所有子句压到宽度小于 n/4；(b) 留下至少 n/4 个洞与 n/4+1 只鸽子，使残余含 `php_(n/4)`。若成功，接 HakenAssembly 的宽度下界就得到矛盾。

**机检结论。** 做不到，而且不是阈值差一点，是 (a) 与 (b) 互斥。

**定理。** `no_joint_of_refutation_assembly`，文件 `PvsNP/HakenOneShotJoint.lean`，无未证假设，不用 `native_decide`。它把 (a) 与 (b) 的合取直接否定。

**数字。** 在 `W = n/4` 处，(a) 的计数阈值是 `3·|π|·C(n,n/4) < 3^(n/4)`，等价于 `|π| < 3^(n/4) / (3·C(n,n/4))`。这个上界在 n = 4 是 1/4，n = 8 是 3/28，n = 12 是 9/220，n = 16 是 27/1820。全部小于 1。而目标假设 `|π| < 2^(n/8)` 在 n = 16 已允许 4 步，在 n = 64 允许 256 步，远多于此。所以 (a) 根本推不出来。文件用 `decide` 机检了 n = 8、12、16 三个反例（`eighth_insufficient_n8`、`eighth_insufficient_n12`、`eighth_insufficient_n16`），并给出 n = 8 处「反驳至少 3 步」与阈值直接冲突的定理 `W4_hypothesis_impossible_n8`。

另一支更根本。(b) 的计数其实是长度账：`hs.length + #occupied = n`（`hs_length_add_occupied`），`ps.length + #pinned = n+1`（`ps_length_add_pinned`），单射钉给出 `#pinned ≤ #occupied`（`card_pinned_le_card_occupied`），于是 `hs.length ≤ n - #pinned`。在 n = 4k 时 `n/4 ≤ hs.length` 推出 `#pinned ≤ n - n/4`，再推出 `n/4+1 ≤ ps.length`（`joint_ps_of_hs`）。账本身是对的，问题是 (a) 要求每条子句都窄，包括那条宽度恰为 n 的鸽子公理。`refutation_uses_pigeon` 已经证明每条鸽子公理都被用到，所以宽度 n 的鸽子句必在 `clausesOf π` 里。它要窄到 n/4，需要赋掉至少 3n/4 个坐标，与 (b) 的「至多 n/4 个钉子」冲突。

### 4.2 死路二：均匀三值计数

**想做的事。** 在所有三值赋值上均匀计数，证明好限制的比例足够大，再做 union bound。

**机检结论。** 好限制的比例是双指数小，union bound 必然失败。

**定理。** `card_good_ge`，文件 `PvsNP/HakenBipolarCount.lean`，无未证假设，间接依赖 `native_decide`。它给出好限制数量的下界：至少 `(3·C(n,k))^(n+1)` 个，而全空间是 `3^v`，`v = (n+1)^2`。比例约为 `(C(n,k) / 3^n)^(n+1)`。

**数字。** 取 k 约等于 n/2，`C(n,n/2)` 约等于 `2^n / sqrt(n)`，比例约为 `(2 / (3·sqrt(n)))^(n+1)`。这是双指数小。n = 8 时 `C(8,4) = 70`，`3^8 = 6561`，单层比例约 0.0107，九层就是 10^(-18) 量级。要覆盖所有坏事件，union bound 需要的限制数远超族大小。

**补一条结构墙。** `no_good_narrow_of_W_le_k`，同文件，无未证假设，间接依赖 `native_decide`。若 W ≤ k，好限制根本不存在：鸽子公理在每条留下 k 个洞的限制下仍有 k 个字面量，宽度不可能小于 k。这条说明均匀计数不只是数值不够，阈值本身就被结构卡死。

### 4.3 死路三：偏置乘积测度

**想做的事。** 把均匀三值测度换成偏置乘积测度，给「赋值」更高权重，让窄化事件变常见，再用 union bound。

**机检结论。** 权重一加大，四条坏事件的概率立刻失控；不加大，窄化事件太稀有。

**定理与读数。** `HakenBiasedSanity.lean`，无未证假设，不用 `native_decide`。取 m = 4n+1，总权重 `(m+2)^v`，其中 v = (n+1)^2。n = 8 时 m = 33，v = 81，`#eval` 读数如下：

| 事件 | 权重比 | 含义 |
|---|---|---|
| e1 | 0.0085 | 所有坐标都不赋 none（noDrop） |
| e2 | 0.6245 | 某个 n 坐标块全未定 |
| e3 | 0.99997 | 宽事件（至少 W = 4 个未定） |
| e4 | 0.99999998 | 每鸽上限（至少 K = 2 个未定；0.99988 是 n=4 的值） |

四个数放在一起看：宽事件几乎必然，每鸽上限也几乎必然，某句全未定有六成，只有 noDrop 稀有（0.85%）。要让「窄化」变常见，必须加大赋值权重；但一加大，e3 与 e4 仍然接近 1，而 noDrop 会更稀有。两端不能同时满足。n = 4 的读数同样方向：e1 = 0.062，e2 = 0.641，e3 = 0.996，e4 = 0.9999。

**这一支的定位。** 它只给读数与闭式，不给主定理。文件头明说没有完整 Haken size 下界。`HakenTailBound` 把 `C(w,W)` 换成二项尾界，把阈值从衰减翻成 `3·|π|·19^W < 20^W`，约 `|π| < 2^(0.037n)/3`，仍是 2 的小指数，离 2^(n/8) 差得远。

### 4.4 死路四：结构族 union bound

**想做的事。** 不逐坐标计数，直接对结构限制族（挑 k+1 只鸽子、k 个洞）做 union bound，一步把宽度压下去。

**机检结论。** 阈值只有 1 左右，只能排除 0 步或 1 步的反驳。

**定理。** `exists_narrow` 与 `exists_width_drop`，文件 `PvsNP/HakenStructCount.lean`，显式数值前提，间接依赖 `native_decide`。结论本身是真的，但前提在 n = 8 不可满足。

**数字。** 族大小 `C(n+1,k+1)·C(n,k)`。n = 8、k = 4：`C(9,5)·C(8,4) = 126·70 = 8820`；单句坏集 `C(8,4)·C(7,3) = 70·35 = 2450`；阈值 `8820 / (3·2450) = 1.2`。n = 12、k = 6：`1716·924 = 1,585,584`；`924·462 = 426,888`；阈值 1.238。一般式是 `(n+1)n / (3(k+1)k)`，在 k 约等于 n/2 时约 4/3。

**为什么上不去。** 若 W ≤ k，存活下来的鸽子公理宽度仍是 k，坏集至少 `C(n,k)^2`，占全族 `(k+1)/(n+1)`，于是任何统一次矩界都给不出小于 1 的阈值。文件 §5 的诚实障碍段把这笔账写死了：本文件只能取 W = w ≥ n > k，而这时阈值又回到 1 附近。取 W 大，窄化不了；取 W 小，坏集太大。两头堵死。

### 4.5 共同根因：1 比 1 的账，缺口正好是 2

四条死路看起来不同，根因是同一条算术。宽度数的是存活字面量。限制一个坐标，就删掉一个文字。要把宽 w 压到 r，需要未定字面量少于 r；而宽度转移的条件是每条子句至多一半被赋值，即未定至少 w/2。合起来要求 `r > w/2`。取 r 略大于 w/2，转移结论是 `w < 2r`，而已有下界是 `n ≤ w`。两者比较得到 `n < 2r`，即 `r > n/2`。这完全可以满足，不产生矛盾。

换句话说，这条桥在 `php n` 上最多只能省一个常数因子 2，而宽度的缺口正好也是 2。`numbers_n8_det_blocks` 就是这条边界的机检读数：`7 < 2·4` 真，`8 < 2·4` 假。宽 8 的子句正好等于 2r，卡死。

还有一层：`numbers_n8_vacuous` 证明 n = 8 的偏置参数下，连转移定理的前提都不可满足。也就是说，不只是结论弱，前提本身就空。第 3.6 节的 B1、B2 数字已经把这条写出来了：`B2` 摊到 `3·|π|` 上，`|π| = 3` 就超过总权重。

### 4.6 还差的三层，以及不能说的话

**缺口一：正的宽度超出量。** 已证的宽度下界是 `n ≤ proofWidth`，公理宽度也是 n，超出量是 0。条件式 size 定理 `size_lower_of_excess` 需要 `axiomWidth + k ≤ proofWidth`，k 为正才能读出 2^k。PHP 上有宽度 O(n) 的窄反驳，所以 k 不可能随 n 增长。这一层不补，宽度到规模的桥就是死的。

**缺口二：真正的 Haken 证明里还有一层。** 文献证明不是「挑一条限制 + union bound + 宽度转移」这么直。它要么对证明做自缩减，要么按鸽子数递归，要么按子句大小分层计数。本仓库的四块零件对应的是最朴素的那条路线，缺的正是这层递归或分层结构。补上之前，这条线不该再派砖。

**缺口三：dag-like 与 tree-like 的差别。** `SizeWidthTradeoff` 是 tree-like 的线性形式；对一般 dag-like，文献只有平方松弛。本仓库的证明是列表式 dag-like，所以即使用文献定理，也不能直接套线性形式。这一条是假设层面的缺口，不是证明层面的。

**不能说的话。** 不能说「PHP 的 Resolution 指数下界已证」。不能说「Haken 已形式化」。不能说「宽度下界就是规模下界」。所有带 `size_lower` 的定理都必须连同 `hnotbad`、`hB`、`hwidth` 一起引用。`php_size_lower_noDrop_final` 这个名字里的 final 只表示「本文件最后一条」，不表示「最终解决」。

### 4.7 四条死路对照表

| 路线 | 阈值公式 | n = 8 的读数 | 机检定理 | 失败方式 |
|---|---|---|---|---|
| 单发窄化 | `3^(n/4)/(3·C(n,n/4))` | 3/28 < 1 | `no_joint_of_refutation_assembly` | (a) 与 (b) 互斥 |
| 均匀三值 | `(C(n,k)/3^n)^(n+1)` | 约 10^(-18) | `card_good_ge` | 好限制双指数小 |
| 偏置乘积 | `noDrop` 概率 0.0085 | 宽事件 0.99997 | `HakenBiasedSanity` 读数 | 加大权重则坏事件失控 |
| 结构族 | `(n+1)n/(3(k+1)k)` | 1.2 | `exists_narrow` | 只排除 0/1 步反驳 |

表的第四列不是「结论错了」，而是「结论对，但前提在目标参数下不成立」。这四条的机检形式都是真定理，失败发生在阈值与目标之间的数量级差。

### 4.8 还能往前走的三个方向，以及为什么现在不派砖

方向一，补自缩减层。文献证明里对反驳做自缩减，把一条长证明压成一条短证明，再递归。这一层需要先把「证明的语法」与「证明的语义」分开，并证明自缩减保持反驳性。本仓库没有这层的基础设施，硬上会写出大量空真接口。

方向二，按鸽子数递归。把 `php n` 的反驳按「用到多少只鸽子」分层，逐层计数。这需要一个新的组合量，并且要证明层与层之间的转移不损失指数。第 4.2 节的均匀计数显示，单层比例已经双指数小，递归必须换测度，不能沿用当前权重。

方向三，按子句大小分层。把宽子句与窄子句分开计数，宽子句用结构下界，窄子句用 union bound。第 4.4 节的死路说明，两层之间的阈值在 k 约等于 n/2 时相交，分层的收益正好被 4/3 与 1.2 的差距吃掉。要突破，需要证明某一层的坏集远小于当前界，而不是调常数。

三个方向都有同一个前提：先把「宽度转移」的结论从 `w < 2r` 加强到 `w ≤ r + c`，其中 c 是与 n 无关的常数。现在没有这条，任何分层都会被 2 倍的缺口挡住。这不是派一条子线能解决的，需要新的数学想法。在此之前，本节把这条线标成暂停，不再派砖。

### 4.9 还缺什么（2026-12-06 22:40 更新）：链已通，计数三死路，BW 逆方向仍缺

**链已通。**`PvsNP/HakenLayerBridge.lean` 把「每步 μ 恰降 1」从层内做到了全链。
`fullChain n t = ρS (n - t)`，`fullChain_mu` 给 `μ = n+1-t`，`fullChain_step` 给每步恰降 1，
`fullChain_embeds` 给第 `t = n-k` 层逐字嵌 `php k`，`fullChain_end` 给 `t = n` 时
`μ = 1` 且嵌 `php 0 = [[]]`。跨层一步 `layerDown k h0` 三件全中：`layerDown_drop`
（`μ (ρS k) = μ (layerDown k h0) + 1`）、`layerDown_mu`（`μ = k`）、
`layerDown_embeds`（`EmbedsPhp n (k-1) (layerDown k h0)`），加 `layerDown_sizeNonIncreasing`
（不增规模，无条件），由 `layerDown_is_level` 打包。层内族反而过不了层：
`unitRho_not_embeds_pred` 证明 `2 ≤ k`、`k < p`、`k ≤ n` 时
`¬ EmbedsPhp n (k-1) (unitRho k p h0)`，因为边界洞 `k-1` 仍是 `none`，鸽子句宽度卡在 `k`。
`n = 8` 全链 `μ = 9,8,...,1`，残余逐层是 `php k`，子句数
`297, 204, 133, 81, 45, 22, 9, 3, 1`（`#eval` 实跑读数）。
这条链只说明限制机器能一路走到 `php 0`，它不含宽度下界，因此不是 size 下界，
§4.6 的缺口一仍然存在。

**计数三死路。**三条都机检过，且都不是调常数能救的（`PvsNP/HakenBadCountGap.lean`）：
① 阈值 `W = k` 不可满足：`hB` 在鸽子公理上强迫 `B ≥ C(n,k)²`，`4·B·2^t ≤ |ι|` 化为
`4·2^t·(k+1) ≤ n+1`，`2 ≤ k ≤ n ≤ 4k`、`t ≥ 1` 时矛盾（`no_threshold_at_Wk`）；
`n = 8, k = 2` 的读数 `4·784·2 = 6272 > 2352 = |ι|`（`t1_fails_Wk_n8`）。
② 阈值 `W = k+1` 只回两半：`hB`（`hB_succ`）与 `hdrop`（`hdrop_fam`）成立，
第三项 `¬ BadBound` 等价于逐限制宽度 `≥ k+1`，即 Haken 的 G2（`badCountGapSucc_iff`），
计数给不出。③ 结构族不是「每层降 1」的族：`μ` 一步降 `n-k`，`2 ≤ n-k` 时
`badSet2 = univ`（`badSet2_univ_of_drop_ge_two`），`BadBound2` 恒假（`not_badBound2_fam`）；
`n = 8, k = 2` 时 `μ` 从 9 掉到 3，一步降 6。族大小与单句坏集的比值恒等式是
`n(n+1)·M = k(k+1)·|ι|`（`ratio_identity`）。

**BW 逆方向仍缺。**`PvsNP/HakenBWAssembly.lean` 四块零件合起来证的是「窄 ⇒ 小」
（`narrow_steps_le_of_distinct`：宽 `≤ w'`、结论句两两不同，步数 `≤ Σ_{i≤w'}C(2n,i)`），
反向「小 ⇒ 窄」（等价「宽 ⇒ 大」）没证。两条不等价，`no_free_converse` 与
`threshold_strict`（`n = 2` 时 `w = 0` 与 `w = 1` 的阈值分别是 1 和 5）把这一点机检成定理。
`BWSizeWidthTradeoff` 在 §6 只有 `#check` 登记，没有证明。缺的是一条宽度下界：
存在 `ρ` 使 `φ|ρ` 的最小反驳宽度 `≥ w'`，才能撞上 `narrow_steps_le_of_distinct` 的临界值。
`HakenMonotone.lean` 的单调塔（`phpSize_mono`、`level_floors_tower`）只把已有下界往上搬，
指数不涨（`php_exp_lower_bound_climbs` 仍是 `2^(k/20)`），顶层 `2^(n/20)` 只能在 `k = n` 拿到。

**一句话的「还缺什么」。**链已通（构造层面），计数三死路已机检，BW 逆方向（小 ⇒ 窄）仍缺。
逐条依据与读数见 `paper/NEGATIVE_haken_1206.md` 的 §二、§三、§五，
以及 `paper/HAKEN_STATUS_1206.md` 的「2026-12-06 22:40 全链与跨层」一节。

## 5 可复现方式与计数

### 5.1 一键脚本

`verify_all.sh` 在当前目录逐条串行执行 `lake env lean PvsNP/<文件>.lean`，每条套 300 秒超时，通过打 PASS，失败打 FAIL 并打印前 3 条错误行后退。脚本不跑 `lake build`，不复用构建目录之外的任何状态。

运行方式：

```bash
cd projects/frontier/p-vs-np-lean
bash verify_all.sh
```

脚本依赖 `timeout` 或 `gtimeout`，并显式把 `$HOME/.elan/bin` 放进 PATH。若两者都找不到，脚本以状态 2 退出。

### 5.2 清单与实际计数

脚本头部注释已校准为「112 条」，但 2026-12-06 又补入 3 个文件（ACC0BinaryXor、ACC0UnboundedGuard、HakenGoodRestrict），实际解析 FILES 数组是 115 条，去重后仍是 115，没有重复项。这个数字就是本节采用的计数。

清单覆盖的范围包括：PARITY 的 DNF、CNF、构造、紧性；AC0 地基与 ACC0 装配；PHP 宽度链；Haken 条件式链；宽度 3 容量的 n = 4 到 11；LADDER 的两条。`ReadsWithinTheorem.lean` 不在清单里，原因是单文件编译峰值约 9.9GB，普通机器跑不完，见 `paper/ARTIFACT.md` §7.1。

### 5.3 单文件复核

想只复核本节引用的结论，可以按下面的顺序单跑。顺序按 import 依赖排，前面的先跑：

| 组 | 文件 | 本节对应的结论 |
|---|---|---|
| PARITY | ParityDnf, ParityDnfLower, ParityDnfTight, ParityCnfLower | A1 到 A7 |
| AC0 | ACC0NoParity | A8 到 A11 |
| PHP 宽度 | PHPLower | A12 到 A15 |
| 结构 | HakenStructRestrict, HakenStructWidth | A16, A17 |
| 计数与转移 | HakenStructCount, HakenWidthTransfer | A19 到 A25 |
| 墙 | HakenBipolarWidth, HakenNoGo, HakenWidthUpgrade | A26 到 A29 |
| 条件式 size | SizeWidthConditional, HakenWidthWFix, HakenSpaceV4, HakenStandardize, HakenAssembly, HakenIterate | A32 到 A38 |
| 负结果 | HakenOldWrapperFalse, HakenVacuity | A40 到 A42 |

单跑命令形如：

```bash
timeout 300 lake env lean PvsNP/PHPLower.lean
```

返回码 0 表示通过。`grep -c ": error"` 应为 0。

### 5.4 `native_decide` 与公理审计

本节只有 A39 直接使用 `native_decide`，位置在 `PvsNP/HakenTailBound.lean` 第 186、216、220 行。审计记录（`paper/HAKEN_STATUS_1206.md`）写的是「135 条私有公理」，本次没有重数。引用 A39 或它的下游（A19 到 A31 的间接条目）时，必须注明这条信任链：`native_decide` 把布尔等式交给编译后的代码执行，Lean 内核只检查类型，不检查执行过程。

`by decide` 不同。它走内核归约，不增加公理。A24、A25、`parity_term_lower_attained` 里的小数值核对都用 `decide`，可以放心引用。

### 5.5 复现清单表

| 检查项 | 期望 | 备注 |
|---|---|---|
| `bash verify_all.sh` 条目数 | 115 | 脚本注释与提交信息都赶不上新增，以 awk 实测为准 |
| 失败条目 | 0 | 当前工作树未全量重跑，按最近审计记录为 0 |
| 本节直接引用文件数 | 28 个 Lean 文件加 1 个脚本 | 见附录 D，共 29 行 |
| 零 sorry | 是 | 全链源文件级检查 |
| 零 admit | 是 | 同上 |
| 零新增 axiom | 是 | `native_decide` 的私有公理单独记账，不算新增声明 |
| 直接 native_decide 文件 | 1 | HakenTailBound，3 处 |

最后一行需要强调：本节没有在本机重跑 115 条全量清单。上一次全量审计的记录是 25 个 Haken 文件全部 EXIT=0、0 error、0 sorry（`paper/AUDIT_Haken_1205.md`）。本次写作只读文件，没有改任何 `.lean`。若要引用「全绿」，请以自己重跑的 `verify_all.sh` 输出为准，不要以本节文字为准。

### 5.6 验收纪律

这一节引用了一批数值结论，验收时必须按下面的规矩，否则「绿了」不等于「对了」。

1. 每张卡至少带一个不等式或一个具体读数。例如第 4.4 节的 1.2，第 4.1 节的 3/28，第 4.3 节的 0.0085。没有数字的结论不进入总表。
2. 新机器先跑一次端到端。`verify_all.sh` 的 115 条不是装饰，第一次在新环境跑通再谈单文件。
3. 不许把参数塞进初始草稿来「凑」结论。本节的定理都是对任意 n 或任意反驳陈述的，不是对某个特制实例。
4. 一条线 30 分钟没有实质产出就停，不硬撑。第 4 节四条死路里有三条是在这个规则下及时停掉的。
5. 写进文档的不等式先代数字验一遍。第 4.5 节的 `n < 2r` 就是先代 n = 8、r = 4 验过才写进来的。

### 5.7 常见误读

误读一：把 `php_size_lower_noDrop` 当成无条件。它的名字里有 noDrop，指的是限制不丢鸽子，不是「无需前提」。

误读二：把 `proofWidth` 与 `proofSize` 混写。前者是最大子句宽度，后者是字面量总数。`php_proofSize_ge_n` 是线性，`php_refutation_width_ge_n` 是宽度，两者不能互相替代。

误读三：把 `HakenMain` 当成已证定理。它是 `def ... : Prop`，只是把目标写下来，没有任何证明。

误读四：把 `native_decide` 当成 `decide`。前者信任编译器，后者走内核。第 5.4 节的信任链必须跟着结论一起引用。

## 附录 A 术语对照

| 中文 | 英文 | 形式化名字 |
|---|---|---|
| 分辨率 | Resolution | `ResStep` `IsRefutation` |
| 宽度 | width | `proofWidth` `stepWidth` |
| 规模 | size | `proofSize` |
| 限制 | restriction | `restrictClause` `restrictCNF` |
| 鸽巢原理 | pigeonhole principle | `php n` |
| 反驳 | refutation | `IsRefutation` |
| 紧的 | tight | 下界与显式构造相等 |
| 条件式 | conditional | 签名带未证假设 |
| 双极 | bipolar | `NoHoleDoubleTrue` 加 `NoPigeonOver` |

## 附录 B 引用口径速查

可以直接引用的句子：

1. 「PARITY 的 DNF 项数下界 2^(n-1) 已机检且紧（`parity_term_lower_attained`，ParityDnfTight）。」
2. 「PARITY 的 CNF 子句数下界 2^(n-1) 已机检且紧（`parity_clause_lower`、`parity_cnf_sharp`，ParityCnfLower）。」
3. 「有界扇入、无真 MOD 门的电路算 PARITY 需要 n ≤ 2^depth（`acc0_no_parity_of_depth`，ACC0NoParity）。」
4. 「`php n` 的任意 Resolution 反驳宽度至少 n（`php_refutation_width_ge_n`，PHPLower）。」
5. 「结构限制后的残余公式逐字包含 `php k`，且反驳宽度至少 k（`php_k_embeds_structural`、`struct_width_ge_k`）。」
6. 「在假设 `SizeWidthTradeoff` 下，宽度超出量 k 给出规模 2^k（`size_lower_of_excess`，SizeWidthConditional）。」
7. 「Haken 链的条件式 size 下界带 `hnotbad` 等前提（`php_size_lower_noDrop_final` 等五条）。」

必须避免的句子：

1. 「PHP 的 Resolution 指数下界已证。」错，未证。
2. 「Haken 定理已形式化。」错，只形式化了零件与条件式。
3. 「PHP 不属于 AC0。」错，本节只覆盖有界扇入无 MOD 门片段。
4. 「`php_size_lower_noDrop_final` 是无条件定理。」错，带 `hnotbad` 等前提。
5. 「宽度下界 n 蕴含规模 2^n。」错，中间缺 size-width 权衡，而且 PHP 的超出量为 0。

## 附录 C 数值汇总

下表把本节出现的读数集中在一处，方便核对。所有读数都来自 `#eval` 或机检定理，不是手算估值。

| 场景 | 量 | 值 | 来源 |
|---|---|---|---|
| n = 3，PARITY DNF | 最小字面量总数 | 12 | ParityDnf 的 #eval |
| n = 3，PARITY DNF | 最小项数 | 4 | ParityDnfTight 的 #eval |
| n = 8，php 8 | 子句数 | 297 | PHP 与 HakenStructWidth 的 #eval |
| n = 8，k = 4 | 残余子句数 | 45 | HakenStructWidth 的 #eval |
| n = 8，k = 4 | 残余空句数 | 0 | not_mem_empty_restrictCNF |
| n = 8，k = 4 | 族大小 | 8820 | HakenStructCount 的 #eval |
| n = 8，k = 4 | 单句坏集 | 2450 | HakenStructCount 的 #eval |
| n = 8，k = 4 | union bound 阈值 | 1.2 | 8820/(3·2450) |
| n = 8，偏置 | noDrop 概率 | 0.0085 | HakenBiasedSanity 的 #eval |
| n = 8，偏置 | 宽事件概率 | 0.99997 | 同上 |
| n = 8，偏置 | 某句全未定 | 0.6245 | 同上 |
| n = 8，转移 | B1 | 1792·35^76 | numbers_n8_B1_small |
| n = 8，转移 | B2 | 83014470·35^77 | numbers_n8_B2_value |
| n = 8，转移 | 大小前提 | 空前提 | numbers_n8_vacuous |
| n = 8，转移 | 边界 | 8 = 2·4 | numbers_n8_det_blocks |
| n = 1025，深度 10 | 结论 | 不存在 | no_acc0_parity_at_1025 |

最后一行需要解释：`no_acc0_parity_at_1025` 是封闭实例，不靠渐近论证。n = 1025、d = 10 时 `2^10 = 1024 < 1025`，深度 10 的有界扇入无 MOD 门电路读不到 1025 个输入，所以算不了 PARITY。这是定理的一个具体落地，不是新下界。

## 附录 D 文件索引

| 文件 | 本节用到的内容 |
|---|---|
| PvsNP/ProofAnalysis.lean | Lit、Clause、CNF、ResStep、IsRefutation、proofSize |
| PvsNP/PHP.lean | phpVar、pigeonClause、holeClause、php、php_unsat |
| PvsNP/PHPLower.lean | stepWidth、proofWidth、refutation_uses_pigeon、宽度下界 |
| PvsNP/ResolutionRestriction.lean | Partial、restrictClause、restrictCNF、mem_restrictCNF |
| PvsNP/RestrictRefutation.lean | WStep、IsRefutationW、proofWidthW |
| PvsNP/ParityDnf.lean | DNF 求值、parity_dnf_lower_bound |
| PvsNP/ParityDnfLower.lean | parity_term_lower、parity_size_lower |
| PvsNP/ParityDnfTight.lean | parity_term_lower_attained、parity_size_lower_attained |
| PvsNP/ParityCnfLower.lean | parity_clause_lower、parity_size_lower、parity_cnf_sharp |
| PvsNP/ACC0NoParity.lean | acc0_no_parity_of_depth、no_acc0_parity、rat_no_acc0_parity |
| PvsNP/HakenSurvival.lean | card_surv_gen |
| PvsNP/HakenStructRestrict.lean | php_k_embeds_structural、php_k_embeds |
| PvsNP/HakenStructWidth.lean | struct_width_ge_k、residual_allNeg_or_wide |
| PvsNP/HakenStructCount.lean | family_card、exists_narrow、exists_width_drop |
| PvsNP/HakenWidthTransfer.lean | width_transfer、width_transfer_proofWidth、numbers_n8_* |
| PvsNP/HakenNoGo.lean | no_joint_narrow、one_shot_wall、refutation_width_ge_k |
| PvsNP/HakenWidthUpgrade.lean | no_narrow_bipolar_refutation |
| PvsNP/HakenBipolarCount.lean | card_good_ge、no_good_narrow_of_W_le_k |
| PvsNP/HakenOneShotJoint.lean | no_joint_of_refutation_assembly、阈值读数 |
| PvsNP/HakenBiasedSanity.lean | n = 4 与 n = 8 的权重读数 |
| PvsNP/HakenTailBound.lean | exists_all_narrow_tail、native_decide 三处 |
| PvsNP/SizeWidthConditional.lean | size_lower_of_excess、php_size_lower_conditional |
| PvsNP/HakenWidthWFix.lean | php_size_lower_noDrop |
| PvsNP/HakenSpaceV4.lean | php_size_lower_noDrop_final |
| PvsNP/HakenStandardize.lean | php_size_lower_noDrop_noWeakening、exists_refutation_hB_fails |
| PvsNP/HakenAssembly.lean | size_lower_of_injective_family |
| PvsNP/HakenOldWrapperFalse.lean | php_wrapper_hwidth_false、n8_not_le |
| PvsNP/HakenVacuity.lean | no_family_n2_false、family_n2_with_hcard |
| verify_all.sh | 115 条清单、PASS/FAIL 汇总 |

<section-end>
