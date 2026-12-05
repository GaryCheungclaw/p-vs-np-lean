# 恶意审稿意见（adversarial review）

日期：2026-12-06 · 角色：默认本文没有价值、逐条找证据推翻它 · 不写措辞建议
输入：`manuscript.md`、`CLAIMS.md`、`WIDTH_ASSESSMENT.md`、`vacuity_audit.md`、`novelty_check.md`、`definition_align.md`
外加：**我自己重算的数字**（不是抄证书）、CI 运行记录、Lean 源码抽查

本机禁 `lake`/`lean`，所以「编译通过」我只用 CI 记录判断；数值我用独立实现（scipy/HiGHS）重算。

---

## 0 我独立重算的东西（供下面每条引用）

| 量 | 论文值 | 我的算法 | 我的结果 | 用时 |
|---|---|---|---|---|
| `L_3(Q_3..Q_7)`（3-limited packing） | 6, 8, 16, 24, 48 | 全整数规划（HiGHS，scipy.milp） | **6, 8, 16, 24, 48** | 0.0–0.3 s |
| `cap3(4)`、`cap3(5)`（**直接**编码 `Definable3N`：每个 `x∉A` 要有一个 `|T|≤3` 的、躲开 A 的子立方） | 6, 8 | 覆盖型整数规划 | **6, 8** | 0.0 s |
| `cap3(6)`（同上的直接编码） | 16 | 同上 | 120 s 超时，incumbent = **16**（未证最优） | 120 s |
| 12 条 clause 见证 | 24 个奇点、可定义 | 重跑 `tools/check_witnesses.py` | 通过（64 偶点全盖、40 奇点非成员） | <1 s |
| 枚举引擎回归 | 6, 8, 16 | `tools/n7_regression.py` | 通过 | <1 s |

**结论：论文的数值我全部独立复现，没有发现算错。** 所以下面攻击的不是「数字错了」。

CI 事实（GitHub Actions，`GaryCheungclaw/p-vs-np-lean`）：

- 最后一次 **lean-build 绿色**：`5fde3e2b`，2026-12-05 11:06Z。
- 此后 12 次连续失败；最近的 `47542006063`（`1d94619f`）在 16:28 已经把
  `Built PvsNP.Depth2ParityEndToEnd ✔`、`Built PvsNP.PackingBridge ✔` 编出来，
  然后到 `[10688/10691]` 被 SIGTERM（exit 143）杀掉。
- **最后一个绿色 commit 里根本没有 `PvsNP/PackingBridge.lean`，也没有 `Depth2ParityEndToEnd.lean`**
  （`PackingBridge.lean` 与 `Depth2ParityEndToEnd.lean` 在该 SHA 都不存在；此后 94 个提交）。
- numeric-reproduce 是绿的（`c0b75e84`、`acf88c6d`），即 Python 那侧可复现。

---

## 1 贡献是否成立：全部结果经典，形式化本身算不算贡献

**攻击点**
1.1 五件交付里四件是教科书定理的逐字转录：`parity_dnf_terms_lower_bound` 就是 Xu (2021) Prop 2.4 的项数那一半；`nb_le_of_definableN` 就是 Krotov–Potapov 式 (1) 在 q=2, r=1, λ=3 的特例；`maxCapacity3_{4,5,6}_eq` 是鸽笼 + 二阶矩；n=9..13 是「方法记录」且被文献支配。剩下的 `cap8_le_47` 是唯一 bespoke 的论证，而它自己在 §4.4/§5 里被作者声明**不是**对 48 的改进。
1.2 唯一可能新的数 24，是一个 **64 变量整数规划 0.3 秒**就给出的答案（我跑了：`L_3(Q_6)=24`）。论文把它包装成「16 个 size class、175,744,896 对、644,160 次逐点检查」，工程量大，数学量为零 —— 而且这 1.75 亿对的工作量可以用一次 LP 对偶（或干脆 HiGHS）替代，作者自己的仓库里就有 `scripts/packing_milp.py`。
1.3 真正属于本文的数学增量只有两条：(a) `packing3_image_projN` 这条一般 n 的包含关系（还不错，但只是把 §5 里的两行论证形式化）；(b) n=8 的「48 不可达 ⇒ 47」，一个有限案例的刚性论证，结论是一个**窄类上的上界**，真值在 [36,47] 未知。
1.4 论文自己反复说「contribution is the formalization」。但形式化要算贡献，通常得满足其一：对象是硬定理（Feit–Thompson、Hales 级），或产出可复用基础设施。这里两者都没有：全部定理的证明加起来约一页半，且 1452 个文件的库里没有第二个使用者。

**结论：能打穿**（作为研究论文的贡献主张）。
**强度：致命。**
**作者能否回应：** 只能靠改定位（改成 formalization experience report / artifact paper），或补一个真定理（例如把 `cap3(8)` 算准，或给出一般 n 的 definable→packing 的严格包含）。
**回应需要什么证据：** 一个不是 2021 年文献子集的定理，或一条被别的项目 import 的 API。

**我会写进审稿意见的原文（英文，3 句）：**
> The paper formalizes a handful of textbook facts — Xu's term count for parity DNFs and Krotov–Potapov's packing bound — whose proofs are one-page counting arguments, and its only apparently new constant, cap₃(7)=24, is the optimum of a 64-variable integer program that any reader can solve in under a second. The one bespoke argument (cap₈ ≤ 47) improves the bound on a strictly narrower class by a single unit, which the authors themselves decline to call an improvement, and leaves the true value anywhere in [36,47]. Formalization is a contribution when it makes a hard theorem checkable or yields reusable infrastructure; the paper demonstrates neither, and its own ledger lists eight overclaims and two vacuous items among the 38 theorems it surveys.

---

## 2 空真与过度声明的处理是否足够

**攻击点**
2.1 台账本身异常诚实（26 可背书 / 2 空真 / 1 恒真 / 8 过度声明 / 1 条件式），这一点**打不穿**。问题在可验证性：
 - `vacuity_audit.md` 开头自认「未重新编译：本机禁 lake/lean」—— 它是**陈述层人工判断**，不是机器结论。
 - 论文没有给任何一条 headline 定理的**依赖闭包**。读者无法知道 `cap8_le_47` 的证明项里有没有偷偷引用 `fss_step` / `iterated_kill` 这些被标成过度声明的东西。
2.2 论文 §6 说「only the two admissible statuses are cited in Sections 3 and 4」，紧接着又列出「two items are vacuous, one tautological, eight overclaims」—— 这句话自身语义不通（两个可采信状态 vs 三/八/二）。审稿人会当成作者没读懂自己的表。
2.3 更硬的：**`parity_dnf_terms_lower_bound` 在 `paper/citation_audit.md` 里出现 0 次** —— 既不在 419 条存在性表，也不在那 19 条 `#print axioms` 表。也就是说，论文的第一件交付**没有任何公理审计记录**；`packing3_image_projN`、`card_le_of_packing_bound`、`term_mentions_all`、`maxCapacity3_4_eq/_5_eq/_6_eq` 同样不在表里（`axiom_packing.lean` 存在，但结果没进论文）。
2.4 论文 §1 说「Every cited statement is a Lean 4 theorem with no `sorry`, and the axiom audit is recorded in the appendix」，Appendix A 指向 `paper/citation_audit.md`；而那份文件覆盖面是 19 条，且**没有**上面这些定理。这是可核对的、指向错误的引用。

**结论：需要作者回应**（台账诚实，但「没有偷偷依赖」目前不可证）。
**强度：重要。**
**验证方法（我要求的）：**
1. 对每条 headline 定理跑 `#print axioms`，把 25 条左右**全部**列进附录，并标注是否含 `Lean.ofReduceBool`（本仓库 151 处用了 `native_decide`；headline 文件我没查到，但只有全表能证明）。
2. 用 `#print` 展开证明项，grep `fss_step|iterated_kill|restricted_vars_le|badWeight_le_` 等被标过度声明的名字；结果贴出来（预期 0 命中，但需要证据而不是断言）。
3. 给一个有向依赖图（`lake` 的 `.olean` 依赖或手写 `import` 图）并标出哪条引用了哪条。
4. 修 §6 那句话。

---

## 3 n=7 的 24：1.75 亿对会不会漏 case

**攻击点**（先说能打穿的部分，再说不能的）
3.1 **覆盖性论证的薄弱环节不在脚本，在脚本头注释里。** 四条不等式 `5n_a+n_b+n_c ≤ 48`、切片引理 `D_a ≤ 3`、以及对角对约束 `D_{A1},D_{A2} ≤ 3−s_P`、`s_Q ≤ 3−e_P`，全部是 docstring 里的人工证明，**没有任何机器检查**。脚本能保证的只是「给定这些必要条件，枚举是穷尽的」；必要条件的正确性靠读者的眼睛。
3.2 我按源码逐行核过 `run_case`：`pairs` 是 |cls[n0]|×|cls[n3]| 的全对；`m` 过滤是必要条件（`Σ(3−e_P) ≥ n1+n2`、`Σ(3−s_P) ≥ 5n_1` 都从 `Σ_u D_1(u)=5n_1` 来）；`cand/cand2` 是给定 (A0,A3) 的全部合法 A1/A2；最后一行的 `ge_all` 检查 X1+X2 ≤ r 是完整的。`r=clip(3−e,0,3)` 看似危险（截断可能放过负上界），但合法切片 `D≤3` 保证 `e≤3`，所以 `r≥0`，**没有 bug**。SWAR 的 `ge_all` 要求字段 < 8：D ≤ 3、X1+X2 ≤ 2，成立。
3.3 尺寸向量 120 个、`range(9)^4` 的枚举域，我用组合恒等式验过：Σ_{n_i≤8, Σ=25} 1 = 3276 − 4·969 + 6·120 = **120**，对。
3.4 **但归约这一步论文里没写。** `cap3(7) ≤ L_3(Q_6)` 是 Lean 的 `packing3_image_projN` + `card_le_of_packing_bound`（PackingBridge.lean:239/313），可 manuscript §4.3 只写了一句「the problem is reduced to L_3(Q_6)」，没有给定理名，也没说为什么奇点集的投影不丢基数（`projN` 在奇点集上单射）。读者无法从论文重建这条链。
3.5 **枚举是绕远路。** 我 0.3 秒算出 `L_3(Q_6)=24`。作者的 1.75 亿对不是错，是「用穷举替代 LP 对偶证书」；论文既没解释为什么不走 ILP，也没和 `scripts/packing_milp.py` 对比。审稿人会问：为什么我要相信 160 秒的 Python，而不是 0.3 秒的 HiGHS + 对偶？答案只能是「HiGHS 是浮点」，那也该写出来。
3.6 另外：`Width3Capacity7Witness.lean` 文件头还写着「上界 27 来自鸽笼，**n=7 的精确值仍未知**」——和论文的 24 直接矛盾，是没清的旧注释。

**结论：打不穿（数值对、枚举对、我复算一致），但「覆盖性」的证据链是人工注释 + 无归约说明。**
**强度：重要（证据链）/ 次要（措辞）。**
**作者能否回应：** 能，成本低。
**回应需要什么证据：** (i) 把四条必要不等式与切片引理写成 Lean（或至少写成带证明的引理文件），(ii) 在 §4.3 明写 `packing3_image_projN` + `card_le_of_packing_bound` 的实例化，(iii) 给一个 HiGHS/LP 对偶的旁证并说明为何仍要枚举，(iv) 删掉旧注释。

---

## 4 n=8 的比较：47 对 48 值不值得写

**攻击点**
4.1 论文自己承认两件事：47 不是对 48 的改进（不同类），且真值在 [36,47] 未知。那么这一节的**净内容**只剩一句：`cap3` 这个类在 n=8 第一次严格小于 packing 类的最优值。这是一个「有限最优值的严格性」比特，不是结果。
4.2 这一节还会**主动制造误读风险**：任何编码理论读者看到「47 vs 48」第一反应是「作者声称改进了 KP 的 48」。论文用两段去否认，说明它知道这个写法危险 —— 那就是不该这么写。
4.3 逻辑上还有一个冗余：§4.4 说「lifting the 48-point packing 在所有 208 个非成员上失败」。但 `cap8_le_47` 已经蕴含「48 不可达」，也就蕴含任何 48 点集（包括那个 packing 的 lift）都不可定义。所以「208 个全失败」是**47 定理的推论**，被当成独立证据呈现。
4.4 下界 36 与上界 47 差 11。作为「bounded exact counting」论文，一个 11 宽的区间不能叫 counting。

**结论：能打穿（作为一节结果）。**
**强度：重要。**
**我的判断：** 不值得单独一节。要么压成 §4.2 末尾的两句 remark，要么把它变成真结果 —— 把 `cap3(8)` 算准。若真值是 47，这一节立刻升值（窄类的精确值 + 与 48 的严格分离）；若是 36–46 中任何一数，现在的 47 就是个松界，写出来只会暴露松。
**作者能否回应：** 能，但需要新计算。
**回应需要什么证据：** `cap3(8)` 的精确值（或至少一个 >36 的下界见证，把区间压窄），且必须用与「更大类」不同的语言陈述，不给 48 留任何「被改进」的暗示。

---

## 5 PackingBridge：投影会不会丢信息、导致陈述变弱

**攻击点**
5.1 基数不丢：`projN` 在奇点集上单射（两个奇点只差最低位不可能），所以 `|A.image projN| = |A|`，`cap3(n) ≤ P_3^2(n−1,1)` 是干净的。这一条**打不穿**。
5.2 丢的是**类**：`Packing3` 只约束球负载，`Definable3N` 还约束距离 3、5、… 的点。所以桥的每一次数值输出都严格弱于定义域侧。事实核对：
 - n=9..13：桥给 80/149/273/512/896，本文自己的机检给 84/152/278/**512**/944 —— 桥**全面更强**，本文那五个数全部作废（论文承认）。
 - n=8：桥给 48，本文给 47 —— 桥**更弱**，恰好弱在本文唯一 sharp 的地方。
 即：桥在本文所有能出数的格子上，要么支配本文（n≥9），要么被本文支配（n=8）。它没有为任何一个「本文的数」提供支撑。
5.3 反例尝试（按要求）：
 - 「两个不同奇集投影相同」→ 不可能（单射），反例失败。
 - 「一个 packing 不能 lift 成 definable」→ 存在：48 点集在 Q_8 的 lift 失败（208 个非成员）。但这个反例同时也是 `cap8_le_47` 的推论，所以它不是独立反例，只是同一定理的另一面。
 - 「投影丢掉的信息恰好是 definability」→ 这是对的，而且论文把它量化成了「差 1」。这其实是本文最漂亮的观察，但它说明桥是**解释性**的，不是**证明性**的。
5.4 措辞错误：§2.5 说「`projN x = x / 2` drops the last bit」。`x/2` 丢的是**最低位**（bit 0），`n7_audit.py` 用的是「drop bit 6」（最高位）。两者数学上都行（立方体对坐标置换对称），但论文与脚本用的是不同的位，且都没说明为什么可以随便换 —— 一个细心的审稿人会借这一点质疑「作者是否真的对过这两个论证」。

**结论：数学打不穿；作为「第三件交付」的效用能打穿。**
**强度：次要（数学）/ 重要（定位）。**
**作者能否回应：** 能。
**回应需要什么证据：** 把桥的角色从「结果」降为「观察」，明确写「它不支撑本文任何数值」；修 bit 的描述；把「差 1」作为桥的**信息损失度量**来讲，而不是作为 n=8 的结果来讲。

---

## 6 复现性：CI 只跑数值、不跑 Lean，算不算复现失败

**攻击点**
6.1 数值侧：**优秀**，不是失败。`reproduce.sh` 三步、SHA-256、`/tmp` 隔离、CI 绿；我自己也独立复现了 6/8/16/24/48。这一条打不穿。
6.2 Lean 侧：**这是本文的 primary artifact，而它现在没有绿色构建。**
 - 最后一个绿色 lean-build（`5fde3e2b`，11:06Z）里**没有** `PackingBridge.lean`、**没有** `Depth2ParityEndToEnd.lean`。
 - 此后 12 次全红；最近一次跑到 10688/10691 被 SIGTERM。也就是说：**没有任何一次成功构建包含论文的两件核心交付**。
 - 论文 Appendix A 写「The Lean side is checked separately by `lake build` and by the CI workflow」—— 这句话在当前 HEAD 上是**假的**：CI 是红的，且历史绿色构建不含这两个文件。
6.3 Appendix A 还有一句可证伪的话：「**Every** numerical claim in Sections 4, 5 and 6 can be re-checked without Lean」。实际 `reproduce.sh` 只覆盖 n=4,5,6,7 的数和 24；§4.4 的 **47**、§4.5 的 **84/152/278/512/944** 都只能靠 Lean 或文献，**不能**无 Lean 复检。这句是过度声明，而且出现在一篇以「证据类型」为卖点的论文的附录里。
6.4 公理审计：见 §2.3/2.4。19 条里没有 `parity_dnf_terms_lower_bound`（0 次出现），也没有 bridge 的两条。`toDNF_correct`、`term_mentions_all` 都没有。既然论文的卖点是「零 sorry + 公理干净」，审计必须覆盖被引用的每一条，而不是 19 条方便挑的。

**结论：数值复现打不穿；Lean 主产物**在 HEAD**不可复现 —— 能打穿。**
**强度：致命**（对一篇 formalization 论文）。
**作者能否回应：** 能，且必须。
**回应需要什么证据：** 一个**绿色 lean-build 的 commit SHA**，该 SHA 含全部被引模块，并在论文里写死；CI 拆成「只构建论文模块」的窄 target（现在 10691 个 job、4 分钟就 OOM/SIGTERM，本来就不该全库跑）；把 25 条 `#print axioms` 全列；改掉 Appendix A 那句「every numerical claim」。

---

## 7 顺带查到的内部矛盾（不单独算一条，但每一条都会被审稿人抓）

| # | 矛盾 | 位置 |
|---|---|---|
| a | 论文说 `2^(n-1) ≤ d.length` 数的是**项**；`CLAIMS.md` 第 3 条与 `novelty_check.md` §1 说数的是**字面量**（「2^(n−1) 字面量」）。`DNF := List Term`，`d.length` 就是项数。三份文件三种说法。 | manuscript §3.3/§3.4 vs CLAIMS §0 补充 3 vs novelty §1 |
| b | 由此「我们弱于 Xu 的 n·2^(n−1)」是**量纲错**：2^(n−1) 项**正好是** Xu 的项数结论；而 `term_mentions_all` 已给出每项宽 ≥ n，故 `Σ|T| ≥ n·d.length ≥ n·2^(n−1)` 是一行推论。作者不是「更弱」，是「没把最后一行接上」。 | manuscript §3.4/§5 |
| c | `definition_align.md` §4 说投影归约「手证，未形式化」；manuscript §4.1 说它由 `packing3_image_projN` 机检。 | 两份文件 |
| d | `Width3Capacity7Witness.lean` 头注：「n=7 精确值仍未知」；论文：24。 | 文件 vs §4.3 |
| e | §1 说 n=9..13「dominated」；§4.5 说 n=12「tie」。 | manuscript 内部 |
| f | §6「only the two admissible statuses are cited … two vacuous, one tautological, eight overclaims」语义矛盾。 | manuscript §6 |
| g | `projN = x/2` 被说成「drops the last bit」（实为最低位），脚本用最高位。 | manuscript §2.5 vs n7_audit.py |

---

## 8 总表

| # | 攻击点 | 强度 | 作者能否回应 | 回应需要什么证据 |
|---|---|---|---|---|
| 1 | 贡献 = 教科书形式化；唯一新数 24 是 0.3 s 的 ILP 输出；唯一 bespoke 结果 47 是窄类上的 1 单位、真值未知 | **致命** | 只能改定位或补真定理 | 一个不在 2021 文献里的定理；或精确的 `cap3(8)`；或被外部 import 的 API |
| 2 | 空真/过度声明台账诚实，但不可机器验证；headline 定理无依赖闭包；§6 句子自相矛盾 | 重要 | 能 | 全量 `#print axioms` + 证明项 grep + 依赖图；修 §6 |
| 3 | n=7 枚举本身无洞（我逐行核过并独立复算），但覆盖性靠 docstring 人工证明；归约在论文里没写；1.75 亿对不如 0.3 s 的 LP 对偶 | 重要 | 能 | 四条不等式写成 Lean；§4.3 写清 `packing3_image_projN` 实例化；ILP 旁证 |
| 4 | n=8 的 47 不是结果，是比特；真值 [36,47] 差 11；「208 全失败」是 47 的推论不是独立证据 | 重要 | 能，但需新计算 | `cap3(8)` 精确值，或压窄区间；换语言陈述 |
| 5 | 桥在基数上不丢信息，但数值上到处被支配；对本文无一贡献；bit 描述错误 | 次要/重要 | 能 | 把桥降为观察；写清「差 1 = 信息损失」；修 bit |
| 6 | 数值复现优秀；**Lean 主产物在 HEAD 无绿构建**（最后绿色 SHA 不含两个核心模块，之后 12 连红）；Appendix A「every numerical claim 可无 Lean 复检」为假；公理审计漏掉 parity 链 | **致命** | 能，且必须 | 一个含全部被引模块的绿色 SHA；窄 target CI；25 条 axioms；改附录 |

---

## 9 最终意见

**reject。**

一句话理由：这不是一篇研究论文 —— 全部数学是 2021 年文献的子集，唯一新常数是一个 64 变量整数规划半秒能出的值，唯一非平凡的论证把一类更窄的对象上界降了 1 而作者自己说这不算改进；同时，作为唯一卖点的 Lean 产物在其 HEAD 上没有任何一次包含核心模块的成功构建，论文指给读者的「公理审计」也没审计到它的第一件交付。

（若改投 formalization/artifact track，最低门槛是：绿色 SHA + 全量 axioms + 删掉 n=8 那节或把它算准 + 修 §7 表里的 a/b/g 三处量纲与事实错误。即便如此，它也只是「把已知定理抄进 Lean」的记录，不构成研究贡献。）
