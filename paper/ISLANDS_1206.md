# 三个孤岛模块判定（C25）

**对象**：`paper/DEPGRAPH_1206.md` §4/§7 标出的 3 个「连清单外 import 也没有」的孤岛：`BarrierEscape`、`Width3Capacity8Witness`、`ApproxTable`。
**方法**：只读源码头 + `grep`（`PvsNP/` 与 `paper/`）；**零编译**（未跑 `lake build` / `lake env lean`）。
**快照**：2026-12-07 00:0x。清单口径以 `verify_all.sh` 现存的 `FILES` 数组为准（**151 条**，00:03 实测；DEPGRAPH 用的 143 是更早快照，见文末注）。

> 归类口径说明：本表「真遗漏」按任务定义 = **属于某条链的证据、必须在清单内**。三者在 `verify_all.sh` 里都已收录，所以这里的含义是「确认归属、保留」，不是字面上的「从清单漏掉」。

---

## 判定表

| 模块 | 证明什么（3 句） | 主定理（行号） | 被引用处 | 归类 | 建议动作 |
|---|---|---|---|---|---|
| **BarrierEscape** (172 行) | 把 RR 自然证明三条件（`Constructive`/`Large`/`UsefulAgainst`/`Natural`）与四条绕行（稀疏/非构造/算法法/放松判定器）写成 `def … : Prop` 的「地图层」。只给形状，**不证** RR 本体、Williams、任何无条件下界。刻意不 import 更重的 `NaturalProofs`/`NaturalProofsCore`。 | 无单一主定理；实质 = `exists_linear_lt_two_pow` :126、`sparse_not_large` :148、`large_or_sparse` :169（纯排中，零信息） | **Lean**：`PvsNP/BruteForceNonConstructive.lean:35`（`import`）、`:94`（复用 `exists_linear_lt_two_pow`）——但该文件**不在清单、也无 importer**。**论文**：`ARTIFACT.md:338/344/347`、`LEDGER.md:158–164`、`citation_audit.md:184/239/330`、`THEOREM_INDEX:548`、`BARRIER_ESCAPE_MAP.md`（同气正文） | **真遗漏（属 AC⁰ 屏障地图链；已收录）** | 保留（`verify_all.sh:106`）。勿当孤岛删。可选：把 `BruteForceNonConstructive` 补进清单（它吃本模块、含 8 条定理，现两头落空） |
| **Width3Capacity8Witness** (119 行) | n=8 宽 3 容量的**显式下界见证**：16 条宽≤3 子句、模型恰 36 点且全奇重量、16 面覆盖全部 220 个非模型点 ⇒ `cap3(8) ≥ 36`。上界 48 在 `Width3Capacity8Face`（更紧的 47 在 `Face47`）；本文件只证 ≥36、不称最优。构造来自机器搜索。 | `maxCapacity3_8_ge` :106（打包 16 条子句的见证）；支撑 `witness8_models`:73、`A8_odd`:77、`A8_card`:80、`witness8_card`:84、`witness8_odd`:88、`witness8_width`:97、`witness8_var`:100 | **Lean**：仅 `PvsNP/AxiomProbe.lean:27`（自动生成的 axiom 审计，不在清单）+ `paper/axiom_audit.lean:9`。**论文**：`manuscript.md:156`（把 36 当年机检下端点引用）、`LADDER.md:283–285/356`、`ARTIFACT.md:296/300/457`、`OUTLINE.md:275/303/304`、`LEDGER.md:264–275`、`WIDTH_ASSESSMENT.md:22`、`cap8_audit.md:168`、`citation_audit.md` 多处 | **真遗漏（属 n=8 宽 3 容量链，主线证据；已收录）** | 保留（`verify_all.sh:208`）。**manuscript 直接引用 36 ⇒ 绝不能剔** |
| **ApproxTable** (300 行) | R31b：n=3 穷举 GF(3) 上 `AND₃`/`OR₃` 的最小 Hamming 误差真表。t=0/1/2 的最小误差**全 = 1（无分离）**，误差 1→0 只在 t=3（精确次数）；结论：确定型多项式 + 全立方 Hamming 误差这个度量**退化**，展示不了次数收益（R–S 靠概率多项式 + 乘积分布）。n=3 穷举 ≠ 一般结论，零 sorry/axiom。 | 负结果 `and3_separation_fails`:239、`or3_separation_fails`:244、`and3_approx_no_gain`:250；最小误差 `and3_min_err_0/1/2`:207/211/216、`or3_min_err_0/1/2`:221/226/231；精确次数 `and3_exact_degree_three`:271、`or3_exact_degree_three`:277 | **Lean**：无任何文件 import。**论文**：`LADDER.md:105–107`（负结果登记）、`ARTIFACT.md:373/375/379/396`（明说「只登记在 LADDER，**不是 p6/p7/p8 正文的直接依赖**」）、`THEOREM_INDEX:173/202/1405`、`citation_audit.md:55/56/309`、`AXIOM_SWEEP:69` | **无关旁支（真实负结果，但不在主线）** | 保留在清单，在 `ARTIFACT` 标注「不属于主线」（现状已仅登 LADDER）。`ApproxDemo.lean`（前身、无人 import）同类，出范围不动 |

---

## 逐项四查补充（第 4 项：同目录近似替代）

1. **BarrierEscape**
   - 替代对比：`NaturalProofs.lean` / `NaturalProofsCore.lean` 是更重的 RR 层，本文件**刻意不 import**它们（文件头自述「地图层，独立命名空间」）；`AdvantageBarrierEscapes.lean` 名字像，但属**另一条链**（优势屏障的显式逃逸实例），不是定义地图。
   - 结论：同目录**没有重复件**，也不是历史遗留 —— 它是 AC⁰ 屏障章的**定义基底**。DEPGRAPH 把它当孤岛，是因为它唯一的下游 `BruteForceNonConstructive` 落在清单**外**，且那个下游自己也无 importer（grep 确认 `import PvsNP.BruteForceNonConstructive` = 0 处）。
2. **Width3Capacity8Witness**
   - 替代对比：`Width3Capacity8Face.lean`（`cap8_le_48` 上界）与 `Width3Capacity8Face47*`（`cap8_le_47` 更紧上界）是**互补**（上界 vs 下界），不是重复；`Width3Capacity7Witness.lean` 是 n=7 的同型模式。
   - 结论：它把 `[36,47]` 区间的**下端点 36 机检钉死**，是容量表里不可替代的一格；`manuscript.md` 已把它当下界证据引用。
3. **ApproxTable**
   - 替代对比：真正的近邻是同目录的 `ApproxDemo.lean`（306 行，R29 的 n=2 前身）；`ApproxTable` 是它的 **n=3 扩展（R31b）**，二者都不被任何 Lean 文件 import。任务示例里的 `Width3Capacity7Tables` 与它**毫无关系**（误导配对，前者是 n=7 容量的重算表）。
   - 结论：不是「被取代的死文件」（它扩展而非复制前身，且有独立负结果定理），但也**不是主线段**：`ARTIFACT.md:375` 已自承它不是 p6/p7/p8 正文的直接依赖。

---

## 总结

**三个「孤岛」是清单边界的产物，不是真的孤儿；没有一个是死文件，一个都不该剔。**

- `BarrierEscape` 与 `Width3Capacity8Witness` 都在 `verify_all.sh` 里，且各自有**清单外的真实消费者**（`BruteForceNonConstructive` 吃前者；自动审计 `AxiomProbe`/`axiom_audit.lean` 吃后者），又都被论文当**主线证据**引用（前者 = AC⁰ 屏障地图，后者 = manuscript 里 `36 ≤ cap3(8)` 的机检下端点）。DEPGRAPH 的 import 图只看清单内 151 条，看不到这两个边界外下游，才把它们标成孤岛 —— **应在清单、保留**。
- `ApproxTable` 是真叶子：Lean 零 import、论文只作 LADDER 负结果登记、`ARTIFACT` 明说不属正文主线 ⇒ **无关旁支**，保留但在 ARTIFACT 标「不属于主线」。
- **真正该补的缺口不是这 3 个，而是 `BruteForceNonConstructive`**：它 import `BarrierEscape`、含 8 条机检定理（`brute_not_exp`、`nonconstructive_is_time_only` 等），当前既不在 `verify_all.sh` 也无 importer，是「屏障地图链」里唯一没被清单或下游覆盖的一环。建议主控评估补入。
- **附带发现**：`verify_all.sh` 现为 **151 条**（`FILES` 数组实测），DEPGRAPH_1206 里的 143 是旧快照；复现口径请以脚本为准，勿按 143 推断。

*（本文件只读判定，未改任何代码 / 清单 / Lean 文件，未触碰 Haken*/Resolution*。）*
