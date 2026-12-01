# AUDIT3_新定理账 —— 今天下午六条头条，前提到底有没有用

日期：2026-12-01　执行：S2-N69-audit3（只查账；仓库零改动，探针全在 `/tmp` 已删）
前置：`AUDIT_假设账.md`（第一轮）、`AUDIT2_自然性质三件套.md`（第二轮）

## 0. 方法 + 一句结论

**方法**：照前两轮——把定理原样/改组后抄到 `/tmp/a3_*.lean`，先跑基线，再只改**那一条**（合取项换 `True`，或前提换更弱形状），
`lake env lean` 看还能不能过。**这些文件都设了 `linter.unusedVariables false`，unused 警告这条路是死的**，只能靠「换 `True` 能不能过」判。
唯一例外：`AlgMachineSep.lean` 的 olean 不存在（今天新写、没编进库），该条按第一轮 T4/T5 的老办法**整份复制到 /tmp 再改**。

**一句结论**：六条里 **5 处内容不被证明消费**（两条分离定理的 `Asked` 项、`∃f` 项，`natural_barrier_both` 的 `∀N` 与 `∀f∈PPoly`），
**4 处可实质弱化 + 1 处等价改写 + 2 处应改**（一条补 `0 < nbits` 对齐、一条可加强到任意 `t`）。
最狠的两条：`machineStatement_not_sharp` 有**通用包装**（任意 `¬Sharp` 例子免费升格，`Asked` 白送）；
`natural_barrier_both` 的「两个无穷」在证明里只落在**一层**上（`N = 1`）。

## 1. 总表

| 定理（文件:行） | 那一项 | 类型 | 证据（探针 / 错在哪） |
|---|---|---|---|
| `machineStatement_not_sharp`（AlgMachineSep.lean:119） | `AlgebrizingOnAlgAsked …` | **装饰**（证明零消费） | `a3_sep1_a.lean` 换 `True` → exit 0；`a3_generic_pack`（任意 `M,t,c` 只要 `¬Sharp` 就能凑出整条）exit 0 |
| 同上 | `¬ AlgebrizingSharp …` | 全部内容 | 反向换 `True` 也 exit 0（`a3_sep1_b`）⇒ 两半互不消费 |
| 同上（背景） | `qMachine` 的 `Asked` 前提 | 确实空 | `a3_sep1_vac`：`¬∃f, machineStatement qMachine … (algOracleBit …)` exit 0（`algOracleBit [] = false`） |
| `machineStatement_not_sharp_nonvacuous`（AlgMachineSep2.lean:173） | 第 1 项 `Asked` | **装饰** | `a3_sep2_b.lean` 换 `True` → exit 0 |
| 同上 | 第 2 项 `∃ (p nbits m) (f), …` | **不被消费**，但**非空洞** | `a3_sep2_a` 换 `True` → exit 0；`a3_sep2_d`：`¬∃f, machineStatement wMachine … (algOracleBit 2 1 1 f)` exit 0 ⇒ 反例参数上无 f |
| 同上 | 第 2 项弱成 `∃ O, machineStatement M t c O` | 可弱化（陈述级） | `a3_sep2_c.lean` exit 0 |
| 同上 | 第 2 项补 `0 < nbits ∧` | **应改**（与 `Asked` 前提对齐） | `a3_sep2e.lean` exit 0 |
| 同上（背景） | 三段通用包装 | — | `a3_generic_pack3` exit 0：`Asked` 与 `∃f` 都是外挂件 |
| `oracleNP_eq_oracleP_of_sliceGap`（RelativizationBarrier.lean:163） | `hSlice` | 承重（现写法下） | `a3_rel_fail.lean:11:46` `hSlice : True` 与 `SliceGapFor A` 类型不符 |
| 同上 | `hPS` | 承重 | `a3_rel_fail.lean:17:53` 同上 |
| 同上 | `hPS` 只在切片上用 | **可弱化**（且 `hSlice` 整个可删） | `a3_rel_hps_sliced.lean`：`(∀ j q, oracleSliceLang A j q ∈ OracleP A) → 坍缩` exit 0 |
| `exists_collapse_of_sliceGap`（:182） | `SliceGapFor codeOracle2` 的 `∀ j q` | **用满**，不能只给某几档 | `a3_rel.lean:62:25`：把 `∀ j` 钉死 `j=0`，末步 `oracleSliceLang A 0 q` vs `A j q` 类型不符 |
| 同上 | 同一前提的 PSPACE 写法 | 等价改写（不是弱化） | `a3_collapse_pspace_spelling.lean` / `a3_slicegap_gives_pspace`，均 exit 0（只差一个 `↔` 朝向） |
| `natural_barrier_both`（BarrierBoth.lean:80） | `hcon` | 承重 | `a3_both_fail.lean:21:57` `obtain ⟨L,k,…⟩ := hcon` 失败 |
| 同上 | `hBoth` 的 `∀ N` | **装饰**（只用 `N = 1`，BarrierBoth.lean:91） | `a3_both_one_layer.lean`：换成「存在**一层** `n ≥ 1` 又大又逃出」exit 0 |
| 同上 | `hBoth` 的 `∀ f, f ∈ PPoly →` | **装饰**（只用给定 `F`） | `a3_both_atF.lean`：换成「只对这一条 `F`」exit 0 |
| 同上 | `F` + `hF : F ∈ PPoly` | 承重但只喂参 | `a3_both_fail.lean:98:38` `hc₀ 1 F hF` 类型不符；`a3_both_f_exists.lean`（`hF : ∃ F, F ∈ PPoly`）exit 0 |
| 同上 | `hsec : ∀ c, …c… 1` | 承重 | `a3_both_fail.lean:85:31` `hsec` 是 `True`，`Function expected` |
| 同上 | `hsec` 只用 `c ≥ 1` | 可弱化（边际） | `a3_both_sec_ge1.lean`：`∀ c, 1 ≤ c → …` exit 0 |
| `asked_strictly_weaker_than_algebrizing`（AlgAskedVsSoft.lean:76） | 前半（软 ⇒ Asked） | 上游直译，零内容 | `a3_asked_soft_half.lean` exit 0（一行 `algebrizing_implies_algebrizingOnAlgAsked`） |
| 同上 | 后半（反例） | 已是独立定理 :70 | `a3_asked_counter_half.lean` exit 0（就是 `asked_not_imply_algebrizing`） |
| 同上 | 两半各换 `True` | 互不消费 | `a3_asked_a` / `a3_asked_b` 均 exit 0 |
| 同上 | 只证了 `t = 0` | **可加强**（任意 `t` 也对） | `a3_asked_counter_general_t.lean` exit 0 |

## §A 两条分离定理的「卖点」

**`∃f` 换 `True` 能过（exit 0）——所以它不被证明消费。** 但要说清两层：

1. **`Asked` 那一项不是「有内容但没用」，是「本来就没有内容」**：`machineStatement_algebrizingOnAlgAsked`（AlgAW.lean:122）对**任意** `M, t, c` 成立。
   `a3_generic_pack` 把它写成了通用包装：只要你有任何一个 `¬ Sharp` 的例子，就能免费拼出 `machineStatement_not_sharp` 的整条陈述。
   所以这条定理的**全部信息** =「存在机器使 `machineStatement` 不 Sharp」，`Asked` 是白送的贴纸。三段版 `a3_generic_pack3` 同理。
2. **`∃f` 虽不被消费，但不是空洞**：`a3_sep2_d` 证明反例用的参数 `(2,1,1)` 上**没有** `f` 能让机器接受 `alg f`；
   能让它接受的是 `(3,2,1)`（`algOracleBit_wQuery_true`）。**两组参数不一样**。
   所以「非真空」的意思是「`Asked` 的前提在某组参数上成立」，**不是**「反例处同时非真空」。
   另外 `∃f` 那一项没写 `0 < nbits`，比 `Asked` 的量化域宽（`nbits = 0` 不在 `Asked` 里）；补上照样过（`a3_sep2e`），建议补。

结论：§A 的答案是「能过 ⇒ 卖点是装饰」——但真正该改的不是删 `∃f`，而是**承认这条定理只是 `¬Sharp` 的存在性 + 一段对齐说明**，
或者把 `∃f` 收紧成「同一组参数下 `Asked` 前提成立 **且** `Sharp` 失效」（那才是新内容，目前没有）。

## §B `SliceGapFor` 的 `∀ j q` 用满没有

**用满了，不能弱化成「只要某几档」。** `oracleNPSlice_subset_oracleP_of_sliceGap` 里 `j` 来自 `OracleP.exists_enum hW`（RelativizationBarrier.lean:144），
`W` 是 NP 见证任意给的，`j` 无界；`q` 来自 NP 见证的多项式。最后一格是 `obtain ⟨s, hs⟩ := hSlice j q`（:159）→ `exact hPS ⟨s, …⟩`（:160）。
把 `j` 钉死在 `0`，探针在 `:62` 报 `oracleSliceLang A 0 q` vs `A j q` 类型不符 ⇒ 任意 `j` 是真需求。

**但 `SliceGapFor` 的「载荷」是浪费的**：`SpaceDecider` + 精确预算 `|x|^s.d + s.d` 只被用来当「该语言 ∈ PSPACE」。
一旦把 `hPS` 收紧成「每片切片语言都在 `P^A` 里」，**`hSlice` 整条前提都不需要了**（`a3_rel_hps_sliced` exit 0）。
而 `SliceGapFor A` 与「`∀ j q, oracleSliceLang A j q ∈ PSPACE`」本来就只差一个 `↔` 朝向（`a3_collapse_pspace_spelling` + `a3_slicegap_gives_pspace`，均 exit 0）。
⇒ 库里真正的最弱前提是「**每个切片语言 ∈ `P^A`**」，`PSPACE ⊆ P^A` 与 `SliceGapFor` 一起是它的一个**过强**充分条件。

## §C `asked_strictly_weaker_than_algebrizing` 的反例那一半

**能单独拿出来，而且仓库里本来就有**：`asked_not_imply_algebrizing`（AlgAskedVsSoft.lean:70）就是它，一行 `exact` 即可（`a3_asked_counter_half` exit 0）。
两半互不消费（各换 `True` 都 exit 0）⇒ 这条合取定理 = 两个独立定理打包，**合起来没有新增内容**。这不假，但陈述写法让人以为它是「一条更硬的结论」。

顺带一个**可加强**（不是弱化）：反例 `topEqStatement` 对**任意 `t`** 都成立（`S (alg f)` 恒假，`Asked` 前提恒空）
——`a3_asked_counter_general_t` exit 0。文件只写 `t = 0`（借 `algebrizingOnAlgAsked_zero_iff` 把机制讲透，可以理解），
但因此「严格弱于软版」只在 `t = 0` 上陈述，比实际能证的窄。

## 可弱化清单（能直接抄的改进项）

- **W1**（真弱化，最大）`natural_barrier_both` 的 `hBoth`：`LargeInfUseful C` → `∃ c n, 1 ≤ n ∧ LargeAt C c n ∧ F n ∉ C n`。
  证明里 `∀ N` 只在 `N = 1` 取一次（BarrierBoth.lean:91）。**「合并两条无穷」在证明层面只用一层。** 机检 `a3_both_one_layer` exit 0。
- **W2**（真弱化）同条：`(F : BoolSeq) (hF : F ∈ PPoly)` → `(hF : ∃ F : BoolSeq, F ∈ PPoly)`（结论是 `False`，`F` 不必作参数）。`a3_both_f_exists` exit 0。
- **W3**（边际弱化）同条：`hsec : ∀ c, Secure…` → `∀ c, 1 ≤ c → Secure…`。理由：`c = max c₀ (K+1) ≥ 1`。`a3_both_sec_ge1` exit 0。
- **W4**（真弱化 + 删一条前提）`oracleNP_eq_oracleP_of_sliceGap`：`hSlice` + `hPS : PSPACE ⊆ P^A` → 单条 `∀ j q, oracleSliceLang A j q ∈ OracleP A`。`a3_rel_hps_sliced` exit 0。
- **W5**（等价改写，不是弱化）`SliceGapFor A` ↔ `∀ j q, oracleSliceLang A j q ∈ PSPACE`。写这个形状能一眼看出「载荷只是 ∈ PSPACE」。
- **W6**（对齐修正）`machineStatement_not_sharp_nonvacuous` 的 `∃f` 项补 `0 < nbits`，才和 `Asked` 的量化域一致。`a3_sep2e` exit 0。
- **W7**（可加强，反向）`asked_strictly_weaker_than_algebrizing` 对任意 `t` 成立，不必锁 `t = 0`。`a3_asked_counter_general_t` exit 0。

## 不确定的（如实标）

- `SliceGapFor` 能否弱成「只对某个可枚举子集的对 `(j,q)`」：`j` 无界（`exists_enum`），**推理上不可能**，但没机检替代形状——本卡没做。
- `hsec` 能否弱成 `∃ c` 或「对某个依赖 `c₀, K` 的 `c`」：所需 `c` 由其他前提的见证给出，陈述层面写不出来；未机检（没有可表达的形状）。
- W4 里「切片 ⊆ `P^A`」与「`PSPACE ⊆ P^A`」**不可比**这个判断是推理（后者不涉及非切片语言），未机检。
- `natural_barrier_both` 的 `hcon`（`ConstructiveWeak`）能不能再弱：第一轮查过 `hdec` 的可弱形状，这里**没碰**，别当成已审。
- 反方向的不成立（`LargeInfUseful` 推不出 `LargeInf + UsefulWeak`）仍是 BarrierBoth.lean:60-66 自己登记的**未机检推理**，本轮也没验。

## 附录：探针（全部 `/tmp`，已删；基线均先跑过）

`export PATH="$HOME/.elan/bin:$PATH"` 后 `lake env lean /tmp/<名>.lean`。
- 基线：`a3_base.lean`（四条 import + `#check`/`#print axioms`）、`a3_base2`、`a3_sep1_base`（整份 Sep1 复制）、`a3_rel_base`、`a3_both_base`（在 `a3_both.lean` 内）
- T1：`a3_sep1_a`（Asked→True，过）、`a3_sep1_b`（¬Sharp→True，过）、`a3_sep1_vac`（qMachine 对 alg oracle 空，过）、`a3_pack`（两条通用包装，过）
- T2：`a3_sep2`（base/a/b/c/d 五条一次过）、`a3_sep2e`（补 `0 < nbits`，过）
- T3/T4：`a3_rel`（base 过，`fixedj` 在 :62 挂）、`a3_rel_fail`（:11 / :17 挂）、`a3_collapse`（两种写法，过）
- T5：`a3_both`（base + W1/W2/W3 变体，过）、`a3_both_fail`（:21 / :48 / :85 / :98 挂）、`a3_both_layer`（单层版，过）
- T6：`a3_asked`（五条，均过）

未 `lake build`、未跑 `tools/gate.sh`、未动 `.lake/build`、未在仓库新建任何 `.lean`。
