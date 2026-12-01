# AUDIT4_最后五个文件 —— 今天最后五件的账

日期：2026-12-01　执行：S2-N79-audit4（只查账；仓库零改动，探针全在 `/tmp`，已删）
前置：`CARD_S2-N79_四轮审计.md`、`AUDIT3_新定理账.md`

## 0. 方法与一句结论

`/tmp` 抄基线 → 确认能过 → 只改**那一条**前提（换 `True` / 换更弱形状 / 删掉）→ `lake env lean`。
`AcceptBridge.lean`、`CertVerifyTM.lean` 在 `.lake` 里**没有 olean**（今天新写未编入库），按第三轮老办法**整份复制到 `/tmp` 再改**（基线都过，公理只 `propext/choice/Quot.sound`）。

**一句结论**：**3 条装饰前提**、**2 处可实质弱化**、**1 条把要解释的现象当前提**（`reuse_invariant_fails_real.h2`）、
**1 处注释名不副实**（`certVerify_cost` 说“接 certPeak 的 (u+1)”，实际没有）。
四问：§A 反例是真的但不空泛、也只推翻“孤立峰值替换”；§B `codeTail` 比较**双向承重**（删了规格可证伪）；
§C 是**纯和恒等**，无隐藏 `max`，也无数学内容；§D `configCount` 上界**承重**（反向要用）。

## 1. 总表

| # | 定理（文件:行） | 查的那一项 | 结论 | 证据 |
|---|---|---|---|---|
| 1 | `phase_space_le`（PhaseSpace:86） | `hout : extendCount ≤ outputLen` | 承重 | 换 `True` 则 `omega` 无米（`a4_C` 原样引用过） |
| 2 | `twoPhase_space_max_fails`（:199） | `growTM` 是否空泛 | **真两相，不空泛** | §2；`a4_core` 证 run2=3、孤立 max=2 |
| 3 | `twoStage_le_enumPeak`（:224） | `h1` | **装饰**（零消费） | `a4_D3` 删 `h1` exit 0 |
| 4 | `evalPolyTM_correct_q`（CertEnumTM:88） | `hne : coeffs ≠ []` | 承重（上游要） | `a4_hne`：换 `True` → `evalPolyTM_run` 类型不符 |
| 5 | `enumPeak_le_certPeak`（CertEnumTM:217） | 纯算术 | 真，但**无消费者** | 全库 grep：`enumPeak` 只本文件/PhaseSpace 内互引 |
| 6 | `enumPeakAdd_eq_certPeak_succ`（PhaseSpaceFix:55） | 恒等？有 `max` 残余？ | **精确恒等，无 max** | §4；`a4_C` 两个 `*_unfold` exit 0 |
| 7 | `space_le_enumPeakAdd`（:69） | `h1,h2` | 都承重 | `twoPhase_space_add` + `omega` |
| 8 | `reuse_invariant_fails_of_capacity`（:167） | `h1,h2,hbu` | 都承重 | 三者都进 `omega` |
| 9 | `reuse_invariant_fails_real`（:184） | `h1,h2,hb` | **h2 = 把结论当前提**；`h1` 可删；`hb` 可弱 | `a4_reuse2`、`a4_W7` 均 exit 0 |
| 10 | `acceptsInSpace_iff_run`（AcceptBridge:130） | `t ≤ configCount` | **承重** | §5；`a4_D_bare3:145` omega 反例 |
| 11 | `mkTM_accepts_iff_code`（:179） | `hk,hm` | 承重 | `project_run/project_raw/project_space` 都吃 |
| 12 | `certVerify_spec`（CertVerifyTM:321） | `codeTail = t` 比较（:304） | **双向承重** | §3；`noCheck_spec_false` 机检 |
| 13 | `certVerify_run_cost`（:367） | `hk,hm` | **装饰** | `a4_cv_nohkm` exit 0 |
| 14 | `certVerify_cost`（:379） | 注释“接 certPeak 的 (u+1)” | **未兑现** | §6-M1；第一项关于 `S` 是指数 |
| 15 | `certVerify` 的正性分支（:304） | `if 0<c.k ∧ 0<c.m` | 承重 | 反向 `hq1/hq2` 由 `start/blank.isLt` 造 |

## 2. §A `growTM` 是不是空泛反例 —— **不是，但别夸大**

1. **两相都真写**：`growTM`（:123）每步在右端外写格再右移；`growTM_run_space` 给 `run t` 空间 = 入口 + t，
   入口 = 1。第一相 1 步后 = 2（**写了**），第二相从 2 续跑 1 步 = 3。`a4_core` 机检 run2=3、max=2、run1=入口+1。
2. **因果是真的**：把第一相换成 0 步，错的 claim 反而成立（`max(1,孤立 3)=3 ≥ 3`，`a4_A_zerophase` exit 0）
   ⇒ 反例依赖“两相都写 + 续跑”，正是它要说的因果。
3. **推翻的是哪一种**：`twoPhase_space_max`（:115，带 `h2 : 续跑终点 ≤ P2`）是真的、已证；被推翻的只是
   「把 `h2` 换成**孤立跑峰值**」这一种误用。`PhaseSpaceFix` 头注“加法账**而不是 max**”是过头话——
   准确说法：max + 孤立峰值 错；max + 续跑 对。
4. **“重量全压在 max”要打折**：`CertSearchAssemble:295 phase_budget_gap`（`b+2 < 验证相预算`）是另一条纯算术
   支撑；且 `enumPeak`（max 版）全库**无消费者**（§7），所谓“压”的是一个已下线口径。

## 3. §B `certVerify_spec` 的 `codeTail` 比较 —— **双向承重，删了规格就假**

* 正向：`rename_i htail`（:336）后 `rw [codeQuery, htail]`（:341）才能拼回 `codeQuery` —— **没有它就没有见证**。
* 反向：`split` 后要证核对为真，靠 `codeTail_machine_self`（:311）打掉 `hne`（:355）。
* **机检反例**（`a4_B_full` = 整份 CertVerifyTM + 追加）：手搓尾 `tBad`（`k=2,m=1,start=2`，start ≥ k ⇒
  不可能来自任何机器）拼 `wBad`：`#eval` 三问 = **`true`（能解码）/ `false`（certVerify 拦住）/ `true`（去核对放行）**；
  并机检 `wBad_not_codeQuery : ¬∃ s z S, wBad = codeQuery s z S` 与 `noCheck_spec_false`（去核对版违反同一 `↔`）。
  ⇒ 「任何 `w` 都能过」是**假**；核对（外加 `decodeTail` 的 `rest2 = []`）正是把规格收到“`w` 恰是某个 `codeQuery`”的闸。

## 4. §C `enumPeakAdd_eq_certPeak_succ` —— **纯和恒等，无 max 残余，也无内容**

展开式（`a4_C` 机检）：`certPeak = (b+1)+(u+1)+(u+1)+8(u+2)²`，`enumPeakAdd = (b+2)+(2u+2+8(u+2)²)`，
`b=q.eval n`、`u=b^K+K` —— **两边都是四项纯和，无 `max`**，相差恰 1，`ring` 精确。
所以没有“隐藏 max 残余”，也不是不等式蒙混；但它是**定义换写法的算术**：`enumPeakAdd` 定义即 `certPeak+1` 的重排，
§1 的“关键恒等”零数学内容，别当定理卖。真正带 `max` 的 `enumPeak`（CertEnumTM:199）无消费者 ⇒ 见 §7。

## 5. §D `configCount` 上界 —— **承重，但“最优”没人证**

反向（`⇐`）必须用它：`run_eq_of_accept M hacc (configCount k m s) htT`（AcceptBridge:145）要用 `t ≤ configCount`
把“`run t` 是接受态”搬到 `run configCount`。删成裸 `∃ t` 后 `omega` 在 :145 直接给反例（`a4_D_bare3`）；
`configCount + 1` 也挂（`runInSpace` 恰在该点取值，跳不过去）。但它是 `acceptsInSpace` **定义自带**的
（SpaceSim:64），且“够用”靠仓库**未形式化**的鸽笼论证。⇒ 不可删，谈不上最优。

## 6. 装饰前提（3）/ 可弱化（2+1）/ 名不副实（1）

**装饰**
- **D1** `twoStage_le_enumPeak` 的 `h1`：只用 `h2` + `enumWork_le_enumPeak`（`a4_D3` exit 0）。`k1` 仍要（在 `run k1 cfg`）。
- **D2** `certVerify_run_cost` 的 `hk`、`hm`：`simCells_bound_of_configCount` 不碰它们，`certVerify_cost` 原样转手
  （`a4_cv_nohkm` exit 0）—— **4 参里 2 个白带**。
- **D3** `reuse_invariant_fails_real` 的 `h1`：结论写成「第一相出口 < 第二相终点」后 `h1` 完全不需要（`a4_reuse2`）。

**可弱化**
- **W1** `real_u_gt_b`（:178）：`hb : 2 ≤ b` → **`1 ≤ b`**（`a4_W7` exit 0）。
- **W2** 同条 `h2 : b^K+K+2 ≤ …` → 最弱「第一相出口 < 第二相终点」；数字挪到充分条件层。
- **W3**（收紧）**`h2` 把要解释的现象当前提**：它直接假设验证相终点已到 `b^K+K+2`。头注说“越界发生在第二相
  写下验证机带子的那次延长”，但**无任何定理**证验证相确实写到 `u+2`。该条实际内容 = `第二相终点 > 第一相出口 ⇒ 不变式假`。
  真要“落地”，需补「验证机带子 ≥ u+2」的机器级下界（现无）。

**名不副实**
- **M1** `certVerify_cost` 注释说两项“可直接塞进 `certPeak` 的 `(u+1)` 与 `8(W+1)²`”：第一项 =
  `cellsUsed_run_le`（空间 ≤ 入口+步数）代入 `步数 = configCount = k(S+1)(m+1)^S+1`，**关于 `S` 是指数**；
  `S=u=100` 时 ≥ `2·101·3^100`，而 `(u+1)=101`（`a4_C` 数值例）。且它用**无闸门 `run`**，不是 `runInSpace`，
  根本没用到「验证机以 `S` 为预算」。⇒ 装不进 `certPeak`。第二项 `8(W+1)²` 是真的。

## 7. 孤儿定理（不是装饰前提，是没人用）

`enumPeak` 整链（`enumPeak_le_certPeak`、`enumPeak_le_pow`、`twoStage_le_enumPeak`、`enum_stage/work_space_le_certPeak`、
`eval_out_block_le_certPeak`、`counter/work_stage_le_enumPeak`）、`phase_space_le`、`extendCount_le`、
`enumPeakAdd_le_certPeak_succ`（`le_of_eq` 包装）——全库无消费者。`AcceptBridge.lean`、`CertVerifyTM.lean` 本身也
**没有任何文件 import**（今天新写的叶子件）。不影响正确性，但说明“最后五件”目前是**未接线零件**。

## 8. 不确定 / 没机检

- `configCount` 能否换更小（需鸽笼：空间 ≤ s 跑 `t` 步必重复格局）——仓库没这条，未做。
- `certVerify_cost` 第一项在 `S ≤ log_m u` 时能否装进 `(u+1)`：未机检。
- `growTM` 与 `enumPeak` 两相只是**同构类比**；把 `enumPeak` 的 `max` 接到真机器的定理不存在（无消费者）。
- `reuse_invariant_fails_of_capacity` 的 `hbu` 能否再弱：未查（结论几乎是其算术外衣）。

## 附录：探针（全在 `/tmp`，已删；`export PATH="$HOME/.elan/bin:$PATH"` 后 `lake env lean`）

- 基线：`a4_ab`（AcceptBridge 整份，0 err）、`a4_cv`（CertVerifyTM 整份，0 err）、`a4_core`（三条 olean 件 + §A example，0 err）
- §A：`a4_A_zerophase`（k1=0 时错 claim 成立，过）　§C：`a4_C`（两个 unfold + 数值例，过）
- §B：`a4_B_full`（`#eval`=true/false/true；`wBad_not_codeQuery`、`noCheck_spec_false` 均过）
- §D：`a4_D_bare3`（裸 `∃ t`：:145 omega 反例）、`a4_D_plus1`（`+1` 亦挂）
- 其他：`a4_D3`（删 h1 过）、`a4_cv_nohkm`（删 hk/hm 过）、`a4_reuse2`（最弱版过）、`a4_W7`（`1≤b` 过）、`a4_hne`（承重，挂）

未 `lake build`、未跑 `tools/gate.sh`、未动 `.lake`、仓库内未新建任何 `.lean`。本轮 token 约 12–14 万。
