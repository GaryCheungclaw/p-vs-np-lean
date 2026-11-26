# NOTES · `Collapse.lean:109` 到底还差什么（2026-11-26 21:5x，coll_261126）

> 本文件是**缺口清单**，不是进度报告。目标陈述原样放在下面，**不许弱化**。

## 0. 陈述（逐字，`PvsNP/Collapse.lean:109`）

```lean
theorem exists_slice_space_decider (j : ℕ) (q : ℕ[X]) :
    ∃ s : SpaceDecider,
      ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

四格自由量：`s.k`（状态数）、`s.m`（字母表大小）、`s.M`（机器本体）、`s.d`（空间预算指数），
外加一条**语义**（`acceptsInSpace` 等于真判定）。本批交付 `PvsNP/CollapseFinal.lean`
（零 sorry、零 admit，公理只有 `propext / Classical.choice / Quot.sound`）：

| 名字 | 内容 |
|---|---|
| `PvsNP.CollapseFinal.SliceGap` / `sliceGap_verbatim` | 把 109 行抄成定义，并让 Lean 核对抄得一字不差 |
| `PvsNP.CollapseFinal.exists_d_of_poly_space_steps` | **`d` 免费**：单步空间 ≤ `sp.eval n`、总步数 ≤ `tp.eval n`、`T x` 内停机 ⇒ 单一 `d` |
| `PvsNP.CollapseFinal.exists_fin_form` | **`k`/`m` 免费**：`TM (Qb ⊕ Fin 6) (Option Bool)` → `TM (Fin k) (Fin 3)`，逐字同判定 |
| `PvsNP.TM.swapOut` / `TM.swapOut_run` / `TM.swapOut_accept_iff` | **极性免费**：换 `accept`/`reject` 两字段，轨迹逐字不变 |
| `PvsNP.CollapseFinal.VerifierSimulation` | 把「M + 三条账 + 语义」写成一个显式 `Prop` 束（**全部剩余内容**） |
| `PvsNP.CollapseFinal.sliceGap_of_simulation` / `CertificateEnumGap` | 束 ⇒ 109 行陈述（充分条件，不弱化目标） |

## 1. 表格：要填的东西 / 现在有什么 / 缺什么 / 谁补

| # | 要填的东西 | 现在有什么（机器检查过） | 缺什么 | 该由哪条线补 |
|---|---|---|---|---|
| 1 | `s.d` | `exists_plan_two`（两个多项式 → 单一 `D`）+ `Budget.enum_total_budget`（`2^(q.eval n)·(…) ≤ configCount`，**`m` 是多项式也吃得下**）+ 本批 `exists_d_of_poly_space_steps` | **无**（只要机器在、账对） | ✅ 已收口（T8/T9 算术） |
| 2 | `s.k` | `exists_fin_form`（`k = Fintype.card (Qb ⊕ Fin 6)`）+ `TM.reindex` + `acceptsInSpaceBound_reindex` | **无** | ✅ 已收口 |
| 3 | `s.m` | `Instantiate.optBoolToFin` / `Instantiate.acceptsInSpaceBound_toFin`（`Option Bool` 三符号 → `Fin 3`，空间一格不差） | **无**（`m = 3` 就是真机的符号数） | ✅ 已收口 |
| 4 | 外层「候选枚举机」的**串联** | `EnumLoop.loopTM` + `EnumLoop.loop_decides`；**接口已是能用的那版**：`EnumInner.Bpar_not_cleanHaltsB` 证明老的逐字回原位接口对真验证器**不成立**，`EnumLoopBlanks.loop_decidesPT` 已换成「在家伙 + 尾随空白」并对该接口重证判定定理；补空白/剥离 `EnumClose.closeTM`、`EnumStrip.stripTM`；铺带 `LayoutTape.layoutTM` + `layoutTM_padded` | ①这几台**串成一台**（`seq` 全链，含 `initWorkTM` 与输入解析 `m = q.eval |x|`，`LenPrinter.lenPrinter` 只是零件）；②**终点空间账**：`SpaceBoundTM.loopTM_*_halt_space` 只到 `≤ m+2`（`m` = 候选长），要把它换成 `≤ Cs·(|x|+1)^Ds`（`m = q.eval|x|` 是多项式，算术已有，账要重写） | T9 总装（T9Loop2/T9Loop3 的 `seekSlot`/mirror 已补齐轮间回游标） |
| 5 | 内层「验证器模拟」 | `ChainJoin.joinTM = StepB.oneStep ▸ StepChain12.phase12`（**一步**仿真，263 步，带 `Padded` 落点）；`PolyLayout.Legal`/`canon` 把段长物理钉死；`PolyLayout.perRound_stepsOnInput_of_space` 给出「每趟步数是多项式」（吃内层 `SpaceDecider` 的空间多项式） | ①**模拟主循环**（重复一步机直到内层机 halt，步数 = `queryBudget j m`）——`StepB` 只有「一步」；②`T9Loop3` 里 `hlink` 的**真缺口**：`oneStepOut ≠ oneStepIn`（`skOut_right_ne_entry_right`），缺一段「查表阶段把右文格子串补出来」的机器 | T3/T9 总装（**最大的一块**） |
| 6 | **ask 应答设备** | oracle 层有：`SpaceBound3.boundedOracle` + `spaceLangBD_mem_OracleP`（给的是「相对 P 机」`∈ OracleP A_D`，**不是** `SpaceDecider`） | **TM 层完全没有**：检测 `ask` 态 → 取 `buf` → `tagDecode` → 跑子 `SpaceDecider` 于 `|z|^D + D` → 写回答案位，以及这条的**自指空间账**（子调用空间 ≤ 外层多项式预算） | 全新（HardSlice/SpaceBound3 只能算半个） |
| 7 | 语义 `hsem`（接受 ⟺ `sliceLang`，双向） | `EnumLoop.loop_decides` / `loop_decidesPT`（loop 接受 ⟺ ∃ 被**拒**候选）+ 本批 `TM.swapOut`（极性两字段互换，轨迹不变）+ `Collapse.mem_sliceLang_iff_exists_relative` | 把「被拒候选」接成「`relLang` 为真的证书」——需要 #6 的应答设备 + `enumDecider` 的 OTM 语义（`Interp` 里 `#6` 那台解释器） | 组装（跟 #5/#6 一起） |

## 2. 三个问题的答案

**Q1：现在「已经能填」的变量有哪几个？** → `s.d`、`s.k`、`s.m` 三个，**且都是免费的**（定理见上）。
`d` 的显式形状仍是 `routeBd`/`exists_plan_two` 给的 `D`（由空间、步数两个多项式的系数与次数决定）；
`k = |Qb| + 6`；`m = 3`。剩下**填不了的是 `s.M` 本体和那一半语义**。

**Q2：还差几条？** → **4 条**，按「定义 / 定理 / 机器」分：

1. **【机器】外层候选枚举的串联** —— 零件全在（`loopTM`/`closeTM`/`stripTM`/`layoutTM`/`initWorkTM`），
   缺「串成一台 + 输入解析」；外加一条**【定理】终点空间账**（把 `≤ m+2` 换成 `≤ Cs(|x|+1)^Ds`）。
2. **【机器】内层验证器模拟的主循环** —— 现有 `joinTM` 只做**一步**；缺「重复到 halt」的循环机，
   以及 **`hlink` 缺的那一格**（`T9Loop3` 已把它写成机器检查的负结果，需补查表阶段的一段）。
3. **【定义 + 机器】ask 应答设备（自指核心）** —— TM 层零基础；这一条是 `NP^{PSPACE} ⊆ PSPACE`
   的真正内容，也是唯一「没有半成品」的一条。
4. **【定理】语义 `hsem` 的双向** —— 靠 #2/#3 才能落地；极性那半边已由 `TM.swapOut` 解决。

**Q3：整个项目离 `bgs_collapse` 零 sorry 还差多少工作量？**

- **代码量级 ≈ 3.5k–7k 行**新 Lean（其中 #2 ≈ 1.5k–3k、#3 ≈ 1k–2k、#1 ≈ 0.8k–1.5k、#4 ≈ 0.3k–0.6k）。
- **机器数量级 = 3 台**（外层串联机、内层模拟循环机、ask 应答驱动），另加 1 段「查表补格」子机。
- **定理数量级 ≈ 40–60 条**（大多是「run/space/halted 的搬运与合成」，不是新数学）。
- 参考速度：仓库现有 51.4k 行、近两天每天 ~145 次提交；但**这几条恰好是历史上最慢的部分**
  （T3 链两天才把「一步仿真」做成）。诚实口径：**不是「再补三条引理」，是「再造三台机器」**。

## 3. 不许哄的三条

1. `exists_slice_space_decider` **仍然 `sorry`**；本批只把它的**四格拆清楚**，并证明其中三格免费。
2. `CertificateEnumGap` **严格强于**目标（它额外要求多项式空间与停机），所以「假设它」不是
   「弱化陈述再假装证完」—— 它是缺口本身的名字。
3. `d`/`k`/`m` 的「能填」都带前提（机器在、`hspace/hstep/hhalt` 成立）。**没有任何一条**
   接近「`bgs_collapse` 已通」。
