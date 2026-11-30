# L255 · A 路线后半段设计卡：`PSPACE ⊆ P^{A}` 到底要建什么

> 2026-11-30 · 新文件 `PvsNP/CollapseReductionPlan.lean`（8 条真引理全绿，公理 ⊆ `{propext, Classical.choice, Quot.sound}`，零 `sorry`/`admit`）。
> **未改任何既有 `.lean`**，未 `lake build`（仅 `lake env lean` 单文件）。
> 只读：`NOTES_L239_COLLAPSEGAP.md` + `grep ≤ₚ/polyReduce/ManyOne/reduction`（**结果：无归约理论**）+ 顺藤摸出的 `CodeOracleRoute.lean` / `CodePrinter.lean` / `SpaceBound3.lean` / `OracleInPSPACE.lean`。

## 0 一句话结论

**后半段不需要建一般归约理论。** 仓库里已有 A 路线的正确 oracle —— `codeOracle2`（查询串**自带机器代码 + 输入 + 一元空间预算**），并且 `PSPACE ⊆ P^A` 的**义务形状**已被本卡证成定理：

> `PSPACE ⊆ P^{codeOracle2}` ⟺ **每台 `SpaceDecider`** 都有一台多项式时间 OTM，问对**唯一一句** `codeQuery s x (|x|^s.d + s.d)`。

要建的只剩「打印机」：`CodePrinter.lean` 已有 360 行骨架（`oseq (queryChainOTM) (codeEmitOTM)` + 空输入守卫），缺的是 **(a) decides 定理**、**(b) 步数闭式**。**没有一台机器要为 `PSPACE ⊆ P^A` 之外的抽象归约再造。**
唯一真正贵的机器是**通用空间有界模拟机**（`CodeQuerySim`），而且它被**两半共用**（见 §4 P5）。

## 0.5 ⚠️ 与 L254（`PvsNP/CollapseFixOracle.lean`，进行中）的冲突提醒

L254 正在建 `fixedOracle i₀`（`tagEncode i₀ x` 才认，其余 tag 全 `false`）——这是 L239 的原始建议。**它的前半（`NP^{fixedOracle i₀} ⊆ PSPACE`）确实便宜；但后半 `PSPACE ⊆ P^{fixedOracle i₀}` 对「任意固定 `i₀`」是假命题**：

- 一台固定机的语言 `deciderLang i₀` 不必是 PSPACE-难的。取 `i₀` = 恒拒绝机，则 `P^{fixedOracle i₀} = P`，而若 `P = PSPACE` 早就 `P = NP` 了 —— 所以 `PSPACE ⊆ P^{fixedOracle i₀}` **一般不成立**。
- 它只在 `i₀` 被**额外要求是 PSPACE-完全**时才成立，而那正是要证「`PSPACE ⊆ P^{i₀}`」本身 ⇒ 循环，除非另证完全性（一般 `≤ₚ` + 硬语言，2000–4000 行）。
- 所以 L254 若在文末把「还差 `PSPACE ⊆ P^{fixedOracle i₀}`」写成义务，那条义务**多半永远填不上**（不是工作量问题，是陈述在多数 `i₀` 上为假）。

⇒ `codeOracle2` 不是「另一种选择」，而是**同一目标下唯一自洽的 oracle 选型**：查询自带代码 + 一元预算，使「归约」退化成打印、同时保证 `A ∈ PSPACE`（固定次数）。建议 L254 的前半结果保留，后半换接到 `codeOracle2`（本卡的 `pspace_subset_oracleP_iff` 直接可用）。

## 1 审计：仓库里已有什么（别重造）

| 资产 | 位置 | 状态 | 对后半段的用途 |
|---|---|---|---|
| `≤ₚ` / `polyReduce` / `ManyOne` / 归约机 | — | **不存在**（grep 零命中） | 见 §2：**可以不建** |
| `OracleP A`（`ODecidesInTime` + 多项式步数） | `Relativization.lean:115` | ✅ | `PSPACE ⊆ P^A` 的**陈述载体**，本身就是「多项式时间可问出」 |
| `codeQuery s z S` / `codeQuery_inj` / `codeQuery_budget_lt_length` | `CodeOracleRoute.lean` | ✅ | 查询编码 + 自定界 + **预算 < 查询长度**（这就是 `upspaceOracle` 缺的那条） |
| `codeOracle2` / `codeOracle2_codeQuery`（点值等式） | 同上 | ✅ | 一句查询的答案 = 「那台机在那个预算下接受」，**逐字对上 `PSPACE` 口径** |
| 打印机骨架 `codePrinterOTM`：守卫 ▸ `oseq (queryChainOTM (s.d+1)) (codeEmitOTM (codeTail s))` | `CodePrinter.lean`（360 行） | 🔶 骨架 + 守卫一步 + 内层 `run` 有 | **缺 decides + 步数闭式** |
| 一元打印砖：`lenPrinter` / `padQueryOTM` / `emitOTM` / `tagEmitOTM` / `OCat.oseq` / `run_oseq` | 各自文件 | ✅ | 打印机的零件，全在 |
| `codeOracle2Lang ∈ PSPACE ↔ CodeQuerySim`（**无条件 ⇔**） | `OracleInPSPACE.lean:305` | ✅ | 把「`A ∈ PSPACE`」精确钉成**一台通用模拟机** |
| `pspaceOracle_eq_pspace` / `SpaceInterp`（`PSPACE^A ⊆ PSPACE` 的条件版） | `OracleInPSPACE.lean:432` | ✅（前提写在语句里） | NP 半边的形状 |
| `PSPACED D ⊆ PSPACE ∩ OracleP (boundedOracle D)` | `SpaceBound3.lean` | ✅ | **方案 B（限次 D）**；文件自己写明 `PSPACE ⊆ P^{A_D}` **证不出来、方向是错的** |
| `bgs_collapse_of_pspace_and_slice` / `codeOracle_route_of_slice` | `AnsMachine.lean:333`、`CodeOracleRoute.lean:133` | ✅ | 装配：两条义务 ⇒ `∃A, P^A = NP^A` |

**两个关键判断（推翻/精化了 L239 §4 的建议）**

1. **L239 建议「固定判定器 `i₀`」——方向对，形态要改。** 固定 `i₀` ⇒ `A ∈ PSPACE` 免费（它就是 `spaceLang i₀`），但 `PSPACE ⊆ P^{i₀}` 需要 `i₀` 是 **PSPACE-完全**，即一般 `≤ₚ` + 完全性（`PROJECT_STATUS.md` 估 2000–4000 行）。
2. **`codeOracle2` 把这一半的成本抹掉了。** 因为预算**写在查询里且是一元的**，「归约」退化成**照抄输入 + 打一元预算 + 贴代码尾**——不需要任何 `≤ₚ` 理论、不需要完全性、不需要 TQBF。这正是 `SpaceBound3` 里 `boundedOracle`（按编号查、预算不在查询里）做不到的：那个 oracle 的答案要 `|x|^{d_i}` 空间、`d_i` 无界 ⇒ 不在 `PSPACE`，且 `PSPACE ⊆ P^{A_D}` 是**假方向**。

## 2 「最小可行归约理论」设计

### 版本 1（推荐，**零新理论**）：oracle-hardness 形式

`PSPACE ⊆ P^A` 直接写成 `PSPACE ⊆ OracleP A`（这就是定义，不需要 `≤ₚ`）。
「归约」= 一台 OTM + **一句**查询。义务形状：

```
PrinterObligation s M p :=
  ∀ x, (M.orun codeOracle2 (p.eval |x|) (M.oinit x)).cfg.state = M.accept
        ↔ codeOracle2 (codeQuery s x (|x|^s.d + s.d)) = true
```

- **纯逻辑部分（本卡已全部证完，0 欠账）：**
  - `mem_PSPACE_iff_exists_decider`：`PSPACE` = 全体 `deciderLang` 之并（`Set.ext`，3 行）
  - `pspace_subset_oracleP_iff`：`PSPACE ⊆ P^A` ⟺ **逐台** `deciderLang s ∈ P^A` ← **后半段「要证几条」的答案**
  - `deciderLang_mem_OracleP_of_printer`：义务 + 停机 ⇒ `∈ OracleP`（唯一展开点 `codeOracle2_codeQuery`）
  - `pspace_subset_OracleP_of_printers`：一族打印机 ⇒ `PSPACE ⊆ P^{codeOracle2}`（纯组装）
  - `collapse_of_printers_and_slice`：接上 `SliceGapFor codeOracle2` ⇒ BGS 坍缩
- **必须造的机器（全部集中在「打印机」）：** `codePrinterOTM s` 的 **decides** 与 **步数**。
  零件都现成（`queryChainOTM` 打印 `1^{|x|} 0 ++ x ++ 1^S 0`，`codeEmitOTM` 续常数尾，`OCat` 做顺序复合）。
- **不需要造：** 任何通用归约机、输出编码、完全性证明。

### 版本 2（经典 `≤ₚ`，**只在要「通用完全性引理」时才值得**）

若 Gary 要论文里出现「PSPACE-完全 ⇒ `PSPACE ⊆ P^A`」这种**可复用**引理（例如还要走 TQBF），才建：

- `≤ₚ` 精确定义：**用现有 `OTM` 做 transducer**，必须补一条**输出约定**（机器把 `f(x)` 写进带/缓冲的编码），这是仓库**没有**的东西（`OCat` 只有顺序复合 `oseq`，无「读回输出」）。
- 三条基本引理与成本：
  | 引理 | 成本 | 说明 |
  |---|---|---|
  | `≤ₚ` refl | **便宜** | 恒等/复制机：`emitOTM` 已在，只需把输入抄进缓冲并停机 |
  | `≤ₚ` trans | **不便宜** | 顺序复合 `OCat.oseq` 已有（**不是嵌套**，所以比 OTM 解释器便宜）；真成本在「输出编码 + 第二台读回」这套约定 |
  | `≤ₚ` 保 `P` | **中等** | 纯逻辑 + 复用 `oseq` 的 run 闭式；要额外记步数相加 |
- 结论：版本 2 ≈ **2–3 卡**，且**只在走 TQBF/完全性时才回本**。走 `codeOracle2` 则纯属浪费。

## 3 BGS 骨架逐步映射（我们这套形式化里每步是什么/缺什么）

| BGS 步骤 | 本仓库对应 | 状态 |
|---|---|---|
| 选 `A`：PSPACE-完全（经典） | `A := codeOracle2`（查询自带代码 + 一元预算） | ✅ 已定义，点值等式已证 |
| (i) `A ∈ PSPACE` | `codeOracle2Lang ∈ PSPACE ↔ CodeQuerySim`（**无条件 ⇔**） | 🔶 等价已钉死；缺**那台通用模拟机**（= P5） |
| (ii) `PSPACE ⊆ P^A` | 逐台 `PrinterObligation`（本卡钉死形状） | 🔶 缺 decides + 步数（P2/P3） |
| (iii) `NP^A ⊆ PSPACE` | `SpaceInterp` / `pspaceOracle_eq_pspace`；内联的正是**同一台**通用模拟机 | 🔶 另一条线在做；**与 (i) 共用 P5** |
| (iv) 装配 `P^A = NP^A` | `codeOracle_route_of_slice` / `bgs_collapse_of_pspace_and_slice` | ✅ 零新机器 |

**唯一机器级缺口 = 通用空间有界模拟机。** 它同时是 (i) 的成员资格和 (iii) 的内联核心 ——
所以**两半不是各付一次**，是**一次付清、两处使用**。这是本卡对总预算最重要的修正。

为什么 `codeOracle2` 的模拟是「固定次数」而 `upspaceOracle` 不是（数学内核，写清给下一棒）：

- 查询串 `w` 自带预算 `S`，且 `S < |w|`（`codeQuery_budget_lt_length`），代码尾 `|codeTail s| ≤ |w|`；
- 模拟那台机的配置 ≤ `S` 格、状态/字母表参数都 ≤ `|w|`，计数到 `configCount ≤ k·(S+1)·(m+1)^S` 只需 `O(S·log m)` 位；
- 总空间 `≤ c·|w|^2` ⇒ **存在固定次数 `d₀`（≈3）的 `SpaceDecider`** ⇒ `A ∈ PSPACE` 可成立。
- 反面：`upspaceOracle` 的 `∃ i` 让被问编号的 `d_i` **无上界**（`spaceDeciderOf_d_unbounded`），单一句查询就要 `|x|^{d_i}` 空间 ⇒ **不存在**统一次数 ⇒ 不在 `PSPACE` ⇒（L239 §2）那条 `sorry` 语义为假。

## 4 分卡计划（后半段 5–6 张卡）

| 卡 | 内容 | 成本 | 贵在哪 / 风险 |
|---|---|---|---|
| **P1（本卡）** | 义务形状：逐台化 + `PrinterObligation` + 总装 + 查询尺寸账 | **0.3 卡 ✅ 已完成** | — |
| **P2** | `codePrinterOTM` 的 **decides**：守卫 + chain + emit 三段 `run` 接起来 ⇒ `state = accept ↔ x ∈ deciderLang s` | 0.5 卡 | 纯语义，步数账可不碰（只要「跑到 halt 时状态对」）；`codePrinterInner_run` 已有 |
| **P3** | 打印机**步数闭式** `≤ p.eval |x|`，`p = C(c)·(X+1)^{s.d+2}` | **1 卡（第二贵）** | `queryChainOTM` 打 `1^{|x|^{d+1}}` 一元块 = `Θ(|x|^{d+1})` 步；`CountedChain`/`PolySteps`/`PowTM` 可复用，但闭式拼接琐碎 |
| **P4** | 边界：空输入守卫、`s.d = 0`、`x` 极短 | 0.4 卡 | `codePrinterOTM_guard_empty` 已有；只需与 `deciderLang` 在 `x=[]` 上对齐 |
| **P5** | **通用空间有界模拟机**（`CodeQuerySim`）：PSPACE 内跑「解码 + 按预算 S 模拟」 | **1.5–2 卡（最贵）** | 复用 `InterpB/InlineSimSpecB` 段 1（`budget_absorb`）与 `simCells_poly`；**它同时供 (i) 和 (iii)** |
| **P6** | 收尾：`PSPACE ⊆ P^{codeOracle2}` 接线 + `AxiomsReport`/`STATUS` 更新 + 全量审计 | 0.5 卡 | 纯组装，但必须 `#print axioms` 每一条 |

**最贵 = P5（通用模拟）**，其次 **P3（步数闭式）**。
**只想要「定理形状」的最小闭环 = P2 + P5 + P6**（P3/P4 可在审计里注明「步数账未闭」而不阻塞语义定理？不行 —— `OracleP` 定义要步数上界，故 P3 必须做，只是可以用粗界）。

## 5 本卡顺手证掉的真引理（`PvsNP/CollapseReductionPlan.lean`）

| 引理 | 内容 |
|---|---|
| `deciderLang` / `deciderLang_mem_PSPACE` | 单台 decider 的语言 ∈ `PSPACE` |
| `mem_PSPACE_iff_exists_decider` | `PSPACE` = 全体 `deciderLang` 之并 |
| **`pspace_subset_oracleP_iff`** | `PSPACE ⊆ P^A` ⟺ 逐台 `deciderLang s ∈ P^A`（**后半段要证几条**的答案） |
| **`PrinterObligation`**（`def`） | 打印机义务的**精确形状**（一句查询 + 预算 `|x|^{s.d}+s.d`） |
| **`deciderLang_mem_OracleP_of_printer`** | 义务 + 停机 ⇒ `deciderLang s ∈ OracleP codeOracle2` |
| **`pspace_subset_OracleP_of_printers`** | 一族打印机 ⇒ `PSPACE ⊆ P^{codeOracle2}`（纯组装，非缺口） |
| `collapse_of_printers_and_slice` | 上面的 + `SliceGapFor` ⇒ `∃A, P^A = NP^A` |
| `codeQuery_len_eq` / `codeQuery_len_eq'` | 查询尺寸 `= 2|x| + |x|^d + d + |tail| + 2`（步数账的入口；步数本身要 P3） |

## 6 给 Gary 的两个判断（要拍板的地方）

1. **A 路线的正确形态 = 「查询自带代码 + 一元预算」（`codeOracle2`），不是「固定判定器 `i₀`」。**
   固定的 `i₀` 会把成本推到 PSPACE-完全性（2000–4000 行）；`codeOracle2` 把它降到一台打印机（`PROJECT_STATUS` 估 400–800 行）。
2. **「两半共用一台通用模拟机」** ⇒ 总价不是「4 卡 + 5 卡」，而是 **一台 P5 + 两处组装**。若另一条线（NP 半边）也在造模拟机，**必须先对齐，别造两台**（`AGENTS.md` 重复派线的教训）。

## 7 红线自检

- 零 `sorry` / `admit`：✅（`#print axioms` 无 `sorryAx`）
- 公理 ⊆ `{propext, Classical.choice, Quot.sound}`：✅
- 未改既有 `.lean`：✅（只新增 `CollapseReductionPlan.lean`）
- 未 `lake build`：✅（`lake env lean` 单文件）
- 没写假定理：✅ 只证了「并的刻画」「义务 ⇒ 成员」「一族 ⇒ 子集」这类**真**的组装事实；
  **没有**声称 `PSPACE ⊆ OracleP codeOracle2` 成立（那是 P1–P6 的活，陈述里写成义务）。
