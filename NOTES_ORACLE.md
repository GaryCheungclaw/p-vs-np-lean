# NOTES · 缺口 #3：ask 应答设备（自指的核心）— 判定报告

> 本批只干一件事：**诚实地判定这条路有多硬**，外加一台能真跑的最小原型。
> 全部代码在 `PvsNP/OracleAsk.lean`（零 sorry、零 admit，公理只 `propext / Classical.choice / Quot.sound`）。

## 0. 一句话结论

**按现在这个 oracle（`upspaceOracle`），这台设备在多项式空间里做不成 —— 而且不是「难证」，是「方向不对」。**
`Collapse.lean:109` 的 `sorry` 里，真正卡住的不是「自指的哲学」，而是一条**数量级不匹配**：
设备要跑内层机器，空间是 `|z|^{d_i}`，而 `d_i` 关于编号 `i` **无界**（`enumSpaceDecider_d_unbounded`），
查询编号却只受 `poly(|x|)` 限制 ⇒ **需要的空间是`|x|`的指数级**，任何固定多项式预算 `|x|^D + D` 都盖不住
（`query_space_unbounded` 已机器检查）。

## 1. `Collapse.lean:109` 对 ask 设备的精确要求（逐条，不弱化）

109 行原文要的是：

```
∃ s : SpaceDecider, ∀ x,
  acceptsInSpace s.M x (|x| ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

拆成 Lean 里钉死的四条（本批 §1）：

| # | 要求 | Lean 里叫什么 | 内容 |
|---|---|---|---|
| R0 | **形态** | `SliceSpec` / `sliceGap_iff_exists_sliceSpec` | `s` 是 `SpaceDecider`：**单带、无 oracle**（`TM (Fin k) (Fin m)`）、`k m d` 是三个自然数。没有 `ask` 态、没有缓冲区 —— 所以「应答」必须**内联成一台普通机器** |
| R1 | **解析** | `IsTag` / `tagDecode_tagEncode` | 查询串是 `tagEncode i z = 1^i 0 1 z`；设备要能认出来、拆回 `(i, z)` |
| R2 | **回放（自指核心）** | `query_truth`（= `upspaceOracle_tag_iff`） | 在 tag 上必须复现 `acceptsInSpace (enumSpaceDecider i).M z (|z| ^ d_i + d_i)` —— 即**跑第 i 台机器**。这就是「我能算这台机器跑不跑得下来吗」 |
| R3 | **预算** | `query_space_unbounded` | 整台设备只许用 `|x|^D + D`；而 R2 的空间需求是 `|z|^{d_i} + d_i`，**对任何 `D` 都有 tag 超预算** |
| R4 | **统一** | 109 的 `∀ j q` | 同一个 `s.d` 要对该 slice 的**所有** `x` 有效；而 109 对**所有** `j, q` 成立 ⇒ 设备得替所有内层机器应答 |

两条「忠实性」写法（§1）：

* `AnswersUpspace (O) : Prop` = `∀ w, O w = upspaceOracle w` —— **点值等式**，不搞「只在可达缓冲上对」的折扣；
* `AnswersUpspaceInSpace (D)` = 存在**一台**机器、用**一个固定的** `n^D + D`，按 `ComputesBoolInSpace` 停机并答对
  （`ComputesBoolInSpace` 比 `acceptsInSpace = true` 更严：要求预算内**停机**且答案对）。

## 2. 原型做到哪一步？摸到了什么硬墙

### 2.1 做成的两块

**（a）退化实例：`sliceGap_of_rejectTM`**
内层机器取「一律拒绝」的那台（`rejectOTM`）⇒ `sliceLang j₀ q = ∅`，见证机 `rejectTM`、`d = 1`。
109 在这个 `j₀` 上**真成立**，零 sorry。自指含量 = 0，作用只有一个：证明定义链（OTM → `sliceLang` → `SpaceDecider`）是通的。

**（b）解析这一条：`tagScanTM` + `tagScan_decides`**
`IsTag` 的判据（`isTagB`、`scanModeN_spec`、`isTagB_iff`）在纯函数层做完；
真机 `tagScanTM`（`Fin 6` 状态、`Fin 3` 字母表）给出**显式轨迹** `tagScan_scan`、空白步 `tagScan_step_blank`、
和判定定理：

```
tagScan_decides : acceptsInSpace tagScanTM x (|x|^3 + 3) = true ↔ IsTag x
```

配套的四条一般空间引理（`TM.space_move_le` / `TM.space_step_le` / `TM.space_run_le` / `TM.space_init_le`）可复用。
`#eval` 抽样（`[false,true]`→`4`=accept、`[false,false]`→`5`=reject）与定理一致。

### 2.2 硬墙：不在解析，在 R2

* 解析（R1）：4 个活状态的扫描机，**~250 行**证明，痛点在 `Fin` 证明项与 `runInSpace` 接口，但**是机械的**。
* 回放（R2）：需要一台**通用解释器** —— 把编号 `i` 变成机器描述，再在带上跑它、还要复用空间。
  仓库里现成的碎片：`LookupTM`(907 行)、`StepA`(1246 行)、`T9Loop*` 一整串，而 T3 链两天才做出**一步**仿真。
  109 要的是「跑到 halt」的主循环 + 查表补格 + 空间复用 ⇒ **1k–2k 行新机器**，与 `NOTES_COLLAPSE_FINAL` 的估计吻合。
* 更硬的一堵墙：即便把解释器做出来，R3 也过不去（见 §3）。**所以这一格的钱花了也换不来 109。**

## 3. 它在多项式空间里做得成吗？

**不能**（对 `upspaceOracle`）。理由链，每一步都有机器检查的落点：

1. `upspaceOracle` 在 tag 上的真值 = 「第 `i` 台 PSPACE 机器按**它自己的**指数 `d_i` 跑」（`query_truth`）。
2. `d_i` 关于 `i` 无界：`enumSpaceDecider_d_unbounded : ∀ D, ∃ i, D < d_i`。
3. **数量级不匹配**：`query_space_unbounded : ∀ D, ∃ i z, |z|^D + D < |z|^{d_i} + d_i`。
   取 `|z| = 2` 就是 `2^D + D < 2^{D+1} + (D+1)`，随 `D` 无限拉开。
   ⇒ 单带机上，忠实回答一个查询的空间 ≈ `|z|^{d_i}`，**指数级**（`d_i ~ i ~ poly(|x|)` 时就是 `2^{poly}`）。
4. 于是：**任何固定的多项式预算都盖不住某些 tag**。这不是「还没证」，是「按这个 A 不可能」。

### 还有一条更早的坎（计算性，不是空间）

`upspaceOracle` 用的是 `enumSpaceDecider = Classical.choose (exists_surjective_nat SpaceDecider)` ——
**非可计算的枚举**。一台有限机器要复现它，必须能把 `i` 变成机器描述；这要求枚举是可计算的
（`SpaceEnum.spaceDeciderOf` 那条路是可计算的）。否则连「存在一台机器」都拿不出来 ——
这是**类型层面**的问题：不是难证，是**根本写不出来**。

### 严格化的剩余成本（诚实清单）

要把它变成「定理：`∄ s`」，还差两件（都不轻）：

* **(a) 造一台会问高次 tag 的内层 OTM** —— 计数器 + 写 tag + ask，估计 300–600 行（中等）；
* **(b) 空间层级定理** —— 「`|z|^{d_i}` 空间可判、`|z|^D` 空间不可判」的形式化，仓库**零基础**，估计 2k+ 行。

所以现在的口径是：**结论方向确定（不能），形式化否定暂缺**。

### 补：截断救不了

把指数截到常数 `D`（`SpaceBound3.boundedOracle` 的路子）给出的**不是** `upspaceOracle`：
`upspaceOracleTrunc_ne : ∀ D, upspaceOracleTrunc D ≠ upspaceOracle`
（用「全接受」机器 + 指数 `D+1` 作反例）。所以「截断 ⇒ 多项式空间」这条捷径**换掉了 `collapseA`**，
`SpaceBound3` 那半边的正结果搬不到 109 上。

## 4. 如果做不成，整个 `bgs_collapse` 那条路是不是就断了？

**不是「断了」，是「这个 A 选错了」。** 三条：

1. **数学上要的是** `∃ A, P^A = NP^A`。经典取 A = TQBF（PSPACE 完全集）。此时 109 的机器只要
   「跑一个**固定的** TQBF 判定器」：空间是**固定次数**多项式，**没有** `d_i` 无界问题，**没有**自指。
2. `upspaceOracle` 不是一个「集合」，而是「所有 PSPACE 机器带各自指数的并集」⇒ 实际上是 **EXPSPACE 味道**的通用真值谓词。
   于是 `PSPACE ⊆ P^A` 成立得太平凡（`P^A` 大得多），而 `NP^A ⊆ PSPACE` **是假的**。两条腿的第二条根本不可能成立 ——
   109 那个 `sorry` 属于「**方向不可证**」，不是「工作量」。
3. **改道建议（可执行）**：
   * 换 `collapseA` = 有界次数 + **可计算枚举**的 oracle（`boundedOracle D` 就是这形状，但 `PSPACE ⊆ OracleP` 那半边要重做）；
   * 或者直接形式化 **TQBF 版**：需要一台真的 QBF 判定机（估计 1–2k 行），但结构清晰 —— **长，而不险**。
   * 无论哪条，**ask 设备这一格都不再是自指问题**，而是「跑一台固定机器」。

## 5. 本批交付清单（`PvsNP/OracleAsk.lean`）

| 块 | 内容 |
|---|---|
| §1 | `ComputesBoolInSpace`、`AnswersUpspace`、`AnswersUpspaceInSpace`、`SliceSpec`、`sliceGap_iff_exists_sliceSpec`、`query_truth` |
| §2 | `enumSpaceDecider_d_unbounded`、`query_space_unbounded`、`upspaceOracleTrunc`、`upspaceOracleTrunc_ne` |
| §3 | `rejectTM`、`rejectTM_acceptsInSpace_false`、`rejectOTM`、`relativeLang_reject_eq_empty`、`sliceGap_of_rejectTM` |
| §4.1 | `tagScanOut`、`nextMode`、`scanModeN`、`IsTag`、`isTagB`、`tagEncode_succ`、`isTag_cons_false`、`isTag_cons_true`、`scanModeN_spec`、`isTagB_iff` |
| §4.2 | `tagScanTM`、`tagScan_step`、`tagScan_scan`、`tagScan_step_blank`、`tagScanOut_zero` |
| §4.3 | `TM.space_move_le`、`TM.space_step_le`、`TM.space_run_le`、`TM.space_init_le` |
| §4.4 | `two_mul_add_le`、`tagScan_decides`、`#eval` 抽样 |

**下一步该谁做**：缺口 #3 按现方案**建议改道**，不要继续投「解释器 + 空间复用」——
先定 oracle（TQBF 或 bounded+computable），再谈机器。
