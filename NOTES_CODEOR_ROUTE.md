# NOTES · `codeOracle` 路线（本批）

## 结论一览

| 件 | 状态 | 文件 |
|---|---|---|
| ① 打印机器 | **造出来了**（机器级，见下「步数/空间账」） | `PvsNP/CodePrinter.lean` |
| ② 接缝（预算 < 查询长度） | **证通** | `PvsNP/CodeOracleRoute.lean` §1 |
| ③ 装进 `SliceGapFor` 的装配 | **证通**（对任意 `A` 的装配定理已直接套上） | 同上 §2 |
| ④ `PSPACE ⊆ OracleP codeOracle2` | **差最后一步**（见「卡在哪」） | — |

## 查询格式（为什么要 v2 字段序）

`CodeCodec.codeBits` 把**预算放最前**，而预算要用带子上的一元块造、那块 pad 是吃输入造出来的
（`TableQuery2` 早为 `tableQuery` 踩过）。所以本批用同一份代码、只换三段可变字段的次序：

    codeQuery s z S = unary |z| ++ z ++ unary S ++ codeTail s
    codeTail s      = unary k ++ unary m ++ unary d ++ 6 个固定字段 ++ encNats (tableFlat s)

* `codeBits_eq` ：`codeBits s z S = unary S ++ unary |z| ++ z ++ codeTail s`（同一份代码，只差次序）
* `codeQuery_inj`：注入性由 `codeBits_inj` 掉下来（把 `z = []`、`S = 0` 代进去）
* `codeOracle2_codeQuery`：**点值等式**（无折扣）
* `codeQuery_budget_lt_length`：`S < |codeQuery s z S|` —— 接缝
* `codeOracle_route_of_obligations : CodeOracleObligations → ∃ A, OracleP A = OracleNP A`
  （`CodeOracleObligations := PSPACE ⊆ OracleP codeOracle2 ∧ SliceGapFor codeOracle2`）

## 打印机器（步数/空间账）

    codePrinterOTM s  =  守卫(PUnit) ⊕ [ queryChainOTM (s.d+1) ▸ codeEmitOTM (codeTail s) ]

* 守卫（1 步）：空输入直接按 `acceptsInSpace s.M [] (0^d+d)` 落接受/拒绝（常数，与 `x` 无关）；
  非空输入交棒给链。
* 链（`ChainProof.chain_to_query_bounded`，已证）：`K8 ≤ chainQueryBudget (s.d+1) |x|`，
  产出缓冲 `unary |x| ++ x ++ unary S`，`S = blkL.length = padLen (s.d+1) |x| ≥ |x|^(s.d+1)`。
* 常数尾（`codeEmit_run`，本批）：`|codeTail s|` 步，`Dir.stay` 不动带子，缓冲续上代码尾。
* 总步数：`1 (守卫) + K8 + 1 (交棒) + |codeTail s| + 1 (询问作答)`
  `≤ chainBudget (s.d+1) |codeTail s| |x| + 3`（`chainBudget` 已是多项式外壳）。
* 空间：带子 = 输入的常数倍 + pad 块 `padLen (s.d+1) |x|`（`= O(|x|^(d+1) · 2^d)`），
  缓冲 = `|codeQuery|`；都是 `|x|` 的多项式。

## 卡在哪（诚实清单）

**唯一没做完的一步**：`PSPACE ⊆ OracleP codeOracle2` 的装配末尾，卡在两个小引理上（都不是原理问题）：

1. **`n^d + d ≤ padLen (d+1) n`**（`n ≥ 1`）：`n ≥ 2` 时由 `n^(d+1) ≤ padLen (d+1) n` 直接来；
   `n = 1` 时纯幂失效（`1^k = 1`），必须用 `padLen` 的**常数项**：`padLen (d+1) 1 = 6·2^(d+3) - 2 ≥ d+1`。
   两分支都是 5–10 行算术，没写。
2. **`acceptsInSpace` 的空间单调**（小预算接受 ⇒ 大预算接受）：机械的
   `runInSpace` 归纳（`runInSpace S t c = some c'` ⇒ 对 `S' ≥ S` 同一个 `some c'`），
   `Budget.runInSpace_some_mono` 只有**时间**版，空间版要新写 ~20 行（`BudgetMono.acceptsInSpaceBound_mono_time`
   可复用）。⚠️ 注意这不是 `SpaceMono.acceptsInSpace_mono`（那条要「轨迹本就装得下」的前提，正是这里拿不到的）。

两件都是纯机械，**没有**任何「需要新想法」的墙。做完 `ODecidesInTime.reindex`（`CountedChainFin:139` 有模板）
就是 `PSPACE ⊆ OracleP codeOracle2`，然后 `codeOracle_route_of_obligations` 直接给出
`∃ A, OracleP A = OracleNP A`（**那时 109 只剩切片义务一条 Prop**）。

## `Collapse.lean:109` 现状

`109` 的 `sorry` 还是那一个（本批按纪律**没动** `Collapse.lean`）。本路线把它化成的形状：

1. `PSPACE ⊆ OracleP codeOracle2` —— **机器已造出**，差上面两个算术/单调小引理 + 10 行装配
2. `SliceGapFor codeOracle2` —— 解释器（跑 `enumDecider j`、答查询时解码代码跑机器），
   估 1500–2500 行，本批**没碰**（这是任何路线都躲不掉的那块）
