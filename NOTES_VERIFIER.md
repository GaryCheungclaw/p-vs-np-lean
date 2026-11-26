# NOTES · 缺口「内层验证器」：把 `Bpar` 换成参数（分支 `verif_261126`）

> 交付物：`PvsNP/VerifierSlot.lean`（新建，496 行，**未改任何已有模块**；
> `PvsNP.lean` 只加一行 import，`Audit.lean` 只加 `#print axioms` + 一行 import）。
> 判据：`lake build` 全绿、`bash tools/gate.sh` 全过、零 sorry / 零 admit、
> 公理只有 `propext / Classical.choice / Quot.sound`。

## 0. 一句话结论

**「换内层机」从「重造整条链」变成「填三个参数」了。** 而填参数时发现一件事：
**内层机的空间用量根本不是参数 —— 它不进入整链空间账**（见 §2.2）。
所以题目预告的「空间 `Cs/Ds` 那一格」是空的；真正要填的只有
**状态数 `Fintype.card Qb`**、**每轮步数 `b`**、**逐轮判定数据 `RoundDecides`**。

---

## 1. `sliceLang j q` 的判定器 vs `Bpar`：差哪几条（逐条，写成 `Prop`/`def`，不证）

`sliceLang j q = {x | ∃ y, |y| = q.eval |x| ∧ y ∈ relativeLang j}`，
`relativeLang j` = `enumDecider j` 在 `upspaceOracle` 下接受的那些串。
`Bpar` 是「位和奇偶」玩具机（`BparSet = {s | parFrom false s = false}`）。

| # | 差距 | 写成了什么 | 状态 |
|---|---|---|---|
| **V1** | **语义集不对**：内层机在长度 `m` 的候选上要判定的集合是 `relativeLang j`，`Bpar` 判的是「偶候」。 | `RoundDecides B R b`（逐候选：干净停机、停机前不碰 accept/reject、停在哪侧由 `s ∈ R` 定） | `def`，不证 |
| **V2** | **没有 oracle 通道**：`enumDecider j` 是带 `ask` 的 OTM，转移依赖 `upspaceOracle`；所以真内层机必须在收到查询缓冲 `w` 时自己算出 `upspaceOracle w`（自指）。`Bpar` 是纯 `TM`，**结构上**不可能是这台机器。 | `AnswersOracleSlot`（一台不带 oracle 的机器逐点复现 `upspaceOracle`） | `Prop`，不证 |
| **V3** | 候选集合对齐：`sliceLang` 的 `∃ y` 只在长度 `m` 的串上；`loopTM` 经 `incN` 枚举的正是 `{0,1}^m`。 | `candidate_enum_aligned`（`incN k (0^m) = some s ⇒ |s| = m`） | ✅ **已证**（不是缺口） |
| **V4** | **铺带**：`chainTM` 吃 `encInput m tab 0^m`，而 `∃ s : SpaceDecider` 要判**任意** `x`，`m := q.eval |x|` 得现算、带子得现铺。 | `PadsTo l mOf`（铺成的带子占用格数 = 目标编码长度） | `def`，不证（与内层机无关） |
| **V5** | 双向性：`sliceLang` 是 `↔`，既不许接受多、也不许接受少。 | 落在 `RoundDecides` 的**双向**分支里 | 随 V1 |

**`Bpar` 真正「差」的只有两条（V1、V2），其余是接口/无关项。** 而 V1 的差距不是
「数值不同」而是「集合不同」：`BparSet` 与 `relativeLang j` 之间没有可调参数能对齐 ——
`Bpar` 是奇偶，`relativeLang j` 是「`enumDecider j` 接受」，两者没关系。

**一个反直觉的好消息**：`Bpar` 每轮 `2m+2` 步（线性），真验证器每轮 `queryBudget j m`
（多项式）—— 这个差别**不是障碍**。参数化后 `b` 只是个自然数（§2.3），
多项式 `b` 比线性 `b` 只让 `d` 的算术更松（而且空间账完全不受影响）。

---

## 2. 内层槽位参数化成了没有？——成了

### 2.1 参数化的 `SpaceDecider`

```
chainDeciderGen (B : TM Qb (Option Bool)) (T : ℕ) : SpaceDecider
  k := T + 16 + Fintype.card Qb    -- 只依赖内层机的**状态数**
  m := 3                           -- Option Bool
  M := chainFinTMGen B T           -- 真机（reindex + mapSym，判定逐字不变）
  d := 3                           -- 空间账 2(|x|+1) ≤ |x|³+3 给的
```

* `chainStateCardGen`：`Fintype.card (Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) = T + 16 + card Qb`
  —— 状态数只依赖 `card Qb`，不依赖内层机的字母表/转移。
* `chainFinTMGen_acceptsInSpaceBound`：换标签/换符号**不改判定**（同一个 `S`、
  同一个 `configCount (T+16+card Qb) 3 S`）。
* `chainDeciderGen_acceptsInSpace_eq`：对**任意** `x`、`S`，包装机的 `acceptsInSpace`
  = 整链的 `acceptsInSpaceBound`。没有弱化成分。
* `chainDeciderGen_Bpar_k`：`B := Bpar`（`Qb = Fin 7`）时 `k = l.length + 23`，
  与 `SDInst.chainDecider l` **逐字相同** ⇒ 参数化版确实包含原来那台写死的玩具机。

### 2.2 关键发现：整链空间界**完全不依赖**内层机

`chainGen_accept_and_space`：对任意 `B`，整链跑到接受那个时刻全程
`space ≤ 2·(|x|+1)^1`。

**这跟内层机用什么空间无关，连它的状态数都不用。** 原因：
* 单带 TM 空间沿 run 单调（`SpaceBoundTM.run_space_le_of_final`：终点装得下 ⇒ 全程装得下）；
* 枚举段的终点格局是 `homeBlanks B.accept s₀ 1`，格数只由候选长 `m` 定；
* `RoundDecides` 的接口已经写了「**出口带子逐字等于入口带子**」——
  而单带 TM **不可能**长了带子再缩回去，所以「出口 = 入口」本身就隐含
  「它中途没长过带子」。内层机的空间用量被这条接口**免费锁死**。

⇒ 题目预告的「空间 `Cs/Ds`」这一格是 **vacuously 满足**的。
换内层机时**不用**交任何空间界。这是这条链最省的一条性质，也是这轮最值得记住的结论。

### 2.3 步数账只经「每轮步数 `b`」依赖内层机

* `chainTM_run_accept_of_rounds` / `chainGen_accept_and_space`：
  走到接受的时刻 `= shift + 1 + (2m+2) + 1 + K`，`K ≤ k₀·(b+2m+7) + b + 1`。
  `b` 是内层机的**每轮步数**（`AcceptRound`/`RejectRound` 里那个），`k₀` 是见证下标
  （由 `incN_k₀ = some s₀` 定，属数据）。
* `budget_gen`（**纯算术，与内层机无关**）：若 `b + 2m + 7 ≤ 2^|x|`，则
  `shift + 1 + (2m+2) + 1 + K ≤ configCount k 3 (|x|³+3)`。
  只需要 `k ≥ 1`。所以「时间」这一格是 `configCount`（= `k·(S+1)·4^S + 1`），
  对**指数多**的步数也够 —— 这是 PSPACE 该有的口径（空间多项式、时间可以指数）。
* 两条小算术：`four_mul_le_four_pow`（`4n ≤ 4^n`）、`n_add_two_le_two_pow`（`n ≥ 2 ⇒ n+2 ≤ 2^n`）。

### 2.4 主定理

`chainDeciderGen_acceptsInSpace`：对**任意** `B`，只要它交出
`InnerSlot`（`blank/reject≠accept/start∉{accept,reject}`）+ 逐轮数据
（`AcceptRound` / `RejectRound`，都在 `homeBlanks ... 1` 形上）+ `b + 2m + 7 ≤ 2^|x|`：

```
acceptsInSpace (chainDeciderGen B l.length).M (encInput m tab 0^m) (|x|³+3) = true
```

**这里没有一条「真内层机存在」的假设**：`b`、`k₀`、`s₀` 全是数据；
`InnerSlot` 的四个字段都是**那台机器自己的停机约定**，不是「它存在」。
（把整台机当参数 ≠ 假设它存在：`B` 是定理的**输入**，不是被量化的 `∃`。）

---

## 3. 换真内层机还剩什么、多少行

按依赖顺序：

| # | 还差的 | 性质 | 粗估 |
|---|---|---|---|
| **A** | `SliceInnerSpec j b` 的实例：把 `enumDecider j` 的 OTM 换成「`ask` 用子 `SpaceDecider` 自己答」的 TM（V2）。 | **真自指**。`OracleAsk §4` 那台**纯解析**机 `tagScanTM` 就 ~300 行；再加「模拟 OTM 转移 + 调度子机 + 跑子 SpaceDecider」 | **1500–3000 行** |
| **B** | 铺带机（V4）：`|x| ↦ encInput (q.eval |x|) tab 0^m`，要把 `q.eval |x|` 现算出来再铺。 | 与内层机无关，纯工程 | **300–600 行** |
| **C** | 语义双向（V1+V5）：把 `RoundDecides` 与 `relativeLang j` 对上，并把 `chainDeciderGen` 的「接受 ⇔ ∃ 接受候选」双向写出来。 | (A) 完成后是搬运工作 | **200–400 行** |

**⚠ 这条路线真正的天花板不在工程量，而在 A：** `NOTES_ORACLE.md` / `OracleAsk §2`
已经证了两条结构障碍 ——
`query_space_unbounded`（对任何固定 `D` 都有 tag 要 `> |z|^D + D` 空间才能忠实回答）与
`upspaceOracleTrunc_ne`（截断 = 换了 oracle）。
也就是说：**忠实的 `AnswersOracleSlot` 在多项式空间内做不成**——这不是「还没写」，
是「`upspaceOracle` 的自指定义决定了它」。所以 A 这一格是这条 `SpaceDecider` 路线的
**硬边界**，写多少行都过不去；要过去得换靶（`HardSlice` 的非自指 oracle 那条）。

---

## 4. 诚实口径（不哄）

1. 我**没有**证 `acceptsInSpace s.M x (…) ↔ x ∈ sliceLang j q`。
   我证的是：(i) 参数化的 `SpaceDecider` + 判定等价（`chainDeciderGen_acceptsInSpace_eq`）；
   (ii) 真输入族上的**接受**（`chainDeciderGen_acceptsInSpace`，任意 `B`）；
   (iii) 内层机的空间/步数进入整链账的**方式**（只有 `b` 和 `card Qb`）。
2. `d = 3` 是空间账给的，不是优化的；`configCount` 步数对指数时间够用。
3. 拒绝侧语义（「该拒的拒」）没写；`Bpar` 在 `m ≥ 1` 上第 0 个候选必被接受，
   所以玩具机那侧的拒绝侧是空的（`NOTES_CHAIN_TM.md` §9.5 第 2 条不变）。
4. `PvsNP/Collapse.lean:109` 的 `sorry` **没动**（那是别人的）。

## 5. 一句话给下一手

> 内层槽位已经是参数了：给 `chainDeciderGen` 交 `card Qb`、`b`、`RoundDecides`，
> 空间账自动是 `|x|³+3`、步数自动是 `configCount`。**不用交空间界。**
> 剩下的硬活是造那台自指内层机（A），而它撞的是 `query_space_unbounded` 这条结构障碍。
