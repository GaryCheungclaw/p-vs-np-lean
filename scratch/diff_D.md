# diff_D · 外层候选枚举：零件接口对表（D1 线，2026-11-29）

> 目的：把「串成一台」这件事拆成「每个零件的入口/出口/步数/前提」四列，
> 再标出**真正不匹配**的接口。所有行都给了 `文件:行`，便于核。
> 结论先说：**零件已经串好了两台**（`closeTM`、`stripCloseTM = EnumChain.chainTM`），
> 判定/步数/空间账也都在（见 §2 的引用）。**唯一真不匹配**的是外层第一个零件
> ——「把真实实例 `x` 变成 `encInput (q.eval |x|) tab (0^m)`」的打印机（§3）。

## 1. 零件四列表

| 零件 | 入口带形（逐字） | 出口带形 | 步数 | 前提 |
|---|---|---|---|---|
| `EnumLoop.initWorkTM B` `EnumLoop.lean:1312` | `TM.init x`：`⟨start, [], inp b, map inp bs⟩` | `homeAt (inl B.start) x`（`[none]` + 候选 `pack x`，**tail = 0**） | `2` | 无（`initWorkTM_run`） |
| `EnumLoop.loopTM B` `EnumLoop.lean:88` | `homeBlanks (inl B.start) (replicate m false) tail` | 接受 `homeBlanks (inr 4) s tail` / 拒绝 `homeBlanks (inr 2) …` | `K ≤ 2^m·(b+2m+7)` | `CleanHaltsPTB B m b tail`、`B.blank = none`、`reject ≠ accept`、`start ∉ {accept,reject}` |
| `EnumLoopBlanks.loop_decidesPT` `EnumLoopBlanks.lean:951` | 同上 | **判定式**：`∃K s, run K = 接受形` ⟺ `∃k t s, k<2^m ∧ incN k = some s ∧ B.run t 拒` | — | 同左（`tail` 任意） |
| `EnumClose.padBlankTM` `EnumClose.lean:61` | `TM.init (replicate m false)` | `⟨accept, [none], some false, pack(m−1) ++ [none]⟩`（= 枚举入口，**tail = 1**） | `2m+2` | `1 ≤ m` |
| `EnumClose.closeTM B` = `padBlankTM ▸ loopTM B` `EnumClose.lean:225` | `TM.init (replicate m false)` | `Sum.inr (loopTM 出口)`；`closeTM.accept = Sum.inr (Sum.inr 4)` | `2m+3+K` | 同上 |
| `EnumStrip.stripTM T` `EnumStrip.lean:255` | `encInput m tab (c :: cs)`：`1^m 0` + 表段一元 + 候选 | `⟨fidx 0, K 格空白, some c, pack cs⟩`（头落在候选第一位） | `(m+1)+(Σl+|l|) = |x|` | `1 ≤ m`、`l ≠ []`、`tab = l.flatMap unary = a :: as` |
| `EnumStrip.stripCloseTM B T`（= `EnumChain.chainTM`）`EnumStrip.lean:806` | 同上 `TM.init (encInput …)` | 状态 = `Sum.inr (closeTM 从理想入口跑 N 步).state` | `|x| + 1 + N` | 同上 |
| `LayoutTape.layoutTM L R6` `LayoutTape.lean:507` | `TM.init x`（**字母表 `ΓL = Fin 7`**，`inp = const o`） | `⟨start, [s], o, drop 2 ++ [z]⟩`，与 `StepB.oneStepIn` **`Padded`（q=1）** | `2|w|+1` | `1 ≤ |x| ≤ |w|` |
| `LenPrinter.lenPrinter` `LenPrinter.lean:19` | **`OTM (Fin 4) Γ₃`**（不是 `TM … (Option Bool)`），`inp = encBit` | 状态 `0`（扫描完）＋**查询缓冲** `true^{|x|}` | `|x|` | 无（`lenPrinter_scan_input`） |

## 2. 已经串好的两台（不是本线的活，别重复做）

| 机器 | 定理 | 内容 |
|---|---|---|
| `closeTM B` | `EnumClose.closeTM_run_from_handoff` / `closeTM_noReject` / `closeTM_safe` | `2m+3+K` 步逐字格局 + 全程不落拒绝 |
| `chainTM B T` | `EnumChain.chainTM_init_eq` / `EnumInit.stripClose_run` / `stripClose_decides` / `stripClose_accept_witness` / `stripClose_nonhalt` | 入口从 `TM.init` 算、步数 `(m+1)+(Σl+|l|)+1+N`、**判定双向**、全程不停机 |
| 空间账 | `EnumChainTM.chainTM_space_le` / `chainTM_space_le_Bacc` / `EnumCandLen.chainTM_space_le_accept` | 已把 `≤ m+2` 换成 `≤ Cs·(|x|+1)^Ds`，**显式 `Cs = 2, Ds = 1`**（`|x|` 指 `encInput` 字长），拒绝侧零前提、接受侧零前提 |
| 真跑 | `EnumCandLen`/`EnumInit` 里的 `#eval` 与 `decide` 实例 | `closeTM Bpar [false]` 19 步接受 |

所以 §1 表里 `initWorkTM / loopTM / padBlankTM / closeTM / stripTM / stripCloseTM` 这些**都已经接上了**。

## 3. 真正不匹配的接口（要补的东西）

### M1 · 机器类别 + 字母表（最硬的一条）

`lenPrinter : OTM (Fin 4) Γ₃` —— **oracle 机、三符号字母表**；外层链是 `TM Q (Option Bool)`。
仓库里**没有** `OTM → TM` 的翻译引理（grep `OTM` 与 `toTM`：`OTM.toTM` 只把 ask 态当死态处理，
不带 oracle 应答；`LenPrinter` 的 `toTM` 根本不在链上）。`layoutTM` 的字母表是 `ΓL = Fin 7`，
属于内层模拟线（缺口 #2），**不能**塞进外层链。

⇒ 要么写 `OTM ▸ TM` 的桥（还要接 #6 的应答设备），要么另做一台 `TM (Option Bool)` 原生打印机。

### M2 · 计数器语义

`loopTM` 的候选计数器是**输入字里的 `m` 格 `false`**（`encInput m tab (replicate m false)`，二进制自增 `inc`），
`m` 是**候选长度**；`lenPrinter` 写的是**查询缓冲**里的 `true^{|x|}`，是 `|x|`（输入长度）、
而且是给 `|z|^D + D` 预算用的旁路缓冲，不是主带计数器。两者**不是同一个数、不是同一格、不是同一符号**。

### M3 · 算术：`m = q.eval |x|` 落不到带上

`EvalPolyTM.lean` 明说卡住：`tabTM/mulTM` 是**消耗式**读段机，缺「把一元块 materialize 成 k 份」
的机器；`DupTM` 只有 `1^a ↦ 2a`。也就是说 `m = q.eval n` 的**值**算不出来，更不用说
把它写成 `m` 格 `false` 的计数器。这是本线第一段的真缺口。

### M4 · `tail` 对不上（`initWorkTM` 是死路）

`initWorkTM` 交出的入口是 `homeAt`（`tail = 0`），而 `CleanHaltsPTB` 唯一证过的真机实例
（`Bpar`，`EnumLoopBlanks.Bpar_cleanHaltsPTB : CleanHaltsPTB Bpar m (2m+2) 1`）是 `tail = 1`；
`loop_decidesPT` 对 `tail` 任意成立，但**没有** `tail = 0` 的 `Bpar` 实例。
走 `initWorkTM ▸ loopTM` 那条路就卡在「候选长度不是 `|x|`、`tail` 不是 1」。
可用的是 `padBlankTM` 那条（`closeTM`），它给的正好是 `tail = 1`。

## 4. 本段（D1 第一段）真正交付了什么

1. **`Triple` / `PaddedTape`**：跨格局形状的「只差远端空白」带子关系（只管三元组，不管状态类型），
   以及 `move`/`step`/`run` 三级搬运（`EnumStrip.Padded` 只管同状态类型，接不了前端机）。
2. **`ChainFront`**：把「缺的那台前端机」写成**一个精确接口**（机器 + 步数 + 出口带形 `PaddedTape` 到链入口 + 交接前不停机 + 输入域 `dom`）。
3. **`chainFront_accept_iff`**：前端满足接口 ⇒ `(P ▸ chainTM)` 从 `TM.init x` 起的**判定双向**
   （接受 ⟺ 存在被拒候选），步数 `p(x) + 1 + N`。
4. **`chainFront_nonvacuous`**（+ `idAccTM_front` / `init_tap_eq`）：拿「零步直通」机实例化，
   还原成 `stripClose_decides` —— 证明接口非空且接得对。
5. `decide` 实例：`closeTM Bpar` 在 `m = 1` 上 19 步接受；枚举机 5 步进自增态（真跑，内核 `decide`）。

**没做**（精确缺口，含行数估计）：

| 缺口 | 内容 | 估计 |
|---|---|---|
| G1 | 一元物化机（`materialize k 份` / `1^a ↦ k·a`） | 250–450 行 |
| G2 | 二进制→一元的乘法链（`n ↦ n^d`，Horner） | 400–700 行 |
| G3 | 多项式取值落带（`m = q.eval n` 转计数器） | 300–500 行 |
| G4 | 布局铺设：`1^m 0 tab 0^m` 的完整拼装（表段抄写） | 250–400 行 |
| G5 | （若走 `lenPrinter`）`OTM ▸ TM` 桥 + 应答设备 | 600–1000 行，且依赖缺口 #6 |

合计 ≈ **1.8k–3k 行**才有一台「吃真实 `x`」的前端机；`ChainFront` 之后的部分已全部证完。
