# NOTES L37 — `SliceFamilyOracle.lean`（切片链带 oracle）

接着 `NOTES_L36_SLICEFIN.md` 的缺口第 2 条：L36 的整链 `B` 是**纯 `TM`**，
而 `W ∈ OracleP A` 的内层验证器要查 `A`。本文件把整链换成 `OTM`，`B` 本身也可以是 `OTM`
（要问 `A` 就在内层问），并给出接受判据、步数/空间分解与 `SliceMachine` 实例。

- 新文件：`PvsNP/SliceFamilyOracle.lean`（856 行，零 `sorry`/`admit`）
- **不改任何已存在 `.lean`**；`#print axioms` 四条主定理都只有
  `propext, Classical.choice, Quot.sound`
- gate：`lake env lean PvsNP/SliceFamilyOracle.lean` → `EXIT=0`

## 1. 交付表

| # | 名字 | 内容 | 状态 |
|---|---|---|---|
| 1 | `chainOTMRaw` / `chainOTM` | `encInputTMF ▸ (剥段 ▸ (补白 ▸ loopOTM B))`，状态集 `⊕` 形 / `Fin K` 形 | ✅ |
| 2 | `chainOTM_accepts_iff` | 接受 ⟺ `x ∈ rejectedCandLangO B A m`（存在长度 `m` 的被拒候选，**oracle 语义**） | ✅ |
| 3 | `chainOTMRaw_orun_decomp` / `chainOTMRaw_space` / `prefixTime_eq` | 步数分解 + 空间 `max` 形 | ✅ |
| 4 | `sliceMachineOracle`（+ `sliceChainOracle`、`sliceMachineOracle_OAccepts_iff`） | `SliceMachine` 实例，`k = K = stateCard …`、`m = 3` | ✅ |
| 5 | 本文件 | `k` 显式、`d` 怎么定、离 `hBufBdd` 还差什么 | ✅ |

## 2. 关键手法

1. **字面三层 `oseq`**：
   `chainOTMRaw B l m := (encInputTMF m tab).toOTM.oseq ((stripTM l.length).toOTM.oseq
   (padBlankTM.toOTM.oseq (loopOTM B)))`，`tab = l.flatMap CodeBits.unary`；
   `chainOTM := chainOTMRaw.reindex (stateEquiv …)` 把状态集压成 `Fin K`。
   接受态在四层 `inr` 最深处：`chainOTMRaw.accept = Sum.inr (Sum.inr (Sum.inr (Sum.inr 4)))`。
2. **`Padded` 搬到 `OTM` 轨迹**（`PaddedO` / `paddedO_ostep` / `paddedO_orun` /
   `paddedO_orun_state`）：`Padded` 是「左带、读头逐字相同 + 右带只差远端空白」，
   所以状态与停机性质整体搬运，空间也一致。
3. **三段交接**：每段用 `TM.toOTM_run` 把 `orun` 换回 TM 的 `run`，段间各 1 步交接。
   前缀步数（`prefixTime`）：
   ```
   firstTime (encWord m tab) x + 1 + (剥段 Ks + 1) + (补白 Kp + 1)
   Ks = (m+1) + (l.sum + l.length)，Kp = 2m + 2
   ```
   `prefixTime_eq` 逐字给出这个和式。
4. **接受判据不用逐相位分析**：接受态是停机态，故「到过接受态」后**冻结**；
   于是 `T < prefixTime` 时前缀末端也是接受态，而前缀末端形为三层 `embR`（状态三层 `inr`、
   与 `inr⁴ 4` 不可能相等，`emb3_state_ne_chainAccept`）⇒ 矛盾。
   `T ≥ prefixTime` 时 `T = prefixTime + t`，而 `run_embR` 是**无条件**的
   （交接之后按 `N` 的规则跑，含询问），所以链的状态逐字等于 `loopOTM` 的状态。
   两侧再经 `reindex`/`Padded` 对齐到 `loopOTM_accepts_state` 的标准入口。
5. **步数**：交接 3 次各 1 步；枚举循环每轮 `b + 2m + 7`（L28 的 `CleanHaltsB_O` 口径）。
   `chainOTMRaw_orun_decomp`：`∃ PL PH PR, ∀ t, orun (prefixTime + t) = embR³ (loop.orun t EP)`。
6. **空间**：`embR` 只换状态名 ⇒ `embR_space : (embR c).space = c.space`（`rfl`）。
   故 `chainOTMRaw_space`：
   ```
   前缀段 ≤ Spre（逐段实测，作假设传入）
   循环段 ≤ S（loopOTM 的实测界）
   ⇒ 全程 ≤ max Spre S
   ```
   即口径上的 `max(打印机, 枚举) + 常数`；由于 `embR` 不动带子，常数项实际是 **0**，
   真正多出来的是剥段/补白两相，它们被 `Spre` 一起兜住。

## 3. `k` 显式

`tab = l.flatMap CodeBits.unary`、`T = l.length`、`Qb` 是内层验证器 `B` 的状态型：

```
k = stateCard Qb m tab T = 4m + 2|tab| + T + 24 + |Qb|
  （打印机半 2|encWord|+6 = 4m+2|tab|+8；剥段半 T+6；桥接半 4；验证器半 |Qb|+6）
m = 3   （GammaEquiv : Option Bool ≃ Fin 3）
```

`sliceChainOracle B l m = (chainOTM B l m).mapSym gammaEquiv : OTM (Fin k) (Fin 3)`：
换字母表只换带上符号，状态名与缓冲不动（`mapSym_orun` / `mapSym_oinit`），
空间逐字不变（`Cfg.mapSym` 保持 `left`/`right` 长度），所以
`mapSym_OAccepts_iff` 把 `OAcceptsInSpace` 摊回「状态 = accept + 逐时刻空间 ≤ S」。

> 注意 `k` 里已经含 `|Qb| + 6`，所以 L36 记的 `k = K + 1` 是**加 `Fin 1` 包裹**（`otmOfTM` 那一路）；
> 本文件走 `mapSym`，不加包裹，`k = K` 即可。

## 4. `d` 怎么定

`SliceMachine.d` 是「空间/步数刻度指数」：预算口径是
`S = |x|^d + d`、步数上限 `T = configCount k m S`（`SliceMachine.S`）。定 `d` 的顺序：

1. `chainOTMRaw_space` 已把全程空间压成 `max Spre Sloop`，所以只要 `|x|^d + d ≥ max(Spre,Sloop)`：
   - `Spre`：前缀段的逐段实测（打印机 `encInputTMF` 的空间账、剥段/补白的 `2m+2` 级账）；
   - `Sloop`：`loopOTM` 的空间，由 L28 的 `oreInv`/`CleanHaltsB_O` 给出，级别是 `b + 2m + 7` 的多项式。
2. 两项都是 `|x|` 的多项式（`m`、`|tab|`、`T` 都是输入长度的多项式），所以存在 `d`；
   显式写法就是把两个多项式的次数取 `max`、常数取够。
3. 步数侧：`T = prefixTime + K`，`K` 由 `loopOTM_halts_space`（L28）界住，再与
   `configCount k m S` 对齐（配置数本身是指数级，故步数不构成额外约束）。

本文件**没有**把 `d` 显式算出来（那需要把 `Spre`/`Sloop` 的逐项常数写死）；
交付的是「存在性所需的全部结构」：空间 `max` 形 + 步数分解。

## 5. 离 `hBufBdd`（`BufBudgetRun`）还差什么

`BufBudgetRun M A d := ∀ x t, t ≤ configCount k m (|x|^d+d) →
  空间 + buf.length ≤ |x|^d + d`（`PSPACEWithB.lean:197`）。

本文件给到的是「**状态 + 空间**」两件，**缓冲长度**（`buf`）一笔都没记。要补的恰好三块：

1. **`prefix_space_budget`**：打印机/剥段/补白三段的**逐时刻**空间 ≤ `|x|^d + d`。
   现在只有端点（`chainOTMRaw_orun_prefix`）与 `Spre` 形式的假设，需要把每段的
   `space` 递推写出来（`Cfg.space = left.length + 1 + right.length`，逐段都是显式长度账）。
2. **`loop_buf_budget`**：`loopOTM` 在每次问 `A` 后把答案 `push` 进 `buf`
   （`OTM.answer`），所以 `buf.length` 会涨。需要「查询次数 × 每次查询长度 ≤ |x|^d + d」
   的账；L28 的 `oreInv` 只给了**查询长度** `≤ b`，没给缓冲总长。
3. **步数 ↔ 配置数对齐**：`BufBudgetRun` 的时刻上界是 `configCount k m S`
   （`k*(S+1)*(m+1)^S + 1`），需要 `prefixTime + K ≤ configCount k m S`。
   因为 `configCount` 对 `S` 是超多项式增长，只要 (1)(2) 的 `S` 定下来这条是 `omega` 级。

`BufMon.not_bufBudgetRun_spamOTM` 已经说明：**`BufBudgetRun` 不会自动成立**
（有显式反例机器），所以这三块必须真做，不能靠「空间有界」推出。

## 6. 文件结构

| 节 | 内容 |
|---|---|
| §0–§1 | `rejectedCandLangO`、`PaddedO` 家族（`Padded_trans`/`paddedO_ostep`/`paddedO_orun`/`paddedO_orun_state`） |
| §2–§3 | `closeOTM`、`chainOTMRest`、`chainOTMRaw`、`chainOTM`、`chainOTMRaw_step1`/`chainOTMRest_step2`/`closeOTM_step3` |
| §4–§5 | `prefixTime`、`chainOTMRaw_orun_prefix`、`loopOTM_accepts_state`、`stateCard`/`stateEquiv` |
| §6 | `orun_add`、`chainOTMRaw_run_emb3`、`emb3_chain_state`、`emb3_state_ne_chainAccept`、`chainOTM_accepts_iff` |
| §7 | `prefixTime_eq`、`embR_space`、`chainOTMRaw_orun_decomp`、`chainOTMRaw_space` |
| §8 | `mapSym_OAccepts_iff`、`sliceChainOracle`、`sliceMachineOracle`、`sliceMachineOracle_OAccepts_iff` |
