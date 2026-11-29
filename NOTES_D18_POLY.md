# D18 · 「单一多项式」+ `roundInT`（双空白）入口规格改造

仓库 `projects/frontier/p-vs-np-lean`，起点 HEAD `93d8331`（D17）。**未改任何已有 `.lean`**
（`MulStepsClosed` / `StreamEnd` / `LiteralD16` / `HornerIter` / `Unflat` / `IterRepack` 全部原样）。
新文件：`PvsNP/PolyClosedD18.lean`、`PvsNP/IterGateT.lean`。零 sorry、零 admit。

## 1. 单一多项式（`mulSteps` 字样全部消掉）

`PvsNP/PolyClosedD18.lean`，只用 `rw [mulSteps_eq]` + `ring`：

```
oneStepPoly a n c      := a²n² + 2a²n + 2an² + 14an + 3a + 6n + 6c + 17
iterStepSteps_poly     : iterStepSteps a n c = oneStepPoly a n c                (a,n ≥ 1)
cycleSteps_poly_mul    : cycleSteps a n c = (a²n²+2a²n+2an²+8an+3a+4n+6) + 10(an+c) + 6n + 23
cycleSteps_poly        : cycleSteps a n c = a²n² + 2a²n + 2an² + 18an + 3a + 10n + 10c + 29   (a,n ≥ 1)
iterStepsK_poly        : iterStepsK n c K a = Σ_{j<K} oneStepPoly (accK n c j a) n c
cycleKSteps_poly       : cycleKSteps n c K a = Σ_{j<K} oneStepPoly (accK n c j a) n c
                                              + 3·accK n c K a + 3n + 8
cycleKSteps_poly_zero  : K=0  → 3a + 3n + 8
cycleKSteps_poly_one   : K=1  → a²n² + 2a²n + 2an² + 17an + 3a + 9n + 9c + 25
cycleKSteps_poly_two   : K=2  → oneStepPoly a n c + oneStepPoly (an+c) n c + 3((an+c)n+c) + 3n + 8
```

* `iterStepsK_poly` 的归纳：`Σ` 用 `Finset.sum_range_succ'` 拆首项，`accK (j+1) a = accK j (a*n+c)`
  是**定义相等**（`accK_pos` 保正，保证每项都能套 `iterStepSteps_poly`）。
* `decide` 抽查（真跑旧式）：`cycleSteps 2 3 1 = 279`、`cycleKSteps 3 2 2 1 = 930`、
  `cycleKSteps 3 2 1 1 = 125 + 3·5 + 3·3 + 8`，并对新式符号验证。
* `K` 拍为什么给求和形：`accK` 是 `a·n^j + c·(n^{j-1}+…+1)`，摊平成单个 `K` 的多项式需要几何和，
  自然形式是求和；`K=0,1,2` 再给完全摊平版。
* 公理：`cycleSteps_poly / cycleKSteps_poly / iterStepsK_poly` ⊆ `{propext, Classical.choice, Quot.sound}`。

## 2. `roundInT` 入口版（`PvsNP/IterGateT.lean`）

**主发现：双空白入口在「一拍」内被吸收，出口退回单空白标准入口形。**

```
mulU 在双空白入口上 = mulOut（单空白），后三机（roundMove/addU/tmplReemit）
的现成定理直接复用 ⇒

iterStepT_run_of (a n c L) (h : mulU.run (mulSteps a n) (roundInT a n L) = mulOut a n L) :
    iterStep a n c (roundInT a n L) = roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)
iterStepT_run  (h : MulUTailSpec) ：同一结论对任意参数（全域条件化）
runKT_run      (h : MulUTailSpec) ：runK (K+1) 从 roundInT 出发，字面落到
                                    roundIn (accK (K+1) a) n (hzPrefixK (K+1) a ++ L)
```

**`cycleKT_run`（真字面，不带 `TailEq`，全参数无假设）**：

```
cycleKT_run (n c K a L) :
    cycleKTM n c (K+1) a (roundIn a n L)
      = roundInT (accK n c (K+1) a) n (hzPrefixK n c (K+1) a ++ L)
```

路线：`cycleKTM ▸ repackK ▸ fullStepsK_run ▸ readAll_run ▸ wsOf 展开 ▸ unflat_run ▸ roundInT`，
和 D16 的 `cycle_run_literal` 一模一样的拼法，只是 `accK/hzPrefixK` 参数化 + `hzPrefixK_layer`
把两层前缀对齐。`K+1` 起步（`K=0` 时 `hzPrefixK` 为空，`unflat_run` 的 `W = hz :: W'` 前提不成立）。

**唯一断点（写清最小补法）**：四机里只有 `mulU` 的 run 定理形状锁定在 `[hz]` 尾巴。
要把 `iterStepT_run` 变成无假设通式，只需证

```
∀ a b L, mulU.run (mulSteps a b) (roundInT a b L) = mulOut a b L
```

`MulU.mulU_run` 的证明是逐相写的（`phase0 / inner / reset / fin`，每相右带 `replicate … hw ++ [hz]`）；
补法是把这些相引理的尾巴从 `[hz]` 放宽成 `[hz] ++ Z`（`Z` 任意），约 5~8 条相引理。
**不能改 `MulU.lean`**，所以本轮给「点条件化 + `decide` 真跑实例」：
`mulUTail_1_1 / 1_2 / 2_2` 已用 `decide` 真跑通过（`a,b ∈ {1,2}`、`L ∈ {[], [hw]}`），
`iterStepT_run_1_1_1 / 1_2_3` 是它们推出的**无假设**整拍定理，`runKT_run_1_1_1` 是 2 拍实例。

## 3. 还剩

1. `mulU` T 尾通式（见上，唯一断点）：`mulU_run` 逐相引理尾巴 `[hz] → [hz] ++ Z`。
2. `cycleKT_run` 的「T 入口版」：`cycleKTM n c (K+2) a (roundInT a n L)`（首拍吸收 + 上面通式同拼）；
   一旦 (1) 成立即一步得到。
3. `streamEnd` 与 `cycleKT` 串起来（D17 已给 `streamEnd_run`，只需接 `roundInT` 出口右带形状）。
