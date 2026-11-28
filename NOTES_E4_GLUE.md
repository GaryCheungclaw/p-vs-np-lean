# E4 `DecTM`：衔接定理 + `TOut` 与 sim 入口的逐字对账

起点 `24d1b31`。新增 `PvsNP/DecTM.lean`（不改 `SetupTM` / `SetupTMRun` / `StepAcc*`）。
`lake build PvsNP.DecTM` 绿、零 sorry、零 admit。

## ① 合并机与衔接定理（已证）

`decTM M dflt W m : TM (StS k K) ΓH`，`StS k K = StCtx k K ⊕ StA k K`（`SetupTM.StS`）：

* `start = Sum.inl .goL`、`blank = hz`、`inp = inpB`（⇒ `decTM.init x = setupTM.init x` 逐字，见 `decTM_init`）；
* `accept = Sum.inr (Sum.inr 0)`、`reject = Sum.inr (Sum.inr 1)`；
* `δ`：`Sum.inl q ↦ sδ M dflt W m (Sum.inl q)`（**同一个函数值**，不重包），
  `Sum.inr q ↦ (stepAccδ M dflt W q g)` 外面包一层 `Sum.inr`。

### 定理清单

| 定理 | 内容 |
|---|---|
| `decTM_run_setup` | `(decTM M dflt W m).run (setupSteps M dflt W m) (init (b :: bs))` = `⟨Sum.inr (Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val))), [], hs, TOut M W (M.inp b).val (bs.map (·.val ∘ M.inp))⟩`（与 `setupTM_run` 右端逐字相同） |
| `decTM_run_sim` | 从右半任意配置出发：`(decTM).run t ⟨Sum.inr (Sum.inl s₀), L1, hs, T⟩` = `⟨Sum.inr ((stepAccTM M dflt W n').run t ⟨Sum.inl s₀, L1, hs, T⟩).state, …⟩`（`t` 任意、`n'` 任意；本质是 `up_run` 的 `up` 嵌入搬运） |
| `decTM_run_split` | `(decTM).run (setupSteps + t) (init (b :: bs))` = 右边的 `stepAccTM`（`n' = P − M.start.val`）从 `⟨Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val)), [], hs, TOut …⟩` 跑 `t` 步，再嵌一层 `Sum.inr` |
| `dec_acc` | 前提照抄 `sim_acc`（含 `Rep`），另加 `c.state = M.start`、`c.head = finOf dflt (M.inp b).val` 两条对齐用的前提 ⇒ `∃ T_final, (decTM).run (setupSteps + (Σᵢ costOf W P M (M.run i c) + 1)) (init (b :: bs)) = ⟨Sum.inr (Sum.inr 0), [], hs, T_final⟩` |
| `dec_rej` | 同上，多 `M.accept ≠ M.reject`，终点 `Sum.inr (Sum.inr 1)` |

代价式就是 `setupSteps M dflt W m + ((∑ i ∈ range n, costOf W P M (M.run i c)) + 1)`，
`Rep` 前提原样（`Rep W (P − c.state.val) c [] (TOut M W (M.inp b).val vs)`），步数是**具体数**不是「存在」。

### 左半段是怎么搬的（E5 会用到的事实）

`setupTM` 的右半态在 `sδ` 里是自环（`Sum.inr s ↦ (Sum.inr s, g, stay)`），所以「提前落进右半」
= 整条运行冻结。`setup_run_pre_fin`（本文件证）给出

```
setupTM.run (setupSteps − 1) (Cf .goL [] h₀ ss) = Cf (Sum.inl (.fin (vOf M h₀))) [] hs (TOut …)
```

即**倒数第一步还在左半**（`.fin`）。于是若某 `j < setupSteps` 的状态在右半或 `= Sum.inl .dead`，
运行就从 `j` 冻结，`run (setupSteps−1) = run j` 与上式矛盾 ⇒ `setup_run_left`
（`∀ j < setupSteps, ∃ q ≠ dead, run j 状态 = Sum.inl q`）。有它之后 `dec_step_eq_left`
（δ 值相同 + `move` 相同）逐段搬运，`dec_run_eq_left` 归纳即得 `decTM_run_setup`。

实测见证（`decide`，文件末 `example`）：`M1b`（`W=5, m=1`，`setupSteps = 223`）上
`decTM` 真表跑 223 步的落点与 `decTM_run_setup` 右端**判定相等**。

### 与卡片的字面差异（两处类型笔误，非弱化）

1. `accept/reject`：卡片写 `Sum.inr 0` / `Sum.inr 1`。但 `decTM` 的状态是 `StS = StCtx ⊕ StA`，
   `0 : StA` 不存在（`StA = StR ⊕ Fin 2` 没有 `OfNat`），故必须写成 `Sum.inr (Sum.inr 0)`。
   内容不变：这就是 `stepAccTM` 的两个出口再包一层 `Sum.inr`。
2. δ 左半支：卡片写 `(Sum.inl r.1, …)`，若 `r := sδ …` 则 `r.1 : StS`，再包 `Sum.inl` 类型不对。
   本文件直接返回 `r.1`（即 `sδ` 的值本身），这才是「左半逐字用 `sδ`」。

## ② `TOut` vs sim 入口：逐字对账（诊断，不改表）

### 三个形状

```
TOut M W v₀ vs
  = hz :: ho^(q₀+1) ++ hz^(2k+1−q₀) ++ hs :: cellP M W ++ cellP M W
        ++ headcell W v₀ ++ cellsOf W vs ++ [hm]                     (q₀ = M.start.val)

EncTape W n' q v vsL vsR rest
  = hz :: ho^(q+1) ++ hz^n' ++ hs :: cellsOf W vsL ++ headcell W v
        ++ cellsOf W vsR ++ hm :: rest

initEncR M W n' pad x
  = EncTape W n' M.start (M.init x).head (replicate pad M.blank.val)
      ((M.init x).right.map Fin.val ++ replicate pad M.blank.val) []
```

对齐（`q = M.start`、`n' = P − q₀ = 2k+1−q₀`）后，`TOut` 就是

```
EncTape W (P−q₀) M.start v₀ [M.blank.val, M.blank.val] vs []
```

因为 `cellP M W = cell W M.blank.val`，所以「左格区 = 两个值为 `blank` 的格」。

### 结论（一句话）

`TOut` **能**当 `Rep` 的编码（对 `lc c = [blank, blank]`、`rc c = vs`、`state/head` 对上的 `c`），
但它**不是**任何 `initPadR M j x`（j ≥ 1）的编码：**右格区少了 `j` 格空白格**（`hm` 前要插 `j` 格），
而且左格区 `TOut` 恒为 2 格，`initEncR` 是 `j` 格 —— 两个 `j` 是同一个数，所以 `j ≥ 1` 时**必然对不上**。

| 区段 | `TOut` | `initEncR … pad` | 何时相等 |
|---|---|---|---|
| 状态段 | `ho^(q₀+1) ++ hz^(P−q₀)` | 同（`n' = P−q₀`） | 恒等 |
| 左格区 | **2 格**（`cellP cellP`） | `pad` 格（`replicate pad blank`） | 仅 `pad = 2` |
| 头格 | `headcell W v₀` | `headcell W (M.init x).head`（`v₀ = …head.val`） | 恒等 |
| 右格区 | `vs`（**0 格右垫**） | `vs ++ replicate pad blank` | 仅 `pad = 0` |
| `rest` | `[]` | `[]` | 恒等（`Rep` 允许任意 `rest`，不构成障碍） |

`pad ≥ 1` ⇒ 右格区必不等 ⇒ 差的就是 **`hm` 前 `pad` 格空白格**（每格 `W` 个符号）。

### 实测（`#eval`，`W = 5, m = 2`，`k = K = 2`，`x = [true, false]`，`pad = 2`）

```lean
def M2 : TM (Fin 2) (Fin 2) where
  start := 0; accept := 0; reject := 1; blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ _ => (0, 0, Dir.stay)

#eval TOut M2 5 (M2.inp true).val [ (M2.inp false).val ]        -- tout
#eval initEncR M2 5 (2 * 2 + 1 - M2.start.val) 2 [true, false]  -- enc（pad = 2）
#eval (TOut …).length, (initEncR …).length
#eval (TOut ….zip (initEncR …)).findIdx? (fun p => p.1 != p.2)
```

输出（`ΓH = Fin 10`：`hz=0 ho=1 hhd=6 hm=7 hs=9`）：

```
tout = [0, 1, 0,0,0,0,0, 9, 0,1,0,0,0, 0,1,0,0,0, 6,1,1,0,0, 0,1,0,0,0, 7]
enc  = [0, 1, 0,0,0,0,0, 9, 0,1,0,0,0, 0,1,0,0,0, 6,1,1,0,0, 0,1,0,0,0,
        0,1,0,0,0, 0,1,0,0,0, 7]
length: 29 vs 39；首个不同下标：some 28
```

即：**前 28 个符号逐字节相同**（`hs` 之前全部、`cellP cellP`、头格、`cellsOf` 那一格），
差别只是 `hm`（`7`）之前多了 `2 × 5 = 10` 个符号 = **2 格空白格**。左边 2 格正好对上（`pad = 2` 的情形），
所以本例里「差」纯粹就是右边 `pad = 2` 格垫。

### 给 E5 的交接（不是本次的活）

要在 `hm` 前插 `j` 格空白格（`cellsOf W (replicate j blank.val)`，值 = `M.blank.val`），才能让
`TOut` 变成 `initPadR M j x` 的编码。另注意两条路的选择：

* 走 `sim_init_acc` / `sim_init_rej`（`initEncR`，左/右都是 `n+1` 格）：除了右边插格，左边也得从
  2 格变成 `n+1` 格 —— 只有 `n = 1` 时自然吻合；
* 走 `sim_acc` / `sim_rej`（`Rep` 前提是通用的、`c` 随便给）：只需 `c.left` 是 2 格 `blank`
  （已对上）且 `c.right` 尾部至少 1 格垫（`stepOk_pad2` 要 `2 ≤ jl`、`1 ≤ jr`），
  所以**右边插 ≥ 1 格**就够，左 2 格不用动。`dec_acc` / `dec_rej` 正是照这条路写的（`Rep` 前提原样）。

本次没有造插垫机（E5 的活），也没有改动任何已绿文件。
