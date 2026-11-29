# D11：`runKs` → 真 `polyEval`（`PvsNP/PolyEvalTM.lean`）

起点 D10（HEAD 4bdf38a）：`runK n c K a` 里 `c` 是**常量**，四形状/一拍/模板重发全绿。

## 1. 从常量 `c` 到系数表

D10 的 `runK` 只能一个 `c` 跑到底；真多项式要逐项系数。新文件把接口换成
「系数表 `cs` 逐拍取一项」，三个定义与 `accK`/`hzPrefixK`/`runK` 同构：

```
accS n : List ℕ → ℕ → ℕ        -- a ↦ a*n + c 逐项 foldl
pfxS n : List ℕ → ℕ → List ΓH  -- 逐拍 hz 前缀（最近一拍层最外层）
runKs n : List ℕ → ℕ → Cfg → Cfg  -- 逐拍串 iterStep，c 取表里下一个
iterStepsS n : List ℕ → ℕ → ℕ  -- 名义总步数（递归值）
```

## 2. **算术内核（本棒的主定理核心）**

`polyEval` 是 `foldr`（`polyEval (c::cs) n = polyEval cs n * n + c`）。
沿**反转**系数表跑一遍 `<shift>` 的 `foldl` 正好等于它：

```
accS_eq_foldl     : accS n cs a = cs.foldl (fun a c => a*n+c) a
accS_reverse_zero : accS n coeffs.reverse 0 = polyEval coeffs n   -- ★
```

★ 的证明：`accS_eq_foldl` + `EvalPolyTM.polyEval_eq_foldl_reverse`（`.symm`）。
**纯算术，不涉及机器**——这条先落地，机器才有落脚点。

## 3. 机器形状定理与主定理

```
theorem runKs_eq (n) : ∀ cs a L,
    runKs n cs a (roundIn a n L) = roundIn (accS n cs a) n (pfxS n cs a ++ L)
```
`List` 归纳，`generalizing a L`；`cons` 一步用 D10 的 `hornerIterStep_run`
（`iterStep a n c (roundIn a n L) = roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)`）
再把 `pfxS`/`List.append_assoc`/`List.cons_append` 拼上。

```
theorem polyEval_run (coeffs) (n) (L) :
    runKs n coeffs.reverse 0 (roundIn 0 n L)
      = roundIn (polyEval coeffs n) n (pfxS n coeffs.reverse 0 ++ L)
```
= `runKs_eq` + `accS_reverse_zero`。两行。

`polyEval_run_demo`：`coeffs=[1,2,3]`、`n=2` → `polyEval = 1+4+12 = 17`，
`decide` 真跑 `runKs 2 [1,2,3].reverse 0 (roundIn 0 2 [])`，
出口 `cfH 0 (pfxS 2 [3,2,1] 0) (hw^17 ++ hx :: hw^2 ++ [hz])`。

## 4. 公理 / 判据

零 sorry、零 admit。`accS_reverse_zero` ⊆ `[propext, Quot.sound]`；
`runKs_eq` / `polyEval_run` / `demo` ⊆ `[propext, Classical.choice, Quot.sound]`
（`Classical.choice` 由 `mulU_run` 传入）。

## 5. 步数量级（如实，未证闭式）

`iterStepsS n cs a` 是递归名义值，`iterStepsS_nil` 是 `rfl`。
量级：第 `k` 拍的 `a_k ≈ n^k`（乘上系数常数因子），一拍 `iterStepSteps` 由
`mulSteps a n` 的二次方主导 → `O((a_k·n)²) = O(n^{2k+2})`；
`d` 拍求和，末拍 `k=d` 主导 → **`O(d · (n^d)²)`**。
闭式没证（需要 `accS` 的算术界 `a_k ≤ (C+1)·n^k`），如实标注。

## 6. 没做 / 交接

1. **系数流地址机**：`iterStep` 仍把 `c` 当参数——真正的「从系数流读一格、读过后打标记」
   的取数机没造（要一个独立的读表 TM 把 `c` 送进 `iterStep`）。本棒是
   「系数表已在手里，逐拍喂」的**规格层**，机器层在此之上。
2. **入口初始化**：`roundIn 0 n L` 的 `0` 与首项系数装载、以及 `L` 的来源（输入串）
   D6 之前没接。
3. **步数闭式**：见 §5。
4. **终点 accept**：`runKs` 停在 `roundIn`（状态 `0`，块首格），要不要再一步
   改写成 `roundOut`/输出由最终装配机定（`roundOut` 已 open，随时可用）。
