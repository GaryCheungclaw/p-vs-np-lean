# D10 · `n` 模板重发机 + `polyEval` 迭代骨架（一拍 + K 轮接口）

新增文件（两个 `.lean`，未改任何既有文件）：`PvsNP/TmplReemit.lean`、`PvsNP/HornerIter.lean`

编译口径（只编自己，需要先补 olean）：

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -o .lake/build/lib/lean/PvsNP/TmplReemit.olean PvsNP/TmplReemit.lean
lake env lean -o .lake/build/lib/lean/PvsNP/HornerIter.olean PvsNP/HornerIter.lean
```

## 1. `TmplReemit.lean` —— `n` 模板重发

D9 的 `roundOut` 是 `cfH 9 (hz :: hz^{a+n+1} ++ L) (hw^{a*n+c} ++ [hz])`；
`addU` 出口把块尾 `hz` 之后全截掉，所以 `hx :: hw^n` 模板必须在两轮之间补回。
这和 `roundMove` 是同一台机（`c` 换成模板宽 `n`），起名 `tmplReemit n := roundMove n`：

```
theorem tmplReemit_run (m n) (P') :
    (tmplReemit n).run (tmplReemitSteps m n) (cfH 9 (hz::P') (hw^m ++ [hz]))
      = cfH 0 (hz::P') (hw^m ++ hx :: hw^n ++ [hz])
theorem tmplReemit_roundOut (a n c) (L) :
    (tmplReemit n).run (…(a*n+c) n) (roundOut a n c L)
      = roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)      -- 两轮转接
```

步数 `tmplReemitSteps m n = 2*(m+n)+4`（线性，`tmplReemitSteps_eq` 是 `rfl`）。
`decide` 真跑 3 条（`(0,0)、(1,1)、(2,2)`）。

## 2. `HornerIter.lean` —— 一拍 + K 轮接口

一拍 `iterStep a n c : Cfg → Cfg` = `mulU → roundMove c → addU → tmplReemit n`：

```
theorem hornerIterStep_run (a n c) (L) :   -- 前提只在入口形 roundIn
    iterStep a n c (roundIn a n L) = roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)
```

证明两行：`hornerRound_full_run` + `tmplReemit_roundOut`。
一拍步数 `iterStepSteps a n c = mulSteps a n + roundMoveSteps (a*n) c
+ addSteps (a*n) c + roundMoveSteps (a*n+c) n`（乘法段二次方主导）。

K 轮（累计形，全部参数化，不硬编码 `3`）：

* `accK n c k a`：`a_{j+1} = a_j*n + c`；
* `hzPrefixK n c k a`：左带 `hz` 前缀，最近一轮的层最外层；
* `runK n c k a X`：`k` 拍串联；`iterStepsK`：名义总步数。

```
theorem hzPrefixK_layer (k a) : hzPrefixK k (a*n+c) ++ (hz :: hz^{a+n+1}) = hzPrefixK (k+1) a
theorem runK_run (K a n c) (L) :
    runK n c K a (roundIn a n L) = roundIn (accK K a) n (hzPrefixK K a ++ L)
```

（`runK_run` 是 `Nat` 归纳；入口前提只有 `roundIn` 形，左带全参数化。）

## 3. 公理

`tmplReemit_run` / `tmplReemit_roundOut` ⊆ `[propext, Quot.sound]`；
`hornerIterStep_run` / `runK_run` ⊆ `[propext, Classical.choice, Quot.sound]`（沿用 `mulU_run`）；
`hzPrefixK_layer` ⊆ `[propext]`。

## 4. 没做 / 下一棒

1. **真正的 `polyEval`**：`K` 要等于多项式次数 `d`（且 `c` 逐项来自系数），
   需要一个「系数表 → 逐拍 `(a, c)` 流」的地址机读系数；本棒只给骨架。
2. **步数闭式**：`iterStepsK` 目前是递归名义值；要证 `O(d · (n^d)^2)` 的闭式
   需要 `accK` 的算术界（`a_k ≤ (n+1)^{k+1}` 一类）。
3. **入口初始化**：从输入串造 `roundIn`（含首项系数装载），D6 之前的初始化段没接。
4. 终点 `accept` 判定：`runK` 跑完停在第 `K` 轮入口形（状态 `0`），要不要再一步
   收尾（改写 `hx`/输出）由最终装配机决定。
