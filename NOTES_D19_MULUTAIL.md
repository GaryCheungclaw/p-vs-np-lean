# D19 · `mulU` 的 T 尾通式（残差：**已闭合**）

文件：`PvsNP/MulUTail.lean`（新增；**未改任何已有 `.lean`**）
验证：`lake env lean PvsNP/MulUTail.lean` → 0 error；
公理：`tail_first ⊆ {propext, Quot.sound}`，其余 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 1. 结论（绿）

```
tail_first (a b) (L P) (1≤a) (1≤b) :
    mulU.run (a+b+3) (cfH 0 L (hw^a ++ hx :: (hw^b ++ [hz] ++ P)))  =  firstCopy a b L P
    -- firstCopy a b L P = cfH 4 (ho :: hw^{b-1} ++ hm :: hx :: hw^{a-1} ++ hs :: L) P
    -- 关键：对**任意 P 同形**（不是只对 [hz]）

mulU_runT (a b) (L) (1≤a) (1≤b) :
    mulU.run (mulSteps a b) (cfH 0 L (hw^a ++ hx :: (hw^b ++ [hz, hz])))
      = HornerPoly.mulOut a b L          -- 双空白入口 → 单空白出口，字面

iterStepT_run_free (a n c) (L) (1≤a) (1≤n) :
    iterStep a n c (roundInT a n L) = roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)

runKT_run_free (n c K a) (L) (1≤n) (1≤a) :
    runK n c (K+1) a (roundInT a n L) = roundIn (accK n c (K+1) a) n (hzPrefixK n c (K+1) a ++ L)
```

## 2. 证明思路（**不是**逐相改写 700 行）

D18 猜的补法是「5~8 条相引理尾巴 `[hz] → [hz]++Z`」。实测：**那样写出来的是错的**。
`#eval` 显示，双空白入口的整跑出口是**单**空白（`hw^{ab} ++ [hz]`），
并不是「原出口 + 多一个 `hz`」。原因：机器每轮写拷贝时踩**空**一次，
`move` 右移踩空 = `⟨a::l, blank, []⟩`，与踩在显式的 `hz` 上 **完全相同** ⇒
多出来的那一格在第一次踩空时就被吃掉，之后两边的轨迹**逐字相同**。

所以只需证**一段前缀**：

1. `tail_first`：跑到「写第一个拷贝 `ho`、踩进 `P`、回头进状态 4」，
   步数 `a+b+3`（= 1 写 `hs` + `a+1` 右行 + 1 撞 `hx` + 1 消耗计数器 + `b-1` 右行 + 1 写拷贝），
   结论对 `P` **同形**（`P=[]` 时读头落新空白，`P=[hz]` 时落第二格，`cfH` 下同值）。
2. 于是 `P=[]`（`mulU_run` 的入口）与 `P=[hz]`（`roundInT` 的入口）
   **字面落到同一配置**（`cfH_blank_tail` 是 rfl），后段完全一致 ⇒ `mulU_runT`。
   用 `TM.run_add` 把 `mulSteps a b` 拆成 `(a+b+3) + 余下`，余下那段两边同起点 ⇒ 同一个 `run`。
3. 算术骨头：`mulSteps_ge : a+b+3 ≤ mulSteps a b`（`loopChain ≥ b`、`finSteps ≥ 1`）。

副产品两条：`roundSteps_pos`、`le_loopChain`。

## 3. ⚠️ D18 的 `MulUTailSpec` 字面是**假的**（唯一真实边界）

```
mulU_runT_zeroA_not : mulU.run (mulSteps 0 1) (roundInT 0 1 []) ≠ mulOut 0 1 []   -- by decide
```

`a = 0`（或 `b = 0`）时机器**从头到尾不踩空**（清零路读到 `hz` 就接受），
多出来的那一格空白留了下来 → 出口右带 `[hz, hz]`，`mulOut` 要 `[hz]`，字面不等。
所以通式必须带 `1 ≤ a`、`1 ≤ b`；`iterStepT_run` / `runKT_run` 的「无假设」版
实际是「`1 ≤ a`、`1 ≤ n` 假设版」（`iterStepT_run_free` / `runKT_run_free`）。
如果下游真需要 `a = 0` / `n = 0`，得在那个入口上补一格（或走 `TailEq`），不能直接套字面等式。

## 3c. 退化边的**精确**出口（已证，`phase0T` 副产品）

```
phase0T (a b) (L P) (1≤a) : run (a+2) (cfH 0 L (hw^a ++ hx :: (hw^b ++ [hz] ++ P))) = outerStart a b L P
mulU_runT_zeroA (b) (L)   : run (mulSteps 0 b) (roundInT 0 b L) = cfH 9 (hz^{b+1} ++ L) [hz, hz]
mulU_runT_zeroB (a) (L) (1≤a) : run (mulSteps a 0) (roundInT a 0 L) = cfH 9 (hz^{a+1} ++ L) [hz, hz]
```

即：退化边出口 = `mulOut` 的右带**多一格 `hz`**（左带/状态/读头都对）。
下游要接退化边，只需在 `roundInT` 那一侧把尾巴砍掉一格，或给 `mulOut` 加个 `TailEq`。
（`phase0T` 是 `phase0` 的尾巴参数化版：`[hz] → [hz] ++ P`，`P` 任意。）

## 4. 还剩（给下一条线）

1. `cycleKTM` 的 T 入口版：`cycleKTM n c (K+2) a (roundInT a n L)` —— 首拍吸收（`iterStepT_run_free`）+ `cycleKT_run` 同拼，一步可得。
2. `streamEnd` 接 `roundInT` 出口右带形状。
3. `1 ≤ a` 边界的下游影响：查 `HornerIter` 链上 acc 是否可能为 0；若可能，
   用 `mulU_runT_zeroA/zeroB` 的「多一格 `hz`」形，别硬套 `mulOut`。
