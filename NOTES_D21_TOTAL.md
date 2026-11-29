# D21 · 第 5 项总装：`polyEval_full_run`（系数表 + `n` → 自动 accept）

仓库 `projects/frontier/p-vs-np-lean`，起点 HEAD `751ee8d`（D20）。
文件：`PvsNP/TEntryD21.lean`（新增；**未改任何已有 `.lean`**）。
验证：`lake env lean PvsNP/TEntryD21.lean` → **0 error、0 warning**。
公理：`scan_list_single` / `streamEnd_accepts_roundIn` ⊆ `{propext, Quot.sound}`；
`accK_eq_polyEval` ⊆ `{propext}`；
`polyEval_full_run` / `polyEval_full_run_T` ⊆ `{propext, Classical.choice, Quot.sound}`。
零 sorry、零 admit。

（注：`TEntryD20.olean` 原来丢了，用 `lean -o .lake/build/lib/lean/PvsNP/TEntryD20.olean PvsNP/TEntryD20.lean`
重建；未改 `TEntryD20.lean` 正文。）

## 1. 结论（全绿）

```
-- ① 单空白变体
scan_list_single (l) (hl : l 全 hw/hx) (L) :
    streamEnd.run (l.length + 2) (cfH 0 L (l ++ [hz]))
      = cfH 9 (hz :: (l.reverse ++ L)) []                       -- R = [] 版
streamEnd_run_single (a n) (L) :
    streamEnd.run (a+n+3) (cfH 0 L (hw^a ++ hx :: (hw^n ++ [hz])))
      = cfH 9 (hz :: (hw^n ++ (hx :: (hw^a ++ L)))) []
streamEnd_accepts_roundIn (a n) (L) :
    streamEnd.halted (streamEnd.run (a+n+3) (roundIn a n L))    -- 单空白出口直接 accept

-- ② acc = 多项式值
polyEval_rep_shift (c n) (k a) :
    polyEval (c^k ++ [a*n+c]) n = polyEval (c^k ++ [a]) n * n + c
accK_eq_polyEval (n c K a) :
    accK n c K a = polyEval (c^K ++ [a]) n                      -- 出口带子 = 多项式结果

-- ③ 总装
polySteps (n c K a) := cycleKSteps n c (K+1) a + (accK n c (K+1) a + n + 3)   -- 定义即规格
polyEval_full_run_out (n c K a) (L) :                             -- 出口逐字
    streamEnd.run (accK (K+1) a + n + 3) (cycleKTM n c (K+1) a (roundIn a n L))
      = cfH 9 (hz :: (hw^n ++ (hx :: (hw^{accK (K+1) a} ++ (hzPrefixK (K+1) a ++ L))))) [hz]
polyEval_full_run (n c K a) (L) :                                 -- 交卷版：自动 accept
    streamEnd.halted (streamEnd.run (accK (K+1) a + n + 3) (cycleKTM n c (K+1) a (roundIn a n L)))
polyEval_full_run_poly (n c K a) (L) :                            -- 步数/出口都换成 polyEval 字样
polyEval_full_run_T (n c K a) (L) (1≤n) (1≤a) :                   -- D20 T 入口版总装
    streamEnd.halted (streamEnd.run (accK (K+2) a + n + 3) (cycleKTM n c (K+2) a (roundInT a n L)))
```

## 2. 总装怎么拼的（口径逐字）

```
roundIn a n L                                   -- 入口：起始 acc 块 + n 块 + 单空白
  ├─ cycleKTM n c (K+1) a  …  (IterGateT.cycleKT_run；K+1 拍，无前提，单空白入口已收口)
  └─ roundInT (accK (K+1) a) n (hzPrefixK (K+1) a ++ L)   -- 双空白出口（hw^A 块）
       └─ streamEnd  (StreamEnd.streamEnd_run, R = []) → cfH 9 … [hz]  -- accept
```

* **步数**：`polySteps n c K a = cycleKSteps n c (K+1) a + (accK n c (K+1) a + n + 3)`，
  两段显式和（定义式，`polySteps_eq` 是 rfl）。`cycleKSteps` 本身的闭式在 D18
  `cycleKSteps_poly`（`K=0/1/2` 已摊平）——本文件不重证，只按名引用。
* **前提**：`roundIn` 入口版**无前提**（`cycleKT_run` 无假设）；T 入口版显式列
  `1 ≤ n`、`1 ≤ a`（D20 需要，`accK_pos` 自持）。
* **出口带子**：右带 `hw^{accK (K+1) a}` + 读头停空白；左带逐字保留所有扫过的格与
  `hzPrefixK` 空白前缀。`accK_eq_polyEval` 把 `accK` 译成 `polyEval (c^K ++ [a]) n`，
  `polyEval_full_run_poly` 是同一结论的 polyEval 字样版。

## 3. 单空白变体的作用（D20 §5.1 那条）

`roundIn`（单空白）出口可**直接** accept：`streamEnd_accepts_roundIn`，`a+n+3` 步。
语义：一拍单轮跑完（`iterStep` 出口 = `roundIn`）不必再多跑一拍凑双空白。
注意：`cycleKT_run` 的出口是 `roundInT`（双空白），所以总装走的是双空白扫描，
单空白变体是给「单拍/单轮出口」用的独立部件。

## 4. 精确断点（没硬凑的地方，写清楚）

1. **「系数表」只有常数系数**：`cycleKTM n c K a` 的 `c` 在 `K` 拍里**不变**，
   所以总装能落地的多项式是 `polyEval (c^K ++ [a]) n`（`K` 个相同系数）。
   真正的「逐拍读不同系数」（`initTM ▸ coeffTM` 每拍喂一个 `c`）**没有**接进
   `cycleKTM`：`iterStep a n c` 的 `c` 是外部常数，`CoeffStream` 的 per-round 喂数
   只在 `InitBridge.pipeline_run`（单拍、`k=2`）里做过。这是**语义缺口**，不是证明缺口。
2. **`initBridge` 段没进总装链**：`initBridge_run` 的出口是 `cfH 0 L (o^a z o^n z)`
   （`o/z` 流），而 `cycleKTM` 的入口是 `roundIn(T)`（`hw` 块）——两者之间要 `coeffTM`
   读回 + 重编码，正是第 1 条缺的那一环。所以本文件的总装**不含** `2*(a+n)+3` 这段；
   要含它，必须先做 per-round 系数喂数机器。
3. **`cycleKSteps` 不是「已证 run 步数」而是名义式**：`cycleKTM` 是 `run` 的复合定义，
   `cycleKSteps` 只是它的参数和（D18/D16 的写法）。总装步数因此是**两段名义式之和**，
   不是一条 `run N` 的单步计数定理。

## 5. 还剩什么

1. per-round 系数喂数（`initTM ▸ coeffTM ▸ (cycleKTM 单拍) ▸ …`）——真「系数表」入口，
   见 §4.1/4.2；这是第 5 项唯一真正的语义缺口。
2. 若只想口径好看：`polySteps` 的 `cycleKSteps` 部分可套 D18 `cycleKSteps_poly`
   摊成 `K` 参数多项式（`K=0/1/2` 已有），需要时可加一条 `polySteps_poly_K1` 之类。
3. 退化边（`a=0`/`n=0`）在总装层未展开：`roundIn` 入口版无前提，`a=0` 时
   `cycleKT_run` 仍成立（它不依赖正性），所以总装本身不受影响；D20 的退化边
   只影响 `mulU` T 尾的字面形。
