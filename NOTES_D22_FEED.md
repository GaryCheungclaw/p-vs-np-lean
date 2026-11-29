# D22：逐拍系数喂数（`PvsNP/CoeffPerRound.lean`）

D21 §4.1 的语义缺口（`cycleKTM` 的 `c` 在 K 拍内不变）在**调度层**接上了。

## 交了什么

| 定理 | 内容 |
|---|---|
| `feedSteps` / `feed_run` / `iterStepF_feed` | 取数相位逐字：`coeffTM` 把流首块 `o^c` 读成左带 `hread :: hw^c`，`c+1` 步 |
| `iterStepF` | 一拍复合机：系数取**系数表头**（不是外部固定参数），`c :: _` → `iterStep a n c` |
| `iterStepFSteps` | 名义步数 = `(c+1) + iterStepSteps`（`rfl`） |
| `iterStepF_run` ✅ | 前提只有「流首块是 `c`」；出口 = 下一轮 `roundIn` 形（逐字） |
| `runFK` / `accFK` / `hzPrefixFK` / `iterStepsFK` | `K` 拍，系数表逐拍消耗 |
| `runFK_run` ✅ | `roundIn a n L` → `roundIn (accFK cs a) n (hzPrefixFK cs a ++ L)` |
| `accFK_eq_polyEval` ✅ | `accFK cs a = polyEval (cs.reverse ++ [a]) n`（公理 ⊆ {propext}） |
| `runFK_polyEval` ✅ | 出口 acc 块 = 多项式值（交卷式） |
| `accFK_replicate` / `runFK_replicate` | 常数系数表退化成 D21 的 `accK`/`runK`（口径一致） |
| decide 小例 | `accFK 2 [1,0] 1 = 6`、`accFK 2 [0,1] 1 = 5`、`polyEval [1,0,1] 2 = 5` |

## 系数顺序怎么对上的

`cs = [c₁,…,c_K]`，第 j 拍用 `c_j`（先喂先用）⇒ `acc = a·n^K + c₁·n^{K-1}+…+c_K`。
`polyEval` 的 `foldr` 里**表头是最高次**，所以出口 = `polyEval (cs.reverse ++ [a]) n`。
核心引理 `polyEval_fold_inner`：`polyEval (xs ++ [a*n+c]) n = polyEval (xs ++ [c, a]) n`。
`reverse (c^K) = c^K` ⇒ 与 D21 `accK_eq_polyEval`（`polyEval (c^K ++ [a]) n`）一致，
`accFK_replicate`/`runFK_replicate` 显式对账。

## 还剩什么（精确）

1. **重编码搬运机**：`coeffTM` 出口 `hread :: hw^c ++ W` 里的 `hw^c` 正是
   `addIn a n c L` 要的块（`hw^(a*n) ++ hx :: hw^c ++ [hz]`），差一台
   「摘 `hread`、把 `hw^c` 挪到 `hx` 之后」的搬运机 —— 本文件不含（写清接口，未硬做）。
   它是 `initBridge` 出口（`o/z` 流）→ 本文件入口（流首块）之间的唯一硬件缺口。
2. **总装接线**：`runFK` 的出口与 D21 `cycleKT_run` 出口同形（`roundIn`），
   接 `streamEnd` 的 `accFK + n + 3` 步扫尾可直接套 D21 `streamEnd_run`
   （签名 `(A) (n) (L) []`），需要时加 `runFK_streamEnd` 一条即可。
3. `iterStepsFK` 仍是名义式（D21 §4.3 同口径），不是单条 `run N` 步数定理。

验证：`lake env lean PvsNP/CoeffPerRound.lean` 绿；零 sorry/admit；
公理报告：`iterStepF_run`/`runFK_run`/`runFK_polyEval` ⊆ {propext, Classical.choice, Quot.sound}，
`accFK_eq_polyEval` ⊆ {propext}。未改任何已有 `.lean`（为 import 重建了 `TEntryD21.olean`，正文未动）。
