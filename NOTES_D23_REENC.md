# D23：重编码搬运机 `reencodeTM` + 任意系数表总装（`PvsNP/ReencodeD23.lean`）

D22 §「还剩什么」两条都接上了。

## 1. 重编码搬运机 `reencodeTM`

D22 说缺口是「`coeffTM` 出口左带 `hread :: hw^c ++ W` 差一台摘 `hread` + 把 `hw^c`
挪到 `hx` 之后的机器」。**查清后发现 `cfH` 的左带是「读头相邻格在前」**，所以
`hread :: hw^c ++ W` 里 `hread` 就在读头左边一格、`hw^c` 紧贴它 —— 不需要跨越任意工作区
`W`，`c+1` 格就能摸到。于是这台机只要照 `roundMove` 的引擎再造一遍，把
**入口状态改成 `2`**（直接接 `coeffTM` 的 accept 相）、**回程停止符改成 `hread`**
（不改写它，左带记账逐字保留）即可：

| 项 | 内容 |
|---|---|
| `reencδ` / `reencodeTM c` | `2` 入口右行 → `10..10+c-1` 吐块 → `10+c` 收尾 → `11+c` 左行 → `0` 出口；`accept=1`、`reject=3` 与所有工作状态不撞号 |
| `reencSteps m c` | `2*(m+c) + 4`（与 `roundMoveSteps` 同款，线性） |
| **`reencode_run`** ✅ | `cfH 2 (hread :: P') (hw^m ++ [hz])` → `cfH 0 (hread :: P') (hw^m ++ hx :: hw^c ++ [hz])`，前提只有入口形 |
| **`reencode_run_coeff`** ✅ | 接口版：入口逐字是 `coeffTM` 出口形 `cfH 2 (hread :: hw^c ++ W) (hw^m ++ [hz])` |
| **`reencode_addU_run`** ✅ | 再喂 `AddU.addU_run`：`addSteps m c` 步后交出 `hw^{m+c}` 块（`cfH 9 (hz :: hread :: hw^c ++ W) (...)`） |
| `reencode_noHalt` | 三个分相边界（`2`、`10`、`11+c`）都不 halted；跑满步数即止，不靠停机判定 |
| decide 小例 | `(m,c) = (1,2)`、`(2,0)`、`(0,1)` 真跑 |

**为什么现有原语不够**（给下一条线的人）：`roundMove c` 的入口状态是 `9`、回程停止符是
`hz`（吃一格 `mulU` 空白）——`coeffTM` 出口是状态 `2`，且 `hread` 不能当 `hz` 用
（它要留作「这块已读过」的记账）。所以不是加个 `run_add` 就能接：必须换状态号 +
换停止符，且 `roundMove` 的 8 条 `d_*` / 走路引理全部要按新 δ 重证（本文件照抄了骨架）。
`ShiftTM` 是**常数位**平移（改的是块的绝对位置），不认 `hread` 记号，解决不了「摘标记 +
把块插到 `hx` 之后」这件事。

**剩下的真缺口（说清，不硬做）**：`coeffTM` 读完以后，**流余下部分 `rest` 还在右带读头处**，
而 `mulU`/`roundMove` 要求右带恰好是 `hw^m ++ [hz]`（块后是全空）。所以整条流水线还需要
一台「**把 `rest` 停到别处**」的机（单带机上不能删格，只能整体右移 → 时间/空间都要
`Ω(|rest|·|块|)` 或先用 `TranscodeU` 的编码换道）。这一台不在本文件里，也不在
`AddU`/`MulU`/`ShiftTM`/`RoundMove` 任何一台里 —— 是 D24 的活。当前所有总装定理
（D21 的 `polyEval_full_run*`、D22 的 `runFK_*`、本文件的 `polyEvalArbitrary_run`）
都是**名义语义层**：入口假设「流已在起点、右带上只有工作块」。

## 2. 任意系数表总装

| 定理 | 内容 |
|---|---|
| `arbSteps n cs a` | `iterStepsFK n cs a + (accFK n cs a + n + 3)`（`arbSteps_eq` 定义即规格） |
| **`runFK_streamEnd`** ✅ | `runFK` 出口接 `streamEnd` 单空白扫尾：`accFK + n + 3` 步，出口带子逐字（左带含 `hzPrefixFK ++ L`） |
| **`polyEvalArbitrary_run_out`** ✅ | 同上但出口 acc 块 = `polyEval (cs.reverse ++ [a]) n` |
| **`polyEvalArbitrary_run`** ✅ | 任意 `cs` 从 `roundIn a n L` 跑到**自动 accept**（`streamEnd.halted`），步数 `accFK + n + 3` 的扫尾 + D22 的 `iterStepsFK` |
| decide 小例 | `cs = [1,0]`、`a = 1`、`n = 2` 自动 accept |

即：D21 的 `polyEval_full_run`（常数系数表 `c^K`）已被 D22+D23 推广成
**任意系数表 `cs`**，出口 = `polyEval (cs.reverse ++ [a]) n`，自动判停。

## 判据

零 sorry、零 admit。公理报告：

* `reencode_run` / `reencode_addU_run` ⊆ `{propext, Quot.sound}`
* `polyEvalArbitrary_run` / `polyEvalArbitrary_run_out` ⊆ `{propext, Classical.choice, Quot.sound}`

验证：`lake env lean PvsNP/ReencodeD23.lean` 绿。**未改任何已有 `.lean`**（只新增本文件）。

## 还剩什么（精确）

1. **流的停放/换道机**（上面 §1 末）：`rest` 在右带读头处，`mulU` 要它让位。
   两条路：(a) 先整体右移 `rest` 再跑一轮（时间 `O(|rest|)`/轮，总 `O(K·|rest|)`）；
   (b) 用 `TranscodeU` 把流编到左带（`hread` 记账已经在左带，顺手）。
2. **`reencode_run` 还没有接进 `iterStep`/`runFK` 的物理版**：`iterStep` 现在仍是
   「`c` 作外部参数」的名义复合（`tmplReemit` 直接吐 `hw^c`）。真接法是
   `coeffTM → reencodeTM → mulU → roundMove(no-op) → addU → tmplReemit`，
   其中 `roundMove` 那步的 `c` 要换成「从带上读」，即本轮这台机。
3. `iterStepsFK` 仍是名义式（D21 §4.3 同口径）。
