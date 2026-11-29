# D49：系数路线总装（一条链从入口到 accept）

仓库 `frontier/p-vs-np-lean`。文件 `PvsNP/CoefAssemble.lean`（新，162 行）。
验证：`lake env lean PvsNP/CoefAssemble.lean` → EXIT=0；零 sorry/admit；
公理 ⊆ `[propext, Quot.sound, Classical.choice]`。

## 1. 三段硬件与接缝

| 段 | 定理 | 入口 → 出口 | 步数 |
|---|---|---|---|
| ① 入口桥 | `InitBridgeWire.entryWire_run` | `roundIn a n L` → `cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])` | `entryTotal a n = (2*(a+n)+3)+(a+1)` |
| ② 搬运机 | `FerryCoef.ferry_run` | 上式 → `roundIn a n L` | `ferrySteps a n`（`a=0: 2n+4`；`a≥1: 2n+a+3`） |
| ③ 重编码+总装 | `ReencodeD23.polyEvalArbitrary_run` | `roundIn a n L` → 自动 accept | `accFK n cs a + n + 3`（尾段；前半 `runFK` 步数另记 `arbSteps`） |

**接缝 ①→②**：`ferry_run` 入口 `cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])` 与
`entryWire_run` 出口**逐字相同**（状态 `2`、左带 `hread :: hw^a ++ L`、右带 `o^n ++ [hz]`）。
**差 0 步、0 重贴**——`entryWire_ferry_run` 就是直接复合，无移位无改写。

**接缝 ②→③**：`ferry_run` 出口 `roundIn a n L` 就是 ③ 的入口本身。
**差 0 步、0 重贴**——`runFK n cs a : Cfg → Cfg` 直接吃这个 `roundIn`。

**接缝 ①内部**：`initTM`（取数流 `o/z`）▸ `coeffTM`（读首块 `o^a`），
由 `InitBridge.pipeline_run_one` 串好，`(2*(a+n)+3)` + `(a+1)`，与 `L` 无关。

## 2. 本文件定理

* `coefSteps n cs a = entryTotal a n + ferrySteps a n + (accFK n cs a + n + 3)`：名义总步数（`coefSteps_eq` = rfl）。
* `coefFront_run`（= `entryWire_ferry_run`）：①②复合 = 恒等回 `roundIn a n L`。
  `coefFront_run_steps`：入口桥步数写 `entryTotal - (a+1)` 口径。
* **`coefRun_run`**：整条逐字——入口 `roundIn a n L` ▸ ①②（恒等）▸ ③ `streamEnd` 尾段，
  终态 `cfH 9 (hz :: hw^n ++ hx :: hw^{accFK} ++ (hzPrefixFK ++ L)) []`，各段步数显式。
  证明：`rw [coefFront_run]`（把前段烧成恒等）→ `ReencodeD23.runFK_streamEnd`。
* `coefRun_out`：同终态，acc 块写 `polyEval (cs.reverse ++ [a]) n`
  （`rw [coefFront_run, accFK_eq_polyEval]` → `polyEvalArbitrary_run_out`）。
* **`coefRun_halted`**：整条跑到 `streamEnd.halted`（自动 accept）——`rw [coefFront_run]` → `polyEvalArbitrary_run`。
* `decide` 小例（最小参数 `n=0, cs=[], a=0, L=[]`）：
  - `decide_front_0_0`：①② 8 步回 `roundIn 0 0 []`；
  - `decide_coefRun_0_0`：整条 11 步（4+4+3）落 `cfH 9 [hz, hx] []`。

## 3. 为什么是「嵌套 run」而不是单个 `TM.run`

本仓库 `TM` 无复合算子（`grep "def comp"` 空）；`TM.run_add` 只对**同一台**机拆分。
三台机（`initTM`/`ferryTM`/`streamEnd`）结构不同，故「一条 run」= 逐段嵌套的 `run`
复合 + 名义总步数 `coefSteps`，与 `polyEvalArbitrary_run` 自身口径一致
（它也是 `runFK` 函数链 + `streamEnd.run` 的嵌套）。真正的「零缝隙」结论靠两条接缝
的**逐字同形**（①②→③）——已在 §1 钉死。

## 4. 坑（D48 §5 依旧适用，本轮复用）

1. 本仓库 `++` 左结合，`A ++ B ++ C ≠ A ++ (B ++ C)`（非 defeq）——终态形状一律
   抄 `runFK_streamEnd` 打印文本（右嵌套）。
2. `rep 0` 模式在 elaboration 阶段被缩掉 → decide 例子 RHS 直接写 `[hz, hx]`，别写 `replicate 0`。
3. `TM.run_add` 的 `M` 是显式参数（本轮未用）。
4. 步数口径混用会 type mismatch：`polyEvalArbitrary_run_out` 的步数是
   `polyEval … + n + 3`，不是 `accFK … + n + 3` → 先用 `accFK_eq_polyEval` 把
   目标改写成 `polyEval` 口径再 exact。

## 5. 剩什么

系数路线（入口 → accept）本条**已通**。上层「多条系数路拼整机」/ 与 E 线的
`bridgeThenEval_run`（`CrossSeam.lean`）合流，仍要求一台把 `seamIn` 搬到
`roundIn a n L'` 的 `sh`——那一格仍是假设（`bridgeThenEval_run` 的 `hsh`）。
