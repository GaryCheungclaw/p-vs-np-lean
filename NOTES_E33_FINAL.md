# E33 · 按真实计数收口（`CntFullFinal.lean`）

日期：2026-11-29 · 仓库 `frontier/p-vs-np-lean` · 起点 HEAD `b2da708`

## 一句话

上一棒（E31）把 `hrest` 证伪了：入口形上一拍的真实代价不是 `a*n`，而是
`a + n + c + 2` 的合并值 —— `Eiter_closed`：
`Eiter a n c (roundIn a n L) = a*n + c + n + 2`，`Erest = c + n + 2`。
`CntFullExplicit.cntFKExp` 里硬编码 `a*n`，那条显式式**在入口形上不成立**。
本次新开 `PvsNP/CntFullFinal.lean`（不改任何已存在 `.lean`），把每拍换成真实值，并重新证整趟/收口/闭式。

## 结果（`lake env lean PvsNP/CntFullFinal.lean` → EXIT=0）

| 定理 | 内容 |
|---|---|
| `cntFKExp' n cs a` | `[] ↦ 0`；`c::cs ↦ (a*n + c + n + 2) + cntFKExp' n cs (a*n+c)` |
| `cntFKExp'_nil` | `cntFKExp' n [] a = 0` |
| **`cntFK_final`** | `cntFK n cs a (roundIn a n L) = cntFKExp' n cs a` |
| **`cntFull_final`** | `cntFull = cntFKExp' + cnt streamEnd (accFK+n+3) (runFK (roundInT a n []))` |
| **`seamThenEval_count_final`** | `∃ j ≤ k, run … = pad j … ∧ j = k - cntFull_final` |
| `sumSucc` / `sumSucc_cons` | `Σ_{i<K} a_{i+1}` |
| `cntFKExp'_eq_sumSucc` | `cntFKExp' = sumSucc + K*(n+2)` |
| `sumAcc` / `sumSucc_eq` | `Σ a_{i+1} = n·Σ a_i + Σ c_i` |
| **`cntFKExp'_eq_affine`** | `cntFKExp' = n·Σ a_i + Σ c_i + K·(n+2)` |
| `cntFull_final_sumSucc` | 整趟的求和式版 |

公理：`cntFK_final / cntFull_final / seamThenEval_count_final` → `[propext, choice, Quot.sound]`；
求和式/闭式 → `[propext]`。**零 sorry / 零 admit。**

## 证明要点

1. `cntFK_final` 逐拍归纳；每拍用 `Erest/HrestProof.Eiter_closed` 换成真实值，
   下一拍入口靠 `HornerIter.hornerIterStep_run`
   （`iterStep a n c (roundIn a n L) = roundIn (a*n+c) (hz :: replicate (a+n+1) hz ++ L)`）保持 `roundIn` 形。
2. `cntFull_final` = `cntFull` 展开（`EvalTail.roundInT_nil`）+ `cntFK_final`。
3. `seamThenEval_count_final` 直接取 E31 的 `seamThenEval_count_run` 的 `j` 并代入 `cntFull_final`。
4. 闭式分两层：
   - 第一层：每拍 `a*n + c + n + 2 = a_{i+1} + (n+2)` ⇒ `cntFKExp' = Σ a_{i+1} + K(n+2)`；
   - 第二层：`a_{i+1} = a_i*n + c_i` 逐拍 ⇒ `Σ a_{i+1} = n·Σ a_i + Σ c_i`，
     得终态 `n·Σ a_i + Σ c_i + K·(n+2)`。**化到「Σ a_i + Σ c_i」这层就收住**（再往下是几何和，要除法，不做）。

## 还剩什么

- `hrest` 本身是假命题（E31 已证 `hrest_false`），所以一切依赖 `hrest` 的旧引理只作历史；
  真实的 `cnt` 收口已在 `cntFull_final` / `seamThenEval_count_final` 里无条件给出。
- 若要把 `Σ a_i` 化成闭式（`a·(n^K−1)/(n−1)` 型），需整除/几何和，当前不做。
- 下一步（若要接 T8 主链）：把 `DeviceLayer` 缺口继续钉 —— 与本次计数无关。
