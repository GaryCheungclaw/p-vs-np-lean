# NOTES · L195 · `mulPolyPolyErase` 段内语义义务（`hhalt`/`hland`/`hout` + `Mid` seam）

文件：`PvsNP/MulVarPolySeam.lean`（只新增，未改任何已存在 `.lean`）
gate：`lake env lean PvsNP/MulVarPolySeam.lean` → EXIT=0，零 sorry/admit，
公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 结论：后段（`mvErase`）的 `Station` 是**假命题**，不是漏做

L193 的 `mulPoly_run` / `mulPoly_station` 要两条前提：

    前段 Station (blockSimFin (hornerPolyTM cs b) encBlk decBlk) In Mid p
    后段 Station (blockSimFin (mvErase b)      encBlk decBlk) Mid Out q

本文件把后段逐条量过，结论：

| 义务 | 后段 `mvErase` |
|---|---|
| `hstart` | ✅ `start = ⟨0, Ph.r0, …⟩` |
| `hhalt` | ✅ **最强版**：任意步数都永不停机 |
| `hland` | 走 `BlockSim.blockSim_run_full` 本可给（要 `hhalt`，已有） |
| `hout` | 取 `Out := tap (bz …)` 即 `paddedTape_refl` |
| **`hacc`** | ❌ **假** ⇒ 整个 `Station` 不存在 |

### 为什么 `hacc` 假（三步链）

1. `mvErase b`：`start = 0`、`accept = 5+b`、`reject = 6+b`；
   `meδ` 输出状态永不为 `5+b`/`6+b`（L183 `meδ_fst_ne_accept/reject`）。
   ⇒ 不变量：状态 ∉ {5+b, 6+b} 沿整条轨道保持
   （`mvErase_inv`，停机格局 `step = id` 也保）。
   ⇒ 从 `0` 出发 **永不受理、永不拒绝**，因此**永不停机**（`mvErase_never_halted`）。
2. `blockSimFin` 的停机态 = `⟨M.start, Ph.halt, …⟩`，唯一通往 `Ph.halt` 的分支是
   `if st.ph = Ph.r0 ∧ st.q = M.accept`；它要求 `st.q = 5+b`，被第 1 步的不变量排除
   （`blk_step_inv` / `blk_inv`：`ph ≠ halt` 与 `q ≠ accept` 同步保持；
   其余相位的 δ 只把 `q` 原样搬或换成 `(M.δ …).1`，都 ≠ `accept`）。
   ⇒ `blockSimFin (mvErase b) …` 相位永不到 `halt`，即**永不停机**
   （`mvErase_blk_never_halted`，这是后段 `hhalt` 的块编码形态）。
3. `Station.exit` 要求第 `p 0` 步落在 `accept`（= 停机态），与第 2 步直接矛盾
   ⇒ `mvErase_blockSimFin_no_station`：**不存在任何** `Mid Out p`，
   连 `∃ Mid Out q` 都不存在（`mulPolyPolyErase_back_station_absent`）。

所以 `mulPoly_run` 在 `(hornerPolyTM cs b, mvErase b)` 这一对上**不可实例化**——
不是步数不够，是后段压根不受理。L193 把 `hhalt/hland/hout` 留空是**对的**。

## 前段（`hornerPolyTM`）

* `hacc` ✅：`hornerPoly_run`（L186）落点就是 `accept = HSt.running 0 (Sum.inr 0)`
  （`hornerPoly_lands_accept`）。
* `hhalt` ❌ 未证：`HornerPolyNoHaltPending c cs' b`（明确 Prop，逐字形态）。
  L186 归纳过程里逐相用过 `not_halted_pair`，但**没抽成独立引理**。

## 交给下一层的两根线

1. `HornerPolyNoHaltPending c cs' b` —— 前段 `hhalt`。可照 L193 里
   `poly_run_mul` 的思路，把「每相都 `not_halted_pair`」抽成
   `∀ k ≤ 该相步数, ¬ halted` 的引理，再按 `runLenR` 的分段拼接。
2. `EraseStationFixPending b` —— 后段修法：给 `mvErase` 换受理号到出口 `4+b`
   （`δ` 一字不改，只 `accept := 4+b`，正是 L183 已证的 `mvErase_run` 出口状态），
   再补「部分步状态 ≠ `4+b`」。这两条一有，`mulPolyPolyErase_station_of_segments`
   就能直接落到具体实例（该接口已证，无残留显式参数）。

## 已交货清单（`MulVarPolySeam.lean`）

* `move_state` — `move` 不改状态。
* `mvErase_inv` / `mvErase_state_ne_accept` / `mvErase_state_ne_reject` / `mvErase_never_halted`
  —— 抹模板机从 `0` 出发永不受理 / 永不拒绝 / 永不停机（后段 `hhalt` 最强版）。
* `blockSimFin_accept_ph` / `blk_step_inv` / `blk_inv` / `blk_never_halted`
  —— 通用：`blockSimFin M` 相位永不到 `halt`（只需 `∀q a, (M.δ q a).1 ≠ M.accept`）。
* `mvErase_blockSimFin_start_ph` / `mvErase_blk_never_halted` —— 抹模板段的块机形态。
* `mvErase_blockSimFin_no_station` / `mulPolyPolyErase_back_station_absent`
  —— **后段无 `Station`**（核心发现）。
* `hornerPoly_lands_accept` —— 前段 `hacc` ✓。
* `HornerPolyNoHaltPending` / `EraseStationFixPending` —— 两个明确缺口 Prop。
* `mulPolyPolyErase_station_of_segments` —— 两段补齐后的复合 `Station` 接口（无残留参数）。
