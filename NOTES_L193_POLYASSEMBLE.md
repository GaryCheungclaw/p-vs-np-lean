# L193 · `mulVar` 总装：多项式机 ▸ 抹模板 ▸ `Station`

**文件**：`PvsNP/MulVarPolyAssemble.lean`（新，不改任何已存在 `.lean`）
**判据**：零 sorry / 零 admit。实测公理：
`mulPoly_run` / `mulPoly_station` → `[propext, Quot.sound]`；
步数三条 → `[propext, Classical.choice, Quot.sound]`。

## 交付

### 1. 段复合器
- **`mulPolyTM M N e dec`** = `(blockSimFin M e dec).seq (blockSimFin N e dec)`
  （两端**共用同一编码** `e / dec`，交接带形状一致）。
- 小件：`mulPolyTM_start / _accept / _blank`（`@[simp]`，都是 `rfl`）。
- **`mulPolyPolyErase cs b`** = `hornerPolyTM cs b` ▸ `mvErase b`，编码 `Enc10.encBlk / decBlk`。

### 2. 契约层总装
- **`mulPoly_station`**：`Station M In Mid p` + `Station N Mid Out q`
  ⇒ `Station (M.seq N) In Out (fun n => p n + 1 + q n)`（即 L179 `mulVar_comp_station`，
  这里给出「多项式机 ▸ 抹模板」的接线点；出口在 `Sum.inr`、前段在 `Sum.inl` ⇒ 交接不停机）。
- **`mulPoly_station_block`**：块编码层同款（两段 `blockSimFin` 的 `Station` ⇒ `mulPolyTM` 的 `Station`）。
  与 `station_blockSimFin_p`（L179）配合即可给出各段 `Station`。

### 3. 整条 `run` 等式
- **`mulPoly_run`**：`∃ L a R, (M.seq N).run (p n + 1 + q n) (ofTap (M.seq N).start (In n))
  = ⟨(M.seq N).accept, L, a, R⟩ ∧ PaddedTape (Out n) ⟨L, a, R⟩`。
  证明链：`hM.exit` → `seq_run_accept_from'`（前段 `Station.safe` 给沿途不停机、
  后段 `comp_N_safe` 经 `run_padded` 搬回理想入口）→ `hN.exit` → `pad_trans` 传 `Out n`。
  即：**跑完 = 前段步数 + 1 + 后段步数**，落点 = 后段落带（`Out n` 的空白加宽版）。

### 4. 步数（四次，绝不三次）
- **`meSteps_le_four`**：`mvEraseSteps m b = 2m+2b+4 ≤ 39 (m+1)² (b+1)²`
  （常数 `39` 与 `mvSteps_le` 对齐，便于总账相加）。
- **`mulPolySteps_le`**：`mvEraseSteps m b + 1 + mvSteps a b
  ≤ 39(m+1)²(b+1)² + 1 + 39(a+1)²(b+1)²`（前段四次界直接引 L179 `mvSteps_le`）。
- **`mulPolySteps_cubic_false`**：`¬ ∃ κ, ∀ a b, mvSteps a b + 1 ≤ κ(a+1)(b+1)²`
  （沿用 L179 `cubic_bound_false` 的反例族 ⇒ 任何含 `mvSteps` 和项的总账都不能写三次）。

## 备注
- `mvErase b` 是 `TM ℕ ΓH`，`hornerPolyTM cs b` 是 `TM HSt ΓH`；总装一律经
  `blockSimFin` 抬到 `Option Bool` 字母表（`Station` 只认 `Option Bool`）。
- 段 `Station` 的落地义务（`hhalt` / `hland` / `hout`）按 L179 模板留给
  `station_blockSimFin_p` 的调用方显式给出；本文件只做**复合与代价账**，不重证段内语义。
