# L219 · 编码层补白分配律 + 两段 `Station` 的无条件（`aux` 取坐标）版

文件：`PvsNP/MulVarLandEnc.lean`（**新增，不改任何已存在 `.lean`**）
基线：L217 `9be0821`。gate：`lake env lean PvsNP/MulVarLandEnc.lean` → `EXIT=0`。

## 交付（全部真证、零 sorry）

| 定理 | 内容 | 公理 |
|---|---|---|
| `encList4_replicate_hz` | `encList4 encBlk (hz^i) = (some false)^{4i}` | propext, Quot.sound |
| `encLeft4_replicate_hz` | 左带版同形 | propext, Quot.sound |
| `encList4_pad` | `encList4 encBlk (X ++ hz^i) = encList4 encBlk X ++ (sf)^{4i}` | propext, Quot.sound |
| `encLeft4_pad` | 左带版（直接复用 `MulUEnc.encLeft4_append`） | propext, Quot.sound |
| `pad_count_det` | 补白格数被带长唯一决定 ⇒ `iF = nB` 是硬条件 | propext, Quot.sound |
| `some_false_ne_none` | 编码补白 ≠ 远端空白 | — |
| `front_land_of_aux` | 前段 `hland`：`∃ iF jF`，直接实例化 `blockSim_run_aux`（`n:=P n, k:=nF`），不停机用 `hornerPoly_noHalt` | +Classical.choice |
| `hornerPoly_front_station_closed` | **前段 `Station` 无假设版**（`∃ iF jF`，步数 `11*nF+1`） | 同上 |
| `back_land_of_aux` | 后段 `hland`：`n:=nB n, k:=nB`，不停机用 `mvEraseFin_noHalt_gen`（`hcc`） | 同上 |
| `mvEraseFin_back_station_closed` | **后段 `Station` 无假设版** | 同上 |

公理全部 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 关键更正（相对 L217 NOTES 的判断）

1. **`hland` 不是编码层重排，是 `blockSim_run_aux` 的直接实例**。
   `hland` 的形状与 `blockSim_run_aux` 的结论**逐字一致**（`bz (padCfg c n n) → bz (padCfg (run k c) i j)`）。
   所以两段 `Station` 的 `hland` **无条件**可证，代价只是 `iF/jF` 必须 `Classical.choose` 出来
   （这就是 `_closed` 版本里的 `∃ iF jF`，**不是新假设**）。
   剩下的编码层重排只在**拼接**时出现，不在 `hland` 里。

2. **编码层重排的正确形**：`encBlk hz = (some false)×4`（`MulVarBlankNorm.encBlk_hz`），
   **不是** `none ×4`。所以任务是 `encLeft4 encBlk (X ++ hz^i) = encLeft4 encBlk X ++ (some false)^{4i}`
   —— 已证（`encLeft4_pad`）。原 brief 里写的 `none^{4i}` 是错的。

3. **拼接（`mulVarPoly_final_closed` 无条件版）的真实卡点**：`pad_count_det`。
   `Station` 接口要求前段 `Out` 与后段 `In` 是**同一个** `Mid`（`mulVar_comp_station`），
   而后者是 `tap (bz (padCfg (cInB) (nB n) (nB n)))`，左带尾是 `(sf)^{4·nB}`；
   前段出口左带尾是 `(sf)^{4·iF}`。`PaddedTape` 只能吸收 `none`（`some_false_ne_none`），
   **吸收不了 `sf`**，故必须 `iF n = nB n` **逐点精确**，而不能靠「多出补白 ≤ P−nF」的松弛。
   这要求一条**精确空白消耗引理**：`11` 步模拟前段 `nF` 步后左端被吃掉的 `hz` 数恰为
   `P n − nB n`（等价于 `blankR` 型显式计算 `= nB`）。**这一条尚未在仓库里**，
   也不能从 `blockSim_run_aux`（只给 `i + k ≥ n` 的区间）推出。

## 未做（诚实口径）

- `mulPolyPolyEraseFin_station_closed` / `mulVarPoly_final_closed` 的**拼接无条件版**未交：
  需要上述「精确空白消耗 = `nB`」引理（或把后段 `In` 一般化为任意补白 + `run_padded` 与
  `PaddedTape` 一体的重述）。现有 `mulPolyPolyEraseFin_station` / `mulVarPoly_final` 仍是
  「两条 `Station` 作假设」的条件版；本文件把这两条假设各自**降成了 `∃ iF jF` 的真定理**。
- 四次步数界仍未证：需系数上界（`pc` 无约束），与 L217 同。
