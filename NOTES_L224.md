# L224 · `mulVar` 路线无条件终装：`mulVarPoly_final_closed` ✅

文件：`PvsNP/MulVarPolyClosed.lean`（**新增，不改任何已存在 `.lean`**）
基线：L221 `429f64f`。gate：`lake env lean PvsNP/MulVarPolyClosed.lean` → `EXIT=0`，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`，零 sorry / 零 admit。

## 交付

| 定理 | 内容 | 公理 |
|---|---|---|
| `blankR_pos` | `0 < r ⇒ 0 < blankR cs b r a`（前段左空白前缀非空） | propext, Quot.sound |
| `padCfg_cfS_eq` / `padCfg_cfH_eq` | `padCfg` 作用在 `cfS`/`cfH` 上的显式四元组形 | propext |
| `hdOf_eq` | `hdOf (hw^i ++ (hx :: X))` 与 `X` 无关 | propext |
| `flat_zero` / `flat_succ` | `tlOf` 后右带尾的平面形（`i = 0` / `i = k+1` 两支） | propext |
| `right_band_raw` | 右带**逐字相等**（`cc + nB = 1 + jF`） | propext |
| `left_band_eq` | 左带逐字相等（`left_seam` 的直接后果） | propext |
| **`mulVarPoly_final_closed`** | **无条件**：`∃ In Mid Out p q, ∀ n, 整条 `run` 等式 ∧ 出口 `PaddedTape`` | propext, Classical.choice, Quot.sound |

## 相对 L221 NOTES 的两处修正（重要）

1. **右带不是不等式，是逐字相等。** L221 只说接缝要 `nB ≤ iF`。但后段入口是
   `padCfg (mvEraseFin b) (cInB …) (nB) (nB)`——右带被补 `nB` 格 `hz`，编码后是
   `(some false)^{4·nB}`（`encBlk_hz`），**不是 `none`**，`PaddedTape`（远端 `none`）
   吸收不了。所以右带必须逐字相同：
   前段 `encList4 (tlOf R ++ hz^{jF})` vs 后段 `encList4 (tlOf R' ++ hz^{nB})`，
   解出 **`cc n := 1 + jF n - nB n`**（`jF ≥ nB` 时合法且 `1 ≤ cc`）。
2. **`nB ≤ jF` 也是免费的。** `blockSim_run_aux` 的不变式是**对称**的
   `i + k ≥ n ∧ j + k ≥ n`（`n := nF + nB`、`k := nF`），故 `iF ≥ nB` **和** `jF ≥ nB`
   都直接拿到（`leftover_ge_nB` 用两次）。

结果：整条接缝是**三元组逐字相等**（`PaddedTape` 的两侧余量 `p = q = 0`），
比 L221 设想的「差 `iF - nB` 个格、靠 `P'` 吸收」更强也更省事（`P'` 仍然按配方取，
用来把左带 `hz^{blankR} ++ L ++ hz^{iF}` 拆成 `hz :: P' ++ hz^{nB}`）。

## 拼装路线（逐步）

1. `P n := nF n + nB n`，`hP` 现成（`Nat.le_add_right`）。
2. `choose iF jF hi hj hrun using blockSim_run_aux …`（**保留** `hi/hj`，不用
   `front_land_of_aux` 因为那样会丢掉不变式——本文件自己 choose）。
3. `iF ≥ nB`、`jF ≥ nB` 由 `leftover_ge_nB` + `(hrun n).1 / .2.1`。
4. `m n := valR (c::cs') b (c::cs').length (an n)`；`P' n := hz^{blankR-1} ++ L n ++ hz^{iF-nB}`；
   `cc n := 1 + jF n - nB n`，`hcc` 由 `jF ≥ nB`。
5. 前段 `Station`：`hornerPoly_front_station_land`（`hland := (hrun n).2.2`）。
6. 后段 `Station`：`mvEraseFin_back_station_closed b m cc P' hcc`。
7. **接缝 `hseam`**（`funext` + 逐字）：`rw [runF_shape]` → `padCfg_cfS_eq` /
   `padCfg_cfH_eq` → `simp only [bz, tap, st0]` → 三条 `rw`：
   `left_band_eq`（左带）、`hdOf_eq.symm`（头）、`right_band_raw.symm`（右带）。
8. `rw [← hseam] at hBst` 把后段入口换成前段出口，`mulVarPoly_final` 收尾。

## 未做（诚实口径）

- **步数四次界未证**。步数是显式的 `(11·nF + 1) + 1 + (11·nB + 1)`，但 `nF`/`nB`
  的规模依赖 `an`、`b` 和系数 `pc cs r`（`runLenR` 里 `mulRoundSteps`/`dupTSteps`），
  而 `pc` 无上界、`an` 无界，所以「`∃ C, p + q ≤ C·(n+1)^4`」在**当前假设下不成立**，
  不是证明难度问题。要四次界必须补：`an n ≤ n`、`b ≤ n+1`、系数 `≤ n+1`（或直接给
  「输出长度」口径的多项式界）。与 L217/L219/L221 同一卡点，未在本卡内落地。
- 本定理的 `In` 是**编码后**的入口三元组（`tap (bz … (padCfg … (cInF …) P P))`），
  不是「`1^n` 串」；从 `1^n` 到 `In` 的编码映射是上游 `Enc10` 的事，不在本卡范围。

## 判据

`#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`；无 `sorry`/`admit`；
未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES）。
