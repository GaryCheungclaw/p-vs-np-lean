# L199 · 落地 L195 的两条修法（前段 `hhalt`、后段 `accept := 4+b`）

文件：`PvsNP/MulVarPolyStationFix.lean`（新文件，未改任何已存在 `.lean`）
判据：**EXIT=0，零 sorry / 零 admit**；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 交了什麼

### 1. 前段（Task 1）：`HornerPolyNoHaltPending` 已兑现

| 定理 | 内容 |
|---|---|
| `poly_round_state` | **一轮内任意步**的状态形：`k < roundLen(r)` 时状态仍是 `HSt.running r inner`（三段分别用 `poly_run_mul` / `poly_hstep_bridge_list` / `poly_run_dup`，`hge` 直接取自 `MulVarHornerTMOk.COk_all`） |
| `hornerPoly_runR_state` | **整段 `runLenR` 内任意步**：`k < runLenR cs b (r'+1) a` ⇒ 状态 = `HSt.running rr inner` 且 `rr ≠ 0`。按剩余轮数归纳：一轮跑完把 `r` 从 `r'+2` 降到 `r'+1`（≥1），余下交给归纳假设（`poly_round_run` + `if_neg` + `left_shift`） |
| **`hornerPoly_noHalt`** | `HornerPolyNoHaltPending c cs' b`：`rr ≠ 0` ⇒ 撞不上 `accept = running 0 (Sum.inr 0)`；`running` 也不是 `HSt.bad` |

关键点：`L195` 说「L186 归纳里逐相用过 `not_halted_pair`，抽出来即可」——实际抽出来的
**不是** `not_halted_pair`（那只覆盖被模拟的 `mulRound`），而是「**整机状态仍是 `running r _` 且 `r ≥ 1`**」这条
**相位型不变量**。`accept` 要求 `r = 0`，`r ≥ 1` 直接排除它；`reject = HSt.bad` 构造子不同。

### 2. 后段（Task 2）：`EraseStationFixPending` 已兑现

| 定理 | 内容 |
|---|---|
| `erase_state_ne_four` | `mvErase b` 从模板入口出发，**`mvEraseSteps m b` 步内状态 ≠ `4+b`**（四相切分：相1 状态 0/1、相2 状态 1/2、相3 状态 `2+j ≤ 2+b`、相4 状态 `3+b`；末端 `4+b` 只在第 `mvEraseSteps` 步） |
| `blankR_gen` | `blankR` 的**带尾版**：`run j (cfH 1 L (hw^j ++ R)) = cfH 1 (hz^j ++ L) R`（原 `blankR` 只吃 `hw^j ++ [hz]`，这里尾巴 `R` 任意——接后段加宽带要用） |
| `erase_phase4_state` | 相 4 内 `j ≤ m'+1` 步状态恒为 `3+b`（按 `m'` 归纳，每步 `d_ph4_hw`） |
| **`eraseStationFix`** | `EraseStationFixPending b`：取 `q := fun _ => 0`，逐点由 `erase_state_ne_four` |

### 3. 换受理号的机器 `mvEraseFin`

| 定理 | 内容 |
|---|---|
| `mvEraseFin b` | `{ mvErase b with accept := 4 + b }`——`δ`/`reject`/`blank` 一字不改（L195 指定的修法） |
| `mvEraseFin_step_eq` | 状态 ∉ `{4+b, 5+b, 6+b}` 时两机 `step` 相同（都不停机 ⇒ 都走 `move δ`） |
| `mvEraseFin_run_eq_gen` | 沿途状态 ≠ `4+b` 时两机整段 `run` 相同（归纳，`5+b/6+b` 用 `mvErase_inv`） |
| `mvEraseFin_run` / `mvEraseFin_halted_end` | 跑 `mvEraseSteps m b` 步落 `cfH (4+b) …`（= 新 `accept`）⇒ **真的停机**（这正是 `Station.exit` 要的） |

## 没交的（Task 3/4）与它卡在哪（重要，别踩坑）

`mulPolyPolyEraseFin_station` 还**没有**交，原因是**带子对齐**上有一处必须补的技术：

* `MultiPoly_station_block` 复合要求 `hFront.Out ≡ hBack.In`（`Station.comp` 用同一个 `Mid` 函数）。
* 前段 `Station.exit` 的实际出口带子是 `bz (padCfg (run N cIn) iF jF)`——即**带上 `blockSim_run_full`
  给的 `jF` 个补白块**（`encBlk hz = some false ×4`，不是 `none`，所以 `PaddedTape` 的 `none` 加宽**吃不掉**它）。
* 于是后段的入口带右尾是 `hw^v ++ (hx :: hw^b ++ hz^{jF+1})`，**不是** `hz^1`——现有
  `MulVarErase.mvErase_run`（只证 `[hz]` 一项）**用不上**。
* 需要的下一步（形状已定，纯机械）：把抹模板的整相引理抬到 **`c ≥ 1` 个尾空白**：
  `run (mvEraseSteps m b) (cfH 0 (hz::P') (hw^m ++ (hx :: hw^b ++ hz^c))) = cfH (4+b) (hz::P') (hw^m ++ hz^{b+2} ++ hz^{c-1})`，
  同款 `c` 版的 `erase_state_ne_four`；本文件 `blankR_gen` 已是该路线的第一块砖。
* 另外前段出口左带 `hz^{blankR} ++ L0 ++ hz^{iF}` 的**首个** `hz` 正好当后段要求的 `hz :: P'`
  （`blankR cs b K a ≥ a+b+2 ≥ 1`，可写 `P' := hz^{blankR-1} ++ L0 ++ hz^{iF}`、`m := valR cs b K a`、`c := jF+1`）。

Task 4（`mulVarPoly_final`）依赖 Task 3 的复合 `Station`，同故未交。

## 备注

* 前段 `hge` 前提：`poly_run_mul`/`poly_run_dup` 原本就吃 `MulVarHornerTMOk.COk_all` 的 hge，
  本文件直接引用，未新增假设。
* 全部定理的公理自检在文件 §5（`#print axioms`）。
