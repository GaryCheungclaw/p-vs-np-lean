# P31 第十六棒 A —— `RoundIterate`：整圈迭代 `k` 圈（交接卡）

模块：`PvsNP/RoundIterate.lean`（namespace `PvsNP.RoundIterate`）。起点 `6b7f4ad`（3484 jobs 全绿）。
零 sorry、零 admit；公理 `propext / Quot.sound / Classical.choice`（白名单内）。
**没改任何已绿件**（只往 `PvsNP.lean` 加一行 import、`Audit.lean` 末尾追加审计行）。

## 交付了什么

| 定理 | 内容 |
|---|---|
| `realStep` | 一圈的三元组滚动 `(n,q,q') ↦ (n+q-q'', q', q'')`（`q'` 就是本圈 `q''`） |
| `realStep_key` / `realStep_total` | **总量守恒**：`q' ≤ n+q` ⇒ `(n+q-q') + q' = n+q` |
| `realStep_precond` | **下一圈的 `hc` 自动成立**（`q'' ≤ n+q` 守恒，只需第一圈给一次） |
| `realStep_fixed` / `rollFun_idem` | **一步到不动点**：正规形 `(·,q',q')` 再滚就不动 |
| `roundIterate` / `roundIterate_closed` | `k` 次像；**`k ≥ 1` 时就是一圈后的带形** |
| `roundIterate_closed_explicit` | 逐字：`roundIterate K (n,q,q') = (n+q-q', q', q')` |
| `roundIterate_canonical` | 已在正规形上 ⇒ 任意圈数都不动 |
| `stateIn_roll_nf` / `stateIn_roll_length` | 出口状态段正规形 `hz :: hw^k ++ hz :: ho^(k+1) ++ hz^(n+q-k)`；长 `n+q+k+3`（带长不变） |
| `stateOut_roll` | 第 ④ 段（`cntRearmTM`）入口带形**逐字不变**：`stateOut (n+q-k) k k = stateOut n q k` |
| `pRegion_roll` / `pRegionC_roll` | 参数区只认第三分量 ⇒ **一整圈不动**；`pRegionC W g' 0 k = pRegion W g' k` |
| `roundIterate_run` | **机器级 `k` 圈**：逐圈证书 ⇒ `costSum cost K` 步到第 `K` 圈入口（纯 `TM.run_add`） |
| `roundIterate_run_closed` | `K ≥ 1` ⇒ 出口带形逐字 = `stateIn (n+q-k) k k` |
| `rounds_full_shape` | **③ 完整形状**：状态段推一格、参数区原封不动、`reg`（模拟区+尾部）原样 |
| `rounds_cost_eq_budget` | **接预算钟**：`cost := budgetCost q 0` 时 `costSum = K*(4q+12) + K*(K-1)`（= `budgetCostSum` 在 `c0=0, n0=K`） |
| `rounds_budget_joint_shape` | 步数 + 带形**一条式子焊死**：`K*(4q+12)+K*(K-1)` 步 ⇒ `stateIn (n+q-k) k k` |
| `rounds_via_roundSystem` | 接 `StepLoopH.RoundSystem.gRounds_run` 的槽位（入口字段填这条轨即可） |
| `cell_ne_headcell` / `headcell_length` / `marker_swap_length` | 第三处缺口的对账：两块**不同**但**等长**（搬标记空间中性，`2W`） |

## 核心：两条守恒把 `k` 圈压成 1 圈

1. **总量守恒** `(n+q-q'') + q'' = n+q`。一圈后入口前提 `q'' ≤ n+q` 自动续上 —— 不用每圈重给 `hc`。
2. **幂等** `rollFun (rollFun p) = rollFun p`。一圈后第三分量已 = `q''`，再滚只把 `n+q-k` 原样写回。
   ⇒ **`k ≥ 1` 圈的像就是一圈的像**；圈数只影响**步数**（`costSum`），不影响带形。

这三条把 `NOTES_P31_WALLROUND.md` 末尾那句「把定理按 `(n+q-q'')` 递归喂回去」落成了定理。

## 接预算钟（`StepLoopH.blh3_budget_joint`）的口径

`blh3_budget_joint` 的记账和我们这条滚动**同型**：都是「总量守恒 + 一格一格吃」。

* 它：`c0` 格已消耗 + `n0` 格预算，走 `g ≤ n0` 圈 ⇒ 已消耗 `c0+g`、剩 `n0-g`，
  步数 `g*(4q+12) + 2*c0*g + g*(g-1)`（`budgetCostSum`）；
* 我们：`n+q` 是总量，第一分量 `n ↦ n+q-k`，第三分量 `k` = 本圈吃掉的计数。

**最终装配把圈数 `K` 取成预算格数 `n0`、`c0 = 0` 起步，两边步数闭式逐字是同一条式子**
（`rounds_cost_eq_budget`）——`rounds_budget_joint_shape` 把它连「带形落点」一起焊死。
若要连走带机一起用，`rounds_via_roundSystem` 直接补 `RoundSystem.entry` 槽位、套 `gRounds_run`。

## 如实报告：第三处几何缺口（迭代还差一条腿）

`wallToWall_run` 的一圈出口把**模拟区**写成 `cell W g' ++ headcell W u`（标记 `hhd` 在 `u` 块），
而一圈**入口**要 `headcell W v ++ cell W u`（标记在 `v` 块）。两块只差首符号
（`cell = hz :: cbody`、`headcell = hhd :: cbody`），但作为 List 确实**不同**（`cell_ne_headcell`）。

⇒ 想真正把「一圈」当一台机迭代，还差一条**搬标记**腿：`cell a ++ headcell b ↦ headcell a ++ cell b`。
本文件只给对账：两块**等长**（`marker_swap_length`，都是 `2W`）——搬标记**空间中性**，
是一条 `2W` 步量级的小机。**没建这条腿**（留给最终装配）。

## 判据

* `lake env lean PvsNP/RoundIterate.lean`：绿，零 sorry。
* `lake build PvsNP`：见 gate 报告。
* `lake env lean Audit.lean`：新增 19 条审计行，公理全在白名单。
* `tools/gate.sh`：1/3（全量构建）、2/3（公理审计）见报告；**3/3 文档核对当前被另一条线的
  未跟踪文件 `PvsNP/PhaseNoHalt.lean` 拖红**（`patchSymFrom_noHalt` / `rearmLoop_exit_nh`
  两处点名），与本文件无关（把我的文件移开仍报同样两条）。

## 下一棒可能的接法

1. **搬标记腿**（`2W` 步，`cell a ++ headcell b → headcell a ++ cell b`）→ 把一圈真裹成一台整圈机；
2. 整圈机接 `RoundSystem`（`rounds_via_roundSystem` 的槽位），交接机用 `RoundSystemReal.realT`；
3. 每圈证书由 `wallToWall_run` 逐圈供给后，直接吃 `gRounds_run` + `rounds_budget_joint_shape`
   接预算钟；`h1nh`/`h2nh` 的上界问题见 `PhaseNoHalt.lean` 的如实报告（`+10` 而非 `+12`）。

---

## 第十八棒 A 交付（2026-11-29）—— 两条走头腿 + 整圈机

**先比对**：`scratch/diff_A.md`（比 `WalkPosH.walkToBlock_run/walkBack_run`、`RoundTM2.walkRTM/walkLTM`、
`ApplyTMWalk.walkHit/walkHomeL`、`WallRoundH.retWalk` 的带形/步数/写不写）。结论：**只新建一处**。

### 新文件 `PvsNP/WallHeadH.lean`（0 error，`#print axioms` 只 propext/Classical.choice/Quot.sound）

| 定理 | 内容 |
|---|---|
| `wh1TM` | **唯一新机**：3 条 decode 相位（`dec1` 左扫 `hz` 串 → `dec2` 左扫 `ho` 串 → `done` 落在 `cell a` 首格）+ `scan`/`bad` |
| `wh1_scan` | ① 右扫 = **引用** `ApplyTMWalk.walkHit`（`μ := hhd`，`(dec1,hhd,left)`，`|P|+2` 步），零新归纳 |
| `wh1_dec_hz_aux` / `wh1_dec_ho_aux` | 解块体两相位（`W+1` 步），**conjunct 1 = 沿途状态不变式**（不停机） |
| `wh1_run` | ① 墙 → 模拟区首格，`nL + 2W + 2` 步（`k = W-(a+2)` 分 `k=0`/`k≥1`） |
| `wh1_out_shape` / `wh1_tapeStr` / `wh1_noWrite` | 出口投影 / 整条带逐字不变 / δ 从不改符号 |
| `simRegion_to_wall` | ② 模拟区首格 → 墙 = **引用** `WallRoundH.retWalk`（`A := (cellsOf vsL).reverse`），`nL+2` 步，5 行 |
| `wh1_demo` / `wh1_demo_raw` / `simRegion_to_wall_demo` | `decide` 实例（10 步 / 2 步） |

**没重造**：`wpTM`、`walkBack`、`retTM`、`walkRTM`/`walkLTM`、`walkHit`、`walkHomeL`、`stepOf`、`mvLeft/Right`。
（`walkToBlock_run` 不可用：目标是参数区计数块首且**写** `hj`；`walkBack_run` 会把 `hj` 复原成 `hw`。）

### 新文件 `PvsNP/RoundLoopFull.lean`（同上，0 sorry）

* `swapRigTM := wh1TM ▸ (mswapTM ▸ retTM)`（`TM.seq` 串联，状态 `Sum WH1 (Sum ℕ RT)`）；
* `rigSteps W nL := wh1Steps + 1 + (mswapSteps + 1 + (nL + 3))`；
* `retLeg`：`turn` 1 步 + `simRegion_to_wall`，`nL+3` 步回墙；
* `mswapRet_run`：内层 `mswapTM ▸ retTM` 全腿（假设 `h2nh`（mswap 不停）、`h3nh`（ret 不停））；
* `swapRig_run`：整圈机主定理 —— 墙上 `cell a ++ headcell b` → 墙上 `headcell a ++ cell b`；
* `roundLoop_run`：把 `RoundIterate.roundIterate_run` 的 `hR` 槽位直接收口成 `k` 圈子句。

### 如实报缺（不硬凑）

1. **停表义务**：`swapRig_run` 仍以 3 条假设收口 —— `h1nh`（① 全程不进 `done`/`bad`；
   只有 decode 两相位有不变式，右扫段靠通用 `walkHit` 无安全引理）、`h2nh`、`h3nh`，
   以及复合段 `hleg`/`hNnh`（内层腿的"跑完"与"不停"）。与 `roundFull3_run` 的 `h1nh` 先例同类；
   下一棒可用 `stepOf`/`mswap_not_halted`/`stepR` 逐段归纳后从签名里删掉。
2. **per-round 的 `hR`**：`roundLoop_run` 只做了"给定每圈 leg 事实 → k 圈"；
   把 `cellsOf vsL`/`rest` 与 `stateIn`/`roundIterate` 的**区域编码**对上（`UniformCell` 那套）仍是下一棒。

---

## 第十九棒 A3 交付（2026-11-29）—— 三条逐相位不停机补完 + 标签回入口族

### 一、停表义务全部变成定理（`WallHeadH` §8-§11 + `RoundLoopFull` §2、§4-§6）

**统一套路（比逐相位归纳省一半）**：停机是吸收态（`TM.step_of_halted`），所以
「跑到最后一步**之前**的状态不是停机态」⇒「全程没停」。于是每台机只需证**倒数一格**：

| 定理 | 内容 |
|---|---|
| `WallHeadH.not_halted_run_le` | 停机吸收：`¬ halted (run n c)` ⇒ `∀ j ≤ n, ¬ halted (run j c)` |
| `WallHeadH.wh1_penult` | `wh1Steps - 1` 步后状态 = `dec2`（`wh1_run` 的相位账减最后一步） |
| `WallHeadH.wh1_noHalt` | **`h1nh` 成品**：`i < wh1Steps` ⇒ 状态 ≠ `done` / ≠ `bad` |
| `WallHeadH.ms_penult` / `ms_noHalt` | `mswapSteps - 1` 步后状态 = `3` ⇒ **`h2nh` 成品**（≠ `0`/≠ `4`） |
| `WallHeadH.retWalk_penult` / `rt_penult` / `ret_noHalt` | `|A|+2` 步后状态仍 `walk` ⇒ **`h3nh` 成品**（≠ `done`） |
| `RoundLoopFull.mswapRet_noHalt` | 内层 `mswap ▸ ret` 全程 ≠ `inr done`（`seq_noHalt_from` 的直接实例） |
| `RoundLoopFull.swapRig_noHalt` | 整圈机 `rigSteps` 步内状态 ≠ `inr (inr done)` 且 ≠ `inl bad` |

**签名变化（这两条现在是无条件定理）**：

* `RoundLoopFull.mswapRet_run`：删掉 `h2nh`/`h3nh` 两个前提，只剩 `ha`/`hb`；
* `RoundLoopFull.swapRig_run`：删掉 `h1nh`/`hleg`/`hNnh` 三个前提，只剩 `ha`/`hb`；
* `RoundLoopFull.swapRig_run_hnh`：同样变成无条件（5 行，从 `swapRig_run_cell` 加 `rigSteps_eq` 得到）。
* 新增 `swapRig_run_cell`（出口直接写 `headcell a ++ cell b`）。

### 二、标签回入口族（`RoundLoopFull` §7）

`swapRigTM.accept = inr (inr done)` 是停机态，而 `wallEntry` 的 `hR` 要「入口态 → 入口态」。
做法：`loopTM` 与 `swapRigTM` 逐字同表，**只多一条回标边** `inr (inr done) → inl scan`，
`accept`/`reject` 挪到不可达的 `inl bad`（这样接缝不是停机态，回标边才走得到）。

* `loop_step_eq` / `loop_eq_swapRig`：接缝之前两台机逐字同步（用 `swapRig_noHalt`）；
* **`loopRound_swap`：一回合从入口标签出发、回到入口标签**，带子逐字
  `cell a ++ headcell b ↦ headcell a ++ cell b`，步数 `1 + rigSteps`。**「只差交接」那条没有了。**
* `loopRound_demo`：`decide` 真机复验（`W=2,a=b=0`，18 步，入口标签 = 出口标签）。
* `loopK_run`：`K` 回合的记账骨架（`costSum`），每圈的账由 `loopRound_swap` 供给。

### 三、本轮查明的**硬事实**（写清，不糊弄）

`RoundIterate.roundIterate_run` 的 `reg` 槽位是**固定**右带。搬标记回合一定改右带
（入口首符号 `hz`、出口首符号 `hhd`，`hhd ≠ hz`），所以**那个槽位对真回合不可满足**——
不是「还差交接」，是**代数上不可能**。真机满足的是「右带逐圈给」的族 `reg : ℕ → List ΓH`
（`loopK_run` 的形态）。连跑第二圈还要一台把区域**复位**成 `cell a' ++ headcell b'` 的机
（区域编码 / `UniformCell` 那套），这是**唯一剩下的缺口**，与标签无关。

另：`roundLoop_run`（`roundIterate_run` 的直接收口）保留原签名不动 —— 它对「不改带子的回合」有效，
是 `loopK_run` 的退化情形；真回合请用 `loopRound_swap` + `loopK_run`。

### 验证

`lake env lean PvsNP/WallHeadH.lean` / `lake env lean PvsNP/RoundLoopFull.lean` 均 0 error、0 sorry、0 admit；
`#print axioms` 只 `propext` / `Quot.sound` / `Classical.choice`。
