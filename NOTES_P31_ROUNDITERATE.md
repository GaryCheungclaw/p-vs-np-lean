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
