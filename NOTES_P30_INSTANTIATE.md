# P30 第十三棒 B —— `LoopInstantiateH`：真机器 × `LoopSystem`（交接卡）

模块：`PvsNP/LoopInstantiateH.lean`（namespace `PvsNP.LoopInstantiateH`）。commit `44363eb`。
全量 3480 jobs 绿、审计 1191 条定理（公理全在白名单）、`tools/gate.sh` 三项全过、零 sorry。

## 拿到了什么

真一台机器的「k 圈」，且 `LoopSystem` 那三条此前没人证过的前提**全部兑现**：

* `R := SegTransport.toLeftTM`（`ho^q` 右→左，落在 `hz` 上，`q+2` 步，接受 `(1,0)`）；
* `T := clockTM q`：`toRightTM` 的**重贴相位版**——左行计数挂 tag `1`，
  `(1,0)` 原地一步落到 `(0,0)`（= `R.start`，回边二的触发态）；`accept = (2,0)`、
  `reject = (2,1)` 是死角；
* `concreteLoopSystem (q L t) : LoopSystem Q3`，`steps = hsteps = q+2`，
  入口 `⟨(0,0), L, ho, ho^q ++ hz :: t⟩`、出口 `⟨(1,0), ho^(q+1) ++ L, hz, t⟩`（每圈逐字不变）；
* `loopTM_concrete_round` / `loopTM_concrete_run`（`k * (2q+6)` 步回到入口，同一类型同一带子）/
  `loopTM_concrete_noHalt`（沿途不停机）。

关键引理：`clock_state`（钟前 `q+1` 步状态恒 `(1, q+1-j)`，纯 δ 归纳、不看带子）、
`clock_run_one`（`writeL` 复用）、`clock_run`（+1 落点）、`toLeft_pref`（`j ≤ q` 的带子前缀）、
`toLeft_state_le`（`j ≤ q+1` 恒 `(0,0)`）。

## ⚠️ 如实报告的否定结果（下一棒要看）

**`toRightTM` 原样当钟过不了 `clock_mid`**，两个碰撞点：

1. `toRightTM.start = (0,0) = R.start` ⇒ `j = 0` 就撞（`loopTM` 的 δ 会立刻走回边二，
   钟起不来；`run_inr` 里 `step_inr` 的 `hst` 就是 `clock_mid` 的 `j = 0` 那一格）；
2. 左行计数相位也是 `(0,c)`，走到 `c = 0` 又等于 `R.start`。

修法（本文件已做）：**两格 δ**——计数相位 tag `0 → 1`，落点从「`(0,0)` 顺手接受」
改成「`(1,0)` 原地落到 `(0,0)`」，接受/拒绝挪 `(2,0)/(2,1)`。这是改钟，不是加假设。

## 还没接上的（下一棒）

* 本轮的圈机/钟都是 `SegTransport` 的**搬段机对**，不是 `roundFull3TM` × 重排环。
  那条路的真缺口不在 `LoopSystem` 三条前提（它们在任何 sum-不相交装法下都是结构性的），
  而在 `RoundSystem` 自己的两格：`round_run` 要 `roundFull3_run` 的 `h1nh/h2nh`（没证），
  以及交接机必须「跑完落回 `R.start`」——`rearmLoop` 的出口是 `RS.halt`、类型也不在
  `roundFull3TM` 那半边，需要一层包装（出口边落到 `inl R.start`）。
* 若要用真重排环：`RearmLoopFull.rearmLoop_run + rearmLoop_exit` 的步数是常数
  （只依赖 `cells.length / W / g' / q''`），`q' = q'' = q` 时入口带形是**不动点**
  （`stateIn n q q → stateIn n q q`），参数区则要用 `cntLoop_region_restored` 才能首尾逐字
  ——这一条（区域 `pRegionC W g' q 0` 与 `pRegion` 的差别）是真正剩下的活。
