# P30 第十四棒 A —— `WalkPosH`：标块机两个位移相（交接卡）

模块：`PvsNP/WalkPosH.lean`（namespace `PvsNP.WalkPosH`）。commit `df95d27`。
零 sorry、零 admit；公理只有 `propext` / `Quot.sound`。

## 交付了什么

`MarkPreH` 的标块趟从「已就位」配置起（读头已在计数块首格 `hw`、参数区两段已在左带）。
本轮把缺的两个位移相补上，并**一台机**把「去程 + 标块 + 复原 + 回程」串成一条：

* `wpTM : TM WS ΓH`，状态 `scan / b1 / b2 / arm / mk (MS) / unm0 / unm / back / done`
  （`mk` 相内嵌 `RearmCount.MS`，`hw ↦ hj` 与 `markTM` 逐字一致，撞非 `hw` 转 `unm0`）。
* `walkToBlock_run`：从墙 `hs` 右行穿 `cells`、过 `hm`、跳 `hw^W ho hw^g' ho`，
  停在块首 `hw`；步数 `|cells| + W + g' + 5`（最后 1 步 `arm` = 决定步），
  左带 `readyLeft W g' cells (hs :: L) = ho :: hw^g' ++ ho :: hw^W ++ hm :: cells^rev ++ hs :: L`。
* `markVerify_wp`（`q''+1` 步）+ `markVerify_wp_agrees`：与 `MarkPreH.markVerify_run`
  **逐字同带**（左带/读头/右带全等，只有状态标签 `mk MS.done ↔ MS.done`）。
* `unm_restore` / `restore_agrees`：左行复原 `hj^q'' ↦ hw^q''`，与
  `MarkPreH.markRestore_run`（右行）同一净效果、方向相反。
* `walkBack_run`：块尾 → 一步转身 → 左行复原 → 回墙；步数 `|cells| + W + g' + q'' + 6`；
  出口带形逐字 `cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)`。
* `wallRoundTrip_run`：三段 `run_add` 一条定理，「从墙出发跑完标块再回墙」；
  `roundTrip_region`：出口区域 = `pRegion W g' q'' d`（`pRegionC_zero`）。

## 为什么这是 rearmLoop 的入口前置

`RearmCountLoop.cntTrip_run` 的入口带形就是
`⟨CS.arm, L, hs, cells ++ hm :: (pRegionC W g' m k d ++ hz :: rest)⟩`；
本轮 `wallRoundTrip_run` 的出口是同一带形（`m = 0, k = q''`，区域逐字复原），
只差机器级状态交接（`.done` → `CS.arm`，与 `RearmCountLoop.armReset` 同款记账）。
`RearmLoopFull.rearmLoopFull_run` 的整圈同样以 `stateIn`/`pRegionC` 为该形状。

## 判据

* `lake build`：3481 jobs 全绿（含 B 线未跟踪件 `Reemit2H` / `RoundSystemReal`）。
* 审计：1198 条定理，公理全在白名单（4 条 `sorryAx` 是本轮之前就有的已知封顶层）。
* `tools/gate.sh` 1/3、2/3 通过；3/3 文档核对只剩
  `PvsNP/RoundSystemReal.lean`（**他人在改的未跟踪件**）里一条 `RoundSystem.round_accept`
  —— 与本轮改动无关，本文件未触碰。
