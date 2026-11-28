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

---

# P30 第十四棒 B —— `RoundSystemReal`：交接机跑完落回 `R.start`（交接卡）

模块：`PvsNP/RoundSystemReal.lean`（namespace `PvsNP.RoundSystemReal`）。
起点 `c884280`。全量 **3482 jobs 绿**、审计 **1206 条定理**、`tools/gate.sh` 三项全过、零 sorry。

## 拿到了什么

状态空间 `Q := RQ ⊕ (CS ⊕ RS)`（`RQ = (PS ⊕ SSt) ⊕ RSt` = `roundFull3TM` 的），
`qLift/rCfg` 是两半边的抬层。**交接机出口那格 δ 做出来了**：

* `realT`（δ = `realTδ`）：与 `cntRearmTM hz` 逐字相同，只多一格
  **`Sum.inr RS.halt ↦ Sum.inl R.start`（原地）**；停机态放 `inl` 半边 ⇒
  `realT_not_halted_inr`：交接半边**永不停机** ⇒ `clock_mid`/`hand_noHalt` 靠 `Sum` 标签
  **结构性**成立，不用逐相位算；
* `realT_step` / `realT_run_eq`：`cntRearmTM hz` 的 `run` 抬成 `realT` 的 `run`（逐步 δ 同步）；
* `exitHand_run`：`rearmLoop_exit` 那趟 + 出口边一格，**一条 `run`**落点
  `⟨inl R.start, stateIn (n+q-q'') q' q'', hs, …⟩` = 下一圈入口那一格；
* `exitHand_run_pRegion`：**③ 机器级**——出口带的 `pRegionC W g' 0 q'' d` 经
  `cntLoop_region_restored` **就是** `pRegion W g' q'' d`，与下一圈入口带逐字相同；
* `realR`（`roundFull3TM` 抬进 `inl`，接受态 = 出口 `Sum.inr RSt.done`，`halted` 与
  `roundFull3TM` 逐字一致）+ `realR_run_lift`（`N` 步 `run` 抬一层的通用引理）+
  `realR_round`（`roundFull3_run` 的逐字机器版，两条 `noHalt` 仍是前提）。

## 「下一棒的真缺口」（逐条，含差哪一格）

1. **① `h1nh`/`h2nh` 仍未证**（`realR_round` 原样收成前提）。要
   `patchSymFrom`/`setStateFrom` 的**逐相位不停机**，仓库里这两台机**没有任何**
   `NoHaltG`，也没有分段 `noHalt` 伴生（`bwWalk`/`convRun`/`tail_run`/`walkHit` 只有 `run`）。
   `setStateFrom` 侧较近：八相位只差 `cv→fin→done`；`patchSymFrom` 侧多一个真坑——
   `home` 读到 `hs` 就落 `halt`，「除 `halt` 外全体」对 δ **不封闭**，要单独证
   「`home` 相位读头收尾前不在 `hs` 上」（`hs ∉ cells` 那条走位引理）。
   ⇒ 差**一整台机的相位账**，不是一格 δ。
2. **② 的「`q''` 圈那半」单台机做不到**：圈里写 `hw`、收尾那程写 `hz`，两台机**只差
   δ 里那个符号**，控制状态序列完全一样（都从 `RS.arm` 起、`walkH/walkO/back` 走）。
   带上唯一能分的信号是「块里还有没有 `hj`」，而 `RearmH.rδ` **不读 `hj`**。
   ⇒ 差的正是那一格 δ：**`rδ` 在 `hj` 上的分支**（有 `hj` ⇒ 写 `hw` 支；全 `hw` ⇒ 写 `hz` 支）。
   本轮交付收尾那半（`hz` 机 + 出口边），圈里那半仍按 `RearmLoopFull` 的两台机串。
3. **`realT_run_eq` 的前提**「`cntRearmTM hz` 那趟沿途不停机、不踩 `RS.halt`」没有现成整体
   引理：分段都在（`cntTrip_empty_nh`、`rearmTM_nh`），但整趟的合取是 `rearmLoop_exit`
   证明里的局部 `nhE`/`nhZ`，没导出。⇒ 差「把已证分段拼成整趟」一步，不是新数学。
