# P30 · 第九棒 B：预算钟 × `g` 圈循环 —— 侦察 + 本轮交付

起点 `6472ed0`（全绿 3473 jobs）。工作树里 `RearmCountLoop.lean` 属另一条线，未碰。
侦察只读，未改任何 `.lean` 已绿件。

## 0 一句话

`g` 圈循环拆三块，**两块已经躺在库里**（预算钟扣格、出口二分），真正缺的是**圈间交接**——
而它缺的不是证明，是**布局**：`blh3` 把状态段放**右带**（`ho^q`），`roundFull` 放**左带**
（`stateIn n q q'`），接起来要先搬段；另外一整圈的第 ④ 段（重排环）在 `RoundMachine` 里
仍是**两台机**（`rearmStepTM hw` / `rearmStepTM hz`）。所以本轮按任务卡走 **②**：
交出口分流机 `exitSplitTM`（真机、一步、逐字）。

## 1 三块的证据与判断

| 块 | 证据（逐条 grep + 读定义，未 build） | 判定 |
|---|---|---|
| **预算钟扣格** | `BudgetLoopH3.blh3_round_cont`（`E(c,n) → E(c+1,n−1)`，`4q+2c+12` 步）、`blh3_consume_g`（`hw^g ↦ hz^g`，`g(4q+12)+g(g−1)` 步）、`blh3_reject_exhaust`（耗尽 ⇒ `inr 3`）、`blh3_accepts_iff` / `blh3_rejects_iff`（**双向**，`decide` 实例 `blh3_consume_g3_demo`/`blh3_exhaust_g3_demo`） | ✅ 已交，不用再写 |
| **圈间交接** | 状态段位置：`RoundDrv.stateIn` 定义在**左带**（`stateIn_nf : hz :: hw^q' ++ hz :: ho^(q+1) ++ hz^n`），而 `BudgetLoopH3` 的带上状态段在**右带**（`ho^q ++ hz :: t`）。`RoundFull.roundFull_shape` 给的是「左带出口 = 下一入口同族」，`InterpRound.interpRound_exit_is_entry` 同理——**都只在左带口径内**。跨口径没有搬段机。另：`RoundMachine` §2 的 ④ 是两台机，`roundFull_closed` 也明说「整圈不是一台 TM」 | ❌ **结构缺口**，不做 |
| **退出后分真假出口** | 全仓搜 `exitSplit` / 读答案的机：`blh3` 的出口是「每回合重判状态段」，`q=a ⇒ inr 2`、耗尽 ⇒ `inr 3`——它**不读答案格**；`SpaceSim`/`ClockStrict` 里也没有「预算耗尽后依一格给答案」的机 | ❌ 缺一台机，**本轮交** |

## 2 行数估计（下一棒用）

| 件 | 内容 | 行数 | 风险 |
|---|---|---|---|
| A 搬段机 | 状态段 右带 ↔ 左带（`ho^q` ⇄ `stateIn`），含换头、改分隔符 | 400–600 | 两三次 |
| B 整圈读数环 | 把 ④ 的 `hw^q'` 程 + `hz` 程接成**一台**（`RearmCount` 文末的 `markTM` 配方） | 250–400 | 两三次 |
| C 循环外壳 | 把 A/B/`roundFull3TM` 串成一台 + 对 `g` 归纳（`StepLoop.stepLoop_run` 是现成骨架，但它要求时钟在左、回合在右，与本族布局相反） | 150–250 | 能一次过（若 A/B 已交） |
| **合计** | | **800–1250** | |

> 结论：不要「硬拼」一台机。正确顺序是 **B → A → C**：先把 ④ 收成一台（否则循环体里每圈
> 都是两台机，归纳对不上），再解决口径，最后套 `stepLoop_run` 的归纳形状。

## 3 本轮交付（`PvsNP/RoundLoop.lean`，零 sorry）

`exitSplitTM : TM (Fin 3) ΓH`——三态（`0` 读、`1` 接受、`2` 拒绝），**一步决定**：

* `exitSplit_drain`：带子**逐字不动**（left/head/right 三条），`g = ho ⇒ state = 1`、
  `g ≠ ho ⇒ state = 2`；
* `exitSplit_dichotomy` / `exitSplit_halts_one`：一步内必停（接受或拒绝），**无第三个出口**；
* `exitSplit_accepts_iff`（⟺ `g = ho`）/ `exitSplit_rejects_iff`（⟺ `g ≠ ho`）：双向、不弱化；
* `exitSplit_cellCount`：空间零增量（`cellCount` 口径，接 `SpaceLedger`）；
* 两条 `decide` 实例 + `#print axioms`。

它接的语义位：预算耗尽（或仿真停手）后，格体里 `ho` 记「是」、`hz` 记「否」，
这台机就是「读一格 ⇒ 二分出口」的那一步——`blh3` 现在是**重判状态段**，两者互为备份。

## 4. 第十棒 B 交付（`PvsNP/SegTransport.lean`，零 sorry）

补 §1 第二行的「跨口径搬段」缺口，**只做搬段**（整圈读数环仍归 A 线 `RearmLoopFull`，未碰）。

单带机不能「推」左带 ⇒ 搬段在物理上只能是「读头跨过整段」：带子的**字**一格不变、
只有读头换边。两台机因此**精确互逆**：

```
toLeftTM :  ⟨L, ho, ho^q ++ hz :: t⟩  --(q+2)-->  ⟨ho^(q+1) ++ L, hz, t⟩     [walkHit, 撞 hz]
toRightTM:  ⟨ho^(q+1) ++ L, hz, t⟩    --(q+2)-->  ⟨L, ho, ho^q ++ hz :: t⟩   [writeL, 数 q+1 步左行]
```

* `toLeft_run` / `toRight_run`：两条主规格，步数显式 `q+2`（`q` 任意，含 `q=0`）；
* `toLeft_drain` / `toRight_drain`：left/head/right 三条逐字；
* `segTransport_roundtrip`（+ `_tape`）：两机相接 = 原配置（三条全等），总步 `2q+4`；
  桥只改状态字段（`rearmR`，同 `RoundDrv.resetTM`）；
* `toLeft_blh3_entry` / `toRight_blh3_exit`：与 `blh3` 继续回合的接口 —— 左带
  `hz^c ++ hw^n ++ ho :: L0`（预算块 + 分隔符）一格不动，只吃右带 `ho^q hz t`；
* `toLeft_cells`：格数守恒；§5 四个 `decide` 转移表实例 + 两个 `q=3` 小算例。

语义位：`toLeftTM` 出口读头正好停在 `hz` 上 —— 那是 `stateIn` 最靠近读头的一格
（`stateIn_nf : stateIn n q q' = hz :: …`）；`toRightTM` 走完又把 `ho^q hz t` 原样摆回
右带，`blh3` 可直接接下一回合。**仍是两台机**，收成一台归 C（循环外壳）。

## 5. 第十一棒 B 交付（`PvsNP/StepLoopH.lean`，零 sorry）

补 §2 表里的 **C 块**（循环外壳），做成抽象版：外壳只认「一圈机 + 交接机」的槽位，
具体机器（`blh3`、`SegTransport`、`exitSplitTM`）各自接入。

```lean
structure RoundSystem (Q) where
  R T : TM Q ΓH                -- 一圈机 / 交接机
  steps hsteps : ℕ             -- 每圈步数 / 每次交接步数
  entry exit : ℕ → Cfg Q ΓH    -- 同族入口 / 出口带形
  blank_eq entry_start round_run round_accept round_noHalt hand_run hand_noHalt
```

* ① `gRounds_run`：对 `g` 归纳，入口 = 第 `g` 圈入口、出口 = 第 `g` 圈出口带形，
  总步数见 `totalSteps`（圈数 × 每圈步数 + 交接次数 × 每次交接步数）；`totalSteps_succ`
  是归纳步的算术。机器级拼装 `roundSeq_run`（`TM.seq`，一台复合机 = 一圈 + 一次交接 +
  交接那一步），把 `entry_start` 的要求用在了「下一圈可重入」上；`gRounds_iterate`
  把整圈循环认成单圈推进子 `oneRound` 的 `g` 次迭代。**缺口（归 C）**：`TM.seq` 每叠
  一次状态类型变一次，把 `roundSeq_run` 叠 `g` 次要一台类型稳定的「重启件」，本文件不做。
* ② 预算钟接入：`varCfg` / `costSum` / `varRounds_run` 给变成本循环；`budgetCost` 是
  `blh3_round_cont` 的成本序列，`budgetCostSum` 给闭式；`blh3_budget_joint` 是
  「预算格递减 + 一圈推进」的联合归纳（已消耗 `c0 + g`、预算剩 `n0 - g`），
  `blh3_budget_done` 把它走到预算尽，正好接 `blh3_exhaust` 的入口形状。
* ③ 出口：`exitSplit_halt_run`（一步停机、left/head/right 三条逐字、接受 ⟺ 格是 `ho`、
  拒绝 ⟺ 不是）；`blh3_exhaust_then_exit` 把 `blh3_reject_exhaust` 的出口带子原样
  交给分流机（一步停、三条逐字、落在两个出口之一）。换手只是同带子换状态（`handoff` /
  `exitEntry`）。

`SegTransport` 的搬段机就是这个框架里交接机 T 的候选实现（`segTransport_roundtrip`），
本文件只认槽位、不选实现；把 ① 里的 `R`/`T` 换成真机器（`roundFull3TM` + 搬段环）就是
最终那台「整圈机」，仍归 C。
