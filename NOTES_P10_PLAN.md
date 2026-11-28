# P10 侦察/交付：回合搬运机之一二（`PvsNP/CarrierH.lean`）

起点 `da8d1ad`（全绿 3440 jobs）。本轮只新建 `PvsNP/CarrierH.lean`，并把 `import PvsNP.CarrierH`
挂进默认构建（`PvsNP.lean`）；零 sorry / 零 admit；公理只有 `propext` / `Quot.sound`。

## A：弃置区跳过机 `skipTraceTM` —— 全绿（commit `29f02bd`）

逐字入口 / 出口：

    cfH q L (hm :: trace.reverse ++ hd :: rest)          （q = 2 * skipTraceSteps trace）
    cfH 0 (hz^(skipTraceSteps trace) ++ L) (hd :: rest)

交付：`skipTrace_run`（逐字）、`skipTrace_steps` / `skipTraceSteps`（闭式 = `trace.length + 1`，
即 `hm` 一格 + 弃置区格数）、`skipTrace_noHalt`、`skipTrace_space`（带长全程不变；**注意**：
`skipTrace_space` 需要尾巴非空 `rest ≠ []`——真实几何里尾巴是 `hd :: rest`，天然满足；`rest = []`
时最后一步会踩进空白格、带长 +1，这是真事，别把假设删了）、`skipTrace_demo_nil` /
`skipTrace_demo_two`（`decide` 两例）。

内部件：`skipTrace_step`（单步）、`skipTrace_run_prog`（逐步形态）、`skipTrace_run_gen`。

## B：状态格前移机 `hoForwardTM` —— 主定理全绿（commit `a87fc46`），`noHalt` 未交

逐字入口 / 出口（`c` = 块头与分界之间的 `hz` 格数）：

    ⟨1, hz^c ++ ho :: rest, ho, S⟩   --2c+3-->   ⟨0, hz^(c+1) ++ rest, ho, S⟩

物理读法：`rest | ho | hz^c | ho(读头) | S` → `rest | hz^(c+1) | ho(读头) | S`：
**块头那颗 `ho` 被吃成 `hz`、零块涨一格，读头回到分界 `ho` 上；格数不变（`TM.move` 不删格）。**

交付：`hoForward_run`（逐字）、`hoForwardSteps`（`2c+3`）、`hoForward_demo`（`c = 1` 的 `decide`）。
内部件：5 个单步（`hoForward_step_restart / seek_hz / seek_ho / back_hz / back_ho`）、
`hoForward_seek_walk`、`hoForward_back_walk`、`hoForward_walk_to_ho`、`hoForward_back_to_start`、
`hoForward_rep_succ` / `hoForward_rep_snoc`。

**缺：`hoForward_noHalt`。** 差三条前缀形态（下面是下一步的精确配方，别再想别的路）：

1. `hoForward_seek_prefix`：`∀ j ≤ c`，`run j ⟨4, hz^c ++ x :: rest, hz, rr⟩`
   `= ⟨4, hz^(c−j) ++ x :: rest, hz, hz^j ++ rr⟩`（照 `CarrierH.skipTrace_run_prog` 的归纳）；
2. `hoForward_walk_prefix`：`j ≤ c+1` 时 `run j ⟨1, hz^c ++ ho :: rest, ho, rr⟩` 的形态
   （`j = 0` 原样、`j ≥ 1` 先走 `hoForward_step_restart` 再接 1）；
3. `hoForward_back_prefix`：`j ≤ c+1` 时 `run j ⟨5, hz :: rest, hz, hz^c ++ ho :: rr⟩` 的形态
   （`hoForward_step_back_hz` + `hoForward_back_walk`）。

有了这三条，`noHalt` 就是「`j < 2c+3` 时状态落在 `{1,4,5}`」四段拼（`j=0` 是 1；`1≤j≤c+1` 是 4；
`j = c+2` 与 `c+3 ≤ j ≤ 2c+2` 是 5；`j = 2c+3` 才进 0）。

## 关键侦察结论（B 的语义 vs 任务卡的「对齐下一回合入口」）

拿 `StepHSafe.stepHTM_run` 的出口和 `StepHTM` 入口逐字对了一遍：

- `stepHTM` 出口左带 = `reverse(hz^c ++ ho^(q'+1) ++ [hz])`，读头压 `hs`；
- 下一回合入口左带 = `cntRev q' m g ++ hctr :: c0' :: C' ++ hs :: reverse(BL' ++ ho^(q'+1) ++ [hz])`，读头在 `hz`。

把两条都展开成物理序（远 → 近）就会发现**「预算+状态子块」相对 `hs` 的顺序已经一样**：

    出口（从 hs 往左）：[hz], ho^(q'+1), hz^c
    入口（从 hs 往左）：[hz], ho^(q'+1), hz^c            ← 同一条

也就是说 `ho` 块**不需要搬**；P9 侦察里那条「这一块不用搬，白送」是对的。所以任务卡里 B 的
「把 ho 块逐颗搬到 hs 左侧」在现几何上找不到对应的缺口——真正的缺口还是 P9 说的那三台：
计数器重灌（`cntRev` / `hctr` / `c0` 要重建）、格串反向、相位改名。

所以本轮的 B 按「能站住的最近语义」交付：**原始件「扣一颗状态格 + 回位」**（与
`BudgetLoopH3.blh3_round_walk` 同构，`hw ↦ ho`），它正是「状态块逐颗前移一格」的单步动作；
若下一轮要做真·对齐，正确的下一步应当是先把「计数器重灌」那台写出来（`ArithTM.mulTM` 有底子），
再把 B 推广成「每扣一格就把一颗 `ho` 摆到 `hs` 右侧」的两段式——**不要再照任务卡的字面去打**
（那条字面要求在现几何上要么空转、要么和计数器重灌重复）。

## 环境备注（踩到的坑）

- `simpa using` 不能把 `run 1 c` 与 `step c` 直接对上（本仓库 `TM.run` 的 defeq 在这个方向
  不触发），单步引理一律**把结论写成 `run 1`**，证明里再 `show ... step ...` 展开。
- `List.replicate (a+b)` 的下标不会自动归一：`2c+3` 拆成 `(c+1)+(c+2)` 之后，凡是要用
  `hoForward_rep_succ / rep_snoc` 的地方都得先 `show` 把下标改成 `(k+1)` 的形状（P8b 同款坑）。
- `List.tail_drop` 的参数名是 `(l := x) (i := j)`，不是 `n`。
