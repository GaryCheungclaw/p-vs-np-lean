# P7 侦察（10 分钟）→ 结论

基线 `f705227`。只新建 `PvsNP/BudgetLoopH.lean` + 本文件。

## 1. `LoopS1b.shellTM` 能套在新 `stepHTM` 上吗？——**不能，结构上不行**

`LoopS1b.shellTM`（`LoopS1b.lean` L30-47）的判据是**控制态**：`qu = U.accept → 重启`、
`qu = U.reject → 整机接受`。而 `StepHSafe.stepHTM_run`（`StepHSafe.lean` L551-570）的出口控制态
**恒为** `Sum.inr (Sum.inr (Sum.inr SetStateTM.St.halt))`——与「被仿真机是否接受」无关。
被仿真机的判决写在**带子上**：状态段一元编码 `ho^(q'+1) z`（`StepHTM.stepH_run` 右端）。
⇒ 要把 `stepHTM` 接进循环，必须在 R 和步钟之间插一台**读带判决机**（读一元状态段，
与 `accept`/`reject` 的编号比较）。这台机器**全仓不存在**（grep `decide`/`halt` 判据只有
`Clock.lean` 的语义层 `HaltsInTime`，不是机器）。
⇒ 结论：`shellTM` 只能**抄结构**（`shell_step_*` 的证法可搬），不能直接应用。

## 2. `LoopWrap`（S6 已有骨架，已绿，348 行）——**可以直接复用管线**

`LoopWrap.loopWrap R C`：`R.accept → C.start`；`C.accept → R.start`（继续）；`C.reject → 停机`。
已证：`run_upL` / `step_accept` / `run_round_continue` / `run_round_stop` / `run_iterate`
（`stepSum` 求和）。缺点：`accept` 与 `reject` **都是** `Sum.inr C.reject`，无法区分
「仿真机接受」和「预算耗尽」两种停机 ⇒ 不能直接用，**抄结构**改四出口外壳。

## 3. 计数器：`decCtr`（`DecCtr.lean` L60-95）不能直接用

`decCtr` 的一元计数器绑死 `RoundCtx` 几何（两道 `hs` 墙 + `hw^n` 源段，成本 `2i+2n+8`），
`CountAll/CountBits.incN` 是 `List Bool` 结构计数器、只能加不能减。
⇒ **要新造**一台几何极简的「减一并测零」机 `bgtTM`（3 个有效态，1 步一回合）。

## 4. 本轮交付（40 分钟口径）

* `bgtTM`：`hz^j hw^g hs rest` 上的一元预算钟，一回合 1 步；`bgt_round_hw` / `bgt_round_empty`。
* `shellTM`（四出口：`inr 2` = 循环接受 / `inr 3` = 循环拒绝 / 继续）：照抄 `LoopS1b.shellTM`
  的单步证法；R 侧照抄 `LoopWrap.step_upR`。
* `probeR`（判决桩：`hs` = 被仿真机接受 → R.reject；其余 → R.accept）+ 具体 `decide` 实例（g=2 两条路）。
* 定理：`loop_consume_run`（4g 步，`hw^g` 打平成 `hz^g`）、`loop_accept_run`（+2 步到接受）、
  `loop_reject_run`（+3 步到拒绝）、`budgetLoop_steps`（闭式）、
  `budgetLoop_accepts_iff` / `budgetLoop_rejects_iff`（双向，在本实例上）。
* **不交**：`stepHTM` 全参数版接进循环（缺判决机，见 §1）；只交结构 + 具体实例，写清缺口。
