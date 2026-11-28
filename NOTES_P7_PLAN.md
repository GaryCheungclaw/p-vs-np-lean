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

## 4. 本轮实际交付（`309ac1f`，`lake build PvsNP.BudgetLoopH` 绿，3323 jobs）

`PvsNP/BudgetLoopH.lean`（零 sorry / 零 admit，公理只有 `propext` / `Quot.sound`）：

* **`bgtTM`**（一元预算钟，`Fin 4`，1 步一回合）：`bgt_round_hw`（扣一格）、
  `bgt_round_empty_hs` / `bgt_round_empty_hz`（测零判停）。
* **`shellTM R`**（四出口：`inr 0` 预算起点 / `inr 1` 继续 / `inr 2` 循环接受 / `inr 3` 循环拒绝）
  —— 单步证法照抄 `LoopS1b.shellTM`（`shell_step_inl` / `shell_move` / 各出口一步）。
* **`probeR`** 判决桩：`hs`（被仿真机接受标记）→ `R.reject`（循环接受）；其余 → `R.accept`。
* **`budgetLoop = shellTM probeR`**：
  - `loop_round_hw`：一回合 4 步（R 1 + 交接 1 + 预算 1 + 重启 1）；
  - `loop_consume_run`：4g 步把 `hw^(g+1)` 打成 `hz^(g+1)`（**局部重启**，不重扫整带）；
  - `loop_accept_run`：`4g+6` 步 → `inr 2`（接受）；
  - `loop_reject_run`：`4g+7` 步 → `inr 3`（拒绝）；
  - `budgetLoop_steps`：两条路步数闭式（对 `g` 线性）；
  - `budgetLoop_dichotomy`（**真双向**）：`4g+7` 步后停在接受 ⟺ 预算块尾部是 `hs`；
  - `budgetLoop_accepts_iff` / `budgetLoop_rejects_iff`：闭式终点 ⟹ 判决（`↔ True` 形式，
    因为终点已由闭式定理写死；含内容的双向我放在 `budgetLoop_dichotomy`）。
* **`decide` 实例**：`budgetLoop_accept_demo`（`g=2`，14 步 → `inr 2`）、
  `budgetLoop_reject_demo`（`g=2`，15 步 → `inr 3`）。

## 5. 明确没做的（下一步的入口）

1. **接 `stepHTM`**：需要一台「读一元状态段 `ho^(q'+1) z`、与 `accept`/`reject` 编号比较」的
   判决机替换 `probeR`。仓库里没有（`SetStateTM` 只会写，不会读回判等）。
   `StepH.stepH_exit_is_entry` 给的出口 = 下一步入口（只差相位重置 + 计数器重装）——
   判决机之后还要一个「回到 `stepHTM` 入口」的几何重排（表区痕迹 `readTrace` 要复原）。
2. **预算钟几何落位**：本文件的预算块就在读头下；真机上要挪到固定区（`LoopS1b.decCtr`
   的 `2i+2n+8` 成本表可以照抄）。
3. `accepts_iff` 的「最早接受时刻」细化（∃ `i ≤ T` 形式）——目前只给闭式终点。
