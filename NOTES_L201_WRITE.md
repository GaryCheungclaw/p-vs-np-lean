# NOTES L201 · δ 第三相（6′ 写回相）

**结果：部分交付，零 `sorry`，公理 ⊆ `[propext, Quot.sound]`，`EXIT=0`。**
新文件只有一个：`PvsNP/InterpBMachineWrite.lean`（未改任何已存在 `.lean`）。

## 本卡落地了什么（全部真证）

6′ 写回相的**机器本体**（不是「存在一台机」，是具体 `def`）：

* `writePhaseTM hc B2 p ans M : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))`
  - `start = q3`（写答案位相）、`accept = outerState p ans`、
    `reject = outerState p M.reject`；控制态 `q0/q1/q3 = ctrlState ⟨0/1/3, ·⟩`。
  - `δ` 四条规则：`q3` 写答案位 `wAns = bitEmbed (decide (ans = M.accept))` 并右移转 `q0`；
    `q0` 右扫、遇 `mR` 转 `q1`；`q1` 左扫、遇 `mL` 转**接受态**（原地）；其余原地。
  - 与 `copyTM` 的状态 0/1 逐条一致（扫描段），多出来的只是「写答案位 + 进接受」两步。
* `writePhaseIn` / `writePhaseOut`：入口（头在**外层答案格** `a`，其右 `mL · pack t · mR · tl`）
  / 出口（状态 `outerState p ans`、答案格 `= wAns`、内层区 `pack t` 一格未动）。
* 三区不交 ⇒ 控制态不停机：`ne_acc_q0/q1/q3`、`ne_rej_q0/q1/q3`、`halted_q0/q1/q3`。
* `δ` 五条取值：`delta_write`、`delta_0`、`delta_0_mR`、`delta_1`、`delta_1_mL`。
* 单步语义五条（`copyTM` 的 `step_*` 一一对应）：`step_write`、`step_0_right`、`step_0_mR`、
  `step_1_left`、`step_1_mL`。
* `l201_partial`：上面能拼成的一条总交付。

## 没落地什么（**显式写成 `def … : Prop`，不声称成立**）

`WritePhaseRunPending`：从入口跑 `2·|pack t| + 4` 步落到 `writePhaseOut`。
卡点是三条**纯组合**引理要把 `InterpBSeg2d` 的 `scanR / scanL / leftPhase`
从 `Fin 4` 搬到 `Fin (stateCount k P ki ctrl)`：

1. `scanR_w`：右扫穿越（通用左上下文）；
2. `scanL_w`：左扫返回**保留 `mL` 右侧的 `L₀`**（`copyTM.scanL` 是 `L₀ = []` 的特例）；
3. `leftPhase_w`：撞 `mR` → 左扫 → 进接受（`copyTM.leftPhase` 的 `L₀` 版）。

写这些时踩到的 Lean 具体坑（留给下一卡，省时间）：

* 重写 `run 1 c → step c` 用 `show … from rfl` 包起来再 `rw` 会**匹配不到**（`run 1`
  在目标里是 `TM.run M 1 c`，而 `show` 只做 defeq 不做语法匹配）；
  正解：单独立一条 `theorem run_one : M.run 1 c = M.step c := rfl` 再 `rw [run_one]`（本卡已试过，
  它本身可证，只是后续组合还是没收敛）。
* `a :: as ++ l` 解析成 `(a :: as) ++ l`（`::` 优先级 67 > `++` 65），而 `step_*` 引理的模式是
  `b :: l'`。凡是要喂 `step_*` 的地方，配置里必须写成 `a :: (as ++ l)` 的**语法形状**。
* `h : List.length_cons` 对 `(x :: xs).length` 用 `simp only` 有时「no progress」；
  改用 `rw [List.length_cons]; omega` 更稳。

## 口径复述

* 空间**精确 `= E`**（`acceptsInSpace` 非单调，见 `BudgetGap`）；本卡设计的出口空间与入口
  **逐字相等**（答案格是预留外层格、原地覆写；`ansBit :: L₀` 与 `L₀` 换一格不多不少），
  等式留给 `WritePhaseRunPending` 兑现后再写。
* 单带上「把内容搬去另一物理位置」是 Θ(L·n)（`NOTES_L181_SEG2D.md`），本卡**不**声称做到。
