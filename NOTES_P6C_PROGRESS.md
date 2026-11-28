# P6c 进度（2026-11-28 20:5x，50 分钟检查点超时停手）

## 状态

* **A 项（`seq_noHalt` + `patchState_noHalt`）：完成，已绿。**
  `PvsNP/StepHSafe.lean §6/§7`，`lake build PvsNP.StepHSafe` 全绿、零 sorry。
  - `seq_noHalt (M N hbl) {c c' t s} hrun hacc hM hstart hN :
    ∀ i < t+1+s, ¬ (M.seq N).halted ((M.seq N).run i ⟨Sum.inl c.state, …⟩)`
    三分支：`i ≤ t` 走 `seq_run_inl_from` + `seq_not_halted_inl`；`i = t+1` 走
    `seq_step_accept`（用 `hstart`）；`i = t+1+k` 走 `seq_run_inr` + `hN`。
  - `patchState_noHalt q q' W g' v u BL vsL vsR rest hl hlen hW hWg hv :
    ∀ i < patchStateSteps W right (cellsOf W vsL).length q q', (patchStateTM q' W g' right).run i ⟨…⟩.state ≠ Sum.inr St'.halt`
    — 两段拼（`applyTM_safe_right` + `setState_safe`）。
* **B 项（`stepHTM_run` 单机全参数版）：WIP，未绿。** 生成器 + 产物：
  - `/tmp/genB2.py`（token 生成器，把长带子表达式统一成 token 再展开）
  - `/tmp/WIP_B_block.lean`（最新一版展开后的 Lean 文本，~85 KB）
  - 该块应接在 `PvsNP/StepHSafe.lean` 的 A 项之后、`end StepHSafe` 之前
    （`/tmp/genA.py` 会拼 `原始 7494d1a 版 + A + B`）。
* **C 项（`stepHTM_demo` 复验 105 步）：未开始。**

## B 剩下的编译错（最后一版，共 9 处 / 11 条）

行号指 `genA.py` 拼出来的那份：

1. `564 hent3` 未关（`simp only [List.append_assoc, List.cons_append]` 不够）：
   需要把 `@ARET@` 里的 `List.replicate … ++ pre3` 与 `trailH` 的定义对上
   （`PvsNP.CarryBackH.trailH` 展开 + `hctr` 是 `hm` 的 abbrev，直接 defeq）。
2. `611 hE2seta` 的 `show` 模式不匹配：`E2s.left` 是「结构字面量投影」，
   `show` 前要先用 `rfl` 把投影算掉（或用 `cfg_eta` 引理）。
3. `626 / 672 / 673`：`rw [hS3]` / `rw [hent3]` 找不到模式 —— `hS3` 的 LHS 步数是
   `S3`，而 `carryToCfg` 给的是 `(@ARET@).length + C.length + 4`，
   **`rw [hlen3]` 必须在 `rw [hent3]` 之后、且 `S3` 现在已完全展开成显式项**（token 化后
   `S3` 不再是 `let`，所以 `hlen3` 的 LHS 也要跟着展开成同一串字符）。
4. `677 / 714`：`seq_run_accept_from'` / `seq_noHalt` 的 `s`、`t` 显式传参时，
   `S3 + 1 + SP` 与 `hD`/`nD` 里写的串必须**逐字相同**（token 展开后容易差括号）。
5. `723 free var`：`seq_noHalt` 的 `(c := …)` 里引用了在 `rw [hE3seta]` 之后
   才被消掉的 `E3s.*` 投影 —— 把 `nD` 的 `rw [hE3seta]` 放到 `seq_noHalt` 调用**之前**
   用 `show` 一次性改写目标，不要在调用里混用。

## 建议的下一手（省时间）

`seq_run_accept_from'` 路线要 4 次「投影 ↔ `cfH` 形态」的换算，每次都要
`cfH_eta` + `cfH_left` 手工搬。**另一条更省的路**：把 9 段（5 台机 + 4 个交接步）
用 `TM.run_add` 串起来，每段一个 `have`：

* 5 个机器段直接用现成闭式（`skipMulTM_run` / `read3TM_spec` / `s1cTail_run` /
  `carryToCfg` / `applyTM_right` / `setState_run`，后两个拼成 `patchState_run`）；
* 4 个交接步各 1 条 `seq_step_accept`（逐层 `rw` 两次），形态简单、无投影搬运；
* 步数：`stepHSteps … + 4`，`omega` 摊开（tokens 已就位）。

已备好的工具引理（本文件 §8）：`cfH_state / cfH_left / cfH_eta / cfH_eta'`
——`cfH` 落在 `hwEntry a b c ++ …` / `blk g ++ …` 这类**非 cons 形态**上时不会自动
归约（`replicate` 卡住），必须先 `cases` 或走这四个引理，否则 `.state`/`.left`
全是 stuck 项（这是本轮返工的主因）。
