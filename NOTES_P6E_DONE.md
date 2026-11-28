# P6e 完成（2026-11-28 晚，第二次尝试）

## 状态：全绿，gate 全过

* **`stepHTM_run`（单机全参数版）：完成。** `PvsNP/StepHSafe.lean §9`。
  - 9 段法落地：5 台机闭式（`skipMulTM_run` / `read3TM_spec` / `s1cTail_run` /
    `carryToCfg` / `patchState_run`）+ 4 个交接步（4 次 `seq_run_accept_from'`
    各 `+1`），步数 `stepHSteps … + 4`。
  - 出口逐字 = `stepH_run` 右端（`readTrace` 原样、`L1` 不动）。
  - 零 sorry；axioms：`propext / Classical.choice / Quot.sound`。
* **`stepHTM_run_demo`：完成。** `§10`。把全参数定理在 P5 的实例参数上落地
  （`q=m=g=a=b=c=sg=1`、`pre` 六块、`W=4`、`g'=1`、`q'=0`、`BL=[hz,hz]`、
  `vsL=[]`、`v=u=0`、`vsR=[0]`），得 105 步后 = `StepH.demoOut` —— 与
  `StepH.stepHTM_demo`（`decide` 真跑）同一条结果。
* 接线：`PvsNP.lean` import `PvsNP.StepHSafe`；`Audit.lean` 加
  `stepHTM_run` / `stepHTM_run_demo` / `seq_noHalt` / `patchState_noHalt` 审计。
* `bash tools/gate.sh`：全量构建 3432 jobs 绿、公理审计 1009 条全在、文档核对通过。

## 本轮踩的坑（下一轮省时间）

1. **`rw` 只认句法匹配**：`(patchStateTM …).start` vs `Sum.inl ApplyTM.St.scan`
   虽然 defeq，`rw`/`show` 都不认 → 要显式 `rw [PatchState.patchState_start]`
   / 在 simp 集里放这条。
2. **`refine Eq.trans ?_ ?_` + 两个 bullet** 在第二个 bullet 靠 `rw` 收尾时会
   「don't know how to synthesize implicit argument b」—— 换成
   `have h1 := <lemma>; rw [...] at h1; exact h1` 立刻好。
3. **`cfH` 落在非 cons 右带上投影是 stuck 的**（`cfH_eta`/`cfH_left`/`cfH_state`
   必须显式搬）；顺带 `cfH_state` 不是 rfl，`rw [cfH_state]` 后再 rfl。
4. `C.reverse ++ (c0 :: Y) = cellsOf … ++ Y` 这类换算，先做成一条
   `hCf : ∀ Y, …`（`rw [← hcell]; simp only [List.append_assoc, List.cons_append, List.nil_append]`），
   后面 `rw [hCf]` / `rw [← hCf]` 各处复用，比每次 `simpa [← hcell]` 稳。
5. `seq_noHalt` 的 `hM`/`hN` 要 `¬ halted` 形态（∧ 形态可以用
   `fun i hi h => h.elim (hX i hi).1 (hX i hi).2` 现场转），且参数顺序是
   `hbl hrun hacc hM hstart hN`（`seq_run_accept_from'` 是 `hbl hrun hM hacc s hN`）。

## commit

* `9813d78` stepHTM_run 本体（绿）
* `0cddd79` 接线 PvsNP.lean / Audit.lean
* `04f999d` 文档核对归零（StepHSafe 模块头 `_safe` 措辞；EvalPolyTM 标题）
* `da0e317` stepHTM_run_demo + Audit 接线

## 下一步可做

* `stepH_space` 的单机版（`stepHTM` 一条，`∀ t ≤ T`）—— `StepH.stepH_space` 已有分段版，
  可直接用 `run_totalLen_le`（不依赖本轮的引理）。
* 相位调度器接线（`stepH_exit_is_entry` 已备好，缺「出口 → 下一入口」的循环层）。
