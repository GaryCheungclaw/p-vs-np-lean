# P30 第十二棒 B —— `RestartTM`：类型稳定的重启件（交接卡）

模块：`PvsNP/RestartTM.lean`（namespace `PvsNP.RestartTM`）。commit `3f5a689`。
全量构建 3478 jobs 绿，审计 1178 条定理、公理全在白名单，`tools/gate.sh` 三项全过。

## 为什么要有这个件

`StepLoopH.gRounds_run` 是**配置级**归纳（`loopCfg`），机器级只做到 `roundSeq_run`
（`TM.seq` 拼「一圈 + 一次交接」）。`TM.seq` 每叠一层状态类型就多一层 `Sum`
（`Q⊕Q` → `(Q⊕Q)⊕Q` …），所以「一台机跑 `g` 圈」拼不出来。

## 交付形状

* `def loopTM (S : LoopSystem Q) : TM (Q ⊕ Q) ΓH` —— 闭环机，状态类型**固定** `Q ⊕ Q`：
  左 = 圈机 `R`，右 = 钟 `T`。δ 里两条回边：
  - `Sum.inl R.accept ↦ Sum.inr T.start`（圈机接受 → 交钟，见 `step_accept`）
  - `Sum.inr R.start ↦ Sum.inl R.start`（钟落回圈机入口态 → 交圈机，见 `step_back`）
  其余照抄原机（`step_inl` / `step_inr`）。
* 搬运：`run_inl`（圈阶段，`j ≤ steps`）、`run_inr`（钟阶段，`t ≤ hsteps`）、
  `run_clock`（`steps + 1 + t` 步跑到钟第 `t` 步格局）。
* **一圈** `loopTM_delta_round`：入 `inlCfg (entry k)`，出 `inlCfg (entry (k+1))`（**同一类型**），
  步数 `steps + 1 + hsteps + 1`。这就是那个「+1 交接」：最后一步是回边二，把 `inr R.start`
  翻回 `inl R.start`。
* **`k` 圈** `loopTM_iterate`：`run (k * loopLen)` 后出 `inlCfg (entry k)`（`loopLen := steps+1+hsteps+1`）。
* **沿途不停机** `loopTM_iterate_noHalt`：任一前 `k * loopLen` 步都 `¬ halted`。
  两条合起来把配置级 `gRounds_run` 升成机器级。

小实例 `demoSystem`（`Fin 3`，3 状态闭环机）带三条 `by decide`：3 步落在钟侧、
4 步回同类型下一圈入口、8 步跑完两圈 —— 说明定理非空。

## ⚠️ 唯一的真缺口（接具体交接机时必须兑现）

`LoopSystem` 比 `RoundSystem` 多三条字段，都是**回边占用状态**带来的真前提：

1. `clock_mid : ∀ k j, j < hsteps → (T.run j (handoff T (exit k))).state ≠ R.start`
   —— 钟在跑的中途不许路过圈机入口态 `R.start`（回边二的触发条件就是它）。
2. `clock_noacc : R.start ≠ T.accept`
3. `clock_norej : R.start ≠ T.reject`

`StepLoopH.RoundSystem` 不提供这三条。下一棒若把 `SegTransport` 的搬段机当钟接进来，
要**逐条证明**「搬段过程中状态段从不回到圈机入口态」。若某个具体交接机做不到 (1)，
替代方案是把钟的状态空间改成 `Option Q ⊕ …` 并在钟侧加一个专用「完成态」，
但那要么改交接机的 δ、要么再加一步——都是本文件之外的新活。
