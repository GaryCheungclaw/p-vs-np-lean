# QUEUE_AUTO.md · 自动补位队列（2026-12-04 12:25 立，13:05 重写）

> 规则：**并发上限 3 条**（Gary 2026-12-04 13:04 定，省钱）。active < 3 且队列有 `[ ]` → 取第一张 spawn。跑着 3 条时不许再补。
> 每张卡：只新建文件（或只改卡指定的 WIP）、零 sorry/admit/新 axiom、抢 `heavy.lock.d`（owner 已死的锁改名 `.stale.<label>-<pid>`，不许直接删）、单命令 15 分钟内、不 build 全库。
>
> 🔴 **绿了就提交**：子会话会被网关 1006 拦腰切断（今天连死六条），每编译绿一次立刻 commit。卡的范围切小，一张卡只做一个零件。

## 跑着（3 条）

- [running R5c-sat-verifier] **R5c · SAT 验证机**：在 `NondetTMReal` 上造猜赋值 + 逐子句核，主定理双向。
- [running R6-bitsOfN] **R6 · 位重建双射**：`Fin (2^m) ≃ (Fin m → Bool)` + 两条往返，补 `SuccSATCorrect`。
- [running E1e-pad-unpad] **E1e · unpad 与往返**：`x ++ 1^c → x`，先 pad 再 unpad 回原样。

## 排队

- [ ] **R2b · MCSP 归约骨架**：`Inst → SATInst` 朴素归约 + 尺寸账，做不到保尺寸就**证否**它。
- [ ] **Q3c · layM 全称 run**：WIP 在 `archive/quarantine/LayRunMain_WIP_1304.lean`（8 error）；`LayRunClosed.lean` 70 条引理已在 main，只差相位拼接。
- [ ] **E1d · 通用 DTIME 层级**：WIP 在 `archive/quarantine/TimeHierarchyGeneral_WIP_1304.lean`（4 error）；第一档 `DTIME(0) ⊊ DTIME(n)`。
- [ ] **R7 · monotone k 阶测度**：在 `measure_step_two_var` 之上补 anti-concentration（`μ(k,c) ≥ 1/C(n,k)` 那一类正下界）。

## 已完成

- [x] Q2 succinct refutation：`SuccinctRefute.lean`，`refute_time_lt_gates`
- [x] Q5 论文增补：`PAPER_ADDENDUM_20261204.md`（45 条定理名，9 处 not formalized）
- [x] Q1c 放大规模账：`MagnificationAccount.lean`，17 条定理（提交 030aed8）
- [x] Q4b 测度：`RazborovDeep.lean` 修 9 错 + `measure_step_general_false` 证否 + `measure_step_two_var`（提交 867da8d）
- [x] Q2b 引擎接线：`EngineWiring.lean`（提交 52c349f），差 `SuccSATCorrect`
- [x] R5b 非确定 TM + 玩具机：`NondetTMReal.lean`（提交 b52701f）
- [x] E1b4 padTM 修好：9 处 rw 失败根因是隐式参数含依赖类型（提交见 git log）
- [x] R2 MCSP：`MCSP.lean` 859 行零 sorry
- [x] R1c easy witness DAG、R1a2 Williams 引擎、E2 证明复杂度、E1b/E1c、N52/N53
