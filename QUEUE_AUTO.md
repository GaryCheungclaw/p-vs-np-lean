# QUEUE_AUTO.md · 自动补位队列（2026-12-04 12:25 立）

> 规则：主会话每 20 分钟检查一次（cron 自动触发）。`subagents list` 的 active < 5 且有 `[ ]` 未启动卡 → 按顺序取第一张 spawn，把 `[ ]` 改成 `[running <label>]`。交卷后标 `[x]`。
> 每张卡 spawn 时：只新建文件、零 sorry/admit/新 axiom、抢 `heavy.lock.d`、单命令 15 分钟内、不 build 全库、超 4 小时写交接。

## 队列

- [ ] **Q1 · magnification 弱档**：把 R4 的 `MagnificationTarget` 往前推一步 —— 补 MCSP → NP 的归约（先把 `MCSP∈NP` 编通，R2 的 MCSP.lean 目前含 sorry），再写清「弱下界 ⇒ NP ⊄ PPolyDag」所需的全部量化档位。目标不是把它变成定理，而是把每一步的指数账算死。
- [ ] **Q2 · Williams succinct refutation**：`hRed` 那条。输入是 succinct 描述（m 位描述 2^m 门），要证「短描述可枚举」的精确不可能性已有（`enumeration_obstruction`），本轮改攻 guess-and-check 那侧：给 `SuccCirc` 造一台猜描述的 NEXP 机，证它接受 ⟺ 可满足。
- [ ] **Q3 · PSPACE 三机复合的全称 run**：N52 剩下的一半 —— 四条搬运引理 + 相位拼接，把 `layM ⨾ spM` 的 `run` 等式从 n=3/4 推到全称。
- [ ] **Q4 · monotone k 阶测度**：R3 的深水区，若 R3 只做到 k-近似定义就继续；重点是随机 k-子集的分布层 + 误差界。
- [ ] **Q5 · 论文收口**：`PAPER_DRAFT.md` 按 `PPolyDag` 口径重述所有 P/poly 结论（现在写的是公式口径 NC¹），并加一节「单调模型：唯一已证成立的 P vs NP 型分离」。

## 已完成

（交卷后追加到这里）
