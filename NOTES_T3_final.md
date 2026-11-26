# NOTES_T3_final — T3 收尾（2026-11-26 晚，子代理 `pvnp-t3-fin`）

> 工作副本 `/tmp/pvnp_stepB_a`，分支 `stepb_261126`（起点 `4dee423`）。
> 新文件：`PvsNP/StepBFinal.lean`。**不改** `StepOneStep.lean` / `ChainJoin.lean` / `EnumLoop*.lean` / `Poly*.lean`。

## 0. 口径（与 HANDOFF「〇」节一致）

- **主链 = 固定槽那套**：`oneStep ▸ phase12`（`ChainJoin.oneStepThenPhase12`）。T9 只按这条走。
- **`sB3` 那套 = 备选**：`StepBAssemble.stepB2` / `stepTM` 保留、不删、不再投人力。
  理由：快一倍（127 步 vs 263 步），但入口头在 `y`/左文从 `s` 起，接不上 `stepA` 出口（头 `z`/左文从 `o` 起）；
  为省 100 步写一台表区▸格区转换机不划算。

## 1. 本节记录

（下面内容随施工补齐，见文末「实测数字」。）
