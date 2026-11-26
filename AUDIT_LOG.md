# 质检记录（WORKFLOW.md 六项协议）

## 2026-11-25 23:3x — `92249c3`（BackSegGt / Embed / RoundOne）

| 项 | 结果 |
|---|---|
| 1 陈述对照 | ✅ `roundOne_run_hit` 落 `Sum.inr (Sum.inl (Sum.inr 1))` = `branch` 的 `Nok` 槽位 = `hitPath` 内部状态，与 `Branch.lean` 的 `Nok := Sum.inr (Sum.inl _)` 约定一致；`_miss` 落 `Sum.inr (Sum.inr …)` = `Nno` 槽位，一致；`_end` 落 `search5` 的 `(2 : Fin 3)` 拒绝态 |
| 2 假设审查 | ✅ 全部是真前提：`γ < b0`、`b < a`（偏移不等式）、`(b0 :: t).length = k`（表长登记）。无 `h : False` 类空条件 |
| 3 反作弊 | ✅ `RoundOne/BackSegGt/Embed` 三文件：无 `axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`；`#print axioms` 全在白名单 |
| 4 数值核对 | ✅ 手算 `roundOne_run_hit`：`cmpU_eq` 的 `(γ+4)+(γ(2γ+9)+(2γ+10))` + 分支 1 步 + `hitPath` 的 `1+(1+(q1+2))` = 定理式，一致 |
| 5 真跑 | ✅ 全量 build 3261 jobs 绿；`decide` 实例编译期即执行（`Lean` 的 `decide` 是内核校验，非 `native_decide`） |
| 6 文档 | ✅ `gate.sh` 三项全过（135 文件无假声称） |

**结论：合格，已合并。** 备注：`roundOne_run_end` 只给落点，拒绝态由 `roundOne_run_end_reject` 单独给出，两条合看才完整（已在 `NOTES_T3_roundone.md` 说明）。

## 2026-11-26 08:5x — `StepA`（`daaf1a0` → 主仓 `afe96bd`）

| 项 | 结果 |
|---|---|
| 1 陈述对照 | ✅ `stepA_run` 入口 `stepAIn`、出口 `stepAOut`；`stepA` 定义 = `readState ▸ (phaseFindHead ▸ (moveRight ▸ (eraseCell ▸ (pushx ▸ copyRun))))`，六段逐一对上；第 2 段只含 `phaseFindHead`（不含 `backToSep`），与机器定义一致（旧的 `stepAsteps` 多算了 backToSep，已删 `stepAfull`） |
| 2 假设审查 | ✅ `hq : q+2 ≤ W`、`haW : a+2 = W`、`hv : v+2 ≤ W`、`hk : k+2 ≤ W-1`、`hA`（格子定宽 + 真值假）。全是形状/偏移前提，无 `False` 类空条件 |
| 3 反作弊 | ✅ 无 `axiom` / `native_decide` / `unsafe` / `implemented_by` / `extern` / `sorry` / `admit` |
| 4 数值核对 | ✅ 手算：`(W+1) + 1 + (\|A\|W+a+3) + 1 + ((W-(a+2))+v+3) + 1 + (2v+5) + 1 + (4(v+1)+2) + 1 + ((k+1)(2(W-1)+8) + (W-1+2k+8))`；第 2 段 = `pre.length+2`，`pre = encCellsW W A ++ o^(a+1)` 长度 `\|A\|W+a+1` ✓；5 次 `seq` 交接各 1 步 ✓ |
| 5 真跑 | ⚠️ **没有为 `stepA` 本身写 `decide` 小实例**（子对话没做，本文件只有各段内部的 `by decide` 判据）。已记录为待补：下一步 `stepB` 或 `stepTM` 收口时补一个整体小实例 |
| 6 文档 | ✅ `gate.sh` 三项全过（3262 jobs / 26 定理公理干净 / 136 文件无假声称） |
| 额外 | ✅ `lake env lean PvsNP/StepA.lean` 单独编过，`#print axioms stepA_run` = `[propext, Classical.choice, Quot.sound]` |

**结论：合格，已合并**（第 5 项留一条待补，不影响正确性）。
