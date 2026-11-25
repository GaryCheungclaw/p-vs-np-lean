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
