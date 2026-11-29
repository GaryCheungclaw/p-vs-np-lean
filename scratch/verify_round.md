# V1 · 本轮新落地文件独立复核（只读）

- 仓库：`projects/frontier/p-vs-np-lean`，branch `main`，HEAD `04ab66a`
- 复核时间：2026-11-29 18:1x–18:3x（Asia/Shanghai）
- 方法：仅 `git ls-files` 验存在 + `lake env lean PvsNP/<f>.lean`（**未跑 `lake build`、未跑 `tools/gate.sh`、零改动 .lean**）
- 工具链：`leanprover/lean4:v4.35.0` + mathlib v4.35.0（`.lake` 5.6G，本地已有 olean）
- 结论：**31/31 绿**（EXIT=0、0 error、0 sorry/admit、0 `axiom` 声明、无 `native_decide`/`implemented_by`/`@[extern]`/`unsafe`）

## 逐文件表

| 文件 | EXIT | error 数 | sorry 数 | 自报公理（实测输出） | #print axioms 条数 |
|---|---|---|---|---|---|
| PadExact | 0 | 0 | 0 | 未自报 | 0 |
| PadCount | 0 | 0 | 0 | propext, choice, Quot.sound / propext | 3 |
| PadCountMulU | 0 | 0 | 0 | propext, choice, Quot.sound | 3 |
| MulUCnt | 0 | 0 | 0 | 未自报 | 0 |
| CntFullExplicit | 0 | 0 | 0 | propext, choice, Quot.sound | 3 |
| CntFullUncond | 0 | 0 | 0 | propext, choice, Quot.sound | 4 |
| HrestProof | 0 | 0 | 0 | propext, choice, Quot.sound | 7 |
| CntFullFinal | 0 | 0 | 0 | propext, choice, Quot.sound / propext | 6 |
| WalkTail | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 8 |
| BlankContract | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 9 |
| MulUHsafe | 0 | 0 | 0 | 未自报 | 0 |
| AddUHsafe | 0 | 0 | 0 | 未自报 | 0 |
| SingleFull | 0 | 0 | 0 | 未自报 | 0 |
| SingleFull2 | 0 | 0 | 0 | 未自报 | 0 |
| SingleFull3 | 0 | 0 | 0 | 未自报 | 0 |
| SingleFull4 | 0 | 0 | 0 | 未自报 | 0 |
| SingleFull5 | 0 | 0 | 0 | 未自报 | 0 |
| IterPhysical | 0 | 0 | 0 | 未自报 | 0 |
| InitBridgeWire | 0 | 0 | 0 | 未自报 | 0 |
| RoundStepsMono | 0 | 0 | 0 | 未自报 | 0 |
| MulStepsMono | 0 | 0 | 0 | 未自报 | 0 |
| ShiftOne | 0 | 0 | 0 | propext, Quot.sound / propext | 9 |
| Materialize | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 23 |
| SelfRefEnum | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 11 |
| CandidateZone | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 6 |
| ZoneControl | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 7 |
| ZoneControl2 | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext | 10 |
| ChainWire | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 10 |
| HSemAssembly | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext | 10 |
| SelfRefSem | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound / propext | 18 |
| SelfRefStep | 0 | 0 | 0 | propext, Classical.choice, Quot.sound / propext, Quot.sound | 9 |

- 全库 `#print axioms` 实测输出 **147 条**，去重后只出现 4 种集合：`[propext]`、`[propext, Quot.sound]`、`[propext, Classical.choice, Quot.sound]`、`[propext, choice, Quot.sound]` —— **无 `sorryAx`，无自定义公理**。
- 规模：31 文件 10,618 行，`theorem`/`lemma` 合计 513 条。

## 红名单

（无。31/31 编译通过、零 sorry、零 error。）

## 疑点（≤5）

1. **14/31 文件不自报公理**：PadExact、MulUCnt、MulUHsafe、AddUHsafe、SingleFull(1–5)、IterPhysical、InitBridgeWire、RoundStepsMono、MulStepsMono。这些文件的公理基线只能靠"被谁 import → 那条链上的 `#print axioms`"间接推断，没有自证入口。建议后续在这些文件末尾各补 3–5 条 `#print axioms` 主定理。
2. **HSemAssembly 的"闭环"是条件闭包**：`hsem_of_device` / `enumSem_of_device` 的签名带假设 `(hD : DeviceLayer M T B q bb)`（外加 `hflip`），文件自己也写明"机器层唯一缺口 = DeviceLayer"。所以 T15 的成果是 **归约**（把缺口钉成一个可验收 Prop），不是无条件闭环——对外表述时不要说成"已证 HSem"。
3. **13 个文件放宽了 `maxHeartbeats`**（HrestProof、CntFullFinal、MulUHsafe、AddUHsafe、SingleFull×5、IterPhysical、InitBridgeWire、RoundStepsMono、MulStepsMono），单处最高到 2,000,000（默认 200,000）。不影响可靠性，但说明这些证明很吃时间，"绿"是带时限预算的绿；换机器/换 mathlib 小版本可能变红。
4. **工作树有未提交改动**：`Audit.lean`(+480)、`PvsNP.lean`(+176)、`PvsNP/PhaseNoHalt.lean`(1 行) 为 modified，另有 `PvsNP/DeviceLayerInst.lean`、`PvsNP/SingleClosed.lean` 未跟踪。本轮 31 个文件**均未 import** 这几个模块（已逐个 grep 确认），因此本次复核结果对 HEAD 成立；但这批脏文件不属于本次复核范围，状态未明。
5. **CntFullFinal 的闭式口径**：`cntFKExp' ` 在 HEAD 已下探到 `Σa_i + Σc_i` 层（`cntFKExp'_eq_affine`、`sumSucc_eq`），与 commit message 说的 "a*n+c+n+2 每拍" 是同一族的特例表述；若对外引用数值，建议直接引 `cntFull_final` 的形式，别引 commit 里的口语式子。

---

# V2 · 集中公理总表（14 个「不自报公理」文件自证入口）

- 新增文件：`PvsNP/AxiomsReport.lean`（只 import + `#print axioms`，**零改动任何既有 .lean**）
- 跑法：`lake env lean PvsNP/AxiomsReport.lean`，**未跑 `lake build`、未跑 `tools/gate.sh`**
- 结果：**EXIT=0**，`#print axioms` **28 条**，零 error、零 sorry
- 官方输出：`/tmp/v2.log`（唯一 warning 是 mathlib 包目录有本地改动，与本次无关）

| 文件 | 定理 | 公理集合 |
|---|---|---|
| PadExact | `run_pad_exact` | `[propext]` |
| PadExact | `addU_pad_exact_decide` | `[propext]` |
| PadExact | `mulU_pad_exact_refute` | `[propext]` |
| MulUCnt | `mulU_cnt` | `[propext, Classical.choice, Quot.sound]` |
| MulUCnt | `cntFullMulU_eq` | `[propext, Classical.choice, Quot.sound]` |
| MulUCnt | `mulU_cnt_eq_cntFullMulU` | `[propext, Classical.choice, Quot.sound]` |
| MulUHsafe | `mulU_hsafe` | `[propext, Classical.choice, Quot.sound]` |
| AddUHsafe | `addU_hsafe` | `[propext, Quot.sound]` |
| SingleFull | `rm_noHalt` | `[propext, Classical.choice, Quot.sound]` |
| SingleFull | `phase1_run` | `[propext, Classical.choice, Quot.sound]` |
| SingleFull2 | `phase1_run3` | `[propext, Classical.choice, Quot.sound]` |
| SingleFull2 | `singleTM3_upto_40` | `[propext, Classical.choice, Quot.sound]` |
| SingleFull3 | `singleTM3_upto_65` | `[propext, Classical.choice, Quot.sound]` |
| SingleFull3 | `rmR_run_le` | `[propext, Quot.sound]` |
| SingleFull4 | `halted4_iff` | `[propext]` |
| SingleFull4 | `run_one4` | `[propext]` |
| SingleFull4 | `phase1_run4` | `[propext, Classical.choice, Quot.sound]` |
| SingleFull5 | `halted5_iff` | `[propext]` |
| SingleFull5 | `singleδ5_of_lt` | `[propext]` |
| IterPhysical | `iterStep_physical` | `[propext, Classical.choice, Quot.sound]` |
| IterPhysical | `runKP_run` | `[propext, Classical.choice, Quot.sound]` |
| InitBridgeWire | `wholeRun_physical` | `[propext, Classical.choice, Quot.sound]` |
| InitBridgeWire | `wholeRun_steps_le` | `[propext]` |
| RoundStepsMono | `roundSteps_mono` | `[propext, Quot.sound]` |
| RoundStepsMono | `wholeRun_closed_form` | `[propext, Classical.choice, Quot.sound]` |
| MulStepsMono | `roundSteps_mono_uncond` | `[propext, Quot.sound]` |
| MulStepsMono | `wholeRun_closed_form'` | `[propext, Classical.choice, Quot.sound]` |

- 去重后仍只有 4 种集合：`[propext]`、`[propext, Quot.sound]`、`[propext, Classical.choice, Quot.sound]`、`[propext, choice, Quot.sound]`（后两者同一集合的两种打印名）。
- **无 `sorryAx`、无自定义公理、无 `native_decide`/`implemented_by`/`@[extern]`/`unsafe`**。
- 无一例定理名找不到（14 个文件全部命中）。
