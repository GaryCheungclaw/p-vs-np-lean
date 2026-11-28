# 质检记录（WORKFLOW.md 六项协议）

## 2026-11-28 12:0x — D6（`3b93410` 右垫 + `SimBound` 步数界）

| 项 | 结果 |
|---|---|
| 1 陈述对照 | ✅ `sim_init_halts2` 的入口 = `sim_init_halts` 的入口把 `initPad`/`initEnc` 换成 `initPadR`/`initEncR`（两侧各垫 `n+1`）；出口的 `Rep W (P - state.val) (M.run n 垫过配置) [] T_final` 与 `SimIterate.sim_iterate` 出口逐字一致；新增 `Pad2` 余量 (`1 ≤ jl ≤ n+1`, `1 ≤ jr ≤ n+1`)。`sim_init_halts2_enc` 去垫后两项由 `lc_pad2`（左格区前 `jl` 格）与 `rc_pad2`（右格区后 `jr` 格）钉死。`sim_steps_bound` 的常数 `6P+4W(n+1+|x|+n)+4W+2k+2K+47` 与 `costOf_le` 逐项对上（`4W·|left|` 换成 `4W·(n+1+|x|+n)`） |
| 2 假设审查 | ✅ `hW`/`hK`/`hP` 是宽度/状态段长度前置；`hnh`/`hstop` 是真的停机前提。**`hrt`（右带全程非空）已删**：`grep '≠ []' PvsNP/SimBound.lean` 无命中，`sim_init_halts2` 签名只有 6 条前提。右垫 `jr ≥ 1` 由 `pad2_run_info` 的 `jr - i ≤ jr'` 兜住 `StepOk.hr` |
| 3 反作弊 | ✅ 无 `axiom`/`admit`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`sorry`；`Audit.lean` 856 条定理公理全在白名单（含新增 20 条 SimBound） |
| 4 数值核对 | ✅ 手算 `x=[false,true]`、`n=2`、`W=P=5`：上界 `2*(6·5+4·5·7+4·5+2·2+2·2+47)+1 = 2*245+1 = 491`；`decide` 实测 `ΣcostOf+1 = 279`，两条 `example` 各自编译期验证 |
| 5 真跑 | ✅ 全量 build 3413 jobs 绿；`sim_init_steps_poly` 的 `demoInp` 实例把全部前提 `decide` 掉、并跑通结论 |
| 6 文档 | ✅ `gate.sh` 三项全过（280 文件无假声称） |

**结论：合格，已合并。** 备注：右垫是「对称 PadL」，`PadL` 要求 `right` 逐字相等、`PadR` 要求 `left` 逐字相等，两边同时垫时不能拆成两个 `PadL`/`PadR` 叠加，故另立 `Pad2`（两边各带一个余量），未改动 `SimInit.lean` 任何定义。

## 2026-11-26 22:5x — `oracle_261126`（OracleAsk：缺口 #3 判定）

| 项 | 结果 |
|---|---|
| 1 陈述对照 | ✅ `SliceSpec`/`sliceGap_iff_exists_sliceSpec` 逐字对上 `Collapse.lean:109`（`∃ s, ∀ x, acceptsInSpace … = true ↔ x ∈ sliceLang j q`），未弱化；`AnswersUpspace` 是点值等式 |
| 2 假设审查 | ✅ 无空前提。`query_space_unbounded` 的前提只有 `D : ℕ`；`sliceGap_of_rejectTM` 的 `hj` 是「`enumDecider j` 就是那台一律拒绝的 OTM」的真约束 |
| 3 反作弊 | ✅ 无 `axiom`/`admit`/`native_decide`/`unsafe`；`#print axioms` 24 条全在白名单 |
| 4 数值核对 | ✅ `tagScan_decides`：`|x|^3+3` 盖住 `2|x|+2`（`two_mul_add_le`）；`#eval` 抽样 `[false,true]→4`、`[false,false]→5` 与定理一致 |
| 5 真跑 | ✅ 全量 build 3319 jobs 绿；`tagScan_scan` 的轨迹是显式配置等式，不是「跑一下看看」 |
| 6 文档 | ✅ `gate.sh` 三项全过；`NOTES_ORACLE.md` 的判定（这一格按现 oracle 不可填、建议改道）与代码一致 |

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

## 2026-11-26 09:2x — `stepB` 装配前审计（子代理 `pvnp-stepB2`）：**未过(缺件)**，已补 side condition

对「阶段 7→11 串机」做的不是合并质检，而是**装配可行性审计**。六项检查里 1/2/3/4/5 全过的那部分已合并；
`stepB` 本身**没有落地**，原因记在 `NOTES_T3_stepB_audit.md`（缺件 A–D）。

| 项 | 结果 |
|---|---|
| 1 陈述对照 | ❌ `stepAOut` 与阶段 7 / 8c / 9 / 10 的入口**逐字不符**（`#eval` 算出真实带序：头在 `z`、整带无 `y`、`x` 留在格区左端；8c 要的是 `w^G ++ seg0` 带缝表布局） |
| 2 假设审查 | ✅ 本轮新增定理的假设全为形状/偏移前提（`hk : k+2 ≤ W-1` 等），无空条件 |
| 3 反作弊 | ✅ `StepAJoin` / `StepBSafety` / `RestoreBack`：无 `axiom`/`native_decide`/`unsafe`/`sorry`/`admit` |
| 4 数值核对 | ✅ `stepAback` = `81 + 1 + 4 = 86`（decide）；`restoreBack` = `(2+2)+1+(2+3) = 10`（decide）；`restore_run` 的 `k+2`、`backToSep_run` 的 `k+3` 与源码一致 |
| 5 真跑 | ✅ 三个 `decide` 实例：`stepAback.run 86`、`restoreBack.run 10`（k=2）、`restoreBack.run 7`（k=0）；另三条机器验过的否定事实（出口无 `y` / 头是 `z` / 左边长 20） |
| 6 文档 | ✅ `gate.sh` 三项全过（3265 jobs / 26 定理公理干净 / 140 文件无假声称） |

**缺件（阻塞 `stepB`，详见审计笔记 §3）**：A `dir`(seg4) 无消费者机；B `fillQ/fillG` 入口布局；
C 整表循环单机 `step1`；D 表区→格区导航（带 `q'/g'/dir`）。
**本轮补上**：`stepA_run_state`（stepA 全程不停机）、`restore_run_state`、`moveLeft_run_state`、
`stepAback_run`（`stepA ▸ backToSep`）、`restoreBack_run`（阶段 7 ▸ 11）。

## 2026-11-26 11:1x · 文档数字铁律（Gary 定）

- 起因：`GapBridge.lean` 文件头写出口 `w^(P-k-3)`，`ps_run` 实际 `w^(P - (k+1) - 1)` = `P-k-2`，差一格。
  定理没错，注释错，但骗了接手的那一手（它花时间核带子账才发现）。
- `tools/gate.sh` 第三项只验标识符存在，**不验注释里的数字**，这是盲区。
- 新规矩（已写进 `WORKFLOW.md`）：注释只写形状，数字一律指回定理名或直接抄定理陈述。Gary 明确不做人工核验。
- 已修：`PvsNP/GapBridge.lean` 第 30 行注释改为 `w^(P-(k+1)-1)` + 「以 `ps_run` 为准」。

## 2026-11-26 22:xx · SeamGuard2：三处「只盘点、没修」的隐患修掉（`guard2_261126`）

新模块 `PvsNP/SeamGuard2.lean`（24 条定理，零 sorry / 零 admit，公理只用 `propext`/`Classical.choice`/`Quot.sound`）。

| # | 隐患（NOTES_SEAM_GUARD） | 修法 | 证据 |
|---|---|---|---|
| 1 | `StepAJoin` 5 条单参数 `example` 冒充否证（§3.6/§5.4） | 全参数形状 + 全参数否定 + 「接上去会怎样」后果定理 | `stepAOut_head_eq_z` / `stepAOut_left_noY` / `stepAOut_left_length`（闭式）/ `stepAOut_ne_restore_entry` / `stepAOut_to_restore_noop` / `stepAOut_ne_cmpU_entry` / `stepAOut_to_cmpU_reject` |
| 2 | 重定义不继承守卫：`T9Total` 参数化后守卫静默失效（§5.1） | 守卫绑到 `roundTM.run`（机器语义）而非 `roundOut`（声明），形状+否定成对 + 两条 `rfl` 定义锚 | `roundTM_run_shape` / `roundTM_run_ne_roundIn` / `roundTM_no_self_loop` / `roundTM_def_anchor` / `roundIn_def_anchor` |
| 3 | `roundsSteps_closed` 像机器定理其实是纯算术（§5.2） | 搬进 `T9Total.Steps` + 证「线性性即全部内容」+ 同命名空间放机器读数否证 | `Steps.sum_arith_linear` / `Steps.roundsSteps_closed_arith_only` / `Steps.roundsSteps_closed` / `Steps.roundsSteps_no_machine_reading` |

实测（`#eval`，先量再写）：两组参数下出口头恒 `z`、左文无 `y`、长度闭式对得上；
接到 `restore` 一步进接受态且带子一字未改；接到 `cmpU` 一步进拒绝态（`12`）。

门：`bash tools/gate.sh` 三项全过（3315 jobs / 299 定理公理干净 / 190 文件无假声称）。

## 2026-11-28 12:xx · E1 质检：接受/拒绝两出口 `stepAccTM`（新模块 `StepAcc` + `StepAccRun`）

| # | 检查 | 结果 |
|---|---|---|
| 1 陈述对照 | ✅ `stepAcc_run_right/stay/left` 与 `stepDyn_run_*` **逐 token 比对**：只差定理名、机器名、`Sum.inl` 嵌入三项，步数表达式/前提/带形一字未改；`acc_rep_round_*` vs `rep_round_*`、`sim_round_acc`/`sim_iterate_acc` 同样只差这两项 |
| 2 假设审查 | ✅ 无「结论本身」式假设；`sim_rej` 多一条 `M.accept ≠ M.reject`（真前提：闸门先查接受，两态重合时拒绝出口不可达，陈述无它则假） |
| 3 反作弊 | ✅ 无 `axiom`/`native_decide`/`unsafe`/`sorry`；`#print axioms` 全部在 `propext`/`Classical.choice`/`Quot.sound` |
| 4 数值核对 | ✅ `sim_acc` 步数与 `sim_halts` 逐字相同（`sim_acc` 直接抄 `sim_halts` 陈述，仅换出口），手算：一轮 = `costOf`（沿用 `costOf_eq_*`），终局 +1 |
| 5 真跑 | ✅ 两条 `decide`：`demoA`（`accept=0 ≠ reject=1`）`entry 0 0` ⇒ `Sum.inr 0`、`entry 1 0` ⇒ `Sum.inr 1` |
| 6 文档 | ✅ `gate.sh` 三项全过（3415 jobs / 874 定理公理干净 / 282 文件无假声称） |

搬运：`run_transfer_acc` = `run_transfer_round`（新证，`stepAcc_step_eq` 单步对齐）+ `StepDyn.run_transfer'`；
五段不变式直接吃 `StepDynRun.noHaltEntry_round` / `inv3_*` / `phase3_*`，**未重抄**。

## 2026-11-28 18:0x · E7a 判定语义（新模块 `DecSem`，非空输入）：`decPTM` 落 accept ⟺ `M` 在 `n` 步内接受

| # | 检查 | 结果 |
|---|---|---|
| 1 语义定义 | ✅ `AcceptsWithin M c n := ∃ i ≤ n, (M.run i c).state = M.accept`（真实「n 步内」语义）；`acceptsWithin_iff_run` 证它 ⟺「第 n 步在 accept」，用的是 `TM.run_of_halted`（停机吸收），**不是**把「n 步内」偷换成「第 n 步」 |
| 2 前提打包 | ✅ `stepOk_geom`：`j ≥ n+1`、`c_i = M.run i (initPadR M j x)`、`P = 2k+1`、前 n 步没停机 ⇒ `∀ i<n, StepOk`。`jl' ≥ j-i ≥ 2`、`jr' ≥ j-i ≥ 1` 由 `pad2_run_info` 的垫宽单调性给出；其余几何由 `stepOk_pad2` 从 `Pad2` 拆出（注释逐条写了理由） |
| 3 接受方向 | ✅ `decP_accept_of_accepts`：首次接受时刻 `i₀`（`Nat.find`）+ `decP_acc(i₀)` + 接受态吸收（`Σ_{i<i₀} ≤ Σ_{i<n}`），终点步数与 `Σ_{i<n}` 对齐 |
| 4 排他方向 | ✅ `decP_accept_imp`（逆否）：前 n 步都不接受 ⇒ 落点 ≠ accept。分两支：(a) n 步内停过机 ⇒ 首个停机点必是 reject（`sim_rej` 进 `Sum.inr 1`，`Fin 2` 里 `1 ≠ 0` 与接受出口成对排斥）；(b) 没停过机 ⇒ `sim_iterate_acc` 给镜像态 `Sum.inl (entry q v)`、`q ≠ accept`，`stepAcc_step_not_acc` 说再走一步也进不了 `Sum.inr 0` |
| 5 反作弊 | ✅ 零 `sorry`/`admit`；无新公理（审计 918 条全在 `propext`/`Classical.choice`/`Quot.sound`） |
| 6 真跑 | ✅ `lake build PvsNP.DecSem` 绿；`bash tools/gate.sh` 三项全过（3423 jobs / 918 定理 / 文档核对） |

**未交付：④ 空输入 `x = []`。** 不是「加个 `cases x`」能补的：`SetupTMRun` 的 `setupTM_run_syms`/`phaseA` 前提是输入非空，
`m = 0` 时 `setupTM` 走另一条路（`mg 2` 时内墙与尾墙相邻、被搬段是空表，而 `margin_one*` 要求 `s :: ss`；
`TOut` 的格区是 `3W` 而 `setupSteps` 的账按 `2W`），故 `setupSteps M dflt W 0` 不是空输入的实际步数，
整条 `decP_run_split` 步数账需重算。补 ④ 需新的机器级开发（估 2–3 小时），见模块文档末尾。**未用 `x ≠ []` 之类的假前提糊过去。**

## 2026-11-28 17:xx · E7b 空输入整条链（新模块 `SetupNil` + `DecSemNil`）：`decP_accept_iff_nil`

| # | 检查 | 结果 |
|---|---|---|
| 1 陈述对照 | ✅ `setupTM_run_nil` 与 E3 `setupTM_run` 同型（同交棒态 `Sum.inr (Sum.inl (StR.entry M.start (finOf dflt …)))`、同 `TOut`），只是 `x = []`、`v₀ = M.blank.val`、`vs = []`、`m = 0`；`margin_nil` 与 `margin_one_cons` 同一个 `Cf` 谓词、同一步数式 `shiftSteps W S + (2W+5)`（`S = []`）；`decP_accept_iff_nil` 与 E7a `decP_accept_iff` 同型，`AcceptsWithin` 沿用 `DecSem` 定义未另立 |
| 2 假设审查 | ✅ **没有** `x ≠ []` / `0 < x.length` 之类回避；`setupStepsNil` 是独立写死的闭式（不是 `if m = 0 then …`）；前提只有 `hW : 2 ≤ W`、`hK : K + 3 ≤ W`（真几何约束）与语义侧 `hok`/`hstop` |
| 3 根因对账 | ✅ 两处都按诊断修：① `mg 2` 时被搬段是空表 ⇒ 新增 `margin_nil`（`sh_phase_cf` 全参数本来就能吃 `[]`，缺的只是空段 margin）；② `TOut` 格区是 `3W`（`cellP·cellP·headcell`）而旧账按 `W*(m+2)=2W` ⇒ 空输入用独立闭式（`home_walk` 段记 `3W+2`，写头格段记 `W` 而非 `W*(m+2)`） |
| 4 数值核对（先量再写） | ✅ `#eval` 在真表上扫首个到达交棒态的步数：`k=K=1, W=5, m=0` ⇒ **N = 183**（`run 183` = 交棒态、`run 182` ≠；终点带 22 符 = `TOut M1b 5 0 []`）；旧闭式 `setupSteps M1b 0 5 0 = 173`，差 **10**（正是 `3W` vs `2W` 的账）；`setupStepsNil_eq_eval : setupStepsNil M1b 0 5 = 183` 由 `decide` 钉死；`DecSemNil` 末尾 `decide` 实例把真表 `decPTM` 跑 `setupStepsNil` 步的落点与 `decP_run_setup_nil` 右端逐字对上 |
| 5 反作弊 | ✅ 零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`；`#print axioms` 15 条新定理全在 `propext`/`Classical.choice`/`Quot.sound` |
| 6 真跑 | ✅ `lake build` 绿（3425 jobs）；`bash tools/gate.sh` 三项全过（933 定理 / 4 条已知 sorryAx / 文档核对）；未改任何已绿文件的陈述（`SetupTM`/`SetupTMRun`/`DecTM`/`PadGrow`/`DecPad`/`DecSem` 一字未动） |

**结论：④ 已补齐，E7 空/非空两支都闭。** 备注：`x = []` 的「输入在哪结束」仍是机器参数（`m = 0`），与 `DecSem` 的处理一致，没有用带上看不见的记号偷换语义。
