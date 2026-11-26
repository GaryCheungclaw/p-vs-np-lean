# PROJECT_STATUS · P vs NP 形式化（单一有效状态文档）

> 生成于 2026-11-26 23:0x，分支 `status_261126`，起点 `0bad76d`。
> **本文件取代所有 `NOTES_*.md` 的「现状 / 还差什么 / 下一步」部分。** 旧 NOTES 只作零件说明书用，
> 哪一份还能信、哪一份已经过期，见 §5。
>
> 所有数字都是本文件写作时**现查**的（命令与输出见 §6），不是从旧笔记抄的。

---

## §0 一句话现状

`bgs_collapse` **还没零 sorry**：真 sorry 仍 2 处（`Collapse.lean:109` 的 `exists_slice_space_decider`，
以及 `Main.lean:12` 故意留的 `P_ne_NP`）。单步主链（右方向）整趟通了、左方向整趟也通了、
外层枚举链的每台机器都证完了，**但「串成一台」和「每轮接回下一轮」两处仍断着**，
坍缩侧的 oracle 设备一台都没有。按目前口径还差 **7 条缺口（3 台必需机器 + 4 条定理）**，
总估 **3900 到 7600 行**新 Lean（拆法见 §3，路线见 §4）。

---

## §1 已完成的主链（全部机器检查过）

### 1.1 外层枚举链（T7 那一串，每台单独已证）

| 机器 | 落点定理 | 说明 |
|---|---|---|
| `layoutTM` | `layoutTM_padded` / `layoutTM_chain_state` | 铺带机，`2|w|+1` 步；出口与 `StepB.oneStepIn` 差远端一格空白（`Padded`，`p=0,q=1`）；接主链后状态逐位相同 |
| `stripTM` | `stripClose_run` / `stripClose_run_state` | 剥离机，`(m+1)+(l.sum+l.length)` 步 |
| `closeTM` | `closeTM_run_from_handoff` / `closeTM_run_accept_Bpar` / `closeTM_run_reject_Bacc` | 补空白 `padBlankTM` 接枚举循环 `loopTM` |
| `loopTM` | `loop_decidesPT` / `loop_accepts_onlyPT` | 候选枚举循环，判定定理在「在家伙 + 尾随空白」接口上；反向定理给得出「被拒候选」 |
| `chainTM`（= `stripCloseTM`） | `chainTM_space_le_accept_rounds` / `chainTM_space_le_accept_Bpar` | 整链接受侧**零 run 级前提**（只剩逐轮数据），真机 `Bpar` 落地只剩奇偶账 |

配套的 `SpaceDecider` 实例（`SDInst.chainDecider` / `Demo`）：`k = l.length + 23`、`m = 3`、`d = dT5`，
`#eval` 端到端跑过（`m=2, l=[0]`，第 30 步接受，空间 7 格）。

### 1.2 单步机（T3，右方向）

| 定理 | 内容 |
|---|---|
| `oneStep_run` / `oneStep_run_aux` / `oneStep_run_state` | 整趟 `oneStep = stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`，`oneStepSteps` 步；实测 **226** 步（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`）、**251** 步（`A=[(1,f)]`） |
| `phase12_run_cfg` | 阶段 1 到 2 的整趟，`36` 步 |
| `oneStepThenPhase12`（`ChainJoin.joinTM`） | `oneStep ▸ phase12` 一轮，出口 `roundOut`，实测 **263 / 283** 步 |
| `round_run` / `round_run_state` | 同一轮的 run + 全程不停机（`T9Total` 命名空间） |

### 1.3 左方向（dir = 0，T3 左向）

| 定理 | 内容 |
|---|---|
| `oneStep_marker_advances` / `oneStep_marker_succ` | 右向主链把头标记每趟右移一格（这是「不覆盖左向」的机器级证明） |
| `navL_run` / `navL_run_state` | 阶段 1▸2▸3L，入口与右向**逐字相同**（不用造前缀机） |
| `leftStep_run` / `leftStep_safe` | 左向整趟（`copyRunL` = `munchRun ▸ copyRun`），出口 = 下一趟入口 `leftNextIn`，实测 271 / 281 步 |
| `loopStep_run` / `loopNext` | 一轮自接：出口与下一轮入口**三件带子逐字相等**（要左移一格并把 `B` 收两格） |
| `loopN_run` | `n` 轮归纳（`∀ n`），结构约束 `n + 1 ≤ A.length` **留在类型里** |
| `leftLoop` / `leftLoop_nRounds` | 真循环机（1 步状态复位），`n` 轮后状态回到 `leftStep.start`；`k=3` 真跑 1070 步 |

### 1.4 内层验证器槽位（参数化，不重造链）

| 定理 | 内容 |
|---|---|
| `chainDeciderGen` | 参数化 `SpaceDecider`：`k = T+16+card Qb`、`m = 3`、`d = 3` |
| `chainDeciderGen_acceptsInSpace_eq` | 包装机 `acceptsInSpace` 与整链逐字等价（无弱化） |
| `chainGen_accept_and_space` | 整链空间 `≤ 2(|x|+1)`，**与内层机用什么空间无关** |
| `chainDeciderGen_acceptsInSpace` | 任意 `B` + `InnerSlot` + 逐轮数据 ⇒ 在 `|x|³+3` 空间内接受 |

### 1.5 坍缩接口（不给目标加假设，只把缺口命名）

| 定理 | 内容 |
|---|---|
| `exists_d_of_poly_space_steps` | `d` 免费：单步空间 + 总步数多项式 + 停机 ⇒ 单一指数 |
| `exists_fin_form` | `k`/`m` 免费：任意状态类型 → `TM (Fin k) (Fin 3)`，判定不变 |
| `TM.swapOut` / `swapOut_accept_iff` | 极性免费：换 accept/reject 两字段，轨迹不变 |
| `VerifierSimulation` / `sliceGap_of_simulation` | 把 109 的全部剩余内容写成一个 `Prop` 束 |
| `bgs_collapse_of_pspace_and_slice` | 任意 oracle：`PSPACE ⊆ OracleP A` + `SliceGapFor A` ⇒ `∃ A', OracleP A' = OracleNP A'` |
| `tqbf_route_of_obligations` | 改道的全部内容 = 两条 `Prop`（已证装配） |

---

## §2 被证伪的结论（**最重要**，8 条）

这一节的存在理由：今天有 8 条曾经被写进计划、写进交接单的结论被机器检查推翻。
**凡是在别处看到这些说法，一律以本节为准。**

| # | 被证伪的结论 | 否证定理（可 grep） | 替代方案 |
|---|---|---|---|
| 1 | 「相邻两趟首尾接得上」（`hlink`） | `hlink_false`（`T9Loop3`）、`hlink_uninhabited`（`T9Loop4`）：两趟的状态是不同构造子、末格 `(k,true)` vs `(v,false)`，**任何参数都不成立** | `roundTM = mirrorWrite ▸ seekSlot`（`round_run`），旧 `oneStep_rounds` 的消费者是空的 |
| 2 | 「`oneStepOut` 能喂进 `roundIn`」 | `oneStepOut_ne_roundIn_right`（`T9Loop4`，全参数全称）：格块 `B` 夹在镜像格与 `s` 之间 | 原地对调机：内核 `segRot` + `sr_rot` + `sr_loop_run`/`sr_loop_safe` 已证（`T9Loop8`），**外壳（`walkR ▸ segRot ▸ walkL`）还没装** |
| 3 | 「`oneStep ▸ phase12` 套进循环就成」 | `roundOut_ne_roundIn`（`T9Total`）：出口状态格后少了 `s`（`preS` 里 `z` 个数 1 vs ≥2），且 `x` 标记差一格 | 走 #1 的 `roundTM` 那条；`T9Total` 的计数层因此**空转**（文件里明确写了） |
| 4 | 「固定槽链顺手覆盖左右两方向」 | `oneStep_marker_advances` / `oneStep_marker_succ`（`StepBFinal`）：头格子序号每趟 `+1`，左移要 `-1` | 左向独立一台：`leftStep` + `leftLoop`（已证，见 §1.3） |
| 5 | 「左移复用 `copyRun`」 | `leftDest_ne_copyRunIn`（`StepBFinal`，全参数全称）：左移后目标格 pad 右边是旧头格的 `o` 串，不是 `s` | `copyRunL = munchRun ▸ copyRun`（`StepLeftWrite`），磨段把 pad 磨成 `w`、让 `x` 站到左端 |
| 6 | 「一轮闭环不需要条件」 | `round_closed_iff`（`T9Loop4`）：`mirrorWrite` 入口只有一个 `m`，状态格与镜像格绑死 ⇒ 闭环 **iff `m = m'`** | **已修**：`mmInGen` 把状态格 `q`、镜像格 `mir` 解耦，`roundGen_feeds_next` 无条件接得上（`T9Loop5`） |
| 7 | 「老 `hacc` 接口对真验证器够用」 | `Bpar_not_cleanHaltsB`（`EnumInner`）：`Bpar` 是偶候接受、奇候拒绝，**不可能**「每个候选都接受」；那条 `loop_found` 是空定理 | 逐轮口径 `AcceptRound` / `RejectRound` ⇒ `chainTM_space_le_accept_rounds` / `chainTM_space_le_accept_Bpar`（`EnumCandLen`） |
| 8 | 「`upspaceOracle` 那条路只差工作量」 | `query_space_unbounded` + `enumSpaceDecider_d_unbounded` + `upspaceOracleTrunc_ne`（`OracleAsk`）：`d_i` 关于编号无界 ⇒ 忠实应答要指数空间；截断就换了 oracle | 换 oracle：`codeOracle`（`TqbfRoute` §4，2500 到 4000 行） |

### 2.1 另有两条**路线裁定**（不是定理，是实测 + 架构决定）

| 裁定 | 依据 | 结论 |
|---|---|---|
| `sB3` / `stepTM`（`StepBAssemble.stepB2`）降级为备选 | `#eval`：入口头在 `y`、左文从 `s` 起，接不上 `stepA` 出口（头 `z`、左文从 `o` 起） | 代码保留、不删、不投人力；主链只用固定槽 `oneStep`。**两条设计不许混接** |
| 缺件 D/E/F 的旧估行数作废 | `StepBFree.lean`（E 不用造机）、`StepBGapD.lean`（F ⊂ D，D 落「状态槽 = 配置段第 0 格」后 F 需 0 行） | 三者已全部消解；`NOTES_T3_gapB2.md` / `NOTES_T3_link_plan.md` 里 150 到 350 行的估算**不要再引用** |

---

## §3 当前缺口（7 条，已按三份报告去重）

来源合并：`NOTES_TQBF.md` §2.3 的六行缺口表 · `NOTES_VERIFIER.md` §3 的 A/B/C · `NOTES_COLLAPSE_FINAL.md` §2 的四条。
`NOTES_T9_assembly.md` 那一类旧清单（四字段装配）已作废，不采。
去重规则：同一台机器在三份报告里名字不同（「ask 应答设备」=「解释器」=「oracle 调度」），合成本表 G5。
**注意**：本表的 G1 到 G7 与 `NOTES_TQBF.md` 里同名的 G1 到 G6 不是一套编号，别混。

| # | 缺口 | 性质 | 估行数 | 依赖谁 |
|---|---|---|---|---|
| ~~**G1**~~ | ~~T9 循环接缝：`oneStepOut ▸ roundIn` 的原地对调外壳~~ **已完成（2026-11-26 22:5x）**：`segSwap = walkR ▸ segRot ▸ walkL`，实测 296 步（W=5 组），出口逐字 = `roundIn`，`oneStep_segSwap_roundTM` 证到 `roundOutC`。真限制 `k + 2 ≤ W - 1`。文件 `T9Loop8` | ~~机器~~ 已结 | 0 | — |
| **G2** | T9 循环不变量（镜像格 = 下一状态，由查表填）+ 出口 `R` 区旧源段 `s :: encU k` 的改写**长度账** | 定理 | 未定（粗估 400 到 800） | G1 |
| **G3** | 外层枚举整链**串成一台** + `m = q.eval |x|` 现算（`PadsTo` / `initWorkTM` / `lenPrinter` 现在只是零件） | 机器 | 800 到 1500 | `layoutTM` / `stripCloseTM` / `loopTM` 全已证 |
| **G4** | 终点空间账：`≤ m+2` 换成 `≤ Cs·(|x|+1)^Ds` | 定理 | 200 到 400 | G3 |
| **G5** | oracle 应答设备（`ask` 调度 + 跑子 `SpaceDecider` + 空间复用）。**解析这一半已证**（`tagScan_decides`，`Fin 6`/`Fin 3`，`|x|^3+3` 空间） | 机器 | 1500 到 3000 | 先定 oracle（§4） |
| **G6** | `PSPACE ⊆ P^A`：`codeOracle` 是**打印机器** 400 到 800；`TQBF` 是 TQBF 完全性 2000 到 4000 | 定理 | 400 到 800（codeOracle） | 无（与 G5 并列，只要 oracle 定了） |
| **G7** | 语义 `hsem` 双向（接受 ⟺ `sliceLang`，两端都不许弱） | 定理 | 300 到 600 | G3、G5 |

**合计**（G1 已结清后）：新 Lean **3400 到 6300 行**；必需新机器 **2 台**（G3 串联机、G5 应答驱动），
另有 2 台**可选**（左向 `leftLoop` 接进 T9；`layoutTM` 与串联机之间的输入解析前缀机）。

### 3.1 逐条的「不是缺口」澄清（省得重复劳动）

* `s.d` / `s.k` / `s.m` 三个字段**免费**（`exists_d_of_poly_space_steps` / `exists_fin_form` / `Instantiate`）。
  缺的是 `s.M` 本体与那一半语义，不是常数。
* 内层机的**空间界不用交**（`chainGen_accept_and_space`）：`RoundDecides` 的「出口 = 入口」接口
  已经把内层机的空间用量免费锁死。所以「空间 `Cs/Ds`」那一格是空义务。
* 左方向**不是缺口了**（`leftStep` / `leftLoop` 已证）。缺的只是「谁消费它」：目前 `dir = 0` 零消费者。
* 缺件 A 到 F **全部消解**（见 §2.1 第二条）。旧笔记里这些行数估算一律作废。

---

## §4 路线选择：`upspaceOracle` 不可行，建议 `codeOracle`

### 4.1 为什么原路（`upspaceOracle`）不能走

三条机器检查的结构事实（`OracleAsk`）：

1. `enumSpaceDecider_d_unbounded`：`∀ D, ∃ i, D < d_i`（内层机器的指数关于编号无界）。
2. `query_space_unbounded`：`∀ D, ∃ i z, |z|^D + D < |z|^{d_i} + d_i`（忠实应答要的空间盖不住）。
3. `upspaceOracleTrunc_ne`：把指数截成常数就**换了 oracle**，`SpaceBound3` 的正结果搬不过来。

另外 `enumSpaceDecider` 用的是 `Classical.choose (exists_surjective_nat …)`，**不可计算**，
一台有限机器连「把 `i` 变成机器描述」都写不出来。所以 109 那条 `sorry` 在 `upspaceOracle` 下
**方向就是假的**（`NP^A ⊆ PSPACE` 那一半不成立），不是工作量问题。

### 4.2 建议 `codeOracle`（2500 到 4000 行）

仓库里编码层**已经有**（`CodeCodec.codeBits` / `codeOracle_codeBits`）：查询串自带机器代码 + 输入 +
一元空间预算。三条好性质（`TqbfRoute` §4）：

* `codeBits_budget_lt_length`：`S < |query|` ⇒「答一个查询所需空间 ≤ 查询长度的多项式」**逐条成立**，
  没有 `d_i` 无界；
* `codeOracle_budget_bounded_by_query`：解码是纯扫描（数一元段），**不需要整数开方/长除**；
* `PSPACE ⊆ P^codeOracle` 只是**一台打印机器**（把 `s` 的代码 + `x` + 一元预算打到带上问一句），
  不是 TQBF 完全性。

代价拆开：`PSPACE ⊆ P^A` 400 到 800 · 解释器（= G5）1500 到 2500 · 切片装配 300 到 600 ·
编码 150 · 接 109 200，合计 **2550 到 4250**，与 2500 到 4000 的口径一致。

### 4.3 TQBF 作为后备，不是首选

结构同样干净（固定指数，无自指），但 `PSPACE ⊆ P^TQBF` 变成**整个项目最贵的一条定理**
（TQBF 完全性 2000 到 4000，零基础），总估 5000 到 9000。QBF 判定机本身不是墙
（骨架 `negChainTM` 实测 ~250 行；通用版 1000 到 1800）。

**两条路共享 G5（解释器）与 G7（语义）**，所以先做 `codeOracle` 不浪费任何工作量。

### 4.4 施工顺序建议

1. ~~**G1**~~ **已结清**（`oneStep_segSwap_roundTM`）。下一个最小的是 **G4**（终点空间账 200 到 400 行，纯定理）。
2. **G3 + G4**（1000 到 1900 行）：与外层 oracle 选择无关，机械活，可并行。
3. **G5 + G6 + G7**（2200 到 4400 行）：按 `codeOracle` 走。G2 与 G7 最后收口。

---

## §5 旧 NOTES 逐份判定（47 份）

用途：让后来人知道**该信哪一份**。判据只有两条：(a) 它说的「现状/还差什么」今天还成不成立；
(b) 它点的定理名还能不能 grep 到。**「完全过时」= 不要拿它当状态文档用**，留着当历史即可。

### 5.1 完全过时（6 份，别再引用结论）

| 文件 | 为什么过时 |
|---|---|
| `HANDOFF_chain.md` | A 路线（pad-tag）交接单，`3213 jobs` 时代；两条路线都已被固定槽主链取代 |
| `NOTES_T3_stepB_audit.md` | 结论「阶段 7 到 11 串不成一台，缺 4 个前置件」：四个前置件全消解了 |
| `NOTES_T3_stepB_plan.md` | `stepB` 装配计划；架构已决定**不做** `stepA ▸ stepB` |
| `NOTES_T5_counter.md` | 文件自己写着「T5 全证完，下面还没证那节过期」 |
| `NOTES_T7_loop.md` | `enumLoopTM` 设计稿；实现已到 1315 行并远超设计（反向/判定/多项式界都有了） |
| `NOTES_T9_assembly.md` | 四字段装配清单；已被 `SpaceDeciderInst` + `CollapseFinal` 取代 |

### 5.2 部分过时（28 份，可用但要按本文件校正）

| 文件 | 还成立的部分 | 已过期的部分 |
|---|---|---|
| `HANDOFF_20261126.md` | §〇 口径（固定槽主链、`sB3` 降级）、§五 铁律、§六 不能忘的口径 | 进度数字（3276 jobs）、「T9 总装 = `oneStep ▸ phase12` 套循环」（被 `roundOut_ne_roundIn` 否证） |
| `NOTES_CHAIN_TM.md` | §1 到 §8 的 `chainTM` 形状与步数 | §3 的 `hacc` 接受侧（对真机是空的，见 §2 第 7 条） |
| `NOTES_COLLAPSE_FINAL.md` | 四格拆解、三格免费、`VerifierSimulation`、不许哄三条 | §1 第 4/5 行的缺口描述（T9 循环与 `hlink` 已改写） |
| `NOTES_G1.md` | 「`q/a/v` 被压住、`k/npad/u/pad2/kk` 无定义」的诊断 | 结论「`d` 填不了」：`Layout`/`Legal` 已经补上 |
| `NOTES_SEAM_GUARD.md` | 41 处接缝盘点、六种状态分类、S6 清单 | 「没修的三处」已由 `SeamGuard2` 修掉 |
| `NOTES_T1_layout.md` | `codeBits` 十二段布局与长度账 | T1 已并入 `CodeCodec` / `Layout`，不再是待办 |
| `NOTES_T3_8c_design.md` | 五段表检索的设计推理 | 8c 已全部落地，设计稿只作历史 |
| `NOTES_T3_assembly.md` | 阶段表 0 到 5 的零件索引 | 阶段 6 以后已被 `oneStep` 取代 |
| `NOTES_T3_bridge3_gap.md` | §7.4 `whnf` 爆炸的踩坑记录（很值钱） | `bridge3` 已证完；`markX` 设计错误已修 |
| `NOTES_T3_final.md` | §1 到 §5 的方向账与端到端步数（263/283、271/281） | §6 第 1 条「左向写机没造」：已由 `leftStep`/`copyRunL` 交付 |
| `NOTES_T3_gapB.md` | 缺件 B 的 `markGap`/`unmarkGap` 与 `hitDir` 接线 | B3 未做的导航机后来由 `bridge3` 那套取代 |
| `NOTES_T3_gapB2.md` | `pullSeg` 是 `copyRun` 变体这条事实 | §5 里 150 到 350 行的缺件估算（作废） |
| `NOTES_T3_gapD_design.md` | **状态槽 = 配置段第 0 格**（现行主链的根据）、`slotOut_rev`、`b3Right_ne_mrEntry` | 施工顺序已走完；缺口编号（D/E/F）已被 `oneStep` 吞掉 |
| `NOTES_T3_leftmirror.md` | 镜像骨架为什么喂不进 `copyRun` 的诊断 | 实现已由 `StepLeftEnd`/`StepLeftLoop` 取代 |
| `NOTES_T3_leftwrite_seam.md` | `roundL_safe`/`writeL_safe` 等安全半句 | 接缝已由 `loopNext` + `loopN_run` 收口 |
| `NOTES_T3_link_plan.md` | 三端实测形状（`#eval` 记录） | 缺件 E/F 的结论已被 `StepBFree` / `StepBGapD` 改写 |
| `NOTES_T3_lookup5.md` | 五段表布局规格 | 已实现，规格不再是指南 |
| `NOTES_T3_search.md` | 零件表（`cmpU`/`skip2`/`entU5`） | 8c 已完成 |
| `NOTES_T3_step.md` | 阶段 0 到 3 的步数表 | 阶段表已被 `oneStep` 取代 |
| `NOTES_T3_stepB2.md` | 自身已标「备选线」，口径正确 | 不要按它开工（`sB3` 已降级） |
| `NOTES_T3_write.md` | `writeCell` 不能原地写的原因 | 已被 `slotWrite`/`slotWriteS` 吸收 |
| `NOTES_T7_b3.md` | `initWorkTM` 的形状方案 | 后续由 `EnumCandLen` 补全（`hacc` 换逐轮） |
| `NOTES_T7_blanks.md` | `CleanHaltsPTB` 接口与「入口差一格」 | 「这一步没做」的入口转接后来做了 |
| `NOTES_T7_close.md` | `padBlankTM` / `closeTM` 三件货 | `chainTM` 已把它接上 |
| `NOTES_T7_enum_loop.md` | 零件清单 | 文件行数与定理数的记录已过期（683 → 1315 行） |
| `NOTES_T9_LOOP7.md` | `srcShrink_safe` / `advTM` / `full3_run` | T9 总装路线已改（phase12 环死了） |
| `NOTES_T9_gaps.md` | 三件交付（`PolyAssemble`/`PolySteps`/`PolyInterface`） | 缺口排序已被 T9Total 改写 |
| `NOTES_T9_nonhalt.md` | `strip_nonhalt` 与单向读头论证 | 复合机已由 `stripCloseTM` 落地 |

### 5.3 仍有效（13 份，可当零件说明书用）

| 文件 | 为什么还准 |
|---|---|
| `NOTES_STEP7.md` | `oneStep` 的接线顺序与三个坑，是现行主链的现场记录 |
| `NOTES_T3_leftloop.md` | T3 左向收官（`loopN_run` 的约束 `n+1 ≤ |A|` 写在类型里），结论未变 |
| `NOTES_T3_leftwrite.md` | `copyRunL = munchRun ▸ copyRun` 的口径 |
| `NOTES_T3_cmp.md` | `cmpU` 状态表 = 实现本身 |
| `NOTES_T3_step1_impl.md` | `step1Lt` 的「预填副本」偏离与理由 |
| `NOTES_T7_reverse.md` | 反向定理 / 判定语义 / 多项式界的形状 |
| `NOTES_INTERP_CORRECTION.md` | 「会合点在编码层，不在类型层」这条概念修正仍然对 |
| `NOTES_L2_layout.md` | `Layout`（15 字段）+ `Legal`（10 条）定义与五条长度账 |
| `NOTES_G2G5.md` | 空间单调性 + 停机入口（只有「211 条定理」这个数字过期） |
| `NOTES_G4.md` | 纯算术 `routeBd` 与 `configCount` 预算 |
| `NOTES_ORACLE.md` | 三条结构障碍（`query_space_unbounded` 等），§4 的改道建议就是今天的路线 |
| `NOTES_TQBF.md` | 四问四答与成本对比表（§4 直接引用） |
| `NOTES_VERIFIER.md` | 内层槽位参数化 + 「空间账不依赖内层机」 |

（6 + 28 + 13 = 47，与 `ls NOTES_*.md HANDOFF_*.md | wc -l` 逐份对得上。）

---

## §6 验证记录（本文件所有数字的来源）

```
$ cd /tmp/pvnp_status_a && export PATH="$HOME/.elan/bin:$PATH"
$ lake build PvsNP | tail -1
Build completed successfully (3328 jobs).

$ lake env lean Audit.lean | grep -c "depends on axioms"
423
$ lake env lean Audit.lean | grep -c "sorryAx"
4              # Collapse.lean:109 与 Main.lean:12 那两处真 sorry 的下游

$ ls PvsNP/*.lean | wc -l
202            # 另有 PvsNP.lean 根文件
$ grep -hE "^(theorem|lemma|def|abbrev|structure|inductive|instance) " PvsNP/*.lean PvsNP.lean | wc -l
4195           # 声明总数（不是定理数；Audit 只登记 423 条主轴）
$ cat PvsNP/*.lean PvsNP.lean | wc -l
62854
$ ls NOTES_*.md HANDOFF_*.md | wc -l
47

$ grep -n "sorry" PvsNP/Collapse.lean PvsNP/Main.lean
PvsNP/Collapse.lean:109:  sorry          # exists_slice_space_decider，本项目的真缺口
PvsNP/Main.lean:12:theorem P_ne_NP : P ≠ NP := sorry   # 故意留的
```

`bash tools/gate.sh` 三项（全量构建 / 公理审计 / 文档核对）在 `0bad76d` 上全过；
本文件只新增一个 `.md`，不触碰任何 `.lean`，不影响门禁。

---

## §7 三条不许忘的口径

1. **这个项目不证明 P = NP**，也不会。它形式化的是 BGS 1975 的两个相对化结果；
   `Main.lean:12` 的 `P_ne_NP := sorry` 是**故意**留的，别去填。
2. **判据不变**：零 `sorry` / 零 `admit`；`#print axioms` 只许
   `propext` / `Classical.choice` / `Quot.sound`。
3. **接缝守卫**：`TM.seq` 只看「上一段进了接受态」，**不看出口带子形状**。
   任何新串的机器都要像 `SeamGuard2` 那样给「形状定理 + 全参数否定定理」一对，
   否则会出现「一条条真定理描述一台不存在的机器」。
