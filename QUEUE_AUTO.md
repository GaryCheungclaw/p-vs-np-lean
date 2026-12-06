# QUEUE_AUTO.md · 自动补位队列（2026-12-04 13:50 重写·战略版）

> 并发上限 5。Gary 13:49 定：**按 60/30/10 分配**。
> 🔴 绝不 subagents kill 强杀在跑的线（13:05 实测会引发网关崩溃）。
> 🔴 绿了就 commit。卡里必须写明「缺口在哪一条」，做不动写失败报告，不许硬撑。

## 🔥 主线锚：PHP Resolution 宽度下界（Gary 2026-12-05 15:35 拍板，四周交付）

**目标**：分两级——① **非平凡宽度下界**（Beame–Pitassi 型：restriction + 临界赋值，做在公理窄的公式上；PHP 自身 `width ≥ n` 只是公理宽度，不算成果）；② **Haken 测度版 PHP size 下界** `2^{Ω(n)}`。size-width tradeoff 在 PHP 上退化（变量 ~n²，w=n 只给常数），不再作为路线。
**理由**：这是目前唯一对着已知真定理（Haken / Beame–Pitassi）的活，做出来可发表。**空槽只补这条线，不再开小 n 计数卡，不再派评估文档类活。**

| 周 | 交付物 | 验收 |
|---|---|---|
| 第 1 周 | `width` 定义 + 基本引理 + restriction 机器 | 相关 lemma 进 `verify_all` |
| 第 2 周 | 受限公式 + 关键赋值测度（临界赋值构造） | 测度在 restriction 下的单调性引理 |
| 第 3 周 | 非平凡宽度下界（Beame–Pitassi 型，restriction + 临界赋值；公理窄的公式，PHP 自身只记 `width ≥ n` 基线） | 主定理绿，相关 lemma 进 `verify_all` |
| 第 4 周 | Haken 测度版 size 下界 `2^{Ω(n)}`（PHP）+ 收论文 | 可投稿；啃不动降级为「非平凡宽度界 + 条件式 size 界」 |

**风险兜底**：第 4 周若 Haken 测度「限制后测度不降」啃不动，降级为「非平凡宽度下界 + 条件式 size 界」，照样可发表。

## 🧾 今日收口（2026-12-05 17:45）

**在跑：0 条。** 11 个新文件已逐个 `lake env lean` 复跑（timeout 90），全部 EXIT=0 / error=0：
`HakenSpaceFix` `HakenWideSetCount` `HakenOldWrapperFalse` `HakenWidthInjective` `HakenAssembly` `HakenSpaceV3` `HakenOneShotCount` `HakenSpaceV4` `HakenOneShotJoint` `HakenTailBound` `HakenStandardize`

**机检下来的真东西**：限制机器（`restrictProofW`）· 单射只赋真下宽度下界 `k ≤ proofWidthW`（不能漏 `PinOnlyTrueOn`）· `wideSet` 精确基数 `3^(v-n)` 与 hB 正确上界 `2^n·3^(v-n)`（靠 `3n ≤ 2^n`）· 二项尾界 `c=19/20`，阈值 `|π| < 2^(n/27)/3`（n≥44 才非平凡）· v 必须是 `(n+1)^2`（`phpVar 2 1=7>6`）。

**机检钉死的三条死路**：
1. 旧 `hwidth` 全 n≥1 空真（同洞双钉→空句→宽 0）。
2. 单发联合事件在 `PinOnlyTrueOn` 下对任何反驳都为空（鸽子公理宽恰 n，压窄 ⇒ `hs < W`，与 `hs ≥ n/4` 撞）。
3. `hwidth` 对任意反驳是假命题：`Legal` 允许 weakening，`padStep` 可合法加宽并引入越窗变元，`wideSet = 全空间 > B`。

**下一个真缺口**：限制族要允许赋 **false**（双极），并按「每只鸽子被赋值 ≤ n/2」计数，才能同时保住 `hs ≥ n/4` 与残余 php 的宽度下界；weakening 消去也不能靠删步，得重导子句。这是研究级重写，不是再添一块砖。

**成本**：`PHP-OneShotJoint` 5.7M token、`PHP-Standardize` 8.6M token；后续单线上限压到 2M，超了先回报。

**23:30 追加结论（BipolarCount, 8b970cb）**：均匀三值空间下「好限制」（每鸽 ≤ n-k 赋值 ∧ 无同洞双真 ∧ hs≥k）只有 `(3·C(n,k))^(n+1)` 条，占 `3^v` 的 `(C(n,k)/3^n)^(n+1)`，双指数小；联合阈值 `|π| < (C/3^n)^(n+1)·(20/19)^W/3` 对 n≥8 永远 <1。**结论：均匀计数与 Haken 不匹配，必须换偏置乘积测度**（每变量 unset `1-2p`、true `p`、false `p`，p≈1/n），noDrop 才是典型事件。宽度机器（`bipolar_width_ge_k`）不受影响。



## 🎯 主线分配（Gary 2026-12-04 14:32 拍板）

| 占比 | 方向 | 理由 |
|---|---|---|
| 60% | Williams / 电路前沿 | 唯一可能出新下界的地方 |
| 30% | 证明复杂度 | Haken 那类是真定理，可形式化，独立成篇 |
| 10% | 机器地基 | **只做够用**（如「模拟一步」），不做完整通用机 |

**通用机降级成工具，不当主线。** M4a 做完即停，不往下铺。

## 资金分配（Gary 13:49 认可，已被 14:32 版取代）

| 占比 | 方向 | 目标 |
|---|---|---|
| 60% | Williams 算法方法延伸 | ACC⁰∘THR 的 SAT 算法 → 试 TC⁰；出真新下界 |
| 30% | 证明复杂度 / 证明分析 | Resolution 骨架已绿；PHP 下界；A(π) 提取 |
| 10% | 元复杂性蕴含链 | 只做整理，不做突破 |

## 🟢 当前在跑（2026-12-06 18:55 更新）

**0 条在跑，Haken 线已封存，等 Gary 定下一步。**

**12-06 收口**：新增 12 个文件，117 条全量复跑 **117 passed / 0 failed**（936s，`paper/VERIFY_1206.md`）。

三条障碍 + 2 倍壁垒全部机检，详见 `paper/BARRIER_php_restriction.md`：

| 障碍 | 定理 | 数字 |
|---|---|---|
| 单发窄化互斥 | `HakenNoGo.no_narrow_below_k` | n=8,k=5 时宽 (7,5,8)，窄于 5 的鸽子句 0 条 |
| 坏集等于全族 | `HakenGoodCount.bad2_all` | n=8 #good=6305，3·bad1=14313 > 6305 |
| 转移差 2 倍 | `HakenTwoXBarrier.no_single_step_contradiction` | n=8,k=4：p 下界 1/4，上界 10 > 8 |

另有一条**空真判定**：`HakenConditionalSize` 机检旧条件式 size 界的前提互相矛盾，那批定理是空真，不能当 size 下界引用。

**队列状态**：PHP 侧不再派砖；下一步待定（Williams / 论文整编 / 非均匀测度重写）。

## 🗄️ 历史：2026-12-05 23:05 补位记录

**23:35 起：0 条在跑（今晚收工）。** 已收：`PHP-Bipolar`（46a281a）· `PHP-BipolarWidth`（9370c4f）· `PHP-BipolarCount`（8b970cb）· `PHP-WidthUpgrade`（40c8f9d）· `PHP-ChainAudit`（6e924ae）· `Williams-FSSVerify`（28150a4）。四个最终文件主控自己复跑 EXIT=0。

| 线 | 唯一可写文件 | 任务 |
|---|---|---|
| `PHP-Bipolar` | `PvsNP/HakenBipolar.lean` | 双极限制下的精确宽度恒等式（`width = n - #已赋值`），不碰联合存在性 |
| `PHP-ChainAudit` | 只读 + `paper/AUDIT_Haken_1205.md` | 逐文件审 Haken 链（含 HakenIterate/WidthWFix/NoDropCount），找无条件的假陈述 |
| `Williams-FSSVerify` | 只读 + `paper/AUDIT_FSS_1205.md` | 复核今晚另一条线提交的 FssAssembly / CircuitDnfBridge |

> 23:03 重启后实测：无 lean/lake 进程，无 active 子线；`[running M1b...]` / `[running A1...]` 是 12-04 的旧标记，已删。
> 未跟踪的 `Width3Capacity7Extremal.lean` / `Width3Capacity7Tables.lean` 属另一条 n=7 线，不动。

## ☀️ 12-06 09:45 重启后补位

- 实测：只有另一条 n=7 线的 `lake build PvsNP.Width3Capacity7Tables` 在跑（PID 6714/6783，2.8GB），不是我的线；我这边 0 条。
- 旧的 `[running U1...]` / `[running M1f...]` / `[running P2...]` 是 12-04 遗留，已删。

| 线 | 唯一可写文件 | 任务 |
|---|---|---|
| `Williams-CircuitGap2` | `PvsNP/ParityCircuitGap.lean` | 同函数上 `gateCount ≤ n-1` 与 `DNF size ≥ 2^(n-1)` 并存 |
| `PHP-BiasedSanity` | `PvsNP/HakenBiasedSanity.lean` | `m=4n+1` 下四事件权重体检（noDrop/宽/每鸽上限） |
| `PHP-NoGo` | `PvsNP/HakenNoGo.lean` | 三条不可能性收成一条墙定理 |

> 10:05 实测：3 条 active（NoGo/BiasedSanity/CircuitGap2），各有 lean 在跑；无过期 `[running]`。

## 排队（Williams 优先）

 - [x] **M2a · ACC⁰∘THR 的 SAT 算法骨架**：先把"SYM∘ 电路"的语法做出来（对称门 + AND/OR），再做块状蛮力的时间账（`2^n / (n+2)^k` 的具体 k）。这是 M2 的入口，不做算法本身，只做它存在的形态与代价
 - [x] **M2b · 参数断点扫描**：把 Williams 定理的 k/Sew/类大小写成参数，`#eval` 扫一圈，标出哪组参数下证明必断。**断点就是新数学的入口**
 - [x] **M2c · Easy witness 的 IKW 陈述精确化**：`hEW'` 已归到 IKW，写成可检查的 Prop 并给非空真实例
 - [x] **P3 · A(π) 提取算法**：从短反驳提取赋值（有限语法上的可计算函数 + poly 界）
 - [x] **P4 · 有界宽度下界**：Ben-Sasson–Wigderson 的 size ≥ 2^width 的一个小实例
- [x] **E1d · 低预算 DTIME 层级** `5163924`（`DTIME f ⊊ DTIME(f+n+2)`，`f n ≤ n-1`）（WIP：`archive/quarantine/TimeHierarchyGeneral_WIP_1304.lean` 已修完第一档）
- [x] **R7 · 反集中组合核** `0e5e5cb`（`satCount_eq` 精确等式 + ℚ 比值界）：`μ(k,c) ≥ 1/C(n,k)` 那一类正下界

## 已完成（今日）

- [x] M2a `3d43252` · M2b `d30127a` · M2c `c56e6f8` · P3 `92fd897` · P4 `16b10a4`（15:44 补记：卡片已完成但未勾）

- [x] Q3c `layM_run` 全称（`c30fd50`）
- [x] B1 相对化内核（`94a0842`）`∀O` 无条件
- [x] R2b 朴素 MCSP 归约**证否**（`8bcbe55`）
- [x] E1d2 `DTIME(0) ⊊ DTIME(n+1)`（`2819706`）
- [x] E1e2 pad/unpad 往返（`0d7aecd`）
- [x] R5c2 SAT ∈ NP 双向定理（`8367623`）
- [x] R6 位重建双射（`3f8149d`）
- [x] Q2b 引擎接线（`52c349f`）
- [x] W1 ACC⁰ 具体语法（`956c2ee`）
- [x] W2 THR 前沿缺口（`3894d9d`）
- [x] W3 抽象骨架接真电路（`cf3ea7d`）
- [x] W4 NTIME 单调性（`50f84fa`，暴露 `hNTmono` 近乎空真）
- [x] M1a `hRed` 收口（`27cea85`，暴露接口太弱）
- [x] M1c `hW` 矛盾→修好（`f693007`）
- [x] M1d `hTier` 第一档（`785c49d`，暴露缺通用模拟）
- [x] M1e 算术 + **主定理空真**（`195042f`）
- [x] P1 证明分析骨架（`3838cb8`）
- [x] L1 前沿扫描（`/tmp/pnp3/FRONTIER_2026.md`）

## 🔴 内存炸弹清单（2026-12-04 13:57 实测）

- **`PvsNP/ReadsWithinTheorem.lean`**：单文件编译 lean 吃到 **9.9GB**，交换区打到 8.5GB（满），必须强制要求重启。**任何构建/审计都要跳过它**，或包 `timeout 120`。
- 规矩：所有 `lake env lean` 必须包 `timeout 120`（超时会连带杀子进程）；同时最多 2 个编译进程。

## 🔴 量具坏了：`lake build` 不能当全库健康指标（2026-12-04 14:20 审计实证）

- 实测：`lake build PvsNP` 返回 RC=1，但 "Some required targets logged failures" 只列**一行**（`PvsNP.EmitOTM`）。
- 真相：**1423 文件 / 1051 通过 / 371 失败 / 1 超时**，其中 **369 个是被 `EmitOTM.lean` 一个文件当依赖失败静默跳过的**，Lake 根本不报它们的名字。
- 结论：**一个 hub 文件就能遮住几百个不可编译文件**。此前"全库 lake build EXIT=0"的说法是在测一个坏量具。
- 正确做法：逐文件 `lake env lean <file>` 审计（`A1` 的脚本），或修完 hub 后再跑 `lake build` 看失败数变化。
- 报告：`/tmp/pnp3/AUDIT_BROKEN.md`（含 A/B/C 三类归因）。
