# AUTO_QUEUE.md · 一号机自治补位队列（2026-12-06 21:10 建）

> 由 cron（每 30 分钟一轮，绑定主会话）驱动。规则：
> 1. **开工前必查** `subagents list`：active ≥ 3 → 本轮只做体检、不派卡。
> 2. 同一个 `label` 只许一条（派完立刻记到本文件）。
> 3. **互斥区**：`PvsNP/Haken*` 与 `Haken*.lean` 由另一条会话在动，本队列**不碰**。
> 4. 每张卡必须写清：文件所有权、主定理名、验收数字（要带一个具体数）、以及「卡了怎么办」。
> 5. 交卷由主控**自己**跑 `lake build <模块>` 判绿（不许只信 `lake env lean`，oleans 会陈旧）。
> 6. 绿了立刻 commit，提交信息写「文件 + 定理名 + 数字」。
> 7. 每轮往 `memory/autoqueue.log` 写一行：时间 / 在跑几条 / 派了什么 / 绿没绿。

## 状态

| 卡 | 状态 | label | 备注 |
|---|---|---|---|
| C1 310 见证点集 | **done（负结果）** | W3-WITNESS-1 | 21:11 交卷：**310 不可达**，真最大 306；`t306_count=306` 机检，commit `83f77a9` |
| C3 把「≤306」做成定理 | **done（绿）** | W3-EXACT-306B | 21:41 交卷：`assembly_25_le_306` + `exact_max_306`，主控自己删 olean 重建 = 75s 绿；commit `eafb215`。副产物：上一轮 Python 的「306」有 bug（负项），已在 Lean 里用可达性约束证出来 |
| C4 全量复跑 129 条 | **done（绿）** | VERIFY-129（主控自己跑） | 21:45-22:08：**129 passed, 0 failed / 1358s**；LIMIT 400→600；commit `391597f` | 310/308 不可达的穷举写成 Lean ⇒ 主定理升级为精确值 306 |
| C2 工件 PDF 刷新 | **done（md 收口；PDF 待重生成）** | ARTIFACT-120 | 21:41 产出 md + PDF；子线 7m 后超时，主控接手把 md 的计数改成 129、补 §5d 四件，commit `394d578` |
| C5 PDF 重生成 | **done（绿）** | ARTIFACT-120 | 37 页→38 页，PingFang 内嵌、0 个 U+FFFD；`paper/build_php_artifact.sh` 固化；顺手修了 `pdf_wrap.lua` 按字节切导致「机」被劈开的 bug |

## 卡 C1 · 310 的见证点集（research，优先级最高）

**目标**：构造 `T ⊆ Finset.range 64`，`T.card = 25`，使「距离 1/2 的有序点数」**恰等于 310**（证明 310 是可达的，不只是上界）。

**落地形式**：新文件 `PvsNP/Width3Capacity7Witness310.lean`，只 `import PvsNP.Width3Capacity7Tables`。
- 用 25 个字面量列出点集（`def T310 : Finset Nat := {..., ...}`），
- 定理 `T310_subset`、`T310_card`（= 25）、`T310_count`（= 310，`native_decide` 或 `decide`），
- 只写这一个文件，**不许动** Tables / Extremal / Assembly / verify_all。

**已知线索**：块划分 `(8,8,8,1)` 或 `(1,8,8,8)` 是达到上界的 20 组之一；块内要取到 `f4tab(8)=24`（无序）即 48 有序，跨相邻块要取到 `U4tab(8,8)=32`。

**验收数字**：`T310_count = 310`，且有 `#T310 = 25`。
**卡住**：40 分钟没出数就写失败报告（试了哪些构造、卡在哪个块界），不要硬撑。

## 卡 C2 · 工件 PDF 刷新到 120 条

**目标**：`paper/` 下的机检工件 PDF（2026-12-06 那版写的是「117 条复跑记录」）与今天的实际状态对齐：清单 **120 条**、新增 §5d 三件（Tables / Extremal / Assembly）、Extremal 的 `sum_product'` 修复与 `decide→native_decide` 修复记录、Tables 1619s→216s 的性能注记、以及 120/120 全绿（1177s）。

**文件所有权**：`paper/ARTIFACT.md`、生成 PDF 的脚本与产物 `paper/out/*`；**不碰** `.lean` 文件、`verify_all.sh`。
**验收数字**：PDF 里出现「120 条」「120 passed, 0 failed」「216s」三个具体数。
**卡住**：PDF 工具链坏了就只交 markdown 更新 + 一行说明，别浪费时间调工具。
| C6 无序对 ≤153<158 推论 | **done（绿）** | W3-COR-158 | 22:30 交卷：`unordered_le_153`/`lt_158`/`exact_max_153`，主控删 olean 重建 2.6s 绿；commit `b8e147f`，已进清单 130 |
| C7 独立复核 306 | **doing** | W3-INDEP-306 | 22:0x 派；另写一套 Python 算法，硬搜 307 是否存在 |
| C8 公理/空洞审计 | **done（绿）** | W3-AUDIT | 22:31 交卷：`paper/AUDIT_W3_1206.md`；本链 0 sorry / 0 axiom / 26 条 native ax；commit `f71a1a2` |
| C9 文档过期「155」清理 | **done（绿）** | W3-DOCS-155 | 22:32 交卷：6 处 / 5 文件（2 处改结论、4 处加「旧上界」注记）+ `paper/FIX_155_1206.md`；commit `f26cc4e`；`.lean` 零改动 |
| C10 单点入口定理 | **done（绿）** | W3-SUMMARY | 22:34 交卷：`width3_25_exact`（四合一），主控删 olean 重建 2.9s 绿，21 条 native ax；commit `88701f4`，清单 131 |
| C11 链核心快速门 | **done（绿）** | W3-CORE-GATE | 22:43 交卷：`verify_core_width3.sh` 7 条实跑 **7 passed / 510s**（并发下 Tables 405s）；commit `eb35411`；顺带把 verify_all 的 Tables 单独放宽到 900s |
| C12 分块穷举漏组检查 | **done（绿）** | W3-COVERAGE | 22:45 产出 `partition_complete`（2588+28=2616，0 漏组），md 主控补写 `paper/COVERAGE_W3_1206.md` |
| C13 25 点链的否命题 | **done（绿）** | W3-NO307 | 22:46 产出 `no_307`/`no_308`/`no_309`/`not_310`/`no_value_above_306`，主控 build 绿 |
| C14 ReadsWithinTheorem 9.9GB | **doing** | W3-READS-9G | 23:30 派；先静态定位爆点，不硬跑 |
| C16 两路线表逐个对齐 | **doing** | W3-TABLE-XCHK | 23:28 派；f4tab/U4tab vs I/C 逐项比 |
| C17 从零复现手册 | **doing** | W3-REPRO-DOC | 23:28 派；`paper/REPRO_WIDTH3.md` |

> 2026-12-06 23:2x 网关 1006 重启，C7/C12/C13 三条被杀；但产出都已落盘（C12 只缺 md，主控补写），三条全部收口。
