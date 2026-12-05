# 自动补位队列（Gary 2026-12-03 21:06「自动化继续」）

规则：三槽位常驻，任一交卷 → 立刻从下面取下一张卡开跑，不许空位。
每张卡必须：单文件、只 git add 该文件、零 sorry、编译过立刻 commit、报告带一个 `≠` 或具体数值。

## 队列（按优先级）
1. **L15ag** 5 位块的主表轨迹（把 L15ad 的结论搬到 5 位线）
2. **L15ah** `prefixCostW5` 与实测的第二次对账（L15ae 若只差部分，这里收尾）
3. **L15ai** 把 `BlockCeiling` 的进位论证并入论文骨架（PAPER_OUTLINE.md 更新，只改 md）
4. **L15aj** 4 位线 vs 5 位线的圈数-步数对照总表（一张表定死两个数：15 vs 31、305 vs 12）
5. **L15ak** `realtime` 状态机的相位图形式化（把 q 状态画成有限图并证无死锁）
6. **L15al** 任意 w 的进位代价：`k → k+1` 的进位次数 = w 位里尾部 1 的个数（纯算术）
7. **A43** DAG 路线：把 A42 的任意 `f` 语义接到多项式规模定理上（端到端一句）
8. **A44** 自然证明屏障包：把 A34 的结论与 DAG 语义接上（若还能加厚）
9. **P2** 论文正文骨架 → 成稿（英文，只写 md，不动 lean）
10. **L15am** 会话/证明资产归档方案（只写 md，不改 lean 文件）

## 已交卷（不许重复派）
L15h/i/m/n/o/p/q/r/s/t/u/v/w/x/y/z/aa/ab/ac/ad/ae/af/ag/ah/ai/aj/ak、A37–A46、P1/P2/P3/P4/P5

## 第 2 轮（2026-12-03 23:40 派，卡已落地）
- **A47** `SavitchEdgeClose.lean` — 剩下三条单带控制边（popRd→base / depthInc→pushRd / merge*→depthDec）真 δ 闭合
- **A48** `SavitchDagAlign.lean` — 带长非不变量（A46 的 3≠2）⇒ 逐格对齐降级成 PhaseAligned + `cells ≤ cells+n` 界
- **P6** `paper_v1.md` — 按 `AUDIT_paper_v1.md` 致命 6 条改稿（只改 md）

下一批候选（未派）：①-b 剩余若 A47 也过不了 → 改口径写成「相位图 + 三组插相边」；③-1 `AlgOracleEvaluator` 真机化（2.6k–3.8k 行，最大工程）；L15am 归档方案（md）。

## 2026-12-04 00:15 状态（网关重启循环）
- 机器 **23:54 重启**过一次；之后网关 `openclaw` 进程反复重启（日志 47 次启动行，最后一次进程才 3 秒），`sessions_spawn` 全部 10s 超时、子线实际没起来；一次 `exec` 被 SIGKILL。
- 已交且入库：A54 `52fd050`、P8 `f740524`、A55 `98f206f`（la­pBound，51/52 与 79/80 双向紧）、P7 `d52115f`（DIGITS.md 24 条）、P9 手工 `7f6f724`（撤 `421≠160`）。
- **卡已写好但未派**：`CARD_A53c_fixReadsWithin.md`（`PvsNP/ReadsWithinTheorem.lean` 现仓 untracked、5 errors/4 blocks）、`CARD_A56_lapCapstone.md`（k 圈收口三件）。网关稳定后直接派这两张。

> ⚠️ 2026-12-03 23:32 有别的会话把 5 个未入库 `PvsNP/*.lean` 挪进 `quarantine/20261203_2327/`（含已完工的 A46/L15ak）。已核实两者 0 sorry、`lake env lean` EXIT=0，已挪回并入库（`0afa5c6`、`d884508`）。**以后清理未入库文件前先编译一次，别把完工的当垃圾。**

> 🔴🔴 **2026-12-03 23:52 自己犯的错（必看）**：上面那句「`lake env lean` EXIT=0」是**假的**。我当时用 `lake env lean f.lean 2>&1 | head -6; echo EXIT=${PIPESTATUS[0]}`，两个坑同时踩：
> 1. **zsh 里是 `pipestatus` 不是 `PIPESTATUS`** → 变量取空，`EXIT=0` 是假的；
> 2. `| head` 把末尾的 `error:` 裁掉了，只剩开头的 deprecation warning，看着像过。
>
> 结果：A46 `cellDag_gate` 其实留了未解目标、公理表带 `sorryAx`；L15ak 有一处 `decide` 合成失败。两个文件都在 `2f39fbb` 被另一条会话移出仓库（`quarantine/broken_20261203_2350/`），全库恢复可编。
>
> **新铁律：判定编译只看 `grep -c "error:" == 0`（输出先重定向到文件），不许看管道后的 `EXIT`。**
