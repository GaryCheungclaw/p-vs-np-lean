# CARD_S2-N79 —— 第四轮审计：今天最后五个文件

日期：2026-12-01 15:40
性质：审计卡。不写新定理，只查账。探针 `/tmp`，跑完删，**不许在仓库建 `.lean`**。

前置：`AUDIT3_新定理账.md`（方法）。前两轮查出 2 + 5 条装饰前提。

---

## 0. 要查的五个文件（每条都还没被扰动过）

| 文件 | commit | 重点定理 |
|---|---|---|
| `PvsNP/CertEnumTM.lean` | `bf80280` | `enumPeak_le_certPeak`（217）、`evalPolyTM_correct_q`（88）|
| `PvsNP/PhaseSpace.lean` | `ea4b573` | `twoPhase_space_max_fails`（199）、`phase_space_le`（86）|
| `PvsNP/PhaseSpaceFix.lean` | `d0ff580` | `enumPeakAdd_eq_certPeak_succ`（55）、`reuse_invariant_fails_real`（184）|
| `PvsNP/AcceptBridge.lean` | `5be1636` | `acceptsInSpace_iff_run`（130）、`mkTM_accepts_iff_code`（179）|
| `PvsNP/CertVerifyTM.lean` | `ef68254` | `certVerify_spec`（321）、`certVerify_cost`（379）|

## 1. 方法

1. 抄基线到 `/tmp/probe_*.lean` 确认能过
2. 只改**那一条**前提：换 `True` / 换更弱形状
3. 编译失败 ⇒ 承重；通过 ⇒ 装饰 / 可弱化

## 2. 特别要查的四件

### §A `twoPhase_space_max_fails` 的反例是不是「真的」两相

`growTM` 会不会是**空泛**反例（比如第一阶段根本没写东西，或者第二阶段跟第一阶段无因果）？
如果是，这条否证就不够硬，得说清楚——**`enumPeak` 的 `max` 被推翻，全部重量压在它上面。**

### §B `certVerify_cost` 的两条 `↔` 方向

`certVerify_spec` 是**精确 `↔`**。查：反向（`∃ s z S → certVerify w = true`）真的用到了 `codeTail = 尾` 那个比较？
还是说其实任何 `w` 都能通过？

### §C `enumPeakAdd_eq_certPeak_succ` 是不是恒等式（不是不等式蒙混）

行 55 写的是 `=`。核对它两边是不是**逐项相同 + 1**，有没有隐藏的 `max` 残余。

### §D `acceptsInSpace_iff_run` 的 `configCount` 上界

`∃ t ≤ configCount k m s` 这个上界，是不是被**用到**了（比如反向要拿它）？
还是说 `∃ t` 裸着就够（那样 `configCount` 是装饰）。

## 3. 交付

`AUDIT4_最后五个文件.md`（≤120 行）：表 + §A/§B/§C/§D 各一段结论 + 可弱化清单 + 不确定项。

## 4. 硬规则

- 只读仓库；不许 `lake build` / `tools/gate.sh` / 全库
- 中文、大白话、证据精确到 文件:行
- token ≤ 30 万

## 5. 汇报

文件路径 + 装饰品几条 + 可弱化几处 + §A–§D 各一行结论 + token
