# CARD_S2-N69 —— 第三轮审计：今天新出的六条，前提到底有没有用

日期：2026-12-01 15:05
性质：**审计卡**。不写新定理，只查账。探针一律 `/tmp`，跑完删，**不许在仓库建 `.lean`**。

前置：`AUDIT_假设账.md`（第一轮方法）、`AUDIT2_自然性质三件套.md`（第二轮）

---

## 0. 为什么还要查

今天下午新出的六条，**一条都还没被扰动过**：

| 定理 | 文件 |
|---|---|
| `machineStatement_not_sharp` | `AlgMachineSep.lean:119` |
| `machineStatement_not_sharp_nonvacuous` | `AlgMachineSep2.lean:175` |
| `exists_collapse_of_sliceGap` | `RelativizationBarrier.lean:182` |
| `oracleNP_eq_oracleP_of_sliceGap` | `RelativizationBarrier.lean:163` |
| `natural_barrier_both` | `BarrierBoth.lean:80` |
| `asked_strictly_weaker_than_algebrizing` | `AlgAskedVsSoft.lean:76` |

前两轮查出过 **2 条纯装饰前提 + 4 处可弱化**，说明这不是形式主义。

## 1. 方法（照前两轮）

1. 先把「定理签名 + 证明体」原样抄到 `/tmp/probe_*.lean`，**确认基线能过**
2. 只改**那一条**前提：换成 `True`（或换成更弱的形状）
3. `lake env lean /tmp/probe_x.lean`，编译失败 ⇒ 承重；通过 ⇒ 装饰 / 可弱化
4. 每条都要跑基线，确认差异只来自那一条

⚠️ 已知坑（第一轮踩过）：这些文件都设了 `linter.unusedVariables false`，
**「通过但有 unused 警告」这条路是死的**，只能靠「换 `True` 能不能过」判。

## 2. 特别要查的三件

### §A 两条「分离」定理的前提

`machineStatement_not_sharp_nonvacuous` 里有三个合取项。逐个扰动：
`Asked` 那一项换成 `True`、`∃ f` 那一项换成 `True` 会怎样？
**如果 `∃ f` 那项能换成 `True` 还过，说明「前提真成立」是装饰，整个卖点就没了。**

### §B `SliceGapFor` 是不是被用满

`exists_collapse_of_sliceGap` 只吃 `SliceGapFor` 一个前提。
查清楚：证明体里它是被**全档 `∀ j q`** 用，还是只用了一部分？
（这决定能不能把前提弱化成「只要某几档」。）

### §C `asked_strictly_weaker_than_algebrizing` 的两半

它是「软版 ⇒ Asked」+「反例」的合取。
**反例那一半能不能单独拿出来**？如果不能（比如必须一起才成立），说明陈述写得不自然，记下来。

## 3. 交付

`projects/frontier/p-vs-np-lean/AUDIT3_新定理账.md`（≤120 行）：

| 定理 | 前提 | 类型 | 证据（探针行/错在哪） |
|---|---|---|---|

外加：
- §A / §B / §C 各一段结论
- **可弱化清单**（直接能用的改进项）
- **不确定的**（如实标，不许编）

## 4. 硬规则

- 只读仓库；探针 `/tmp`，跑完删
- 不许 `lake build` / `tools/gate.sh` / 全库
- 中文、大白话、证据精确到 文件:行
- token ≤ 30 万

## 5. 汇报

文件路径 + 装饰品几条 + 可弱化几处 + §A/§B/§C 各一行结论 + token
