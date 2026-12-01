# CARD_S2-N57 —— 第二轮审计：`Large` 与 `UsefulAgainstPPoly` 能不能放宽

日期：2026-12-01 13:21
性质：**审计卡**。不写新定理，只查账。**不许新建仓库内 `.lean`**（探针放 `/tmp`，跑完删）。

前置：
- `projects/frontier/p-vs-np-lean/AUDIT_假设账.md`（第一轮，方法照它来）
- `PvsNP/NaturalFinal.lean`：`Large`、`UsefulAgainstPPoly`、`testFn`、`NaturalAgainstPPoly` 的定义
- `PvsNP/BarrierFinal.lean`（若已存在）或 `PvsNP/BridgeWeak.lean`：最新头条

---

## 0. 为什么还要查

第一轮把 `hdec` 和 `hF` 放宽了，但**自然性质那三件套只查了「构造性」这一件**。
剩下两件从来没被扰动过：

- `Large C`：`C` 在每一层都不小
- `UsefulAgainstPPoly C`：`C` 能区分 `P/poly` 里的某个函数族

这两件如果哪一件能放宽，头条的假设还能再弱一档。如果都不能，也要**机器检查过**才算数。

## 1. 方法（照第一轮）

1. 先抄基线：把目标定理（最新的那条头条，或 `natural_barrier_secure_dag_layer`）
   连同证明抄到 `/tmp/probe_*.lean`，确认不改就能过
2. 对 `hNat` 内部的三件逐件扰动：
   - 把 `Large C` 换成 `True`
   - 把 `UsefulAgainstPPoly C` 换成 `True`
   - 把 `ConstructiveWeak C`（或 `Constructive C`）换成 `True`
3. `lake env lean /tmp/probe_x.lean`，记录结果

**注意**：`hNat` 是一个三元组，不能整体换 `True`（第一轮已经知道它承重）。
这一轮要查的是**三件里哪几件真被用、分别在哪一行被用**。

## 2. 另外两条要查的

### §A `Large` 的量化形状能不能弱化成「存在无穷多个 `n`」

`Large` 现在大概是「`∀ n ≥ n₀, |C n| ≥ 2^(2^n) / 2^(c·n)`」这种全称。
如果改成「存在无穷多个 `n` 满足」，证明还过不过？
**这个改动会改变定理的数学含义**（不是修饰），所以：
- 如果过得去 → 这是一条**实质改进**，记下来，下一步做成新定理
- 如果过不去 → 记下**哪一行**要求了全称

### §B `UsefulAgainstPPoly` 里的那个函数族能不能指定

`UsefulAgainstPPoly C` 大概是「存在 `F ∈ PPoly` 使 `F` 否定了 `C`」。
查清楚：证明里用的是 `F` 的什么性质？只是「`F` 不在 `C` 的每一层」，
还是还要求 `F` 的**具体形状**（比如必须能算）？

## 3. 交付

写 `projects/frontier/p-vs-np-lean/AUDIT2_自然性质三件套.md`（≤120 行）：

| 三件套 | 是否承重 | 在哪一行被用 | 弱化试验结果 |
|---|---|---|---|

外加三节：
- §A 全称 → 无穷多个，行不行（带失败行）
- §B `Useful` 到底要求了什么
- §C 不确定的、做不了的（**如实写，不许编**）

## 4. 硬规则

- 只读仓库；探针 `/tmp`，跑完删
- 不许 `lake build` / `tools/gate.sh` / 全库
- 中文、大白话、证据精确到文件:行
- token ≤ 30 万

## 5. 汇报

文件路径 + 三件套各一行结论 + §A 结论（行/不行）+ token
