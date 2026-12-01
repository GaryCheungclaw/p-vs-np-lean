# CARD_S2-N75 —— 把「阶段预算」变成「逐相空间上界」

日期：2026-12-01 15:24
前置：`PvsNP/CertEnumTM.lean`（`bf80280`）§3 的自述卡点第 1 条

---

## 0. 现在的账是半成品（子线自己说的）

`enumPeak` 是**各阶段预算的最大值**，不是从 `run` 导出来的。
仓库现有空间定理只到 `space ≤ 入口 space + 步数` 这一档（单步涨一格），**没有逐相上界**。

后果：`enumPeak_le_certPeak` 这条链虽然成立，但它证的是「**我们希望的**峰值 ≤ `certPeak`」，
不是「机器**真的**只吃这么多空间」。

**这张卡就是补这一刀。**

## 1. 交付

新建 `PvsNP/PhaseSpace.lean`：

### §1 单相空间引理

```lean
/-- 一段不回头（不回退越界）的运行，其空间 ≤ 该段的**输出长度** + 入口空间。 -/
theorem phase_space_le (…) : space (run k cfg) ≤ outputLen + space cfg
```

按仓库现有写法调形；关键是**不写成 `space ≤ 入口 + 步数`**（那是废的，步数比输出大得多）。

### §2 两相拼接

```lean
/-- 求值相 + 枚举相，总空间 = 两者最大值（不是相加）。 -/
theorem twoPhase_space (…) : space (run (k₁ + k₂) cfg) ≤ max (phaseSpace₁) (phaseSpace₂)
```

**这一条是全卡的重点**：现在的 `enumPeak` 用的是 `max`，但没人证过「真的能取 max」。
如果取不了 max（比如第二阶段复用第一阶段的带子后要清场，清场也要空间），
**那 `enumPeak` 就是错的**，必须回报——这个比证出来更重要。

### §3 收口

```lean
/-- 机器实际峰值 ≤ `enumPeak`（把 §1、§2 接到 `CertEnumTM.enumPeak` 上）。 -/
theorem certEnumTB_space_le_enumPeak (q K n) : … ≤ CertEnumTM.enumPeak q K n
```

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/PhaseSpace.lean`。**不改已存在文件**（`CertEnumTM.lean` 一个字不动）
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/PhaseSpace.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 350 行。别整文件回读，只看错误行

## 3. 如果 §2 证不出来

**这是允许的，而且必须立刻回报**，因为那意味着 `enumPeak` 的 `max` 写法没有依据，
下游 `certPeak_le_pow` 那条链就悬空了。**回报要写清：哪一步多花了空间、多花多少。**

## 4. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**§2 的 max 到底成不成立（一句话，这是本卡的核心问题）** + 卡点 + token
