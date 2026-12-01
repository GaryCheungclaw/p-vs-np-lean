# CARD_S2-N76 —— 修账：`max` 被否了，改用「加法记账」或补「复用不变式」

日期：2026-12-01 15:26
前置：`PvsNP/PhaseSpace.lean`（`ea4b573`）—— **`twoPhase_space_max_fails` 把 `max` 证伪了**

---

## 0. 事实（先接受，别绕）

`Cfg.space = left.len + 1 + right.len` 沿运行**单调不降**，写空白不可回收。
反例机 `growTM`：两段各延长 1 格，`max` 说 2，实际 3。

所以 `CertEnumTM.enumPeak` 里的 `max` 写法**没有依据**。两条路，二选一或都做。

## 1. 路线 A（稳，优先）：改加法记账

```lean
/-- 保守但**有依据**的峰值：两段空间相加。 -/
def enumPeakAdd (q : Polynomial ℕ) (K n : ℕ) : ℕ := enumPeakCounterPart + enumPeakWorkPart

theorem enumPeakAdd_bound : ∃ D, ∀ n, enumPeakAdd q K n ≤ n^D + D
```

要点：加法版最多把次数抬高 1（`n^D → n^(D+1)`），**仍然是指数外的多项式**，
所以 `certPeak_le_pow` 那条链照样能接，只是常数变差。**这是无损的退路。**

还要交：
```lean
/-- 机器峰值 ≤ 加法峰值（这条**能**从 `run` 导出，因为 `Cfg.space` 单调）。 -/
theorem space_le_enumPeakAdd (… ) : … ≤ enumPeakAdd q K n
```

## 2. 路线 B（好，但可能做不完）：复用不变式

```lean
/-- 第二阶段全程不越出第一阶段出口的 extent。 -/
theorem reuse_invariant (…) :
    ∀ t ≤ k₂, (run t (run k₁ cfg)).space ≤ (run k₁ cfg).space
```

**只有对真实的两相机结构才可能成立**。做不出来就明说「这台机器的相位结构不具备该性质」，
并给出**为什么**（哪一步会越界）。**不许拿 `growTM` 那种玩具凑。**

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/PhaseSpaceFix.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/PhaseSpaceFix.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 300 行。别整文件回读，只看错误行

## 4. 明确要求

**路线 A 必须做完**（除非连 A 都做不到，那说明 `Cfg.space` 单调性都没证）。
路线 B 做不完就写清原因。

## 5. 汇报

行数 + commit + A 做没做完 + B 做没做完 + 定理名/行号/陈述 + `#print axioms` +
**加法版的 `D` 比原来大多少（一句话）** + 卡点 + token
