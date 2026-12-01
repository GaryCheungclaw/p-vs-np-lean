# CARD_S2-N66 —— 非退化分离：机器命题到底是 Sharp 还是 Asked

日期：2026-12-01 14:50
前置：
- `PvsNP/AlgSharp.lean`（`921d473`）：`AlgebrizingSharp` / `machineStatement` / `StableOnAsked`
- `PvsNP/AlgAW.lean`（`a5d0077`）：`AlgebrizingOnAlgAsked` / `machineStatement_algebrizingOnAlgAsked`
- `PvsNP/AlgSharpCounter.lean`：反例 `botStatement`（**退化**，用非代数 `⊥`）

---

## 0. 要解决的不满

现在「Sharp 与 Asked 互不蕴含」的两条反例都是**退化的**：

- `botStatement`（只认 `⊥`）
- `topEqStatement`（只认恒 `⊤`）

退化反例证明不了「这两个定义在**正经谓词**上也有差别」。
`machineStatement` 是一种正经谓词（「机器接不接受」），而且已经证了它满足 `Asked`。

**问题**：它满足 `Sharp` 吗？如果**不**满足，那就是一条**非退化分离**。

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/AlgMachineSep.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgMachineSep.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 300 行。别整文件回读，只看错误行
7. **时间盒**：200 行还没结论就停手，写清「试过哪几种机器/步数，各自卡在哪」

## 2. 交付形状（优先第一条）

```lean
/-- **非退化分离**：存在一台机器与步数，使「机器接不接受」这个谓词满足 Asked
    但不满足 Sharp。 -/
theorem machineStatement_not_sharp :
    ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
      AlgebrizingOnAlgAsked M t c (machineStatement M t c) ∧
      ¬ AlgebrizingSharp (machineStatement M t c)
```

**做法思路**（可推翻）：`Sharp` 要求「`A` 在立方体点上等于 `f` ⇒ `S A` ⇒ `S (alg f)`」。
挑一台**会问非立方体点**的机器：让 `S A` 靠某个非立方体点上的取值成立，
而 `algOracleBit` 在那个点上答的是别的东西。

⚠️ 这里必须小心：`algOracleBit` 在**非**立方体点上的取值不是任意值，是插值算出来的。
**先在纸上算清楚那个位置到底答什么**，再写 Lean。算不出来就换机器。

## 3. 如果证不出来（**也算成功，但要诚实**）

反过来证：

```lean
/-- 所有机器命题都满足 Sharp（若为真，说明这套分离在正经谓词上消失） -/
theorem machineStatement_algebrizingSharp : AlgebrizingSharp (machineStatement M t c)
```

**证不出来就明说**「两个方向都没拿下，卡在哪一步」，**不许含糊过去**。

## 4. 汇报

行数 + commit + **交的是分离还是「全都满足」还是「都没拿下」** +
定理名/行号/陈述 + `#print axioms` + 若没拿下写明卡点 + token
