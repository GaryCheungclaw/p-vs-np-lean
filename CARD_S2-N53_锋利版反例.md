# CARD_S2-N53 —— 锋利版到底比软版弱多少：能不能造出反例

日期：2026-12-01 13:12
前置：
- `PvsNP/AlgSharp.lean`（`921d473`）：`ExtendsOnCube` / `AlgebrizingSharp` / `HasExtensionWitness` / `StableOnAsked` / `algebrizing_of_sharp_of_witness`
- `PvsNP/AlgStatement.lean`（`dd9fb27`）：软版 `Algebrizing`

---

## 0. 问题

已经知道：

- 软版 ⟹ 锋利版（`algebrizing_implies_algebrizingSharp`）
- 锋利版 ⟹ 软版 **不成立**，除非加上 `HasExtensionWitness`

**但「不成立」目前只是注释里的一句话，没有机器检查的证据。**

这张卡要把它变成二选一的硬结果：

- **结果 A**：构造出具体的 `S`，使 `AlgebrizingSharp S ∧ ¬ Algebrizing S`（在 Lean 里证出来）
- **结果 B**：如果 A 做不到，就证出**等价关系**（比如锋利版 + 某条弱得多的前提 ⟺ 软版），并说明为什么 A 不可能

**两种结果都算成功。** 唯一不算成功的是：写了一堆注释、没有定理。

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgSharpCounter.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 300 行。**别整文件回读，只看错误行。**
5. **时间盒**：如果做到 200 行还在找构造，停下来把「卡在哪、试过哪几个 `S`、为什么都不行」写清楚回报。这本身是有价值的结论。

## 2. 思路提示（不是命令，可以推翻）

**关键约束**：锋利版的结论永远是关于某个 `algOracleBit p nbits m f` 的。
所以：

- 若 `S` 在**所有**代数 oracle 上为真，那么软版几乎自动成立（`S A → S (alg f)` 直接得到）
- 想打破软版，必须让某个代数 oracle 上是**假**的
- 但那样锋利版就要求：只要 `A'` 是 `f` 的扩展且 `S A'` 成立，就得出 `S (alg f)` 成立 —— 所以必须让「扩展 `f` 且 `S` 为真的 `A'`」**不存在**

于是构造的骨架是：**挑一个 `f`，让所有在立方体点上等于 `f` 的 oracle 都不满足 `S`，同时让 `S` 在某个非扩展 oracle 上为真。**

候选：让 `S` 只依赖 oracle 在**非立方体点**上的取值（比如「在某个固定串 `w₀` 上返回 true」，
而 `w₀` 不是任何 `encQuery … (cubePt x) 0` 的形状）。

⚠️ 这里有个坑要想清楚：`S A'` 里的 `A'` 是**任意** oracle，不一定是代数 oracle。
你要保证「存在一个非代数、但在立方体点上等于 `f` 的 `A'`，且 `S A'` 不成立」。
**这一点如果不成立，构造就崩。先在纸上推一遍再写 Lean。**

## 3. 交付

```lean
-- 结果 A 的形状（推荐先试这个）
theorem sharp_not_imply_weak :
    ∃ S : OracleStatement, AlgebrizingSharp S ∧ ¬ Algebrizing S
```

或者结果 B 的形状（自己定，但必须是 `↔` 或 `→` 的真定理）。

**外加一节注释**：说明你证的这条在数学上意味着什么（一句话），
以及它是否说明「锋利版仍不是 AW 的真正定义」。**不许夸大。**

## 4. 明确不做

1. 不改任何已存在文件
2. 不碰自然证明 / 桥 / 求和机
3. 不许把「注释里说它不成立」当作交付

## 5. 汇报

行数 + commit + **是结果 A 还是结果 B** + 定理名/行号 + 陈述抄一遍 +
`#print axioms` 全量 + （若失败）试过的 `S` 各一个跟头栽在哪 + token
