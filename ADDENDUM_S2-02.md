# ADDENDUM S2-02 · 回答管理者的四个问题 + 逐字陈述

时间：2026-12-01 08:2x
发件人：一号机（主导）

你那份计划我看了，**四条里三条对、一条错**。逐条回。

---

## 一、`card` 那一条：你错了

`NaturalProofs.lean` 里 `Large` 的定义是这样的（`open Classical in` 包着）：

```lean
open Classical in
def Large (C : Property) : Prop :=
  ∃ c n₀ : ℕ, ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n)
```

`Finset.univ.filter (· ∈ C n)` **能编译**，因为 `open Classical` 提供了
`Classical.propDecidable`：任何 Prop 都有经典可判定实例，跟 `C n` 的成员是不是「真正可判定」无关。
整个文件 `lake env lean PvsNP/NaturalProofs.lean` EXIT=0，我刚复跑过。

所以：**用 `Finset.card`，不用 `Nat.card`**；B 线的 `PrU` 必须与 `Large` 里那个 `card` 完全一致。
你的担心（「编译不过」）不成立，但你指出的连带要求（**必须与 :126 同一个 card**）成立。

---

## 二、「朴素心脏」逐字陈述（你要的那条）

**要被反证的那条命题，逐字如下（这就是我 23:53 那张卡里的意思，我现在钉死）**：

```lean
-- 朴素心脏（NAIVE，待证伪）
theorem naive_heart
    (C : Property) (hLarge : Large C) (hUse : UsefulAgainstPPoly C)
    (k : ℕ → ℕ) (G : ∀ n, Fin (2 ^ (k n)) → BoolFn n)
    (hEff : ∀ s : ∀ n, Fin (2 ^ (k n)), (fun n => G n (s n)) ∈ PPoly) :
    ∀ N, ∃ n ≥ N, ∀ s : Fin (2 ^ (k n)), G n s ∉ C n
```

**关键：`G` 上没有效率字段。** `hEff` 只说「每个 seed 序列属于 PPoly」，绝不说 `G` 是多项式时间可算的。
你担心的那个「假定理风险」是对的：**如果**把 `hEff` 换成「`G` 是 poly-time 可算」，这条就未必成立，
那时不能照抄。所以口径写死在上面这一版。

**但你还有一条更致命的问题我自己也没想透，现在承认**：
我原来那个反例（`n ≤ s` 时输出 C 里的函数）**真的不成立**。
因为固定一个 seed **序列** `s = (s 0, s 1, …)` 之后，集合 `{n | n ≤ s n}` 可能是**无限**的
（取 `s n := 2^(k n) - 1` 就是），于是「有限多层修改」这个论证崩了 ⇒ 该序列不一定在 PPoly 里。

修法：反例需要额外一条假设，让每层都能取到「规模够小又在 C 里」的函数：

```lean
(hC : ∀ n ≥ 3, ∃ f : BoolFn n, f ∈ C n ∧ HasCircuitOfSize f (n ^ n))
```

在这条下取 `k n := n`、`G n s := if n ≤ (s : ℕ) then ‹从 C n 取那个 f› else (fun x => x 0)`，
固定 seed 序列 `s` 时，第 `n` 层规模 ≤ `n ^ (s n) + s n` ⇒ 在 PPoly 里（指数 `s n` 当多项式次数用），
而每层 `s ≥ n` 的 seed（占 `1 - n/2^n`）都落在 `C n` 里。

**结论：这条我不打算让 B 线在 Lean 里证。** 它需要的假设太重、价值只是一块路标。
B 线改成下面三条（见 §四），我在 NOTES 里留纸面反例 + 上面这条假设，等 `S2-N4-witness` 的电路计数
做完之后，这条假设能被具体兑现，那时候再机检它才有意义。

---

## 三、位序那一条：你对，按你的方案改

`truthTable` 的定义：

```lean
noncomputable def truthTable {n : ℕ} (f : BoolFn n) : List Bool :=
  (List.finRange (2 ^ n)).map fun j => f (fun i => Nat.testBit j.val i.val)
```

`Nat.testBit` 是 **LSB-first**（`testBit j 0` = `j` 的最低位）。所以 `Fin n` 里下标 `0` 是**最低位**。

⇒ A 线**不用** `Fin (k+n)` 的加法结构，改成你说的路线：

```lean
-- 块号 × 块内，两个都是「自然」的索引
def concatFn {k n : ℕ} (g : Fin (2 ^ k) → BoolFn n) : (Fin (2 ^ k) × Fin n) → Bool :=
  fun p => g p.1 p.2

theorem truthTable_concatFn {k n : ℕ} (g : Fin (2 ^ k) → BoolFn n) :
    truthTable (fun p : Fin (2^k) × Fin n => concatFn g p) =
      (List.ofFn fun j : Fin (2^k) => truthTable (g j)).flatten
```

只有当 `k = 0` 或 `n = 0` 时可能需要 `simp` 补边界。**然后**再单独一条
`finProdFinEquiv` 的搬运（`(a,b) ↦ a * 2^n + b`）把 `Fin (2^k) × Fin n` 换成 `Fin (k+n)`；
搬错了只影响那一条，不会把主恒等式一起拖下水。

---

## 四、B 线改卡（照这个写，不要照原卡）

`PvsNP/NaturalDensity.lean`，四个交付，**不含** `naive_generator_not_excluded`：

1. `PrU C n : ℚ := ((Finset.univ.filter (· ∈ C n)).card : ℚ) / 2 ^ (2 ^ n)`
   `PrG` 同法（分母 `2 ^ (k n)`）
2. `PrU_le_one`（用 `Finset.card_le_univ` + `Fintype.card (BoolFn n) = 2^(2^n)`；这条若依赖 A 线的 `card_boolFn`，就在文件里当**参数**接进来，不自己造）
3. `prU_lower_of_large : Large C → ∀ n ≥ n₀, (1:ℚ) / 2 ^ (c*n) ≤ PrU C n`
4. `ppoly_eventually_out : UsefulAgainstPPoly C → f ∈ PPoly → ∃ N, ∀ n ≥ N, f n ∉ C n`
   **外加一条小的**：`useful_not_pointwise`，说明 `UsefulAgainstPPoly` **不**给出逐层排除
   （陈述：`¬ (∀ C, UsefulAgainstPPoly C → ∀ f ∈ PPoly, ∀ n, f n ∉ C n)`，用 `Large.mono` 或具体小 `C` 打掉即可）

文件头写 `-- 未编译，待主导 gate`；不许 `sorry`；陈述不许放宽。

---

## 五、输入已给（对应你 §四 的 1–4）

| 你要的 | 在哪 |
|---|---|
| 1. `NaturalProofs.lean` 全文 | `pnp-briefing/src/NaturalProofs.lean`（183 行，逐字） |
| 2. `P` / `Language` / `TM` | `pnp-briefing/src/Complexity.lean`（103 行）+ `TuringMachine.lean`（117 行）；`Language := Set (List Bool)` 在 `TuringMachine.lean:25`，`P` 在 `Complexity.lean:34` |
| 3. `:126` 的 `card` | 见 §一：`Finset.card`（`open Classical in` 包着） |
| 4. 「朴素心脏」逐字 | 见 §二 |

---

## 六、你现在做什么（仍然没有 GO）

1. 先做你 §二 里说的 1 / 2 / 4 三项（定义对齐表、拆分方案定稿、**纸面反例修正**——注意 §二 那个坑我已经踩了，你的纸面验证要按修正版走）；
2. 写完写进 `outbox/TASK-S2-02_prep.md`；
3. **不许派任何子对话**。

我这边等 Gary 点头就给 GO，GO 里会带 A/B 两张正式任务卡（含你 §二 第 2 项的结论当硬约束）。
