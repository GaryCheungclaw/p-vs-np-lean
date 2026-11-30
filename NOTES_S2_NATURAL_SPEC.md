# NOTES_S2_NATURAL_SPEC —— 步骤二第二站（自然证明屏障）命题形状定稿

日期：2026-12-01 早上
基线：`PvsNP/NaturalProofs.lean`（183 行，EXIT=0，`lake env lean` 复跑确认）
规则：不修改已存在的 `.lean`；新东西全是新文件；零 sorry；公理只许 `propext / Classical.choice / Quot.sound`。

---

## 0. 先说结论（三个判断）

1. **不做完整 RR**（要 OWF / PRG / negligible / 安全参数，每一定义都是几千行项目）。做「组合心脏」。
2. **但交接卡 23:53 版写的那个「组合心脏」照抄会撞墙**，而且撞得很难看（详见 §2）。真正的心脏是 **块拼接 + 混合论证**，不是「把 seed 枚举一遍说每个都在 P/poly 所以都不在 C 里」。
3. 因此本轮先打两块**纯组合、可证、不会被证否**的地基：真值表双射层、密度/计数层。

---

## 1. 已有资产（不重做）

| 定义/定理 | 位置 | 说明 |
|---|---|---|
| `BoolFn n := (Fin n → Bool) → Bool` | `NaturalProofs.lean:29` | 布尔函数 |
| `Circuit`（公式树）+ `eval` / `size` | `:66-88` | `size_pos` 已证 |
| `DagCircuit` / `Gate` | `:38-63` | 只有形状，无深度/大小界（本步不用） |
| `HasCircuitOfSize f s` | `:104` | `∃ c, c.size ≤ s ∧ c.eval = f` |
| `BoolSeq := (n) → BoolFn n` | `:110` | |
| `PPoly : Set BoolSeq` | `:113` | `∃ k, ∀ n, HasCircuitOfSize (f n) (n^k + k)` |
| `Property := (n) → Set (BoolFn n)` | `:116` | |
| `truthTable f : List Bool`（长 `2^n`） | `:119` | `List.finRange (2^n)`, 第 `j` 项 = `f (testBit j)` |
| `Constructive C` | `:123` | `∃ L ∈ P, ∀ n f, truthTable f ∈ L ↔ f ∈ C n` |
| `Large C := ∃ c n₀, ∀ n ≥ n₀, 2^(2^n) ≤ card(C n) * 2^(c*n)` | `:126` | |
| `UsefulAgainstPPoly C` | `:129` | `∀ f, (∀ N, ∃ n ≥ N, f n ∈ C n) → f ∉ PPoly` |
| `NaturalAgainstPPoly C` | `:133` | 三者合取 |
| `RazborovRudichStatement PRFsExist` | `:141` | 形式占位，**证明悬空**（`PRFsExist` 是不透明 Prop，无法证） |
| `Large.mono` / `large_univ` / `UsefulAgainstPPoly.anti` / `.not_const` / `not_useful_univ` | `:150-181` | 已证 |

---

## 2. ⚠️ 为什么「朴素心脏」是假命题（本次最重要的发现）

朴素写法（交接卡 23:53 版）：

> 设 C 是 natural（constructive + large + useful），G 是一个「输出族 ⊆ P/poly」的生成器。
> 因为每个 `fun n => G n s` 都在 `PPoly` 里 ⇒ 由 usefulness 每个 seed 都「最终」不在 `C` 里
> ⇒ `Pr_s[G n s ∈ C n] = 0` ⇒ 与 largeness 的 `2^{-cn}` 冲突 ⇒ C 是区分器。

**倒数第二步是错的。** usefulness 给的是「逐 sequence 最终（cofinally 之后）不在 C」，
门槛 `N(s)` **依赖于 seed s**。种子有 `2^{k n}` 个，`sup_s N(s)` 可能远超 `n`。
机器可检验的反例形状（B 线要落成定理 `naive_generator_not_excluded`）：

- 取 `C n := {f | f 的电路规模 > n^k}`（large + useful 都成立，见 §5 的非空性义务）；
- 取 seed 空间 `s ∈ {0,…,2^{k n}-1}`，令 `G n s` 在 `n ≤ s` 时随便取一个 `∈ C n` 的函数，
  在 `n > s` 时取 `fun x => x 0`；
- 则对每个固定 `s`，`fun n => G n s` 与常值族只差有限多层 ⇒ `∈ PPoly` ✓；
- 但 `Pr_s[G n s ∈ C n] = Pr[s ≥ n] = 1`（只要 `2^{k n} ≫ n`）⇒ **反例成立**。

⇒ 结论：**不要派「threshold 路线」的子线**，会白烧钱或逼出假定理。
任何走到「Pr 必须为 0」的证明都必须先固定一个**不依赖 seed 的门槛**，而那只在下面这条路上有。

---

## 3. 正确的形状（RR 1997 的真实心脏）

### 3.1 骨架（大白话）

1. PRG `G : {0,1}^n → {0,1}^{2n}`，poly 时间可算（于是 `F ∈ P/poly`，见 3）。
2. 定义 `F(x, i) := G(x)_i`（`x ∈ {0,1}^n`, `i ∈ [2n]`）⇒ `F` 是 **`m = n + ⌈log 2n⌉` 位输入**的函数，
   真值表长 `2^m = 2n · 2^n`，**正好是「所有 seed 的输出首尾相接」**。
3. `F ∈ P/poly`（`m ≈ n`，poly(n) 时间 ⇒ poly(m) 规模电路）⇒ 由 usefulness，`F` 的真值表**最终不在 `C` 里**（这一次门槛只依赖 `F`，**只有一个**，不是 `2^{k n}` 个）。
4. 若 `G` 的输出「像均匀」：每个块 `G(x)` 与均匀 `2n` 位不可区分（对 `2^{O(n)}` 时间/规模对手），
   则由**混合论证**，整串（= `F` 的真值表）与均匀不可区分；
   即 `Pr[F 真值表 ∈ C]` 只比 `Pr[均匀 ∈ C]` 小一点点。
5. largeness：`Pr[均匀 ∈ C] ≥ 2^{-c m}`。于是 `Pr[...] ≥ 2^{-c m} - ε > 0`，与第 3 步矛盾。
6. 反过来把矛盾量化：**某个单块测试以优势 ≥ `2^{-c m}/2^n` = `2^{-O(n)}`** 区分 `G` 与均匀
   ⇒ 对块长 `2n` 而言是**非可忽略**优势 ⇒ `G` 不是（对 `2^{O(n)}` 对手安全的）PRG。

**关键点有一个，别忘了**：`C` 的构造性判定器在真值表上跑 `poly(2^m) = 2^{O(n)}` 步 ——
这正好是「指数强度对手」的界。**这就是 RR 为什么只挡住 2^{O(n)} 安全的 PRG。**
如果照朴素写法用「poly(n) 对手」，构造性判定器根本跑不动，整个证明不成立。

### 3.2 需要形式化的四层（依赖顺序）

| 层 | 文件 | 内容 | 依赖 |
|---|---|---|---|
| L1 双射层 | `PvsNP/NaturalTruthTable.lean` | `truthTable` 是单射；`Fintype.card (BoolFn n) = 2^(2^n)`；**块拼接** `concatFn : (Fin (2^k) → BoolFn n) → BoolFn (k+n)` 与主恒等式 `truthTable (concatFn g) = (blocks in order).flatten` | 无 |
| L2 计数层 | `PvsNP/NaturalDensity.lean` | `PrU C n := (card (C n) : ℚ) / 2^(2^n)`；`PrG`；`Large ⇒ 1/2^(c n) ≤ PrU`；`PrU ≤ 1`；`Useful + PPoly ⇒ ∃ N, ∀ n ≥ N, f n ∉ C n`（这条是真定理，但**单独不够**，见 §2）；另有 `naive_generator_not_excluded` 反例 | 无 |
| L3 混合层 | `PvsNP/NaturalHybrid.lean` | 「若整串测试区分全均匀 vs 全来自 G，则存在一个单块测试优势 ≥ 1/2^块数」；用计数/平均（`Finset` 求和）而不是概率测度 | L1 |
| L4 组装层 | `PvsNP/NaturalHeart.lean` | PRG 结构（含时间复杂度字段，用抽象 `Prop` 或 `PolyTimeDecides` 都行，**必须能填**）；`natural_barrier`：natural ⇒ 无 `2^{O(n)}`-安全 PRG；再把结论接回 `NaturalProofs.RazborovRudichStatement` 的口径说明 | L1 L2 L3 |

---

## 4. 本轮（今天）派什么

最多 2 条并行（token 纪律）。两条**互不依赖**，各自可独立 gate：

### 线 A：`S2-N1-truth-table` → `PvsNP/NaturalTruthTable.lean`

交付：
```
truthTable_length        (truthTable f).length = 2^n
truthTable_injective     Function.Injective (truthTable (n := n))
card_boolFn              Fintype.card (BoolFn n) = 2^(2^n)
truthTable_bijective     与 {tt // tt.length = 2^n} 的双射（用 Fintype.equivOfCardEq 或 card 论证）
-- 块拼接（L3 的地基）
concatFn                 (g : Fin (2^k) → BoolFn n) : BoolFn (k + n)
concatFn_apply           逐点公式（要写清 bit 拆分：前 k 位选块、后 n 位喂块）
truthTable_concatFn      truthTable (concatFn g) = (List.ofFn fun j => truthTable (g j)).flatten
```
验收：单文件 gate EXIT=0；`#print axioms` 只三种；文件末尾自带一个小例核对（`k=1, n=2`，手工列出 8 位表）。

### 线 B：`S2-N2-density` → `PvsNP/NaturalDensity.lean`

交付：
```
PrU PrG                  (ℚ 值，避免测度)
PrU_le_one
prU_lower_of_large       Large C ⇒ ∀ n ≥ n₀, 1 / 2^(c*n) ≤ PrU C n
ppoly_eventually_out     UsefulAgainstPPoly C → f ∈ PPoly → ∃ N, ∀ n ≥ N, f n ∉ C n
naive_generator_not_excluded   §2 的反例（把「朴素心脏」机检证明为假命题）
```
注意：`naive_generator_not_excluded` 里需要一个**具体的** large+useful 的 `C`。
如果 §5 的电路计数还没做，就先在文件里把它写成**带假设的形式**（`hC : Large C` `hU : UsefulAgainstPPoly C` 作参数，反例只用「C 在每个 n 非空 / 有 hard 函数」这种弱条件），
不要偷偷假设不成立的东西；若必须用具体 `C`，改为依赖 L3 之后的 `S2-N4-witness`。

---

## 5. 非空性义务（不做就是空定理，本项目已经抓过 12 个）

`Large ∧ Useful` 必须给出**具体模型**，否则整条线是空的：

```
circuitSizeProperty : Property := fun n => {f | ¬ HasCircuitOfSize f (2^(n/2))}
```
- **Large**：数小电路。公式树规模 `≤ s` 的个数 `≤ (5(n+s))^s`，
  取 `s = 2^{n/2}` ⇒ `log₂ ≤ 2^{n/2}(n/2 + log 5) ≪ 2^n`，给出任意 `c`（大 `n`）。
- **Useful**：`f ∈ PPoly` ⇒ `size ≤ n^k + k`；而 `f n ∈ C n` ⇒ `size > 2^{n/2}`；大 `n` 冲突。

造价估 400–700 行（主要是「电路个数 ≤ ...」的有限计数 + `Fintype` 实例）。
**排在本轮之后**（`S2-N4-witness`），但**必须在 L4 之前做完**，否则 L4 的定理没有模型。

---

## 6. 明确不做（写清楚，免得子线自己发挥）

1. 不定义 OWF / PRF / negligible / 安全参数。
2. 不碰 `DagCircuit` 的深度、不碰 `P/poly` 之外的下界。
3. 不改 `NaturalProofs.lean` 任何一行；`RazborovRudichStatement` 保持原样（不透明 `PRFsExist` 就让它不透明）。
4. 不做「代数化 / 相对化」两栏（相对化那栏步骤一已经闭合了）。
5. 对外口径不变：绝不说证明了 P ≠ NP；本步产出的是「自然证明屏障的组合心脏」形式化。

---

## 7. 预算与闸门

| 线 | label | 预计 token | 预计行数 |
|---|---|---|---|
| A | `S2-N1-truth-table` | 0.5–0.8M | 250–400 |
| B | `S2-N2-density` | 0.4–0.7M | 200–300 |

合计本轮 **≤ 1.5M**。派单前 `subagents list` 看 active；同 label 只许一条；每 3–4 条引理必须 commit。
`spawn` 超时先等 90s 查文件再决定重派。
