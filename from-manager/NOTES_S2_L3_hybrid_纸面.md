# NOTES · S2-N3-hybrid-paper（L3 混合论证纸面规格）

时间：2026-12-01 08:2x
性质：**纯纸面**。本文件不含任何 `.lean` 产物，未改动 `pnp-briefing/` 任何既有文件，**未编译任何东西**。
唯一签名权威：`pnp-briefing/src/NaturalProofs.lean`（183 行）；`src/` 里没有的一律写 `‹待确认›`。
本文件不声称证明 P ≠ NP，也不含任何「编译通过 / 已验证」字样。

### 记号约定（非独立小节）

为避免歧义，本文件一律用 **(k, n) 通用式**：

- `k` = 块号位数，`n` = 块内位数，`m = k + n`（拼接后的输入长度）。
- 块数 = `2^k`，块大小 = `2^n`，真值表长 `2^m = 2^k · 2^n`。
- 卡中的 `n` 指 RR 实例的 seed 长度（= 通用式的 `k`）；卡里「块数 `2^n`」在实例下是对的。
- **§4 例外**：§4 的 `n` 是 `BoolFn` 的维度，与 §3 的通用 `(k, n)` 无关（§4 开头另有声明）。

---

## §1 定义对齐表

对照方式：每条给出「卡/卡系文档里的转述」→「`src/NaturalProofs.lean` 逐字原文（行号）」→「差异」→「是否影响 L3 的证明」。
只列有差异或转述不完整的条目；完全一致的列在表末。

| # | 项 | 卡里转述 | 原文逐字（行号） | 差异 | 影响 L3 |
|---|---|---|---|---|---|
| 1 | `BoolFn` | 「`BoolFn n`，n 位布尔函数」 | `abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool`（:26） | 是 `abbrev`，不是 `def`，也没有附带 `Fintype`/`DecidableEq`/`Inhabited` 实例 | **不会**：`abbrev` 可定义展开。但 `Finset.univ.filter (· ∈ C n)` 需要 `Fintype (BoolFn n)`，只能由展开后的 `Fintype ((Fin n → Bool) → Bool)` 提供 —— 该实例名 ‹待确认›，属 B 线核项，不属 L3 |
| 2 | `Circuit` | 「电路」 | `inductive Circuit (n : ℕ)` + `\| var (i : Fin n) \| const (b : Bool) \| not (c : Circuit n) \| and (c d : Circuit n) \| or (c d : Circuit n)`（:57–62）；注释 :55–56「De Morgan **formulas** (trees). Size overcounts shared subcircuits vs DAGs.」；另有独立结构 `structure DagCircuit (n : ℕ)`，字段 `gates : List (Σ g : ℕ, Gate n g)`（:50–52） | `Circuit` 是**公式/树**，不是 DAG；DAG 另有 `DagCircuit`，且 `HasCircuitOfSize` 用的是 `Circuit`（树） | **不会**（L3 只把 `HasCircuitOfSize` 当黑箱命题用），但**会影响 §4 的规模账口吻**：`c.size` 是树节点数，规模界只能当上界用 |
| 3 | `Circuit.eval` | 「`eval`」 | `def eval {n : ℕ} : Circuit n → BoolFn n`（:65，在 `namespace Circuit` 内，全名 `Circuit.eval`） | 是 equation-compiler 形式 `def eval : Circuit n → BoolFn n`（`BoolFn n` 是**返回类型**，不是参数类型）；名字带命名空间 | **不会**：调用点写 `c.eval x` 与卡一致。但 `HasCircuitOfSize` 里 `c.eval = f`（:100）比较的是 `BoolFn n` 级别的**函数相等**（`funext` 级别），不是逐点命题 —— 这条在 §4 合成时必须原样抄 |
| 4 | `Circuit.size` | 「`size`（门数）」 | `def size {n : ℕ} : Circuit n → ℕ`；`var _ => 1`、`const _ => 1`、`not c => c.size + 1`、`and c d => c.size + d.size + 1`、`or c d => c.size + d.size + 1`（:71–76） | **`var` 与 `const` 的 size 都是 1，不是 0**；`and`/`or` 双分支相加 | **会（§4 直接受害）**：`src` :141–144 `const_false_has_circuit` 就是「常值 `false` 的电路规模 = 1」。所以 §4.2 里「`n > s n` 时常值函数规模」必须写 **1**，不是 0；`fun x => x 0` 是 `var 0`，规模也是 1 |
| 5 | `BoolSeq` | 「`BoolSeq`（函数族）」 | `abbrev BoolSeq := (n : ℕ) → BoolFn n`（:103） | 无参数；是 `abbrev`。`PPoly : Set BoolSeq`（:106），不是 `Set (ℕ → BoolFn ·)` | **不会**（定义等价） |
| 6 | `PPoly` | 「`PPoly`（多项式规模电路族）」 | `def PPoly : Set BoolSeq := {f \| ∃ k : ℕ, ∀ n, HasCircuitOfSize (f n) (n ^ k + k)}`（:106） | 界是 **`n ^ k + k`**（自带 `+ k` 加数），**不是** `n ^ k`，也不是「∃ 多项式 p」；量词顺序是 **`∃ k` 在外、`∀ n` 在内** | **会**：§4 的目标式必须写成 `∃ K, ∀ n, HasCircuitOfSize (G n (s n)) (n ^ K + K)`。少写 `+ K` 或把 `∀ n` 提到 `∃ K` 外面，`PPoly` 的展开就对不上 |
| 7 | `Property` | 「`C n ⊆ {f : {0,1}ⁿ → {0,1}}`」 | `abbrev Property := (n : ℕ) → Set (BoolFn n)`（:109） | `C n` 是 `Set`，**不是 `Finset`**；`Large` 里的计数靠 `Finset.univ.filter (· ∈ C n)` 现造 `Finset` | **会**：§3 的一切计数分母只能是 `Fintype.card (BoolFn m) = 2 ^ (2 ^ m)`，分子只能是 `filter` 出来的 `Finset.card`；不许把 `C n` 当 `Finset` 直接 `card` |
| 8 | `truthTable` | 「`truthTable f : List Bool`，长度 `2ⁿ`，字典序枚举输入」 | `noncomputable def truthTable {n : ℕ} (f : BoolFn n) : List Bool := (List.finRange (2 ^ n)).map fun j => f (fun i => Nat.testBit j.val i.val)`（:112–113） | (a) `noncomputable`；(b) 是 `List.finRange (2 ^ n)` 的 `map`，即**按数值 `j` 升序**枚举（不是 `List.ofFn`）；(c) 输入位 `i` 取 `Nat.testBit j i`（**LSB-first**：`i = 0` 是最低位）；(d) :111 的注释「lexicographic order on inputs」与 (c) 不等价 —— 数值升序 ≠ 按 `(x₀, x₁, …)` 的字典序 | **会**：§2 整条推导只依赖 (b)(c)。若谁按 (d) 的注释去索引，§2 会全错 |
| 9 | `Constructive` | 「成员性在真值表长度 `2ⁿ` 上多项式时间可判」 | `def Constructive (C : Property) : Prop := ∃ L ∈ P, ∀ n (f : BoolFn n), truthTable f ∈ L ↔ f ∈ C n`（:116–117） | (a) `L : Language = Set (List Bool)`（`TuringMachine.lean:25`），`P : Set Language`（`Complexity.lean:34`），故 `L` 吃的是**真值表串**；「poly」是对 `|truthTable f| = 2 ^ n` 的多项式；(b) 是 **`↔`（精确判定）**，不是近似判定；(c) `P` 另要求 Q、Γ 都 `Fintype`（`Complexity.lean:35–37`） | **会**：§3 的对手时间界正是 `poly(2 ^ m)`，不是 `poly(m)`；§3 里「`T` 接受 ⟺ 在 `C m` 里」靠 (b) 的 `↔` 双向 |
| 10 | `Large` | 「`\|C n\| ≥ 2^{-c n} · 2^{2ⁿ}`」 | `open Classical in`（:119）`def Large (C : Property) : Prop := ∃ c n₀ : ℕ, ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n)`（:121–122） | (a) 是**整数乘法式不等式**，不是除法式；(b) `c n₀ : ℕ` —— **`c` 是自然数**，`2 ^ (c * n)` 的指数是 ℕ 乘法；(c) 整个 `def` 被 `open Classical in` 包着，`filter` 的判定实例来自 `Classical.propDecidable`；(d) 是 `Finset.card`，不是 `Nat.card` | **会**：§3 要从它反解 `card ≥ 2^{2^m} · 2^{-c m}`（必须在 ℤ/ℚ 里做，Lean 式子里没有除法，反解要显式给方向）；`c : ℕ` 决定 `δ = 2^{-c m}` 里 `c ≥ 1` 只能是正整数 |
| 11 | `UsefulAgainstPPoly` | 「每个 `f` 若 `f n ∈ C n` 对无穷多 `n` 成立，则 `f ∉ P/poly`」 | `def UsefulAgainstPPoly (C : Property) : Prop := ∀ f : BoolSeq, (∀ N, ∃ n ≥ N, f n ∈ C n) → f ∉ PPoly`（:125–126） | 量词顺序是 **`∀ f` 最外**，且「无穷多次」写成 **`∀ N, ∃ n ≥ N`**，不是 `∃ N, ∀ n ≥ N`；结论是 `f ∉ PPoly`（`Prop` 否定，非 `¬` 构造性否定以外的东西） | **会**：§3 要用的逆否形是「`f ∈ PPoly ⇒ 只有有限多个 n 使 f n ∈ C n`」，它只能从 `∀N∃n≥N` 这个**弱**形式得到。若谁把转述写成「`∃ N, ∀ n ≥ N`」，那是强得多的命题，不可互换 |

**以下 2 条一致**：

- `HasCircuitOfSize`（:99–100）`∃ c : Circuit n, c.size ≤ s ∧ c.eval = f` —— 与转述逐字一致（注意是 `≤ s`，不是 `= s`）。
- `NaturalAgainstPPoly`（:129–130）`Constructive C ∧ Large C ∧ UsefulAgainstPPoly C` —— 连合取顺序都一致。

合计：**11 条有差异/不完整 + 2 条一致 = 13 条**（卡里称「九条」，实际点名 13 个标识符）。

---

## §2 `Fin (2^k) × Fin n ↔ Fin (k+n)` 拆分定稿

> 目标恒等式（A 线主式）：`g : Fin (2^k) → BoolFn n` 是「块族」，要把 `truthTable` 的「按整串数值升序」与 `List.ofFn` 的「按块号升序再 flatten」对上。

### 0. 先把类型修对（卡里那条 `concatFn` 有硬类型错）

`ADDENDUM_S2-02.md` §三 写的是

```
def concatFn {k n : ℕ} (g : Fin (2 ^ k) → BoolFn n) : (Fin (2 ^ k) × Fin n) → Bool
  := fun p => g p.1 p.2
```

**类型对不上**：`g p.1 : BoolFn n = (Fin n → Bool) → Bool`，所以 `g p.1 p.2` 要求 `p.2 : Fin n → Bool`；而声明里 `p.2 : Fin n`。同时 `(Fin (2^k) × Fin n) → Bool` 也不是 `BoolFn (k+n)`（后者输入类型是 `Fin (k+n) → Bool`，`|Fin (2^k) × Fin n| = 2^k · n ≠ k + n`，例 `k=1, n=2` 时 `4 ≠ 3`）。

修法：`concatFn` 的第二分量取成 **位串**，即

```
concatFn {k n} (g : Fin (2^k) → BoolFn n) : (Fin (2^k) × (Fin n → Bool)) → Bool
  := fun p => g p.1 p.2
```

并且它要当成 `BoolFn (k+n)` 用，必须补一条**保位序**的搬运 `φ : (Fin (2^k) × (Fin n → Bool)) → (Fin (k+n) → Bool)`，其中 `φ (a, x) ⟨t⟩ = if t < n then x ⟨t⟩ else testBit (a : ℕ) (t − n)`。**这条 `φ` 的位序必须是这个方向**，否则 §2 的全部结论不成立。

### 1. 拆法甲：直接对 `Fin (k+n)` 的 `j` 做 `j.val.testBit`，块号取高位、块内取低位

定义（与其说是 `concatFn`，不如说直接钉死 `F`）：

```
F v := g ⟨Σ_{t<k} (if v ⟨n + t⟩ then 1 else 0) * 2^t⟩  (fun s : Fin n => v ⟨s⟩)
```

即：块号 = 输入的高 `k` 位（坐标 `n, n+1, …, n+k−1`），块内 = 输入的低 `n` 位（坐标 `0, …, n−1`）。这跟 `truthTable` 的 `testBit j i` 完全同向（`i` 位对应变量 `i`）。

推项序（逐位跟踪，`j` 从 `0` 升到 `2^m − 1`）：

1. 第 `j` 项 = `F (fun i => testBit j i)`。
2. 由 `n ≤ m`：`testBit j ⟨s⟩ = testBit (j mod 2^n) ⟨s⟩`（`s < n`，低位不受高位影响）。
3. 块号 = `Σ_{t<k} testBit j (n+t) · 2^t = j / 2^n`（把 `j` 写成二进制，右移 `n` 位）。
4. 所以第 `j` 项 = `g (j / 2^n) (fun s => testBit (j mod 2^n) s)` = `truthTable (g (j / 2^n)) [j mod 2^n]`。
5. `j` 按 `0,1,2,…` 升序跑时，`j mod 2^n` 走完 `0..2^n−1` 后 `j / 2^n` 才加一 ⇒ **块号是外层循环、块内是内层循环**。
6. 而 `List.ofFn (fun a : Fin (2^k) => truthTable (g a))` 的枚举顺序是 `a = 0,1,…,2^k−1`（`Fintype (Fin N)` 的 `elems` 升序），`flatten` 把每块按下标 `0..2^n−1` 接上。

⇒ **第 5 步与第 6 步是同一种顺序（块号升序、块内升序）**，两侧逐项相等，**直接得**

```
truthTable F = (List.ofFn fun a : Fin (2^k) => truthTable (g a)).flatten
```

**不需要任何 `reverse`。**

### 2. 拆法乙：`concatFn g p := g p.1 p.2`，再单独一条 `finProdFinEquiv`（`(a,b) ↦ a * 2^n + b`）搬运

推项序：

1. `Fin (2^m) ≃ Fin (2^k) × Fin (2^n)`，取逆映射 `j ↦ (j / 2^n, j mod 2^n)` —— 这只有在该等价的方向确实是 `(a,b) ↦ a * 2^n + b` 时才成立。
2. 第二分量 `b : Fin (2^n)` 还要再经 `b ↦ (fun s => testBit b s)` 变成位串，才能喂 `g`。
3. 若第 1 步方向正确：得到与拆法甲**完全相同**的项序（块号外层、块内内层）⇒ 也得 `flatten`，**不用 `reverse`**。
4. 若 Mathlib 的 `finProdFinEquiv` 实际方向是 `(a,b) ↦ b * 2^k + a`（即**转置向**），那么 `List.ofFn` 在 `Fin (2^k) × Fin (2^n)` 上的枚举仍是**字典序**（`a` 外层），配上去的值却是 `b * 2^k + a`，与真值表的数值升序**互为转置**：列表变成 `[块0的第0块、块1的第0块、…]`，这是**转置，不是逆序**。
   ⇒ 这时补一个 `reverse` **修不好**，必须改走 `finProdFinEquiv.trans (Equiv.prodComm _ _)`，或干脆不用它、手写 `⟨a * 2^n + b, _⟩`。

> 该等价的实际方向：`‹待确认›`（本机无 Mathlib 源码可查，未编译任何东西）。但**这不影响结论** —— 见下。

### 3. 结论

- **拆法甲直接得 `flatten`**：因为 `truthTable` 用 `List.finRange (2^m)` 的**数值升序**，而二进制数值升序的语义就是「高位慢、低位快」= 块号外层、块内内层，与 `List.ofFn` 的 `Fin (2^k)` 升序 + `flatten` 的内层升序**天然同向**。这不是巧合，是 `testBit` 的 LSB-first 与 `List.finRange` 的升序共同决定的。
- **拆法乙要看方向**：与 `a * 2^n + b` 同向则同样直接得 `flatten`；反向则得**转置**，`reverse` 无解，只能换等价或手写映射。
- **整个 §2 不需要 `reverse`**：`reverse` 只会在「某一维的枚举被倒着走」时出现（例如有人用 `Finset.orderIsoOfFin` 的反向，或 `List.finRange` 的降序），当前 `src` 的 `truthTable` 两维都是升序，故不存在。
- 因此卡里「哪个要补 `reverse`」的二分预设应改成：**「同向 / 转置向」**，而不是「正序 / 逆序」。

### 4. 一行硬约束（可直接抄进 A 线任务卡）

> **块号 = `j / 2^n`、块内 = `j % 2^n`；主式直写 `BoolFn (k+n)`，禁 `reverse`。**（约 30 字符）

### 5. 边界

- **`k = 0`**：`2^k = 1`，块族只有一个元素（`Fin 1` 的唯一元素 `0`），`List.ofFn` 得单元素表，`flatten` 单元素表 = 自身 ⇒ 恒等式退化为 `truthTable F = truthTable (g 0)`，成立；此时 `j / 2^n = 0`（因 `j < 2^n`），块号提取退化为常值 `0`，需一条 `simp` 收口。
- **`n = 0`**：块大小 `2^0 = 1`，每块真值表是单元素表（一个比特），`flatten` 得 `2^k` 个比特；同时 `BoolFn 0 = (Fin 0 → Bool) → Bool` 是常值函数空间，`List.finRange (2^0) = [0]`，`j % 2^0 = 0` ⇒ `n = 0` 时 `j % 2^n = 0` 与 `truthTable (g a) = [g a (Fin.elim0)]` 需要各一条 `simp`/`Fin` 空消去。

---

## §3 L3 混合论证的纯计数陈述

**只用 `Finset` 计数/求和，不出现 `MeasureTheory`、不出现 `PMF`、不出现任何概率测度。**
（`p_j` 一律定义成 `ℚ` 上的「计数 / 基数」，不是概率。）

### 1. 块数（必须先算对）

取 PRG `G : (Fin (2^k) → Bool) → (Fin (2^n) → Bool)`（seed `k` 位 → 一块 `2^n` 位）。
`F (x, i) := G x i`，于是 `F : BoolFn m`，`m = k + n`，真值表长 `2^m`。
按每块 `2^n` 位切：

```
块数 b = 2^m / 2^n = 2^{m − n} = 2^k
```

**结论：块数 = `2^{m−n} = 2^k`。** 一切「块数」的算式在本文件里只写 `2^k`，不写裸 `n`。

> 口径说明：卡中的 `n` 指 RR 实例的 **seed 长度**（= 通用式的 `k`）；为避免歧义，本文件一律用 `(k, n)` 通用式。故卡里「块数 `2^n`」在实例下是正确的，本文件不作「笔误」判定。

**RR 实例代入（三行）**：

```
k := n_R                                （seed 长度；块号位数 = n_R，块数 2^{n_R}）
n := log₂(2 · n_R)                      （块内位数；块大小 2^n = 2 · n_R）
m := n_R + log₂(2 · n_R)                （拼接后输入长度；2^m = 2^{n_R} · 2 n_R）
```

### 2. 纯计数形式（定理骨架）

固定记号：

- `Ω := Fin (2^k) → (Fin (2^n) → Bool)`（「块族表」，`|Ω| = (2^{2^n})^{2^k} = 2^{2^n · 2^k} = 2^{2^m}`）。
- `tbl : Ω → BoolFn m` 由 `tbl ω := 由块族 ω 经 §2 的 flatten 拼出的函数`（与 `truthTable` 的位序同向）。
- `χ : BoolFn m → ℕ`，`χ f := if f ∈ C m then 1 else 0`（`if` 用 `Classical.propDecidable`，与 `Large` :119 同一个判定实例来源）。
- `f₀ : Ω` 固定，`f₀ a := G a`（即 `G` 的整张输出表，逐块）。
- 混合族 `H : ℕ → Ω → Ω`：`H j ω a := if (a : ℕ) < j then ω a else f₀ a`（`j ∈ [0, 2^k]`，即「前 `j` 块换成均匀」）。于是 `H 0 ω = f₀`（对一切 `ω`），`H (2^k) ω = ω`。
- `p : ℕ → ℚ`，`p j := (∑ ω : Ω, (χ (tbl (H j ω)) : ℚ)) / (Fintype.card Ω)`。取 `b := 2^k`、`δ := 2^{-c m}`。

**定理（L3 计数形）**：

> 若 `|p 0 − p b| ≥ δ`，则 `∃ j < b, |p j − p (j+1)| ≥ δ / b`。

**证明骨架（逐项展开，只有计数与三角不等式）**：

1. **望远镜（等式，不是不等式）**：`∑_{j<b} (p j − p (j+1)) = p 0 − p b`
   —— 中间项两两抵消，`p` 在 `H` 上的定义对每个 `ω` 独立成立。Lean 侧对应 `Finset.sum_range_sub`（名字/签名 ‹待确认›）。
2. **取绝对值**：`|p 0 − p b| = |∑_{j<b} (p j − p (j+1))| ≤ ∑_{j<b} |p j − p (j+1)|`（`Finset.abs_sum_le_sum_abs`）。
3. **平均值**：`∑_{j<b} |p j − p (j+1)| ≤ b · max_{j<b} |p j − p (j+1)|`（每项 ≤ 最大值，`b` 项）。
4. 合 1–3：`δ ≤ |p 0 − p b| ≤ b · max_j |p j − p (j+1)|` ⇒ 取到最大值的那个 `j` 满足 `|p j − p (j+1)| ≥ δ / b`。
5. **两端点各是什么**：
   - `p b = (∑_ω χ (tbl ω)) / |Ω| = |C m| / 2^{2^m}`（因为 `ω` 跑遍全部块族，`tbl` 是双射，`χ` 是指示函数）。由 `Large C` 在 **`m`** 处展开：`2^{2^m} ≤ |C m| · 2^{c m}` ⇒ `p b ≥ 2^{-c m} = δ`。
   - `p 0 = χ (tbl f₀) ∈ {0, 1}`：即「`G` 的整张表是否落在 `C m`」。故 `|p 0 − p b| ≥ δ` 成立 **当且仅当** `G` 的表不在 `C m` 里（此时 `p 0 = 0`）；若在 `C m` 里则差值 = `1 − p b ≥ 1 − 1 = 0`，需要另走 Usefulness（见 §3.5 与 L4）。
6. **单块测试的口径**：第 `j` 步的「把第 `j` 块换成均匀」的测试 `D_j` 输入一块 `β : Fin (2^n) → Bool` 与一份均匀补全 `ω`，拼出 `tbl`，跑 `T`；其优势就是 `|p j − p (j+1)|`。`j` 取均匀随机时，单一测试的优势 = 平均值 `≥ δ / b`（由 1–4 的链取平均）。

### 3. 三个数字算死

| 量 | 表达式 | 展开 |
|---|---|---|
| 块数 | `b = 2^{m − n} = 2^k` | `k = ⌈log₂(2 n)⌉` ⇒ `2 n ≤ 2^k < 4 n` |
| 整串优势下界 | `δ = 2^{-c m}` | 来自 `Large` 在 **`m`** 处的 `card ≥ 2^{2^m} · 2^{-c m}`（`Large` 的 `n` 在此实例化为 `m`） |
| 单块优势 | `δ / b = 2^{-c m} / 2^k = 2^{-c m − k}` | 指数 `c m + k = c(n + k) + k = c n + (c + 1) k` |
| 对手界 | `poly(2^m)` | `(2^m)^{O(1)} = 2^{O(m)} = 2^{O(n + k)}`；`k = O(log n)` ⇒ `= 2^{O(n)}` |

对手界那一行的展开（一步不省）：

```
2^m = 2^{n+k} = 2^n · 2^k ≤ 2^n · 4n
poly(2^m) = (2^m)^{d}          （d = 那个多项式的次数，常数）
          = 2^{d m} = 2^{d(n+k)} = 2^{dn + dk}
k = ⌈log₂ 2n⌉ ≤ log₂(2n) + 1 = o(n)  ⇒  dk = o(n)  ⇒  poly(2^m) = 2^{O(n)}
```

**RR 代入后**：

```
δ / b = 2^{-c m − k} = 2^{-c(n_R + log₂ 2n_R) − n_R}
      = 2^{-(c+1) n_R − c log₂ 2n_R} = 2^{-O(n_R)}
对手界 = 2^{O(n_R)}
```

即：**单块优势 `2^{-Θ(n_R)}`、对手时间 `2^{Θ(n_R)}`**，相乘 = `2^{-Θ(n_R)} · 2^{Θ(n_R)}`，**不趋于 0**；而一次真正的 PRG 攻击要求「优势对 `n_R` 非可忽略」+「时间 `poly(n_R)`」，这两条都不满足（见 §3.4）。

### 4. 口径核对（`2^{-O(n)}` vs 「非可忽略」）

**卡里要求写「结论要是『是』」，并给了不等式链 `c n + k > ω(log 2n)`。这条链与它要的结论方向相反，必须报错。**

显式核对（`ε := δ / b = 2^{-(c n + (c+1) k)}`，`c ≥ 1` 正整数、`k = ⌈log₂ 2n⌉`）：

- 「可忽略」定义：`ε ∈ 2^{-ω(log 2n)}` ⟺ `log(1/ε) = ω(log 2n)`。
- 本实例：`log(1/ε) = c n + (c + 1) k ≥ c n`，而 `log₂(2n) = 1 + log₂ n`（`n ≥ 1`），且 `n / log₂ n → ∞`，故 `c n ≥ 2 log₂(2n)` 对一切 `n ≥ 16` 成立（`c ≥ 1`；`n = 16` 时 `c n ≥ 16`，`2 log₂ 32 = 10`；两侧差 `n − 2 log₂ n − 2` 在 `n ≥ 3` 上递增），从而 `c n + (c+1)k > ω(log 2n)`。
- 指数**大**于 `ω(log)` ⇒ **数值**`2^{-指数}` **小**于 `2^{-ω(log 2n)}` ⇒ `ε` 落在**可忽略**一侧。

**正确结论：`ε = 2^{-O(n_R)}` 不满足「非可忽略」，它是可忽略的（对 seed 长度 `n_R` 而言）。**

两种参数化必须分清（这是 L4 组装唯一会踩的雷）：

| 参数取谁 | `ε` 写成 | 判定 |
|---|---|---|
| seed 长度 `k`（= `n_R`，PRG 的标准安全参数） | `2^{-Θ(k)}` | **可忽略** ⇒ 不构成 PRG 攻击 |
| 真值表长度 `2^m`（= 测试的输入长度） | `2^{-c m} = (2^m)^{-c}` | **非可忽略**（是 `1/poly(输入长度)`） |

⇒ **「是」只在第二种参数化下成立；L4 若拿第二种去说「破了 PRG」就错了**，因为 PRG 的安全参数是 seed 长度，不是测试的输入长度。

### 5. 为什么必须是指数对手（一句话，L4 不写清必错）

`Constructive` 给的判定器 `T` 的输入是**长度 `2^m` 的真值表**，`P` 只保证它跑 `poly(输入长度) = 2^{O(m)} = 2^{O(n)}` 步，**不是** `poly(n)` 步；因此 L3 造出来的单块测试 `D_j` 也是 `2^{O(n)}` 时间、`2^{-O(n)}` 优势 —— 两个指数必须**成对**写进 L4，任何一处写成 `poly(n)` 都会把「barrier」错算成「破」。

---

## §4 纸面反例修正版

> **声明：本节 `n` 为 `BoolFn` 的维度，与 §3 的通用 `(k, n)` 无关。**
> 本节 `k n := n` 里那个 `k : ℕ → ℕ` 是「朴素心脏」里的 seed 位数函数，与 §3 的块号位数也不是同一个东西。
> 本节内容**不进 Lean**，只是路标。

### 0. 要证伪的命题（逐字，`hEff` 无效率字段）

```
∀ N, ∃ n ≥ N, ∀ s : Fin (2 ^ (k n)), G n s ∉ C n
```

在假设 `hLarge : Large C`、`hUse : UsefulAgainstPPoly C`、

```
hC : ∀ n ≥ 3, ∃ f : BoolFn n, f ∈ C n ∧ HasCircuitOfSize f (n ^ n)
```

下，要构造 `k`、`G` 使上式**假**（即 `∃ N, ∀ n ≥ N, ∃ s, G n s ∈ C n`），同时 `hEff : ∀ s : ∀ n, Fin (2 ^ (k n)), (fun n => G n (s n)) ∈ PPoly` 成立。

### 1. 显式取 `k n := n` 与 `G`

```
G n s :=
  if h : 3 ≤ n then
    if hn : n ≤ (s : ℕ) then Classical.choose (hC n h)      -- 取 C n 里那个 f
    else (fun _ : Fin n → Bool => false)
  else (fun _ : Fin n → Bool => false)
```

- `(s : ℕ)` 就是 `s.val`（`Fin (2 ^ n)` 到 `ℕ` 的 `Fin.val` 强制），合法。
- **此处偏出卡的写法一处**：卡写 `else (fun x => x 0)`。这在 `n = 0` 时**类型不成立**（`x : Fin 0 → Bool`，没有 `0 : Fin 0`）。改用 `(fun _ => false)`：由 `src` :141–144 的 `const_false_has_circuit`，它**恒有规模 1 的电路**，比 `fun x => x 0`（`var 0`，规模也是 1）在后文的规模账里更省一条边界。
- `Classical.choose` 在这里是**必要**的（`hC` 是 `∃`）；它给出一个**固定但与 `n` 相关**的 `f_n`，不随 `s` 变。这正是卡里那张「缺口 A：`Nonempty`/`Classical.choice` 静默给默认值」的地方 —— 纸面上必须写明「`f_n` 只依赖 `n`」，否则 §3 的「按 `s` 计数」会算错。

**为什么结论会假**：取 `s := ⟨n, n < 2^n⟩`（`n ≥ 1` 时 `n < 2^n` 成立）。则 `n ≤ (s : ℕ) = n` 成立，`G n s = f_n ∈ C n`。于是对一切 `n ≥ 3` 都有 `∃ s, G n s ∈ C n`，取 `N := 3` 即证伪 `∀ N, ∃ n ≥ N, ∀ s, …`。

### 2. 最关键一步：固定 seed **序列** `s : ∀ n, Fin (2 ^ (k n))`，证 `fun n => G n (s n) ∈ PPoly`

需要证：`∃ K, ∀ n, HasCircuitOfSize (G n (s n)) (n ^ K + K)`（必须与 `PPoly` :106 的 **`n ^ k + k`** 形状逐字一致）。

逐层看规模：

- 若 `n ≥ 3` 且 `n ≤ s n`：`G n (s n) = f_n`，`hC` 只给 `HasCircuitOfSize f_n (n ^ n)`。
- 若 `n < 3` 或 `n > s n`：`G n (s n) = (fun _ => false)`，规模 **1**（`src` :141–144；**不是 0**，见 §1 第 4 条）。

**原版为什么崩**：`ADDENDUM §二` 已认账 —— 固定 `s` 后 `{n | n ≤ s n}` 可能是**无限集**（`s n := 2^n − 1` 就是），于是「有限多层修改」不成立。

**加了 `hC` 之后为什么仍然要小心 —— 而且这里实际上救不回来**：

- `hC` 给的界是 `n ^ n`，`n ^ n` 是 `2^{n log n}` 量级；而要落进 `PPoly` 需要 `n ^ K + K`（`n` 的**固定**次幂）。
- 令 `A := {n ≥ 3 | n ≤ s n}`。若 `A` 无限（例 `s n := 2^n − 1`，此时 `n ≤ 2^n − 1` 对 `n ≥ 2` 恒成立，`A = {n ≥ 3}`），则要对**每一个** `n ∈ A` 找到同一个 `K` 使 `f_n` 有 `≤ n^K + K` 规模的电路。
- `hC` 只保证 `f_n` 有 `≤ n^n` 规模的**某个**电路；`n^n > n^K + K` 对固定 `K` 与一切 `n ≥ K+2` 成立（`n^n / n^K = n^{n−K} ≥ 2`）。`HasCircuitOfSize` 是 `∃ c, c.size ≤ s`，对 `s` **单调**，所以从 `≤ n^n` **推不出** `≤ n^K + K`。
- ⇒ **这一步不成立。** 卡里 §二 写的「第 `n` 层规模 ≤ `n ^ (s n) + s n`（指数 `s n` 当多项式次数用）」与 `hC` 的 `n ^ n` **对不上**：`hC` 的指数是 `n`（层号），不是 `s n`（seed 值）。若把 `hC` 改成 `HasCircuitOfSize f ((s n) ^ c)`，则 `G n s` 的规模随 `s` 变，`s` 又跑遍 `2^n` 个值，仍然拼不出「一个 `K` 通吃所有 `n`」。

**结论（按卡的要求直说）：仍然不成立。** 缺的假设是：

> `∃ K, ∀ n ≥ 3, ∃ f : BoolFn n, f ∈ C n ∧ HasCircuitOfSize f (n ^ K + K)`

而这恰好等于说「`C n ∩ {poly 规模函数}` 在无限多层非空」。

**并且这条假设与 `hUse` 直接冲突**（这是本节最重要的发现，不是技术细节）：

> 若存在这样的 `K` 与无限多层 `n₁ < n₂ < …` 上的 `f_{n_i} ∈ C n_i`，令 `f n := f_n`（其余层任取，例如 `fun _ => false`），则 `f ∈ PPoly`（同一个 `K`），且 `f n ∈ C n` 对无穷多 `n` 成立 —— 由 `UsefulAgainstPPoly`（:125–126，`∀N ∃n≥N` 形式）得 `f ∉ PPoly`，矛盾。

⇒ **`hUse` 恰好禁止「无限多层 `C n` 里有 polynomial-size 成员」**。所以这个反例不是「差一个技术假设」，而是**方向本身与 `hUse` 相反**：要证伪朴素心脏就得在无限多层上把 `C n` 的成员塞进 `PPoly`，而 `hUse` 不允许。**这是「朴素心脏」结论之所以可能为真的真正机理**（也解释了为什么 `hEff` 不能换成「`G` 多项式时间可算」—— 那会立刻与 `hUse` 对撞）。

### 3. 算 `Pr_s[G n s ∈ C n]`（计数，不用测度）

`k n = n`，seed 空间 `Fin (2 ^ n)`，`|Fin (2^n)| = 2^n`。

- 使 `n ≤ (s : ℕ)` 的 `s` 个数：`2^n − n`（需 `n ≤ 2^n`，`n ≥ 1` 成立；`n = 1` 时 `2 − 1 = 1`，`s = 1`，核对无误）。
- 命中率 `= (2^n − n) / 2^n = 1 − n / 2^n`。**（卡里 §4.3 写的 `1 − n / 2^{n·n}` 分母应为 `2^n`：seed 空间是 `Fin (2^n)`，不是 `Fin (2^{n·n})`。）**
- 与 `Large` 的 `2^{-c n}` 比：`n ≥ 2` 时 `n / 2^n ≤ 1/2`（`2n ≤ 2^n`，`n = 2` 取等），故 `1 − n/2^n ≥ 1/2`；`c ≥ 1` 时 `2^{-c n} ≤ 1/2`。⇒ **命中率 `≥ 1/2 ≥ 2^{-c n}` 对一切 `n ≥ 2` 成立。**

⚠️ 口径：这两个数是**不同对象**（左边是 seed 上的命中率，右边是 `BoolFn n` 空间的密度），只能做量级对照，不能相减、不能互相代入 `Large` 的式子。

**结论与必须写清的区分**：命中率 `1 − n/2^n` **远大于** `2^{-c n}`，所以这条反例**不构成对 largeness 的任何反驳**。它顶多是「朴素心脏」（那条逐点全称陈述）的反例，**不是**「natural 性质存在性」的反例 —— 这一层必须写清：`Large` 说的是 `BoolFn` 空间的**测度**，本节算的是 seed 空间的**命中率**，两者不冲突；反例若成立，只会伤到「`hEff` ⇒ 结论」这条推理，不会伤到 `Large`/`Useful`/`NaturalAgainstPPoly` 本身。

### 4. 进不进 Lean

**这条反例不进 Lean，只是路标。** 理由三条（按卡的口径）：

1. §4.2 已证「仍然不成立」，能救它的假设与 `hUse` 冲突 ⇒ 现在写成 Lean 定理会是**假命题**，写进去只能带 `sorry` 或假公理，二者都禁止。
2. `hC` 目前是**空的兑现**（`n ^ n` 与 `PPoly` 的 `n^K + K` 不同构），要等 `S2-N4-witness` 的电路计数做完、`hC` 能被具体兑现（给出真正 polynomial-size 的 `C n` 成员）之后，「反例」才可能被重写成一条有内容的命题。
3. 即便那时成立，`Classical.choose` 抽 `f_n` 的做法会把「`f_n` 只依赖 `n`」这个语义藏进不可见的 `choose`，机检价值低于纸面价值。

⇒ 处置：留在本文件当路标；等 `S2-N4-witness` 交付后再评估是否值得机检。
