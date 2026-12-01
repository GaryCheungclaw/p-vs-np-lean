# CARD_S2-N43 —— 扩展值的显式求和公式（插值公式本体）

日期：2026-12-01 12:33
前置：`PvsNP/AlgModel.lean`（`db04d95`）：`cubePt` / `mulExt` / `mulExt_eval` / `lagrangeTerm` / `lagrangeTerm_eval` / `multilinear_unique`

---

## 0. 这张卡要什么

`mulExt` 现在是个「黑盒构造」：知道它取对值、知道它唯一。
**但没人写过它长什么样。** 这张卡把插值公式**显式写出来**：

```
p̃(x) = ∑_{y ∈ {0,1}^m}  f(y) · ∏_{i} ( y_i ? x_i : 1 - x_i )
```

这一条是整个代数化的「可计算性入口」：右边是 `2^m` 项的和，只要 `m` 小（对数级），
**oracle 就能按定义算出来**，不需要什么魔法。没有这条，后面所有「多项式时间能仿真 oracle」的话都是空的。

**只新建 `PvsNP/AlgExtFormula.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgExtFormula.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 450 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 指示项的显式形式（`∏` 版）

```lean
/-- 立方体点 `y` 的指示多项式：`∏ i, (y i ? X i : 1 - X i)`。 -/
noncomputable def indTerm {R} [CommRing R] {m} (y : Fin m → Bool) : MvPolynomial (Fin m) R

/-- 它在 `x` 处取值：`∏ i, (y i ? x i : 1 - x i)`。 -/
theorem indTerm_eval (x : Fin m → R) :
    MvPolynomial.eval x (indTerm (R := R) y) = ∏ i, (if y i then x i else 1 - x i)
```

（N37 里已有 `lagrangeTerm`，但它是按 `(x i ? X i : 1 - X i)` 的**另一种排列**写的；
先 `grep lagrangeTerm` 看能不能直接复用，能复用就别重造，直接引用 + 证 `eval` 那条。）

### §2 **插值公式本体**（核心）

```lean
/-- 低次扩展的显式形式：对 `{0,1}^m` 上所有点求和。 -/
theorem extPoly_eval_sum {R} [CommRing R] {m} (f : (Fin m → Bool) → R) (x : Fin m → R) :
    MvPolynomial.eval x (mulExt f) = ∑ y : Fin m → Bool, f y * ∏ i, (if y i then x i else 1 - x i)
```

**做法建议**：
- 用 `Fintype (Fin m → Bool)` 的 `Finset.univ.sum`，`y` 遍历布尔立方体
- 如果 `mulExt` 的定义正好是这种线性组合（N37 用 Lagrange 项），那 §2 就是
  `mulExt` 展开 + `Finset.sum_congr` + `indTerm_eval`，**不该需要 `multilinear_unique`**
- 反过来如果卡住，可以走另一条路：**证右边也是多线性的、且在立方体上取对值**，
  然后 `multilinear_unique` 说两边相等。**这条路也能走，而且更像「验证定义」**

### §3 「小 `m` 就能算」的诚实账（**必交**）

```lean
/-- 右边的求和只有 `2^m` 项：这就是代数 oracle 的可计算性来源。 -/
theorem sum_terms_count (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m
```

外加一段 Lean 注释（不是定理）写清楚：
「若 `2^m` 是输入规模的多项式，则 `extPoly` 的每一次求值都是多项式时间可算的；
这条公式是把『代数 oracle 神秘』翻译成『枚举 `2^m` 个立方体点』的唯一桥梁。」

**⚠️ 不许**在这一节写「因此 NUS/复杂度结论成立」这类话 —— 只是登记这条计数事实。

## 3. 做不到怎么办

- §1/§2 若 `Finset`/`Fintype` 的 `sum` 与其他 `∑` 记号打架，**允许把 §2 只证 `m ≤ 2` 并点名**
- §3 不许省（一行也算）

## 4. 明确不做

1. 不改任何已存在文件
2. 不碰 `AlgClasses` / `AlgOracleBit`（那是并行线在做的事）
3. 不做「多项式时间仿真」的机器层面证明（那要 TM，下一阶段）

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§2 走的是哪条路（直接展开 还是 唯一性）** + 是否只做 `m ≤ 2` + token
