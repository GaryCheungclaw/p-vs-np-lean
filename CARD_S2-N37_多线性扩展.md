# CARD_S2-N37 —— 代数 oracle 骨架：多线性扩展的存在唯一（**+ 反例回归**）

日期：2026-12-01 12:12
前置（先读，别通读）：
- `projects/frontier/p-vs-np-lean/SCOUT_代数化.md`（侦察报告，147 行，全篇读）
- `PvsNP/Relativization.lean`：`OTM`（第 24 行附近）与 `.wr` 字段的**实际定义**
- `PvsNP/NaturalProofs.lean`：`BoolFn` 的实际定义

---

## 0. 目标

**这是代数化屏障的第一块地基**：把「布尔函数 → 低次多项式扩展」这件事**机检**掉。

数学上这是经典的 Möbius 反演，但**全球没有 Lean 版本**，所以做出来就是新的东西。

**只新建 `PvsNP/AlgModel.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgModel.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 700 行。**别整文件回读，只看错误行。**

## 2. 关键：**不要用有限域，用一般交换环**

侦察报告里担心的「mathlib 的 `MvPolynomial.funext` 只对无限整环、有限域要自写」，可以**整个绕开**：

多线性多项式由它在布尔立方体上的值**唯一确定**，这件事**不需要除法、不需要域**，
任何交换环上都成立（对变量个数归纳即可）。所以：

- 存在性：Möbius 公式 `p = ∑_{S ⊆ Fin m} c_S · ∏_{i∈S} X_i`，`c_S = ∑_{T ⊆ S} (-1)^{|S|-|T|} · f(1_T)`
- 唯一性：两个多线性多项式在立方体上相等 ⇒ 系数逐个相等（归纳）

**先证 `ℤ` 上的版本**（最好证，`Int` 是交换环、没有除零问题），需要时再 `map` 到别的环。

## 3. 要交的四块

### §1 立方体取值的多线性多项式：唯一性（**核心 1**）

```lean
/-- 多线性（每个变量次数 ≤ 1）。 -/
def Multilinear {R : Type} [CommRing R] {m : ℕ} (p : MvPolynomial (Fin m) R) : Prop :=
  ∀ i, p.degreeOf i ≤ 1

/-- 任给立方体上的值，多线性多项式**至多一个**。 -/
theorem multilinear_unique {R} [CommRing R] {m} {p q : MvPolynomial (Fin m) R}
    (hp : Multilinear p) (hq : Multilinear q)
    (h : ∀ x : Fin m → Bool, MvPolynomial.eval (fun i => if x i then (1:R) else 0) p
                            = MvPolynomial.eval (fun i => if x i then 1 else 0) q) :
    p = q
```

（`degreeOf` 的实际 API 先 grep；如果 `degreeOf ≤ 1` 不好用，就改用「单项式全是 squarefree」的口径：
`∀ s ∈ p.support, ∀ i, s i ≤ 1`，这条更好证。）

### §2 存在性（**核心 2**）

```lean
/-- 任给立方体上的值，**存在**一个多线性多项式取这些值（Möbius 反演）。 -/
theorem multilinear_exists {R} [CommRing R] {m} (f : (Fin m → Bool) → R) :
    ∃ p : MvPolynomial (Fin m) R, Multilinear p ∧
      ∀ x, MvPolynomial.eval (fun i => if x i then 1 else 0) p = f x
```

做成 `def mulExt f : MvPolynomial (Fin m) R` + 两条性质更好（下游要用这个名字）：

```lean
noncomputable def mulExt {R} [CommRing R] {m} (f : (Fin m → Bool) → R) : MvPolynomial (Fin m) R
theorem mulExt_multilinear : Multilinear (mulExt f)
theorem mulExt_eval (x : Fin m → Bool) : eval (布尔点) (mulExt f) = f x
theorem mulExt_unique (hp : Multilinear p) (h : ∀ x, eval (布尔点) p = f x) : p = mulExt f
```

### §3 反例回归（**必交，这是这张卡的重点之一**）

```lean
/-- 去掉「多线性」这个条件，唯一性**立刻失效**：`X` 与 `X²` 在 `{0,1}` 上取值相同，
    但在 `ZMod 3` 的 `x = 2` 处不同。 -/
theorem uniqueness_fails_without_multilinear :
    ∃ p q : MvPolynomial (Fin 1) (ZMod 3),
      (∀ x : Fin 1 → Bool, eval (布尔点) p = eval (布尔点) q) ∧ p ≠ q
-- 具体取 p = X 0, q = X 0 ^ 2，用 x = (2 : ZMod 3) 区分
```

这条必须能 `decide` 或显式算出 `2 ≠ 1` 来收。

### §4 与现有 oracle 模型的接口（**小，但不可省**）

侦察报告说清楚了：`OTM` 的回答类型**硬绑 `Bool`**，`.wr` 出现 777 次，改类型等于动地基。
所以代数 oracle 必须走**位编码**。本卡只交**定义 + 一条最笨的引理**：

```lean
/-- 代数 oracle：查询串位编码后的回答（位编码口径，见侦察报告 §1 Q4）。 -/
def algOracle (f : (Fin m → Bool) → Bool) (enc : List Bool → Option (Fin m → Bool)) :
    List Bool → Bool :=
  fun w => match enc w with
    | some x => f x
    | none   => false

/-- 它确实是 `Bool → Bool` 形状，能塞进现有 oracle 模型。 -/
theorem algOracle_isBoolValued …
```

（`enc` 怎么定义不用你管，下一张卡做。这里只要「位编码后是 Bool 值」这件事成立。）

## 4. 做不到怎么办

- §1/§2 如果 mathlib 的 `MvPolynomial` API 卡住，**允许先做 `m ≤ 2` 的具体情形**（`Fin 1`、`Fin 2` 手算），
  但必须点名，并把一般 `m` 的缺口写清楚
- §3 不许降级（反例是这张卡的诚实性支柱）
- §4 可以只交定义

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§1/§2 是完整 `m` 还是只做了 `m ≤ 2`**（必须点名）+ **§3 反例结果** + token
