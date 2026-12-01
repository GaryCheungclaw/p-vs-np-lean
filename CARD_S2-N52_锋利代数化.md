# CARD_S2-N52 —— 把 `Algebrizing` 修锋利：oracle 必须真的是那个函数的扩展

日期：2026-12-01 13:08
前置：
- `PvsNP/AlgStatement.lean`（`dd9fb27`）：`OracleStatement` / `Relativizing` / **`Algebrizing`（软版）**
- `PvsNP/AlgClasses.lean`（`d1442c8`）：`algOracle_congruent` / `algOracle_at_cube_bit0`
- `PvsNP/AlgOracleBit.lean`（`204fef2`）：`encQuery` / `algOracleBit`

---

## 0. 软在哪

现在的 `Algebrizing S`：

```lean
def Algebrizing (S : OracleStatement) : Prop :=
  ∀ (A) (p nbits m) [Fact p.Prime] (f), S A → S (algOracleBit p nbits m f)
```

**它根本没要求 `A` 和 `f` 有任何关系。** `A` 可以是任意 oracle，只要 `S` 在 `A` 处成立，
就宣称 `S` 在任何代数 oracle 处也成立。这比 AW 说的东西弱得多，
因为 AW 的意思是：**如果 `A` 已经是 `f` 的扩展，那么搬到 `A` 的代数化版本上也行。**

这张卡把它修锋利。**只新建 `PvsNP/AlgSharp.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgSharp.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 350 行。**别整文件回读，只看错误行。**

## 2. 要交的四块

### §1 「A 是 f 的扩展」这件事的定义（**核心 1**）

```lean
/-- `A` 在立方体点上等于 `f`：即 `A` 至少承载了 `f` 的全部信息。
    （用第 0 位的查询串问，这是位编码口径下「问 `f(x)`」的唯一办法。） -/
def ExtendsOnCube (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x : Fin m → Bool, A (encQuery p nbits m (cubePt x) 0) = f x
```

**先 `grep -n "cubePt" PvsNP/AlgModel.lean` 看它的参数形状**（要不要显式传 `R`），再落笔。

### §2 锋利版定义

```lean
/-- **锋利版代数化**：只有当 `A` 真的是 `f` 的扩展时，才允许把 `S` 从 `A` 搬到 `A` 的代数化版本。 -/
def AlgebrizingSharp (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool),
    ExtendsOnCube A p nbits m f → S A → S (algOracleBit p nbits m f)
```

### §3 两条关系定理（**核心 2**）

```lean
/-- 锋利版 ⇒ 软版？**不成立**（锋利版多了前提），但反过来弱化式的这条成立： -/
theorem sharp_to_weak (h : ∀ S, AlgebrizingSharp S → Algebrizing S) : … -- 见下

/-- 相对化的命题，在锋利版下依然自动代数化。 -/
theorem relativizing_implies_algebrizing_sharp {S : OracleStatement} (h : Relativizing S) :
    AlgebrizingSharp S
```

⚠️ **第一条必须先想清楚再写**：`AlgebrizingSharp S → Algebrizing S` 一般**不成立**
（锋利版要求 `ExtendsOnCube`，软版不要求；从更多前提得结论 ≠ 从更少前提得结论）。
**如果它不成立，就不要写它，改成写这条：**

```lean
/-- 软版是锋利版的**弱化**：把 `ExtendsOnCube` 的前提扔掉就得到软版。 -/
theorem algebrizing_of_sharp (h : AlgebrizingSharp S) (hdrop : ∀ A p nbits m f, True) : …
```

**判断标准**：写不出来的定理**不许硬凑**，在注释里说清「这条不成立，原因是 X」，
并写一条能成立的替代。**这比硬写一条假定理有价值得多。**

### §4 锋利版的实际用途（**必交，一条真定理**）

```lean
/-- 锋利版 + 一致性引理：如果两个函数在机器会问到的点上一致，
    那么 `S` 在它们的代数 oracle 之间可以互搬。 -/
theorem sharp_transfer (hS : S (algOracleBit p nbits m f))
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
          algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    -- 结论自定：比如「S 在 g 的代数 oracle 处也成立」需要一个
    -- 「S 只看会问到的点」的前提，那前提必须显式写出来，不许藏
```

**这一块允许你按实际能证的东西调整陈述**，但必须满足：**前提一个都不许藏**。
如果发现需要「`S` 只依赖有限个查询」这种前提才能搬，就把这个前提写成显式定义
（比如 `DependsOnAsked`），并在注释里说明它是不是 AW 里真用得上的东西。

## 3. 做不到怎么办

- §1/§2 不许省
- §3 若两条都不成立，就如实写清，并交一条能成立的弱化版
- §4 若需要额外结构前提，显式写出来并说明；**不许用 `sorry` 或 `axiom` 补**

## 4. 明确不做

1. 不改 `AlgStatement.lean` 里的软版（它还在用）
2. 不证 `Algebrizing_not_impl_relativizing`
3. 不碰自然证明 / 桥

## 5. 汇报

行数 + commit + 定义/定理名 + 行号 + `#print axioms` 全量 +
**§3 里哪条成立、哪条不成立（必须点名）+ 不成立的原因** + §4 交了什么 + token
