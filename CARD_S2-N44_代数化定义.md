# CARD_S2-N44 —— 把 `Algebrizes` 从占位符变成真定义（带 oracle 参数的命题）

日期：2026-12-01 12:35
前置（都已提交）：
- `PvsNP/AlgClasses.lean`（`d1442c8`）：`AlgP` / `AlgNP` / `algOracle_congruent` / `AlgCollapse` / `IsAlgebraicOracle` / `Algebrizes`（**占位版**）
- `PvsNP/AlgOracleBit.lean`（`204fef2`）：`algOracleBit`
- `PvsNP/OracleMono.lean`（`6400d9d`）：`otm_congruent`
- `PvsNP/Relativization.lean`：`OracleP` / `OracleNP`

---

## 0. 为什么必须修

`AlgClasses.Algebrizes (statement : Prop) : Prop := ∀ …, statement`
—— `statement` 里根本没有 oracle 参数，所以它实际上只说了「`statement` 恒真」。
子线自己都在注释里承认这个形状是软的。**这张卡把它修成能用的东西。**

这也是「三道屏障」里代数化那一块最基础的定义工作：**没有它，连「什么算代数化证明」都说不出口。**

**只新建 `PvsNP/AlgStatement.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgStatement.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 400 行。**别整文件回读，只看错误行。**

## 2. 要交的四块

### §1 带 oracle 参数的命题（这是修的根）

```lean
/-- 一个「关于 oracle 的命题」：对每个 oracle 都给出一个 `Prop`。 -/
def OracleStatement : Type := (List Bool → Bool) → Prop

/-- 它在某个 oracle 下成立。 -/
def HoldsAt (S : OracleStatement) (A : List Bool → Bool) : Prop := S A

/-- **相对化**：对**所有** oracle 都成立。 -/
def Relativizing (S : OracleStatement) : Prop := ∀ A, S A

/-- **代数化**：对所有 oracle、所有代数化的替换（低次扩展位编码）都成立。 -/
def Algebrizing (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool),
    S A → S (algOracleBit p nbits m f)
```

（`Algebrizing` 的意思是：只要 `S` 在某个 `A` 下成立，那么把 `A` 换成任意代数 oracle
它仍然成立 —— 这正是 AW 说的「代数化证明能搬过去」。**注释里写清这个读法**。）

### §2 相对化 ⟹ 代数化（**核心定理**）

```lean
/-- 相对化的命题自动代数化。 -/
theorem relativizing_implies_algebrizing {S : OracleStatement} (h : Relativizing S) :
    Algebrizing S
```

证明应该是一行：`h` 对任何 oracle 都给 `S`，代数 oracle 也是 oracle。

**这条看起来平凡，但它是整张卡的意义所在**：它把「相对化」和「代数化」放进同一个框架，
于是「代数化比相对化强」这件事第一次在 Lean 里有确切含义（见 §3）。

### §3 反方向不成立（**必交的诚实边界**）

```lean
/-- 反过来**不是**定理：存在代数化的命题不正相对化。这是**假设**（AW 的实质内容），
    不是我们证出来的东西。 -/
def Algebrizing_not_impl_relativizing : Prop :=
  ∃ S : OracleStatement, Algebrizing S ∧ ¬ Relativizing S
```

**必须是 `def`，不许写成 `theorem`。** 注释要说明：要证它需要造出具体的 `S`
（AW 的做法是用代数 oracle 上的分离），那是后面的事。

### §4 一个真例子（证明框架不是空的）

```lean
/-- `P^A ⊆ NP^A` 是一个 **相对化** 命题。 -/
def subsetStatement : OracleStatement := fun A => OracleP A ⊆ OracleNP A

theorem subsetStatement_relativizing : Relativizing subsetStatement :=
  fun A => PvsNP.OracleMono.P_oracle_subset_NP_oracle A
-- （若 OracleMono 的定理名不同，先 grep）

/-- 于是它也代数化。 -/
theorem subsetStatement_algebrizing : Algebrizing subsetStatement
```

**注意**：`P_oracle_subset_NP_oracle` 是**定义级平凡**（`OracleNP = OracleP ∪ …`，
N38 已记录过这个坑）。在这里它只用来验证框架能被填满，**注释里必须写明这一点**，
不许包装成「我们证明了代数化世界的 P ⊆ NP 是结构定理」。

## 3. 做不到怎么办

- §2 若 `[Fact p.Prime]` 这种 instance 参数让定义写不顺，**允许把 `Algebrizing` 写成
  `∀ (p nbits m : ℕ) (hp : p.Prime) (f : …), …`（显式传 `hp`，不用 `Fact`）**
- §1/§2/§3 不许省；§4 若定理名对不上，自己重证一条等价的也行

## 4. 明确不做

1. 不改 `AlgClasses.lean` 里的旧 `Algebrizes`（它在另一个文件，这次不碰；本卡只在新文件里放新定义）
2. 不证 §3 那个命题
3. 不碰自然证明 / 屏障

## 5. 汇报

行数 + commit + 定义/定理名 + 行号 + `#print axioms` 全量 +
**`Algebrizing` 最终写成什么形状（抄一遍）** + token
