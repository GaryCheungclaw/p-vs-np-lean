# CARD_S2-N59 —— 代数世界内部的搬运：`AlgebrizingOnAlg`

日期：2026-12-01 13:25
前置：
- `PvsNP/AlgSharp.lean`（`921d473`）：`StableOnAsked` / `machineStatement` / `machineStatement_stable` / `machineStatement_sharp_transfer`
- `PvsNP/AlgSharpCounter.lean`（`7ecd708`）：`sharp_not_imply_weak`（反例用的是完全非代数的 `⊥`）
- `PvsNP/AlgStatement.lean`（`dd9fb27`）：软版 `Algebrizing`

---

## 0. 这个空缺在哪

今天证了两件事，合起来暴露一个空缺：

1. 软版 `Algebrizing` **太松**：`A` 可以是任意 oracle
2. 锋利版 `AlgebrizingSharp` **太松**：反例用的是非代数的 `⊥`，从缝隙漏过去了

AW 真正的意思介于两者之间：**被搬运的 `A` 本身就是代数 oracle**。
软的让 `A` 任意，锋利的没禁止 `A` 怪，两个都不对。

这张卡补一个**只在代数 oracle 内部搬运**的定义，并证明它在机器命题上真能用。

**只新建 `PvsNP/AlgAW.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgAW.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 250 行。

## 2. 要交的四块

### §1 代数 oracle 类

```lean
/-- 「是某个 `f` 的代数化」这一性质。注意 `p` 是素数、`nbits` 固定。 -/
def IsAlgOracle (p nbits : ℕ) [Fact p.Prime] (O : List Bool → Bool) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), O = algOracleBit p nbits m f
```

若上游已有类似定义，**直接复用，不要重复造**（grep `IsAlgOracle` / `IsAlgebraicOracle`）。

### §2 只在代数世界内部搬运

```lean
/-- **AW 口径**：`S` 在两份代数 oracle 之间，只要在实际问到的点上一致，就能搬。
    量化范围**只到 `algOracleBit`**，不像软版那样允许任意 `A`。 -/
def AlgebrizingOnAlg (S : OracleStatement) : Prop :=
  ∀ (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool),
    (∀ (t : ℕ) (c : OCfg …), ∀ w ∈ (…unfold t c).asked (algOracleBit p nbits m f),
        algOracleBit p nbits m f w = algOracleBit p nbits m g w) →
    S (algOracleBit p nbits m f) → S (algOracleBit p nbits m g)
```

⚠️ 中间那串「在实际问到的点上一致」如果量化起来太重（要带机器和步数），
就**先用无条件版本**再来：直接要求 `∀ w, algOracleBit … f w = algOracleBit … g w`
（即 `f = g` 那种情形也成立，虽然平凡）。**平凡版也要交，并在注释里标「弱」**。

### §3 机器命题满足它（**这张卡的价值所在**）

```lean
/-- 机器命题在代数世界内部自动满足 AW 口径。 -/
theorem machineStatement_algebrizingOnAlg (M : …) (t : ℕ) (c : OCfg …) :
    AlgebrizingOnAlg (machineStatement M t c)
```

证明应该靠 `QTree.eval_congr` 或 `machineStatement_stable`（`AlgSharp.lean` 已有）。

### §4 三条关系（能证几条报几条，**证不出来就说明为什么**）

1. `AlgebrizingOnAlg S → AlgebrizingSharp S`？—— 大概**不成立**（量化范围更窄），说清原因
2. `AlgebrizingSharp S → AlgebrizingOnAlg S`？—— 大概**成立**（锋利版量化到任意 `A`），试证
3. `Algebrizing S → AlgebrizingOnAlg S`？—— 大概**成立**（软版任意 `A` 都行），试证

**三条里哪条不成立，必须点名 + 给原因。不许含糊写「略」。**

## 3. 做不到怎么办

- §2 的「在实际问到的点上一致」量化太重 → 用 §2 备注里的无条件版本 + 标「弱」，**并说清这个弱化丢了什么**
- §3 证不出来 → 停手回报，这条证不出来说明这条路走不通，本身是有价值的结论

## 4. 明确不做

1. 不改任何已存在文件
2. 不证 AW 定理本身（那是公开问题级别的）
3. 不碰自然证明

## 5. 汇报

行数 + commit + 定义/定理名/行号 + `#print axioms` 全量 +
**§4 三条各自成立与否（必须逐条点名）** + token
