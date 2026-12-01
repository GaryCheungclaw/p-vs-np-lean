/-
  PvsNP/AlgStatement.lean

  把 `Algebrizes` 从占位符修成**带 oracle 参数**的真定义（S2-N44）。

  背景：`AlgClasses.Algebrizes (statement : Prop) : Prop` 里的 `statement` 没有
  oracle 参数，于是它只说了「`statement` 恒真」。本文件**不动**那个旧定义
  （它在 `AlgClasses.lean` 里，此后自生自灭），而是在这里给出可用的形状：
  一个「关于 oracle 的命题」是一个函数 `OracleStatement := (List Bool → Bool) → Prop`，
  相对化、代数化都是关于这种**命题族**的性质，而不是关于某个固定 `Prop` 的性质。

  §1  `OracleStatement` / `HoldsAt` / `Relativizing` / `Algebrizing`
  §2  `relativizing_implies_algebrizing`（相对化 ⟹ 代数化，一行）
  §3  `Algebrizing_not_impl_relativizing`（**`def`，不是定理**：AW 的实质内容）
  §4  真例子：`P^A ⊆ NP^A` 相对化且代数化（**注释写明这是定义级平凡**）

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgOracleBit
import PvsNP.OracleMono

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 带 oracle 参数的命题

「相对化」「代数化」这两个词说的是**一整族命题**（对每个 oracle 各给一个命题）
被搬到别的 oracle 上仍然成立，所以说一个固定的 `Prop` 相对化是没有意义的。
这里先把「一族命题」本身定义清楚。 -/

/-- 一个「关于 oracle 的命题」：对每个 oracle 都给出一个 `Prop`。
    （例：`fun A => OracleP A ⊆ OracleNP A`。） -/
def OracleStatement : Type := (List Bool → Bool) → Prop

/-- 它在某个 oracle 下成立。定义即应用，`holdsAt_iff` 是同一件事的 `↔` 版。 -/
def HoldsAt (S : OracleStatement) (A : List Bool → Bool) : Prop := S A

/-- `HoldsAt` 只是 `S` 的应用，没有额外内容。 -/
theorem holdsAt_iff (S : OracleStatement) (A : List Bool → Bool) :
    HoldsAt S A ↔ S A :=
  Iff.rfl

/-- **相对化**：`S` 对**所有** oracle 都成立。
    这就是「把 `S` 的证明里 oracle 当黑盒用」在定义层面的说法。 -/
def Relativizing (S : OracleStatement) : Prop := ∀ A : List Bool → Bool, S A

/-- **代数化**：`S` 只要在某个 oracle 下成立，换成**任意**代数 oracle
    （`f` 的低次扩展的位编码 `algOracleBit`）之后仍然成立。

    读法：AW 说「代数化的证明能搬到代数 oracle 上」——这里把它写成
    「`S` 在 `A` 处的成立，足以把它运到任何 `algOracleBit p nbits m f` 处」。
    注意这个形状**不比较 `A` 与代数 oracle 本身**，假设 `S A` 只起「有东西可搬」
    的触发作用；故意如此，是为了让 §2 的包含关系干净地成立。一个更强、把
    `A` 与替换后的 oracle 联系起来的版本不在本卡范围内。

    `p.Prime` 用显式假设 `Fact p.Prime` 传（与 `algOracleBit` 的参数形状一致）。 -/
def Algebrizing (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
      (f : (Fin m → Bool) → Bool),
    S A → S (algOracleBit p nbits m f)

/-! ## §2 相对化 ⟹ 代数化

这条本身平凡（代数 oracle 也是 oracle，`h` 直接给出），但它的意义在于把两个概念
放进同一个框架：「代数化比相对化强」这件事从这里起才有确切含义（见 §3）。 -/

/-- 相对化的命题自动代数化。 -/
theorem relativizing_implies_algebrizing {S : OracleStatement} (h : Relativizing S) :
    Algebrizing S :=
  fun _A p nbits m _ f _ => h (algOracleBit p nbits m f)

/-! ## §3 反方向不成立（诚实边界）

反方向**不是**定理：要证它得造出一个具体的命题族 `S`，使它在所有代数 oracle 下都
成立、却在某个（非代数的）oracle 下失败。AW 的做法是拿「代数 oracle 之间可以证出的
分离」来造这个 `S`——那是后面的实质工作，这里只登记命题，不假装证过。 -/

/-- **诊断项（不是成就）**：存在代数化但不相对化的命题族。

⚠️ 2026-12-02 更正（S2-N109 机检）：这条**三行就证得出来**，取 `S := fun _ => False`
（`AlgWorldSeparation.algebrizing_not_impl_relativizing_trivially`）。
所以它说明的**不是**「AW 成立」，而是「软版 `Algebrizing` 弱到没有内容可以承载 AW」。
`Algebrizing` 漏了 `0 < nbits`（`nbits = 0` 时代数 oracle 退化成常值），
见 `AlgWorldSeparation.AlgebrizingPos` 与守门定理。
结论：**不得把此条当成就登记**，只能当退化性诊断。 -/
def Algebrizing_not_impl_relativizing : Prop :=
  ∃ S : OracleStatement, Algebrizing S ∧ ¬ Relativizing S

/-! ## §4 一个真例子：`P^A ⊆ NP^A` 相对化、因而代数化

**诚实说明（必读）**：`P_oracle_subset_NP_oracle` 是**定义级平凡**——
项目里 `OracleNP A` 就定义为 `OracleP A ∪ …`，包含关系由 `Or.inl` 一步得到
（S2-N38 已记录过这个坑）。这里用它**只是为了验证框架能被填满**，
不是「我们证明了代数化世界里 `P ⊆ NP` 是结构定理」；它不含任何数学内容。 -/

/-- `P^A ⊆ NP^A` 作为一个关于 oracle 的命题（命题族）。 -/
def subsetStatement : OracleStatement := fun A => OracleP A ⊆ OracleNP A

/-- 它是相对化的：对每个 `A` 都由定义级平凡给出。 -/
theorem subsetStatement_relativizing : Relativizing subsetStatement :=
  fun A => P_oracle_subset_NP_oracle A

/-- 于是它也代数化（§2 的直接应用）。**同样只是定义级平凡**。 -/
theorem subsetStatement_algebrizing : Algebrizing subsetStatement :=
  relativizing_implies_algebrizing subsetStatement_relativizing

end PvsNP
