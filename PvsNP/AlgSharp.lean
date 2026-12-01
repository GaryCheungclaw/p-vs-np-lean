/-
  PvsNP/AlgSharp.lean

  把 `AlgStatement.Algebrizing`（软版）修**锋利**（S2-N52）。

  软版说的是：「`S` 在**任意** oracle `A` 处成立 ⟹ `S` 在所有代数 oracle 处成立」。
  它根本没要求 `A` 与 `f` 有关系，因此比 Aaronson–Wigderson 的原意弱得多。
  AW 的意思是：**当 `A` 已经是 `f` 的扩展时**，把 `S` 搬到 `A` 的代数化版本上才行。

  §1  `ExtendsOnCube`：`A` 在立方体点上等于 `f`（位编码口径：问第 0 位）
      + `algOracleBit` 自己就是 `f` 的扩展（所以前提非空）
  §2  `AlgebrizingSharp`：多一个 `ExtendsOnCube` 前提的锋利版
  §3  关系定理：
      - `relativizing_implies_algebrizingSharp`（成立）
      - `algebrizing_implies_algebrizingSharp`（成立：软版扔掉一个前提就得到锋利版）
      - `sharp_implies_algebrizing`（**不成立**，见 §3 注释）+
        能成立的替代 `algebrizing_of_sharp_of_witness`
  §4  一条**无隐藏前提**的搬运定理：`StableOnAsked` 显式写出来，
      并用 `machineStatement`（机器在 `t` 步后接受）实例化，证明该前提非空。

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgStatement
import PvsNP.AlgClasses

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 `A` 是 `f` 的扩展（在立方体点上）

位编码口径下「问 `f(x)`」只有一个办法：问第 0 位。所以「`A` 承载 `f` 的全部信息」
就写成：对每个立方体点 `x`，`A` 在第 0 位查询串上的回答等于 `f x`。

注意 `cubePt` 是多态的（`Fin m → R`），这里固定 `R := ZMod p`，
因为查询编码 `encQuery` 的载荷就是 `ZMod p` 的元素。 -/

/-- `A` 在立方体点上等于 `f`：即 `A` 至少承载了 `f` 的全部信息。 -/
def ExtendsOnCube (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x : Fin m → Bool,
    A (encQuery p nbits m (cubePt (R := ZMod p) x) 0) = f x

/-- `ExtendsOnCube` 的展开式（定义等同，登记成 `↔` 方便 `rw`）。 -/
theorem extendsOnCube_iff {A : List Bool → Bool} {p nbits m : ℕ} [Fact p.Prime]
    {f : (Fin m → Bool) → Bool} :
    ExtendsOnCube A p nbits m f
      ↔ ∀ x : Fin m → Bool,
          A (encQuery p nbits m (cubePt (R := ZMod p) x) 0) = f x :=
  Iff.rfl

/-- **前提非空**：代数 oracle 自己就是 `f` 的扩展（`nbits > 0` 时）。
    这条说明 §2 的锋利版不是「空前提的假锋利」：至少每个 `f` 都有一个扩展者。 -/
theorem algOracleBit_extends_cube {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) :
    ExtendsOnCube (algOracleBit p nbits m f) p nbits m f :=
  fun x => algOracle_at_cube_bit0 hnb f x

/-- 两个都扩展 `f` 的 oracle 在立方体点第 0 位上彼此一致（传递性推论）。 -/
theorem extends_cube_agree {A B : List Bool → Bool} {p nbits m : ℕ} [Fact p.Prime]
    {f : (Fin m → Bool) → Bool}
    (hA : ExtendsOnCube A p nbits m f) (hB : ExtendsOnCube B p nbits m f)
    (x : Fin m → Bool) :
    A (encQuery p nbits m (cubePt (R := ZMod p) x) 0)
      = B (encQuery p nbits m (cubePt (R := ZMod p) x) 0) := by
  rw [hA x, hB x]

/-! ## §2 锋利版代数化 -/

/-- **锋利版代数化**：只有当 `A` 真的是 `f` 的扩展时，
    才允许把 `S` 从 `A` 搬到 `A` 的代数化版本（`algOracleBit p nbits m f`）上。 -/
def AlgebrizingSharp (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
      (f : (Fin m → Bool) → Bool),
    ExtendsOnCube A p nbits m f → S A → S (algOracleBit p nbits m f)

/-! ## §3 两条关系定理 + 一条诚实的不成立

方向要理清：**软版是更强的假设**（前提更少），锋利版是**更弱的假设**。
因此 `Algebrizing S → AlgebrizingSharp S` 成立（扔掉 `ExtendsOnCube` 前提即可）；
反方向 `AlgebrizingSharp S → Algebrizing S` **不成立**：
锋利版允许 `S` 的真只在「没有任何扩展见证」的 oracle 上成立，
而软版要求对**任意** `A` 都能搬——中间缺的正是「把 `S A` 换成一个扩展 oracle 上的真」
这一步。下面给能成立的最强替代（把这一步显式写成前提）。 -/

/-- 相对化的命题在锋利版下依然自动代数化（`ExtendsOnCube` 前提根本用不上）。 -/
theorem relativizing_implies_algebrizingSharp {S : OracleStatement}
    (h : Relativizing S) : AlgebrizingSharp S :=
  fun _A p nbits m _ f _ _ => h (algOracleBit p nbits m f)

/-- 软版 ⟹ 锋利版：锋利版只是软版扔掉 `ExtendsOnCube` 前提的版本。 -/
theorem algebrizing_implies_algebrizingSharp {S : OracleStatement}
    (h : Algebrizing S) : AlgebrizingSharp S :=
  fun A p nbits m _ f _ hA => h A p nbits m f hA

/-- **搭桥前提**：`S` 在**每个** oracle 处成立时，都能找到一个
    「`f` 的扩展者且 `S` 仍成立」的 oracle。

    这正是软版比锋利版多出来的那部分内容：软版对任意 `A` 直接搬，
    锋利版只对扩展者搬，所以要从锋利版回到软版，必须先把 `A` 换成扩展者
    而 `S` 不失真。**没有这条，`AlgebrizingSharp S → Algebrizing S` 不可证。** -/
def HasExtensionWitness (S : OracleStatement) : Prop :=
  ∀ (A : List Bool → Bool) (p nbits m : ℕ) [Fact p.Prime]
      (f : (Fin m → Bool) → Bool),
    S A → ∃ A' : List Bool → Bool, ExtendsOnCube A' p nbits m f ∧ S A'

/-- **能成立的替代**：锋利版 + 搭桥前提 ⟹ 软版。 -/
theorem algebrizing_of_sharp_of_witness {S : OracleStatement}
    (h : AlgebrizingSharp S) (hw : HasExtensionWitness S) : Algebrizing S :=
  fun A p nbits m _ f hA =>
    let ⟨A', hExt, hA'⟩ := hw A p nbits m f hA
    h A' p nbits m f hExt hA'

/-! ## §4 一条无隐藏前提的搬运定理

锋利版的用途是「`S` 在 `f` 与 `g` 的代数 oracle 之间互搬」。真正能搬的条件是
**`S` 只看机器会问到的点**——这条必须显式写成 `StableOnAsked`，不许藏。

下面给出三层，全部真定理：
1. `StableOnAsked`：显式前提本体。
2. `sharp_transfer`：锋利版语境下的搬运（前提就是 `StableOnAsked` + 一致性）。
3. `machineStatement`：以「机器 `t` 步后是否接受」为内容的命题族。
   `machineStatement_stable` 证明它的 `StableOnAsked` **无条件成立**
   （走 `QTree.eval_congr`），所以第 2 层对它是真能用的，不是空话。 -/

/-- **显式前提**：`S` 在「机器 `M` 会问到的点完全相同」的两个 oracle 之间不动。
    这是搬 `S` 所必需的全部内容，显式写出，藏不得。 -/
def StableOnAsked {Q Γ : Type} [DecidableEq Q] (S : OracleStatement)
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ) (O : List Bool → Bool) : Prop :=
  ∀ O' : List Bool → Bool,
    (∀ w ∈ (M.unfold t c).asked O, O w = O' w) → (S O ↔ S O')

/-- **搬运定理**：`StableOnAsked` + 「两个代数 oracle 在会问到的点上一致」
    ⟹ `S` 从 `f` 的代数 oracle 搬到 `g` 的代数 oracle。前提全部显式。 -/
theorem sharp_transfer {S : OracleStatement} {m : ℕ} (p nbits : ℕ) [Fact p.Prime]
    {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (f g : (Fin m → Bool) → Bool)
    (hstab : StableOnAsked S M t c (algOracleBit p nbits m f))
    (hS : S (algOracleBit p nbits m f))
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
          algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    S (algOracleBit p nbits m g) :=
  (hstab _ h).mp hS

/-- 「机器 `M` 从 `c` 出发、`t` 步后接受」这个命题，作为一族关于 oracle 的命题。 -/
def machineStatement {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (t : ℕ) (c : OCfg Q Γ) : OracleStatement :=
  fun O => (M.orun O t c).cfg.state = M.accept

/-- **无条件搬运**：机器命题在「会问到的点一致」时完全不变（不需要任何前提）。 -/
theorem machineStatement_transfer {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (t : ℕ) (c : OCfg Q Γ) (O O' : List Bool → Bool)
    (h : ∀ w ∈ (M.unfold t c).asked O, O w = O' w) :
    machineStatement M t c O ↔ machineStatement M t c O' := by
  have key : decide ((M.orun O t c).cfg.state = M.accept)
      = decide ((M.orun O' t c).cfg.state = M.accept) := by
    rw [← M.unfold_eval O t c, ← M.unfold_eval O' t c]
    exact QTree.eval_congr (M.unfold t c) O O' h
  exact decide_eq_decide.mp key

/-- 机器命题满足 `StableOnAsked` **无条件**。 -/
theorem machineStatement_stable {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (t : ℕ) (c : OCfg Q Γ) (O : List Bool → Bool) :
    StableOnAsked (machineStatement M t c) M t c O :=
  fun O' h => machineStatement_transfer M t c O O' h

/-- 把 §4 的两块接起来：机器命题在两份代数 oracle 之间搬运，前提只剩一致性。 -/
theorem machineStatement_sharp_transfer {m : ℕ} (p nbits : ℕ) [Fact p.Prime]
    {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (f g : (Fin m → Bool) → Bool)
    (hS : machineStatement M t c (algOracleBit p nbits m f))
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
          algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    machineStatement M t c (algOracleBit p nbits m g) :=
  sharp_transfer p nbits M t c f g (machineStatement_stable M t c _) hS h

end PvsNP
