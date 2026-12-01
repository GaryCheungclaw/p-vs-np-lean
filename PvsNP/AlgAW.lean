/-
  PvsNP/AlgAW.lean

  代数世界**内部**的搬运：`AlgebrizingOnAlg`（S2-N59）。

  今天的账：
  * 软版 `Algebrizing`（`AlgStatement.lean`）太松：`A` 可以是任意 oracle，
    完全不要求 `A` 与被搬过去的代数 oracle 有任何关系；
  * 锋利版 `AlgebrizingSharp`（`AlgSharp.lean`）也太松：`AlgSharpCounter.lean`
    用完全非代数的 `⊥` 绕过去了。AW 的真正意思介于两者之间：
    **被搬运的 `A` 本身就是代数 oracle**。

  本文件补这个「只在代数世界内部搬运」的口径，并证明它对机器命题真能用。

  §1  `IsAlgOracle`：`O` 是某个 `f` 在**固定** `(p, nbits)` 下的位编码代数 oracle。
      上游 `AlgClasses.IsAlgebraicOracle` 是**不固定参数**的版本；这里复用它的
      桥接 `IsAlgOracle.toAlgebraicOracle`，不重造那个定义。
  §2  `AlgebrizingOnAlg`（**弱**：无条件点一致）及其退化性
      + `AlgebrizingOnAlgAsked`（**强**：只在机器实际问到的点上一致，机器相对）
  §3  `machineStatement_algebrizingOnAlg`（弱）+ `machineStatement_algebrizingOnAlgAsked`
      （强，真内容：走 `machineStatement_transfer` / `QTree.eval_congr`）
  §4  三条关系（**结论与卡片预期不一致的地方都点名了**）：
      1. `OnAlg → Sharp`：**不成立**（弱版：`S := (· = ⊤)`；强版同样不成立）
      2. `Sharp → OnAlg`：弱版平凡成立；**强版不成立**
         （反例 `S := botStatement` 配 `t = 0`：Sharp 的结论只搬「同一个 `f`」，
          Asked 要跨 `f → g`，Sharp 做不到）
      3. `Algebrizing → OnAlg`：**成立**（强版也成立，一致性前提根本用不上）

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgSharp
import PvsNP.AlgSharpCounter

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-- 恒 `true` 的 oracle（Sharp 反例里要用的、非代数的那个 `A`）。 -/
def topOracle : List Bool → Bool := fun _ => true

/-! ## §1 代数 oracle 类（固定 `(p, nbits)`） -/

/-- 「`O` 是某个布尔函数在固定 `(p, nbits)` 下的位编码代数 oracle」。
    参数 `p, nbits` 是**固定**的：这是「同一个代数世界内部」的意思。
    上游 `IsAlgebraicOracle` 允许 `p, nbits` 随便跑，见下面的桥接。 -/
def IsAlgOracle (p nbits : ℕ) [Fact p.Prime] (O : List Bool → Bool) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → Bool) → Bool), O = algOracleBit p nbits m f

/-- 每个 `algOracleBit` 都在这个类里（定义即证）。 -/
theorem isAlgOracle_algOracleBit (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) :
    IsAlgOracle p nbits (algOracleBit p nbits m f) :=
  ⟨m, f, rfl⟩

/-- **复用上游**：固定参数版 ⟹ `AlgClasses.IsAlgebraicOracle`（不固定参数版）。 -/
theorem IsAlgOracle.toAlgebraicOracle {p nbits : ℕ} [Fact p.Prime] {O : List Bool → Bool}
    (h : IsAlgOracle p nbits O) : IsAlgebraicOracle O := by
  obtain ⟨m, f, hO⟩ := h
  exact ⟨p, nbits, m, (Fact.out : p.Prime), f, hO⟩

/-! ## §2 只在代数世界内部搬运

### §2a 弱版（无条件点一致）—— 标「弱」

卡片允许的第一个选项：直接要求两份代数 oracle 在**所有**点上一致。
这个前提强到 `funext` 就给出 `algOracleBit … f = algOracleBit … g`，
于是结论只是拿等号改写一下。它**是恒真式**（`algebrizingOnAlg_trivial`），
所以这里明说它丢了什么：

**丢掉的东西**：`f ≠ g` 但「机器只问到两者一致的那几个点」这种情形完全没被覆盖。
弱版把 AW 真正有意思的搬运（两份不同的代数 oracle 在实际查询路径上吻合）
排除掉了，只剩「同一个函数」这一种退化情形。

强版必须带机器、带「asked」，见 §2b。 -/

/-- **弱版**：两份代数 oracle 在**每个**点上都一致时才允许搬 `S`。
    （退化：前提已经把两者变成同一个函数，见 `algebrizingOnAlg_trivial`。） -/
def AlgebrizingOnAlg (S : OracleStatement) : Prop :=
  ∀ (p nbits m : ℕ) [Fact p.Prime], 0 < nbits →
    ∀ (f g : (Fin m → Bool) → Bool),
      (∀ w : List Bool, algOracleBit p nbits m f w = algOracleBit p nbits m g w) →
      S (algOracleBit p nbits m f) → S (algOracleBit p nbits m g)

/-- **弱版是恒真式**：任何 `S` 都满足它（前提等价于两个 oracle 相等）。 -/
theorem algebrizingOnAlg_trivial (S : OracleStatement) : AlgebrizingOnAlg S := by
  intro p nbits m _ _ f g h hS
  have hfg : algOracleBit p nbits m f = algOracleBit p nbits m g := funext h
  rw [hfg] at hS
  exact hS

/-! ### §2b 强版（只在机器实际问到的点上一致）

卡片原本想要的形状：但「asked」必须挂在具体的机器 `M`、步数 `t`、配置 `c` 上
（`asked` 是 `QTree` 的函数，脱离机器没有定义）。所以这个口径是**机器相对**的：
`AlgebrizingOnAlgAsked M t c S`。

`0 < nbits` 不是装饰：`nbits = 0` 时查询编码没有位下标、位编码口径退化；
下面的 `Sharp → Asked` 桥（若要证）也需要它（`algOracle_at_cube_bit0` 要求 `0 < nbits`）。 -/

/-- **强版（AW 口径）**：`S` 在两份代数 oracle 之间，只要在**机器 `M` 从 `c`
    出发、`t` 步内实际问到的点**上一致，就能搬。量化范围只到 `algOracleBit`。 -/
def AlgebrizingOnAlgAsked {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ)
    (c : OCfg Q Γ) (S : OracleStatement) : Prop :=
  ∀ (p nbits m : ℕ) [Fact p.Prime], 0 < nbits →
    ∀ (f g : (Fin m → Bool) → Bool),
      (∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
          algOracleBit p nbits m f w = algOracleBit p nbits m g w) →
      S (algOracleBit p nbits m f) → S (algOracleBit p nbits m g)

/-! ## §3 机器命题满足它（**这张卡的价值所在**） -/

/-- 机器命题满足**弱版**（由恒真式；弱版本身没内容，登记方向）。 -/
theorem machineStatement_algebrizingOnAlg {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (t : ℕ) (c : OCfg Q Γ) :
    AlgebrizingOnAlg (machineStatement M t c) :=
  algebrizingOnAlg_trivial _

/-- **机器命题满足强版，无条件**。这就是「`AlgebrizingOnAlgAsked` 前提非空」的证据：
    对任意 `M, t, c` 都成立——机器在 `t` 步内的输出只依赖被问到的点
    （`QTree.eval_congr` → `machineStatement_transfer`）。 -/
theorem machineStatement_algebrizingOnAlgAsked {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ) :
    AlgebrizingOnAlgAsked M t c (machineStatement M t c) := by
  intro p nbits m _ _ f g h hS
  exact (machineStatement_transfer M t c (algOracleBit p nbits m f)
    (algOracleBit p nbits m g) h).mp hS

/-! ## §4 三条关系 -/

/-! ### 辅助：恒 `true` 的 oracle 不是代数 oracle -/

/-- 任何「有位宽」的代数 oracle 在空串上答 `false`。 -/
theorem algOracleBit_nil {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) : algOracleBit p nbits m f [] = false := by
  simp [algOracleBit, decQuery, Nat.ne_of_gt hnb]

/-- 没有代数 oracle 等于 `⊤`（恒 `true`）：它在空串上答 `false`。 -/
theorem algOracleBit_ne_top (p nbits m : ℕ) [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) : algOracleBit p nbits m f ≠ topOracle := by
  intro h
  have hnil := algOracleBit_nil (p := p) (nbits := nbits) (m := m) hnb f
  have : algOracleBit p nbits m f [] = topOracle [] := congrFun h []
  rw [hnil] at this
  simp [topOracle] at this

/-- **`S := (· = ⊤)` 违反 Sharp**：`⊤` 在立方体点上等于常 `true` 的 `f`，
    但常 `true` 的 `f` 的代数 oracle 不是 `⊤`。 -/
theorem topStatement_not_algebrizingSharp :
    ¬ AlgebrizingSharp (fun O : List Bool → Bool => O = topOracle) := by
  intro h
  have hconcl : (fun O : List Bool → Bool => O = topOracle)
      (algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => true)) :=
    h topOracle 2 1 0 (fun _ : Fin 0 → Bool => true) (fun _ => rfl) rfl
  exact algOracleBit_ne_top 2 1 0 (by norm_num) _ hconcl

/-! ### 关系 1：`OnAlg → Sharp` —— **不成立**

原因（点名）：两个 OnAlg 口径都只比较**两份代数 oracle**，从不约束 `S` 在任何
非代数 `A` 上的取值；而 Sharp 的前提允许**任意** `A`（只要求在立方体点上等于 `f`）。
下面的 `S := (· = ⊤)`（`⊤` 恒 `true`，永远不是代数 oracle）：
* 弱版：恒真式对任何 `S` 成立（`algebrizingOnAlg_trivial`），当然包括它；
* 强版：前提 `S (alg f)` 恒假（`algOracleBit_ne_top`），空前提成立；
* 但 Sharp 不成立（`topStatement_not_algebrizingSharp`）。 -/

/-- 弱版 → Sharp 不成立。 -/
theorem algebrizingOnAlg_not_imply_sharp :
    ¬ (∀ S : OracleStatement, AlgebrizingOnAlg S → AlgebrizingSharp S) := by
  intro h
  exact topStatement_not_algebrizingSharp (h _ (algebrizingOnAlg_trivial _))

/-- **强版 → Sharp 不成立**：对任意机器 `M, t, c`，`S := (· = ⊤)` 满足 Asked 版
    （`S (alg f)` 恒假），却违反 Sharp。 -/
theorem algebrizingOnAlgAsked_not_imply_sharp {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ) :
    ∃ S : OracleStatement, AlgebrizingOnAlgAsked M t c S ∧ ¬ AlgebrizingSharp S := by
  refine ⟨fun O => O = topOracle, ?_, topStatement_not_algebrizingSharp⟩
  intro p nbits m _ hnb f g _ hS
  exact absurd hS (algOracleBit_ne_top p nbits m hnb f)

/-! ### 关系 2：`Sharp → OnAlg` —— 弱版平凡成立，**强版不成立**

**为什么不成立（要点名）**：Sharp 的结论永远是 `S (algOracleBit … f)`——用的还是
前提里那个 `f`。它只能说「从承载 `f` 的任意 `A` 搬到 `f` 的代数 oracle」，
**从来不能从 `f` 的代数 oracle 搬到 `g` 的代数 oracle**（那需要 `ExtendsOnCube (alg f) … g`，
而 `alg f` 在立方体点上是 `f`，于是只能 `f = g`）。
Asked 版恰恰要跨 `f → g` 的搬运。反例：`S := botStatement`（`S A ↔ A = ⊥`），
它满足 Sharp（`AlgSharpCounter.botStatement_algebrizingSharp`），
但 `t = 0` 时 `asked = []`，前提空，Asked 就退化成「对所有 `f g` 都能搬」，
取 `f = 常 false`（其代数 oracle 是 `⊥`）与 `g = 常 true` 立刻失败。 -/

/-- `unfold 0 c` 是叶子，`asked` 为空。 -/
theorem asked_unfold_zero {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (c : OCfg Q Γ)
    (O : List Bool → Bool) : (M.unfold 0 c).asked O = [] := rfl

/-- Sharp ⟹ 弱版（弱版恒真，这条只是登记方向，不含信息）。 -/
theorem sharp_implies_algebrizingOnAlg {S : OracleStatement} (_h : AlgebrizingSharp S) :
    AlgebrizingOnAlg S :=
  algebrizingOnAlg_trivial S

/-- **Sharp → 强版 不成立**：反例 `S := botStatement`，机器取 `t = 0`。 -/
theorem sharp_not_imply_algebrizingOnAlgAsked {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (c : OCfg Q Γ) :
    ∃ S : OracleStatement, AlgebrizingSharp S ∧ ¬ AlgebrizingOnAlgAsked M 0 c S := by
  refine ⟨botStatement, botStatement_algebrizingSharp, ?_⟩
  intro h
  have hS : botStatement (algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => false)) :=
    algOracleBit_const_false 2 1 0
  have hbad := h 2 1 0 (by norm_num) (fun _ : Fin 0 → Bool => false)
    (fun _ : Fin 0 → Bool => true)
    (fun w hw => absurd hw (by simp [asked_unfold_zero M c])) hS
  have hpt : algOracleBit 2 1 0 (fun _ : Fin 0 → Bool => true) [false] = botOracle [false] :=
    congrFun hbad [false]
  rw [algOracleBit_true_query] at hpt
  simp [botOracle] at hpt

/-! ### 关系 3：`Algebrizing → OnAlg` —— **成立**（强版也成立）

软版对**任意** `A`（含 `A := algOracleBit … f`）都允许搬，一致性前提根本用不上。 -/

/-- **软版 ⟹ 强版**（一致性前提完全不用）。 -/
theorem algebrizing_implies_algebrizingOnAlgAsked {S : OracleStatement}
    (h : Algebrizing S) {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ)
    (c : OCfg Q Γ) : AlgebrizingOnAlgAsked M t c S := by
  intro p nbits m _ _ f g _ hS
  exact h (algOracleBit p nbits m f) p nbits m g hS

/-- 软版 ⟹ 弱版（恒真式；方向登记，别当信息）。 -/
theorem algebrizing_implies_algebrizingOnAlg {S : OracleStatement} (_h : Algebrizing S) :
    AlgebrizingOnAlg S :=
  algebrizingOnAlg_trivial S

/-! ## §5 小结（注释，不占定理）

* 弱版 `AlgebrizingOnAlg` **没有内容**（`algebrizingOnAlg_trivial`）：
  它把前提收紧成「两个 oracle 相等」，AW 的全部分量都丢了。
* 强版 `AlgebrizingOnAlgAsked` 有真内容：机器命题无条件满足它（§3），
  且它**与 Sharp 互不蕴含**（关系 1、2 都不成立）、被软版蕴含（关系 3）。
  所以它确实落在卡片想要的区间里：比 Sharp 松（不要求任意 `A`），
  比软版紧（`A` 必须是代数 oracle）。
* 一个意外收获：**Sharp 比预想的更窄**——它只能把 `S` 从承载 `f` 的 `A` 搬到
  `f` 自己的代数 oracle，没法跨到另一个 `g`。这正是「代数世界内部搬运」需要
  独立定义、而不是拿 Sharp 顶替的原因。 -/

end PvsNP
