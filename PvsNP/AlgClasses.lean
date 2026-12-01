/-
  PvsNP/AlgClasses.lean

  把代数 oracle 插进 `P^A` / `NP^A`（S2-N41，三块零件的第一次拼装）。

  前置零件：
  * `AlgModel`       —— 低次（多线性）扩展 `mulExt`，立方体点 `cubePt`
  * `AlgOracleBit`   —— 位编码代数 oracle `algOracleBit` + 语义 `algOracleBit_cube`
  * `OracleMono`     —— oracle 替换引理 `otm_congruent`（按 `asked` 口径）

  本文件只做「焊」，不重证任何上游结论：

  §1  `AlgP` / `AlgNP`：把 `algOracleBit` 塞进现成的 `OracleP` / `OracleNP`
  §2  `algOracle_congruent`：**核心**。两个函数扩展在 `M` 会问到的点上一致
      ⇒ 机器逐字相同。直接套 `otm_congruent`。
  §3  语义版：立方体点上第 0 位的回答到底是什么（`f x` 与「第 0 位」的关系照实写）
  §4  边界登记：`AlgCollapse` / `IsAlgebraicOracle` / `Algebrizes`
      ——**三条都是假设形状，不是定理**。

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgOracleBit
import PvsNP.OracleMono

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 代数化世界里的 `P` 和 `NP`

定义即「`P` / `NP` 的机器 + `f` 的低次扩展（位编码口径）」。
`AlgP`、`AlgNP` 的**全部内容**就是 `OracleP` / `OracleNP` 在 oracle 参数上做了特化；
这里不引入任何新的计算模型。 -/

/-- 代数 oracle 世界里的 `P`：`P` 的机器，oracle 取 `f` 的低次扩展的位编码。 -/
noncomputable def AlgP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    Set Language :=
  OracleP (algOracleBit p nbits m f)

/-- 代数 oracle 世界里的 `NP`：同样只把 oracle 换成 `f` 的位编码低次扩展。 -/
noncomputable def AlgNP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    Set Language :=
  OracleNP (algOracleBit p nbits m f)

/-- **定义级平凡**：`AlgP ⊆ AlgNP`。
    这**不是**结构定理、不含任何数学内容——项目对 `OracleNP` 的定义就是
    `OracleP ∪ OracleNPSlice`，包含关系由 `Or.inl` 一步得到（与无 oracle 的
    `P ⊆ NP` 同理）。不要把它包装成「代数化世界保持了 P⊆NP」这类结论。 -/
theorem AlgP_subset_AlgNP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    AlgP p nbits m f ⊆ AlgNP p nbits m f :=
  fun _ h => Or.inl h

/-! ## §2 核心：一致于「会问到的点」⇒ 同一个 oracle

这是本卡唯一的真内容，且**不是新证明**：上游 `otm_congruent`（`OracleMono.lean`）
已经证明了「`A`、`B` 只在机器实际查询过的串上一致 ⇒ `orun` 逐字相同」。
代数世界只是把 `A`、`B` 具体化为两个位编码 oracle，假设形状（按 `asked` 写）与
`otm_congruent` 完全一致，因此直接套用，一行收口。 -/

/-- 若 `f` 与 `g` 的低次扩展在所有 `M` 于 `t` 步内会问到的点上取值相同，
    则 `M` 在两个代数 oracle 下的状态、头、纸带、缓冲区**逐字相同**。

    `hm` / `hnb` 是为了与 `AlgP` / `AlgNP` 的参数形状对齐（`m > 0`、`nbits > 0`
    是位编码 oracle 有意义的自然前提），本定理本身不需要它们。 -/
theorem algOracle_congruent {m : ℕ} (p nbits : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hnb : 0 < nbits) (f g : (Fin m → Bool) → Bool) {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
           algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    M.orun (algOracleBit p nbits m f) t c = M.orun (algOracleBit p nbits m g) t c :=
  otm_congruent M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c h

/-- 判定形式：同样的假设下，接受/拒绝结论不变（`orun` 相等的直接推论）。 -/
theorem algOracle_congruent_accepts {m : ℕ} (p nbits : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hnb : 0 < nbits) (f g : (Fin m → Bool) → Bool) {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
           algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    ((M.orun (algOracleBit p nbits m f) t c).cfg.state = M.accept) ↔
      ((M.orun (algOracleBit p nbits m g) t c).cfg.state = M.accept) := by
  rw [algOracle_congruent p nbits hm hnb f g M t c h]

/-! ## §3 语义版：立方体点上第 0 位回答的究竟是什么

**诚实说明（重要）**：位编码 oracle 在 `j = 0` 分支回答的**不是** `f x` 这个 `Bool`，
而是

    ((if f x then (1 : ZMod p) else 0 : ZMod p)).val.testBit 0

即「把 `f x` 变成 `ZMod p` 里的 `1/0`，取它 `val` 的第 0 位」。
在 `p` 为素数（故 `p ≥ 2`）时，`(1 : ZMod p).val = 1`、`0.val = 0`，
而 `1.testBit 0 = true`、`0.testBit 0 = false`，所以两者**命题相等**——
但这是需要用到「`p ≥ 2`」的一步推理，**不是** `rfl` / 定义等同。

另一条必须点名的差别：对 `j ≥ 1`，立方体点上的回答恒为 `false`
（因为 `val ∈ {0,1} < 2^j`），也就是说**只有第 0 位承载 `f x`**；
「一次域元素查询」的信息被摊在 `nbits` 个位上，但其中至多第 0 位非零。
这正是位编码口径与「一次答一个域元素」的区别，不能当同一回事。 -/

/-- 在立方体点上，位编码代数 oracle 第 `0` 位的回答等于 `f x` 本身。 -/
theorem algOracle_at_cube_bit0 {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    algOracleBit p nbits m f (encQuery p nbits m (cubePt (R := ZMod p) x) 0) = f x := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [algOracleBit_cube hp hnb f x 0 (by omega)]
  cases h : f x
  · simp
  · have hlt : (1 : ℕ) < p := (Fact.out : p.Prime).one_lt
    simp [@ZMod.val_one p ⟨hlt⟩]

/-- 同一事实的「中间形态」：第 0 位回答就是那个 `.val.testBit 0`，不做化简。
    保留它，是为了让人一眼看到 §3 上文点名的差别，而不是被 `= f x` 抹平。 -/
theorem algOracle_at_cube_bit0_raw {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    algOracleBit p nbits m f (encQuery p nbits m (cubePt (R := ZMod p) x) 0)
      = ((if f x then (1 : ZMod p) else 0)).val.testBit 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  exact algOracleBit_cube hp hnb f x 0 (by omega)

/-! ## §4 边界登记（三条命题，**均非定理**）

下面三条都是 `def … : Prop`：可以**假设**，永远不会被断言。
它们标记的是「代数化纲领里真正需要证明、目前没有证明」的三个位置。 -/

/-- `AlgP = AlgNP`：代数化世界在参数 `(p, nbits, m, f)` 处的**坍缩命题**。
    **现在是假设不是结论**——它就是「代数 oracle 下 P=NP」。只有当有人给出
    `f` 的多项式级仿真/求值算法（或反证某个 `f` 使两者不等）时，它才可能变成定理。 -/
def AlgCollapse (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) : Prop :=
  AlgP p nbits m f = AlgNP p nbits m f

/-- 「`A` 是某个布尔函数低次扩展的位编码」。
    **现在是假设不是结论**：给定任意 `List Bool → Bool`，判定它是否来自某个
    `(p, nbits, m, f)` 是一个真正的刻画问题（等价于问它是否满足 `decQuery`/`encQuery`
    的往返契约），没有一般判定算法；这里只登记「它属于这个类」这个谓词本身。 -/
def IsAlgebraicOracle (A : List Bool → Bool) : Prop :=
  ∃ (p nbits m : ℕ) (hp : p.Prime) (f : (Fin m → Bool) → Bool),
    A = @algOracleBit p nbits m ⟨hp⟩ f

/-- 代数化蕴含式的**占位形状**：`statement` 对任意代数 oracle 参数都成立。
    **现在是假设不是结论**，而且这个形状还不够锋利——`statement : Prop` 里没有
    oracle 参数，所以它目前实质上只说「`statement` 在任意（非空）代数世界里为真」。
    真正想表达的是「`statement` 对代数 oracle **相对化**」（即对每个 `A` 有
    `statement A → statement (algOracleBit …)`），那需要让 `statement` 显式带上
    oracle 参数；留作下一步，不在这里假装已经做到。 -/
def Algebrizes (statement : Prop) : Prop :=
  ∀ (p nbits m : ℕ) (_ : p.Prime) (f : (Fin m → Bool) → Bool), statement

end PvsNP
