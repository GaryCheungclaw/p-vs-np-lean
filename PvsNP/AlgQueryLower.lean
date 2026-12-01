/-
  PvsNP/AlgQueryLower.lean   （S2-N120）

  代数 oracle 的**位查询下界核心一块**。

  ## 诚实边界（先读这段）

  **这不是 AW（Aaronson–Wigderson）查询下界的 Lean 版。** 真正的 AW 下界需要：
  * 对任意 `f`、任意代数化查询模型，一个 `2^m` 级（或 `Ω(m)` 位）的**一般**查询下界；
  * 「代数化相对化」的语义层（`Algebrizing` 目前只是软版 / 占位，见 `AlgClasses.§4`
    与 S2-N109 的 `AlgWorldSeparation`）；
  * 把「一次查询一个域元素」摊到 `m·nbits` 个位上的代价记账（`encQuery_bit_cost`）。

  本文件只交**一句话的核心**：

      若机器在两个 oracle 下的输出不同，则它的查询路径上必然有一个查询串，
      两个 oracle 在该串上给出不同答案；该串能解码时，解码出的点上两个低次扩展不同；
      若这个点恰是立方体点，则两个布尔函数在该点上不同。

  即 **「差异必被问到；不查就问不出来」**。这是 AW 下界的唯一实质，但只是其中一块。

  因此本文件**不能**用来声称 `¬ Algebrizing (P ≠ NP)`，也不能推出任何 `P ≠ NP` 方向的
  结论。它证明的是「一次有限运行的路径级必要性」，不是复杂度类定理。

  ## 与卡片的出入（照实登记）

  卡片 §2② 的措辞是「`f`、`g` 在 `y` 处不同且输出不同 ⇒ 解出 `y` 的查询串必在路径上」。
  这个**点级**措辞在一般情况下是**假的**：代数化查询算法恰恰可以查非立方体点 `x`
  （两个扩展在那里就不同），而不必查 `y` 的编码；`nbits = 0` 时更是所有编码都塌成 `[]`
  （本文件 §6 的 `zero_nbits_misses_difference_at_point` 给了显式反例）。
  本文件因此证明的是**正确且可证的版本**：必被问到的是「两个扩展取值不同的某个点」，
  而不是「`y` 本身」；只有当解码点恰是立方体点 `cubePt z` 时，才能说布尔函数在 `z` 处不同，
  而 `z` 未必等于那个 `y`。`differs_at_iff_queried` 的文档里写清了这一点。

  零 `sorry` / `admit` / 新 `axiom`；只新建本文件，不改任何已存在文件。
  公理只允许 `propext` / `Classical.choice` / `Quot.sound`（由 Mathlib 的使用自然引入）。
-/
import PvsNP.AlgClasses
import PvsNP.AlgQueryBound
import PvsNP.AlgOracleCompute
import PvsNP.AlgWorldSeparation

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 两个 oracle 与「按点一致」的两种写法

`oracle` 是 `List Bool → Bool`，机器问的是**编码后的查询串**。两种「一致」要分开：

* `AgreeOnQueries`：两个 oracle 在**会问到的串**上取值相同（最弱，字符串级）。
* `AgreeOnPoints`：两个函数在所有可解码查询**解出的点上**扩展值相同（语义级）。

后者强于前者（同一串若能解码，扩展值相同 ⇒ 那一位相同；不能解码则两边都答 `false`），
`agree_on_points_forces_same` 就是把这一层翻译做出来。 -/

/-- 解码成功时，位编码 oracle 的回答就是「`f` 的低次扩展在解出点 `x` 的第 `j` 位」。 -/
theorem algOracleBit_of_decQuery {p nbits m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) (w : List Bool) (x : Fin m → ZMod p) (j : ℕ)
    (h : decQuery p nbits m w = some (x, j)) :
    algOracleBit p nbits m f w
      = (MvPolynomial.eval x (extPoly (m := m) (ZMod p) f)).val.testBit j := by
  unfold algOracleBit
  rw [h]

/-- 解码失败时 oracle 一律答 `false`（安全缺省，`algOracleBit` 的定义就是这样）。 -/
theorem algOracleBit_of_decQuery_none {p nbits m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) (w : List Bool)
    (h : decQuery p nbits m w = none) :
    algOracleBit p nbits m f w = false := by
  unfold algOracleBit
  rw [h]

/-- **语义一致 ⇒ 那一位相同**：同一解码点上两个扩展值相等，则 oracle 回答逐位相等。 -/
theorem algOracleBit_eq_of_eval_eq {p nbits m : ℕ} [Fact p.Prime]
    (f g : (Fin m → Bool) → Bool) {w : List Bool} {x : Fin m → ZMod p} {j : ℕ}
    (hdec : decQuery p nbits m w = some (x, j))
    (heval : MvPolynomial.eval x (extPoly (m := m) (ZMod p) f)
           = MvPolynomial.eval x (extPoly (m := m) (ZMod p) g)) :
    algOracleBit p nbits m f w = algOracleBit p nbits m g w := by
  rw [algOracleBit_of_decQuery f w x j hdec,
      algOracleBit_of_decQuery g w x j hdec, heval]

/-- 字符串级一致：两个 oracle 只在机器于 `t` 步内**实际会问到的串**上一致。 -/
def AgreeOnQueries {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ) : Prop :=
  ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
    algOracleBit p nbits m f w = algOracleBit p nbits m g w

/-- 语义级一致：每个会问到的串，**只要解码成功**，解出的点上两个扩展值就相等。
解码失败的串不作要求（两边都答 `false`）。这个假设比 `AgreeOnQueries` 好写，
因为它是关于函数 `f`、`g` 在域元素点上的值，而不是关于编码后的位串。 -/
def AgreeOnPoints {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ) : Prop :=
  ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
    ∀ (x : Fin m → ZMod p) (j : ℕ), decQuery p nbits m w = some (x, j) →
      MvPolynomial.eval x (extPoly (m := m) (ZMod p) f)
        = MvPolynomial.eval x (extPoly (m := m) (ZMod p) g)

/-! ## §2 ① 在会问到的点上一致 ⇒ 机器逐字相同

字符串级那一版**不是新证明**：它就是 `otm_congruent`（`OracleMono.lean`）在
`A := algOracleBit f`、`B := algOracleBit g` 处的特化（`AlgClasses.algOracle_congruent`
已经做过一次）。这里保留它，是为了让 §3 的语义级版本有一个统一的落点，
并且把「按点一致」这层翻译单独记一笔。 -/

/-- **① 字符串级**：两个 oracle 在会问到的串上一致 ⇒ 运行逐字相同。 -/
theorem agree_on_queries_forces_same {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : AgreeOnQueries M p nbits m f g t c) :
    M.orun (algOracleBit p nbits m f) t c = M.orun (algOracleBit p nbits m g) t c :=
  otm_congruent M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c h

/-- **① 语义级**：只要可解码查询解出的点上 `f`、`g` 的低次扩展一致，运行就逐字相同。

    证明就是把 `AgreeOnPoints` 翻译成 `AgreeOnQueries`：解码失败的串两边都答 `false`；
    解码成功的串用 `algOracleBit_eq_of_eval_eq`。 -/
theorem agree_on_points_forces_same {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : AgreeOnPoints M p nbits m f g t c) :
    M.orun (algOracleBit p nbits m f) t c = M.orun (algOracleBit p nbits m g) t c := by
  apply agree_on_queries_forces_same M p nbits m f g t c
  intro w hw
  cases hd : decQuery p nbits m w with
  | none =>
      rw [algOracleBit_of_decQuery_none f w hd, algOracleBit_of_decQuery_none g w hd]
  | some xj =>
      rcases xj with ⟨x, j⟩
      exact algOracleBit_eq_of_eval_eq f g hd (h w hw x j hd)

/-- ① 的判定形式（字符串级）：接受/拒绝结论不变。 -/
theorem agree_on_queries_forces_same_accepts {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : AgreeOnQueries M p nbits m f g t c) :
    ((M.orun (algOracleBit p nbits m f) t c).cfg.state = M.accept) ↔
      ((M.orun (algOracleBit p nbits m g) t c).cfg.state = M.accept) := by
  rw [agree_on_queries_forces_same M p nbits m f g t c h]

/-- ① 的判定形式（语义级）。 -/
theorem agree_on_points_forces_same_accepts {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : AgreeOnPoints M p nbits m f g t c) :
    ((M.orun (algOracleBit p nbits m f) t c).cfg.state = M.accept) ↔
      ((M.orun (algOracleBit p nbits m g) t c).cfg.state = M.accept) := by
  rw [agree_on_points_forces_same M p nbits m f g t c h]

/-! ## §3 ② 差异必被问到

这是本文件的实体。先在任意两个 `List Bool → Bool` oracle 上做（不涉及代数结构），
再落到 `algOracleBit`：见证查询必须解码到两个扩展取值不同的点；若该点还是立方体点，
则两个布尔函数在那里不同。 -/

/-- 两个 oracle 给出不同输出（同一输入、同一配置、同一步数）。 -/
def Distinguishes {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) : Prop :=
  M.orun A t c ≠ M.orun B t c

/-- 路径上存在一个「两 oracle 答案不同」的查询串。 -/
def HasWitnessQuery {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) : Prop :=
  ∃ w ∈ (M.unfold t c).asked A, A w ≠ B w

/-- **② 的骨架（任意 oracle）**：输出不同 ⇒ 路径上必有答案不同的查询串。

    证明就是 ① 的逆否：若路径上处处答案相同，`otm_congruent` 说两次运行逐字相同，
    与「输出不同」矛盾。 -/
theorem queried_disagreement_of_differs {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun A t c ≠ M.orun B t c) :
    HasWitnessQuery M A B t c := by
  by_contra h
  have h' : ∀ w ∈ (M.unfold t c).asked A, A w = B w := by
    intro w hw
    by_contra hne'
    exact h ⟨w, hw, hne'⟩
  exact hne (otm_congruent M A B t c h')

/-- `Distinguishes` 的等价改写（只是为了 §3 叙述顺）。 -/
theorem distinguishes_imp_hasWitnessQuery {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) :
    Distinguishes M A B t c → HasWitnessQuery M A B t c :=
  queried_disagreement_of_differs M A B t c

/-- **② 的代数版（点级）**：输出不同 ⇒ 某个会问到的串能解码，且解码点上两个低次扩展不同。

    注意前提的形状：**不要求** `f`、`g` 在某点不同；结论也不指名某个 `y`。
    它说的是「两个扩展在某个被查询的点上不同」——这是可证的正确版本。 -/
theorem differs_forces_eval_differs {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun (algOracleBit p nbits m f) t c
         ≠ M.orun (algOracleBit p nbits m g) t c) :
    ∃ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
      ∃ (x : Fin m → ZMod p) (j : ℕ),
        decQuery p nbits m w = some (x, j) ∧
          MvPolynomial.eval x (extPoly (m := m) (ZMod p) f)
            ≠ MvPolynomial.eval x (extPoly (m := m) (ZMod p) g) := by
  obtain ⟨w, hw, hdiff⟩ :=
    queried_disagreement_of_differs M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c hne
  refine ⟨w, hw, ?_⟩
  cases hd : decQuery p nbits m w with
  | none =>
      have h1 : algOracleBit p nbits m f w = false := algOracleBit_of_decQuery_none f w hd
      have h2 : algOracleBit p nbits m g w = false := algOracleBit_of_decQuery_none g w hd
      exact absurd (h1.trans h2.symm) hdiff
  | some xj =>
      rcases xj with ⟨x, j⟩
      refine ⟨x, j, rfl, ?_⟩
      intro heval
      apply hdiff
      rw [algOracleBit_of_decQuery f w x j hd,
          algOracleBit_of_decQuery g w x j hd, heval]

/-- **② 的立方体点推论**：若见证查询解码到立方体点 `cubePt z`，则 `f z ≠ g z`。

    这是「差异点」能落到布尔坐标上的唯一情形——而且是 `z`，不是原本任选的 `y`。 -/
theorem f_ne_g_of_cube_decQuery {p nbits m : ℕ} [Fact p.Prime]
    (f g : (Fin m → Bool) → Bool) {w : List Bool} {z : Fin m → Bool} {j : ℕ}
    (hdec : decQuery p nbits m w = some (cubePt (R := ZMod p) z, j))
    (hdiff : algOracleBit p nbits m f w ≠ algOracleBit p nbits m g w) :
    f z ≠ g z := by
  intro hfg
  apply hdiff
  apply algOracleBit_eq_of_eval_eq f g hdec
  rw [extPoly_eval_cube, extPoly_eval_cube, hfg]

/-- **② 汇总（卡片的 `differs_at_iff_queried`）**：一个见证串同时给出三件事。

    ⚠️ 名字沿用卡片，但内容是**单向（⇒）**：输出不同 ⇒ 存在这样的见证串。
    反向（有见证串 ⇒ 输出不同）一般**不成立**——机器可以在某个串上拿到不同答案却
    之后不依赖它（或两分支殊途同归到同一格局），本文件不作这种声称。

    三件事：
    1. 两个 oracle 在该串上答案不同；
    2. 该串能解码到某个点 `x`，`f`、`g` 的低次扩展在 `x` 处不同；
    3. 若解码点是立方体点 `cubePt z`，则 `f z ≠ g z`。 -/
theorem differs_at_iff_queried {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun (algOracleBit p nbits m f) t c
         ≠ M.orun (algOracleBit p nbits m g) t c) :
    ∃ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
      (algOracleBit p nbits m f w ≠ algOracleBit p nbits m g w) ∧
      (∃ (x : Fin m → ZMod p) (j : ℕ),
          decQuery p nbits m w = some (x, j) ∧
            MvPolynomial.eval x (extPoly (m := m) (ZMod p) f)
              ≠ MvPolynomial.eval x (extPoly (m := m) (ZMod p) g)) ∧
      (∀ (z : Fin m → Bool) (j : ℕ),
          decQuery p nbits m w = some (cubePt (R := ZMod p) z, j) → f z ≠ g z) := by
  obtain ⟨w, hw, hdiff⟩ :=
    queried_disagreement_of_differs M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c hne
  refine ⟨w, hw, hdiff, ?_, ?_⟩
  · cases hd : decQuery p nbits m w with
    | none =>
        have h1 : algOracleBit p nbits m f w = false := algOracleBit_of_decQuery_none f w hd
        have h2 : algOracleBit p nbits m g w = false := algOracleBit_of_decQuery_none g w hd
        exact absurd (h1.trans h2.symm) hdiff
    | some xj =>
        rcases xj with ⟨x, j⟩
        refine ⟨x, j, rfl, ?_⟩
        intro heval
        apply hdiff
        rw [algOracleBit_of_decQuery f w x j hd,
            algOracleBit_of_decQuery g w x j hd, heval]
  · intro z j hd
    exact f_ne_g_of_cube_decQuery f g hd hdiff

/-! ## §4 支撑形式：只在少数串上不同的 oracle

「差异必被问到」最干净的用法：如果两个 oracle 的差异**只**发生在某个集合 `D` 里，
那任何能区分它们的运行都必须问到 `D` 中的串。这是把 ② 说成集合语言。 -/

/-- **支撑形式**：若两个 oracle 在 `D` 之外处处相同，而机器能区分它们，
    则路径上必有一个查询串落在 `D` 里。 -/
theorem queried_mem_of_support {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) (D : Set (List Bool))
    (h : ∀ w, w ∉ D → A w = B w)
    (hne : M.orun A t c ≠ M.orun B t c) :
    ∃ w ∈ (M.unfold t c).asked A, w ∈ D := by
  obtain ⟨w, hw, hdiff⟩ := queried_disagreement_of_differs M A B t c hne
  exact ⟨w, hw, by
    by_contra hwD
    exact hdiff (h w hwD)⟩

/-- **单点支撑**：若两个 oracle 只在**唯一一个串** `q` 上不同，则能区分它们的运行必问 `q`。
    这是「解出差异的那个串必在路径上」在字符串级的正确读法。 -/
theorem distinguishes_only_at_query {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) (q : List Bool)
    (h : ∀ w, w ≠ q → A w = B w)
    (hne : M.orun A t c ≠ M.orun B t c) :
    q ∈ (M.unfold t c).asked A := by
  obtain ⟨w, hw, hdiff⟩ := queried_disagreement_of_differs M A B t c hne
  have hwq : w = q := by
    by_contra h'
    exact hdiff (h w h')
  rwa [hwq] at hw

/-! ## §5 ③ 计数式推论（照实：这里只有平凡界）

把 ② 说成数字：能区分 ⇒ 至少一个不同查询 ⇒ 不同查询数 `≥ 1`。
配合 `AlgQueryBound.distinct_queries_le`（`t` 步内不同查询 ≤ `t`）得到
`1 ≤ 不同查询数 ≤ t`，顺带推出 `0 < t`（零步运行不可能区分两个 oracle）。

⚠️ **这是平凡界。** 它**不是** AW 的下界（`2^m` 级 / `Ω(m)` 位）。这里没有任何
「`m` 越大越难」的内容——一次查询就能拿到整个扩展值的一位，一次运行也能问很多点。
真正的 AW 下界需要关于「查询点必须如何避开差异零点集」的代数几何论证，
本文件没有、也不声称有。 -/

/-- **③ 平凡下界**：输出不同 ⇒ 路径上的查询列表非空。 -/
theorem queries_nonempty_of_differs {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun (algOracleBit p nbits m f) t c
         ≠ M.orun (algOracleBit p nbits m g) t c) :
    (M.unfold t c).asked (algOracleBit p nbits m f) ≠ [] := by
  obtain ⟨w, hw, -⟩ :=
    queried_disagreement_of_differs M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c hne
  intro hnil
  rw [hnil] at hw
  simp at hw

/-- **③ 数字形式（下界）**：输出不同 ⇒ 不同查询串数 `≥ 1`。 -/
theorem one_le_distinct_queries_of_differs {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun (algOracleBit p nbits m f) t c
         ≠ M.orun (algOracleBit p nbits m g) t c) :
    1 ≤ ((M.unfold t c).asked (algOracleBit p nbits m f)).toFinset.card := by
  obtain ⟨w, hw, -⟩ :=
    queried_disagreement_of_differs M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c hne
  have hnonempty : ((M.unfold t c).asked (algOracleBit p nbits m f)).toFinset.Nonempty :=
    ⟨w, by simpa using hw⟩
  have hpos : 0 < ((M.unfold t c).asked (algOracleBit p nbits m f)).toFinset.card :=
    Finset.card_pos.mpr hnonempty
  omega

/-- **③ 夹逼**：输出不同 ⇒ `1 ≤ 不同查询数 ≤ t`。
    下界是平凡的（§5 开头已登记）；上界来自 `AlgQueryBound.distinct_queries_le`。 -/
theorem diff_queries_between_one_and_t {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun (algOracleBit p nbits m f) t c
         ≠ M.orun (algOracleBit p nbits m g) t c) :
    1 ≤ ((M.unfold t c).asked (algOracleBit p nbits m f)).toFinset.card ∧
      ((M.unfold t c).asked (algOracleBit p nbits m f)).toFinset.card ≤ t :=
  ⟨one_le_distinct_queries_of_differs M p nbits m f g t c hne,
   M.distinct_queries_le _ t c⟩

/-- **③ 时间下界**：零步运行不能区分两个 oracle；故「输出不同」蕴含 `0 < t`。 -/
theorem t_pos_of_differs {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (p nbits m : ℕ) [Fact p.Prime] (f g : (Fin m → Bool) → Bool) (t : ℕ) (c : OCfg Q Γ)
    (hne : M.orun (algOracleBit p nbits m f) t c
         ≠ M.orun (algOracleBit p nbits m g) t c) :
    0 < t := by
  have h1 := (diff_queries_between_one_and_t M p nbits m f g t c hne).1
  have h2 := (diff_queries_between_one_and_t M p nbits m f g t c hne).2
  omega

/-- 零步运行的精确形态：两次运行都是同一个初始格局，天然相等。 -/
theorem zero_steps_no_separation {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (c : OCfg Q Γ) :
    M.orun A 0 c = M.orun B 0 c :=
  rfl

/-- 立方体点共 `2^m` 个（记账用；**不是**任何下界）。 -/
theorem card_cube_points (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp [Fintype.card_fin, Fintype.card_bool]

/-! ## §6 边界自检

* `t = 0`：§5 的 `zero_steps_no_separation`，无查询、无分离。
* `nbits = 0`：查询编码恒 `[]`（`AlgWorldSeparation.encQuery_zero`），整个位编码退化成一个
  bit（`algOracleBit_zero_eq_iff`）。本文件 §3 的定理对它**仍然成立**（路径级），
  但卡片的点级措辞「必问到 `y` 的编码」在这里明显是假的——下面给显式反例。
* `m = 0`：查询只剩位下标，oracle 只依赖 `f` 在空向量上的那一位；
  下面 `m_zero_oracle_eq_of_agree` 记录这一点。 -/

/-- `nbits = 0` 时，编码查询（不论问哪个点、哪一位）都答同一个 bit。 -/
theorem zero_nbits_encoded_query_single_bit {p m : ℕ} [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) (j : ℕ) :
    algOracleBit p 0 m f (encQuery p 0 m x j)
      = (if f (fun _ : Fin m => false) then (1 : ZMod p) else 0).val.testBit 0 := by
  rw [encQuery_zero, algOracleBit_zero_nil]

/-- **点级措辞在 `nbits = 0` 处确实为假**：存在 `f`、`g` 在某点 `y` 不同，
    但 `nbits = 0` 的两个代数 oracle 完全相同（`m = 1`，`p = 2`）。
    所以本文件不敢写「必问到 `y` 的编码」，只写「必问到扩展值不同的某个点」。 -/
theorem zero_nbits_misses_difference_at_point :
    ∃ (f g : (Fin 1 → Bool) → Bool) (y : Fin 1 → Bool),
      f y ≠ g y ∧ algOracleBit 2 0 1 f = algOracleBit 2 0 1 g := by
  refine ⟨fun x => x 0, fun _ => false, fun _ => true, by simp, ?_⟩
  exact (algOracleBit_zero_eq_iff (p := 2) (m := 1) _ _).mpr rfl

/-- `m = 0` 时，oracle 只记住 `f` 在（唯一的）空向量上的值：
    只要 `f`、`g` 在空向量上相同，两个 oracle 就**逐点相同**（`nbits` 任意）。 -/
theorem m_zero_oracle_eq_of_agree {p nbits : ℕ} [Fact p.Prime]
    {f g : (Fin 0 → Bool) → Bool}
    (h : f (fun i : Fin 0 => i.elim0) = g (fun i : Fin 0 => i.elim0)) :
    algOracleBit p nbits 0 f = algOracleBit p nbits 0 g := by
  funext w
  cases hd : decQuery p nbits 0 w with
  | none =>
      rw [algOracleBit_of_decQuery_none f w hd, algOracleBit_of_decQuery_none g w hd]
  | some xj =>
      rcases xj with ⟨x, j⟩
      rw [algOracleBit_of_decQuery f w x j hd, algOracleBit_of_decQuery g w x j hd]
      have hx : x = cubePt (R := ZMod p) (fun i : Fin 0 => i.elim0) := by
        funext i
        exact i.elim0
      rw [hx, extPoly_eval_cube, extPoly_eval_cube, h]

/-- `m = 0` 的查询串长度：只剩位下标那 `nbits` 位，没有元素负载。 -/
theorem m_zero_query_length (p nbits : ℕ) (x : Fin 0 → ZMod p) (j : ℕ) :
    (encQuery p nbits 0 x j).length = nbits := by
  rw [encQuery_bit_cost]
  simp

end PvsNP
