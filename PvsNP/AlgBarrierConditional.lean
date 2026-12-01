/-
  PvsNP/AlgBarrierConditional.lean

  **代数化屏障的条件式真身**（S2-N110）。

  口径（先说清楚，别被标题骗）：
  本文件证明的**不是**「代数化屏障成立」，而是它的条件式版本：

      给定一个 P=NP 的**代数** oracle 世界，
      则「P ≠ NP」这个命题族不可代数化证明。

  为什么需要「代数」二字：`Algebrizing S` 的定义（见 `AlgStatement.lean`）是

      ∀ A p nbits m [Fact p.Prime] f, S A → S (algOracleBit p nbits m f)

  它只把 `S` 从**任意**世界搬到 `algOracleBit …` 的**像里**。所以拿它取逆否，
  能得到的只是

      ¬ S (某个 algOracleBit …)  →  ∀ A, ¬ S A

  ——坍缩见证必须**落在 `algOracleBit` 的像里**才能实例化。任意的
  `∃ A, P^A = NP^A`（不保证代数性）推不出 `¬ Algebrizing S`，
  这正是第①道缺口与第三道屏障之间**尚未接通**的那一步（见 §8）。

  本文件的真实链条（每条都可机器检查）：

      一个代数世界坍缩  ──逆否──▶  所有世界都坍缩  ──与 bgs_separation 矛盾──▶  ¬ Algebrizing

  以及等价的对偶说法：`Algebrizing` 成立 ⇒ 所有代数世界都分离。

  §1  两个对象：`sepStatement` / `AlgCollapseWitness`
  §2  逆否引擎：代数世界失手 ⇒ 处处失手
  §3  主定理：一个代数世界坍缩 ⇒ 不可代数化证明（带像前提的 ①）
  §4  ① 的存在形式：∃ 代数坍缩世界
  §5  ④ 对偶：`Algebrizing` ⇒ 所有代数世界都分离
  §6  推论：坍缩会「传染」到所有 oracle
  §7  ③ 账本：把 `UpspaceSliceGap` 那条坍缩链摆进来
  §8  未证缺口登记（`def`，不断言）
  §9  附：坍缩命题本身不相对化
  §10 公理自检

  零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.AlgStatement
import PvsNP.Verifier
import PvsNP.Collapse

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 两个对象 -/

/-- 「`P ≠ NP`」作为一个**关于 oracle 的命题族**：在世界的每个 oracle 下，
    都断言 `OracleP A ≠ OracleNP A`。

    注意这不是一个固定 `Prop`——相对化/代数化这两个词只对命题族有意义。 -/
def sepStatement : OracleStatement := fun A => OracleP A ≠ OracleNP A

/-- 「`A` 是某个**非退化**代数 oracle」：`A` 落在 `algOracleBit p nbits m f` 的像里，
    且位宽 `nbits` 为正。

    写成 `def` 而不是 `Set.range`，是因为 `algOracleBit` 的实例参数 `Fact p.Prime`
    依赖 `p`，用 `Σ`/`Set.range` 会很别扭；这里直接用存在量化摊开。

    ⚠️ D11（S2-N118）：`0 < nbits` 是**有意**加进来的。`nbits = 0` 时 `encQuery p 0 m x j = []`
    （`AlgWorldSeparation.encQuery_zero`），oracle 退化成一个常值函数——空串上答 `f 0⃗`
    的那一位、其余一律 `false`。把这种退化 oracle 当「代数坍缩世界」的见证，是把
    屏障说弱了。正位宽由守门定理 `algCollapseWitness_ne_zero` 钉死。 -/
def AlgCollapseWitness (A : List Bool → Bool) : Prop :=
  ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
    0 < nbits ∧ A = @algOracleBit p nbits m inst f

/-- `sepStatement` 在某世界成立，就是 `P ≠ NP` 在那里成立（定义即应用）。 -/
theorem sepStatement_holdsAt (A : List Bool → Bool) :
    HoldsAt sepStatement A ↔ OracleP A ≠ OracleNP A :=
  Iff.rfl

/-- `AlgCollapseWitness` 的展开版，方便 `obtain`（注意 `0 < nbits` 的位置）。 -/
theorem algCollapseWitness_iff (A : List Bool → Bool) :
    AlgCollapseWitness A ↔
      ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
        0 < nbits ∧ A = @algOracleBit p nbits m inst f :=
  Iff.rfl

/-- **守门定理（D11 钉死）**：代数坍缩见证里**必有**正位宽。
    这就是定义的展开，单独立一条是为了让「见证必有 `0 < nbits`」能被 `#check` 到、
    也被下游当接口用；谁再想让退化 oracle 冒充见证，就会在这一步卡住。 -/
theorem algCollapseWitness_ne_zero {A : List Bool → Bool} (h : AlgCollapseWitness A) :
    ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
      0 < nbits ∧ A = @algOracleBit p nbits m inst f :=
  h

/-! ## §2 逆否引擎

这是全部内容的**唯一发动机**，值得单独成条。

`Algebrizing S` 给的是 `S A → S Ã`（`Ã` 为代数 oracle）。
取逆否就是 `¬ S Ã → ¬ S A`；由于 `A` 是全称量化的，**一个代数世界的失手
会让 `S` 在所有世界失手**。 -/

/-- **逆否引擎**：若 `S` 在某个代数 oracle 处失败，则 `S` 在**每个** oracle 处都失败
    （前提是 `S` 代数化）。 -/
theorem algebrizing_alg_failure_kills_all {S : OracleStatement} (hAlg : Algebrizing S)
    (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool)
    (h : ¬ S (algOracleBit p nbits m f)) :
    ∀ B : List Bool → Bool, ¬ S B := by
  intro B hB
  exact h (hAlg B p nbits m f hB)

/-! ## §3 主定理：一个代数世界坍缩 ⇒ `P ≠ NP` 不可代数化证明

这是本文件能给出的**最强条件形式**（不是无条件）：前提是「某个代数世界坍缩」
（`h : OracleP (algOracleBit …) = OracleNP (algOracleBit …)`，显式参数给出）。
注意**不需要** `0 < nbits`：`Algebrizing` 的定义对 `nbits` 没有任何约束，
所以正性前提是多余的（这本身说明该定义偏弱，见 §8 的讨论）。

正因为本定理对**任意** `nbits` 成立，下面 `algebrization_barrier_of_collapse_world`
里从 `AlgCollapseWitness` 解构出的 `hnb : 0 < nbits` **不进证明**——它只是定义的
诚实性要求（D11），不是证明需要；退化的 `nbits = 0` 情形依旧由本定理直接覆盖。 -/

/-- **主定理（一个代数世界坍缩 ⇒ 不可代数化证明）**。

    若某个代数 oracle `algOracleBit p nbits m f` 处 `P = NP`，则
    `fun A => OracleP A ≠ OracleNP A` 不可代数化。

    证明：反设 `Algebrizing sepStatement`。由 `bgs_separation` 取一个
    `P^B ≠ NP^B` 的世界 `B`，把它作为源实例化 `Algebrizing`
    （目标正是给定的代数 oracle），得到该代数 oracle 处 `P^Ã ≠ NP^Ã`，
    与假设的 `P^Ã = NP^Ã` 矛盾。 -/
theorem algebrization_barrier_of_one_alg_world
    (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool)
    (h : OracleP (algOracleBit p nbits m f) = OracleNP (algOracleBit p nbits m f)) :
    ¬ Algebrizing sepStatement := by
  intro hAlg
  obtain ⟨B, hB⟩ := bgs_separation
  exact (hAlg B p nbits m f hB) h

/-- **① 的诚实形式**：若坍缩见证 `A` 同时是代数 oracle，则不可代数化证明。
    （交接卡 §2-① 的原始陈述要求 `A` 任意；**那条在这里推不出来**，见 §8。）

    D11（S2-N118）：见证现在自带 `hnb : 0 < nbits`。此处的 `hnb` **确实没进证明**：
    本定理直接转发给 `algebrization_barrier_of_one_alg_world`，而那条对任意 `nbits` 成立；
    也就是说本条只是「把见证拆开」，不靠正性。正性的作用是把退化 oracle 挡在
    `AlgCollapseWitness` **之外**，不是帮本条证明。 -/
theorem algebrization_barrier_of_collapse_world
    (A : List Bool → Bool) (hA : AlgCollapseWitness A)
    (h : OracleP A = OracleNP A) :
    ¬ Algebrizing sepStatement := by
  obtain ⟨p, nbits, m, inst, f, _hnb, rfl⟩ := hA
  exact algebrization_barrier_of_one_alg_world p nbits m f h

/-! ## §4 ① 的存在形式

把 §3 的见证打包成存在量化：只要有**某个**代数世界坍缩就够了。
这就是交接卡 §2-② 的形状（也是 AW 里 `Ã` 必须在像里的形状）。 -/

/-- ① 的 `∃` 形式：存在某个代数坍缩世界，则不可代数化证明。 -/
theorem algebrization_barrier_of_alg_collapse_world
    (hW : ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A) :
    ¬ Algebrizing sepStatement := by
  obtain ⟨A, hw, h⟩ := hW
  exact algebrization_barrier_of_collapse_world A hw h

/-! ## §5 ④ 对偶形式：`Algebrizing` ⇒ 所有代数世界都分离

交接卡 §2-④ 想写「`Algebrizing` ⇒ 不存在坍缩世界」。**那也推不出来**（同样
卡在像外面）。能推出来的是「不存在**代数**坍缩世界」，这已经够讲清楚屏障：

    代数化的分离证明，必须承认所有代数 oracle 世界都分离。 -/

/-- **④ 的诚实形式**：若 `P ≠ NP` 可代数化证明，则**每个**代数 oracle 处都分离。 -/
theorem algebrizing_separation_at_alg
    (hAlg : Algebrizing sepStatement)
    (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    OracleP (algOracleBit p nbits m f) ≠ OracleNP (algOracleBit p nbits m f) := by
  obtain ⟨B, hB⟩ := bgs_separation
  exact hAlg B p nbits m f hB

/-- ④ 的「不存在」形式：`Algebrizing` 排除一切**代数**坍缩世界。 -/
theorem no_alg_collapse_of_algebrizing (hAlg : Algebrizing sepStatement) :
    ¬ ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A := by
  rintro ⟨A, hw, h⟩
  exact algebrization_barrier_of_collapse_world A hw h hAlg

/-! ## §6 推论：坍缩会「传染」到所有 oracle

把 §2 的引擎套到 `sepStatement` 上：只要有一个代数世界坍缩，
那么在 `Algebrizing` 假设下，**每个** oracle 世界都坍缩——包括 BGS 造出来的那个
分离世界。矛盾就是这么来的。 -/

/-- **传染性**：假设 `P ≠ NP` 代数化，且某个代数 oracle 坍缩，
    则**所有** oracle 都坍缩（`P^B = NP^B` 对每个 `B`）。 -/
theorem algebrizing_forces_collapse_everywhere
    (hAlg : Algebrizing sepStatement)
    (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool)
    (h : OracleP (algOracleBit p nbits m f) = OracleNP (algOracleBit p nbits m f)) :
    ∀ B : List Bool → Bool, OracleP B = OracleNP B := by
  intro B
  by_contra hne
  exact (hAlg B p nbits m f hne) h

/-- 传染性的「打击 BGS」版：同上假设下，`bgs_separation` 的见证也会坍缩，
    直接给出矛盾。这是 §3 主定理的另一种走法（保留作交叉检查）。 -/
theorem bgs_oracle_collapses_of_alg_collapse
    (hAlg : Algebrizing sepStatement)
    (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool)
    (h : OracleP (algOracleBit p nbits m f) = OracleNP (algOracleBit p nbits m f)) :
    OracleP (Classical.choose bgs_separation) = OracleNP (Classical.choose bgs_separation) :=
  algebrizing_forces_collapse_everywhere hAlg p nbits m f h _

/-! ## §7 ③ 账本：把库里那条坍缩链摆进来

库里 `bgs_collapse`（`Collapse.lean`）的形状是

    UpspaceSliceGap → ∃ A, OracleP A = OracleNP A

它给的是**某个**坍缩世界，而它的见证是 `collapseA` 那一路构造出来的 oracle，
**没有**（也没人）证明它是某个 `algOracleBit …`。所以：

    UpspaceSliceGap → 坍缩        （已有：bgs_collapse）
    代数坍缩      → ¬ 代数化       （本文件 §3）
    ↑ 两条链的接口 = 「坍缩见证落在 algOracleBit 的像里」← **没证**

下面把两条链并排摆出来（这不是合成定理，是账本）。 -/

/-- **③ 账本**：`UpspaceSliceGap` 给出坍缩世界；`Algebrizing` 则要求所有代数世界分离。
    两条同时成立并不矛盾——缺口正是「`bgs_collapse` 的见证是否为代数 oracle」。 -/
theorem collapse_barrier_ledger (hSlice : UpspaceSliceGap) :
    (∃ A, OracleP A = OracleNP A) ∧
    (Algebrizing sepStatement →
      ∀ (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool),
        OracleP (algOracleBit p nbits m f) ≠ OracleNP (algOracleBit p nbits m f)) :=
  ⟨bgs_collapse hSlice, algebrizing_separation_at_alg⟩

/-! ## §8 未证缺口登记（`def`，永不断言）

下面两个 `def : Prop` 是本文件的**诚实边界**：它们既可被未来假设，也可被未来
证伪，但本文件不声称它们中的任何一个。写法沿用 `AlgStatement.lean` 里
`Algebrizing_not_impl_relativizing` 的惯例（登记而不证明）。

为什么无条件的 ①/④ 在这里推不出来：`Algebrizing S` 的两个量化端是
「任意源世界」与「代数目标世界」；它**从不比较两个非代数世界**，也从不
把非代数世界映到代数世界。因此取 `S := sepStatement` 时，
`¬S A₀`（任意 `A₀` 坍缩）与 `S Ã`（代数世界分离）可以同时为真，
不产生矛盾。要接通，必须额外知道 `A₀` 是代数的——这就是下面第一个 `def`。 -/

/-- **未证缺口 A**：存在一个**代数**坍缩世界。证了它，§3 就直接给出
    「`P ≠ NP` 不可代数化证明」（在 `bgs_separation` 已无条件成立的前提下）。 -/
def alg_collapse_world_exists : Prop :=
  ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A

/-- **未证缺口 B**：交接卡 §2-① 的无条件形状。本文件**不**断言它；
    §4 只断言了它的「代数见证」版。若将来能证明「每个坍缩世界都可替换成
    一个代数坍缩世界」，这条就跟着成立。 -/
def unrestricted_collapse_barrier : Prop :=
  (∃ A : List Bool → Bool, OracleP A = OracleNP A) →
    ¬ Algebrizing sepStatement

/-- 缺口 A ⇒ 缺口 B：即 §3 的主定理就是两者之间的桥（方向检查用）。 -/
theorem alg_collapse_world_exists_implies_unrestricted
    (h : alg_collapse_world_exists) : unrestricted_collapse_barrier :=
  fun _ => algebrization_barrier_of_alg_collapse_world h

/-! ## §9 附：坍缩命题本身不相对化

要说清楚「为什么不是白证」：把 `P = NP` 当作命题族，它在所有 oracle 下**不**成立
（`bgs_separation`）。所以「坍缩」不是相对化的命题族；
相对化屏障管不到它，代数化屏障才是相关的那道。这条也解释了为什么
`sepStatement` 必须以「存在坍缩世界」为前提来讨论。 -/

/-- 「坍缩」命题族不相对化：`bgs_separation` 的见证处 `P ≠ NP`。 -/
theorem not_relativizing_collapseStatement :
    ¬ Relativizing (fun A : List Bool → Bool => OracleP A = OracleNP A) := by
  intro h
  obtain ⟨B, hB⟩ := bgs_separation
  exact hB (h B)

/-! ## §10 公理自检 -/

#print axioms sepStatement_holdsAt
#print axioms algCollapseWitness_iff
#print axioms algCollapseWitness_ne_zero
#print axioms algebrizing_alg_failure_kills_all
#print axioms algebrization_barrier_of_one_alg_world
#print axioms algebrization_barrier_of_collapse_world
#print axioms algebrization_barrier_of_alg_collapse_world
#print axioms algebrizing_separation_at_alg
#print axioms no_alg_collapse_of_algebrizing
#print axioms algebrizing_forces_collapse_everywhere
#print axioms bgs_oracle_collapses_of_alg_collapse
#print axioms collapse_barrier_ledger
#print axioms alg_collapse_world_exists_implies_unrestricted
#print axioms not_relativizing_collapseStatement

end PvsNP
